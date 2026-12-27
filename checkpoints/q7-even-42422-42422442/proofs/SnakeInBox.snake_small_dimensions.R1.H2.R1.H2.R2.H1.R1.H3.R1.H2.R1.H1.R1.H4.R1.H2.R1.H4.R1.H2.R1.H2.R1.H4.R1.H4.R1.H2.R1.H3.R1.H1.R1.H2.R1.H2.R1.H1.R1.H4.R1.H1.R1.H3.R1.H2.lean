import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517937393688) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 7379472340983537303592) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 1062939679260966924) (lf 13490512007) (lf 13490512007)) (node (lf 17114718439) (lf 8781442902787499622436) (lf 17114718439) (lf 17114718439))) (node (node (lf 92918464454789) (lf 107214597996598) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292645) (lf 1008918473160097838) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 17181032462) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753999036600) (lf 1153024869840420902) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 114910844559503) (lf 756683906128085008) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852236851) (lf 1004399484933111844) (lf 7852236851) (lf 7852236851)) (node (lf 1826971) (lf 1153024868632461332) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 1153049059767681072) (lf 3490079) (lf 3490079))) (node (node (lf 12684845205) (lf 918817891967942680) (lf 12684845205) (lf 12684845205)) (node (lf 11585104750433446281258) (lf 855777396815904776) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167)) (node (lf 3309923) (lf 140753461821550) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 1144021518340046878) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 1008898681950650408) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 1062942977795899404) (lf 128107132035269) (lf 128107132035269)) (node (lf 17248919761) (lf 1153022670682914852) (lf 17248919761) (lf 17248919761))) (node (node (lf 2885804043) (lf 123156241842234) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349415) (lf 918839882200645690) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 1153055654555844622) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089087) (lf 8707655929791062081578) (lf 2089087) (lf 2089087))) (node (node (lf 10268876947) (lf 7600878292670588829712) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 122608298639410) (lf 1499191) (lf 1499191)) (node (lf 1826975) (lf 127554355527716) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 936853188043735090) (lf 3178801) (lf 3178801))) (node (node (lf 999903581552459918) (lf 8265006119719660945432) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117047) (lf 8781496930589865377800) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282128667113555558440) (lf 15570813032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3187075) (lf 1153055660864077932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1144021519011135528) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1071954575231434764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 8707800041680603316260) (lf 16443662515) (lf 16443662515))) (node (node (lf 43433863667727) (lf 1008916280780783688) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622097) (lf 9371864829330008408128) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443285653) (lf 6493992585651732906004) (lf 16443285653) (lf 16443285653)) (node (lf 17249067201) (lf 1044939578563952682) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671546503) (lf 8265069165716397735952) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841239) (lf 846751500762972168) (lf 105015642841239) (lf 105015642841239)) (node (lf 1876163) (lf 101166478721066) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 9002857885863061717048) (lf 3522875) (lf 3522875))) (node (node (lf 774711505958748292) (lf 6715389548831227346974) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691421881) (lf 738671705165299724) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742763) (lf 17181802604) (lf 7315742763) (lf 7315742763)) (lf 878285499884830736))) (node (node (node (lf 22541666230281) (lf 100066497314862) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898341) (lf 900819985864507438) (lf 33538124898341) (lf 33538124898341)) (node (lf 129756131049668) (lf 140750642249740) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023607) (lf 6567833615037838524454) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 684626312090026000) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1004399483456716814) (lf 12953460881) (lf 12953460881)) (node (lf 2023647) (lf 8707655917696434176020) (lf 2023647) (lf 2023647)) (node (lf 3244301) (lf 1153019372953288752) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 756688304174596120) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543145) (lf 130851011411976) (lf 4362543145) (lf 4362543145)) (node (lf 7047258149) (lf 127555160834096) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 7674728343549600366652) (lf 3359055) (lf 3359055))) (node (node (lf 1035920284480454790) (lf 918821190502924318) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 13959299084) (lf 1663171) (lf 1663171)) (node (lf 13429720636300764741676) (lf 855777398694952996) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 83565971005464)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819744752982736926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339370061833) (lf 92362869424168) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 801731996492808204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960233) (lf 6936777502612443775012) (lf 16040960233) (lf 16040960233))) (node (node (lf 110511187435657) (lf 927848737836482614) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 918834384642457654) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 6936723447322287325198) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 1153029267886997542) (lf 1007675) (lf 1007675))) (node (node (lf 936845489248256136) (lf 6715389541134645952528) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094107685) (lf 1044957720103157796) (lf 4094107685) (lf 4094107685)) (node (lf 137453853294746) (lf 1153049057888632852) (lf 137453853294746) (lf 137453853294746)) (node (lf 3227941) (lf 1153052358302613552) (lf 3227941) (lf 3227941))) (node (node (lf 12617728148) (lf 819738698957897752) (lf 12617728148) (lf 12617728148)) (node (lf 4362575931) (lf 6936768480020026228744) (lf 4362575931) (lf 4362575931)) (node (lf 16040927463) (lf 130854232637496) (lf 16040927463) (lf 16040927463)) (node (lf 3309929) (lf 1153051260133146692) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 819747502097350696) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 8265006128515753967656) (lf 101716168319113) (lf 101716168319113)) (node (lf 936859236700815496) (lf 828759092217905164) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248886961) (lf 8707709969688055742500) (lf 17248886961) (lf 17248886961))) (node (node (lf 13624500363) (lf 900825489529700416) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060967) (lf 927851479636181050) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206735) (lf 96766955749396) (lf 15101206735) (lf 15101206735)) (node (lf 14093884496544902529118) (lf 855781797144182826) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268876933) (lf 900799095143612432) (lf 10268876933) (lf 10268876933)) (node (lf 11437512781245968695318) (lf 1044957721445335096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585320401457348688) (lf 17181212708) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 8560226096787239862322) (lf 3375413) (lf 3375413))) (node (node (lf 319523) (lf 9371846792941266337816) (lf 319523) (lf 319523)) (node (lf 139650863194294) (lf 1153029265873731592) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638257865) (lf 2097342) (lf 15638257865) (lf 15638257865)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 878301994438541356) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 1144008871808286764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 140749836845068) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 8781695104366632828964) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431691) (lf 1008918477656555596) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416572945) (lf 8265069196502723313736) (lf 35737416572945) (lf 35737416572945)) (node (lf 16376168596) (lf 855774099086278676) (lf 16376168596) (lf 16376168596)) (node (lf 17248821441) (lf 1153035865225297962) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 6346391613663047041048) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 6936615357632695353352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 114360618450986) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 1153029269094957112) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 7527046288075924013086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 1062930883167813644) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726091) (lf 6494001601647080685604) (lf 15906726091) (lf 15906726091)) (lf 107212047859728))) (node (node (node (lf 79790579942186610048679940) (lf 105564055535662) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723179) (lf 1144014369366392878) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465414) (lf 1099005860212703244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114783927) (lf 8560081975002093977638) (lf 17114783927) (lf 17114783927))) (node (node (lf 26939175854089) (lf 9371630615761105649680) (lf 26939175854089) (lf 26939175854089)) (node (lf 7718002739) (lf 14966620196) (lf 7718002739) (lf 7718002739)) (node (lf 135254830006422) (lf 6936777493816350752788) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326223) (lf 9002839867066505691184) (lf 3326223) (lf 3326223))) (node (node (lf 828746454143238280) (lf 6715389545532692463640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 6493992579054663139336) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778560549) (lf 17181311024) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 8560226102284798001212) (lf 3211601) (lf 3211601))) (node (node (lf 26940786663461) (lf 7527136360068471586846) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940559313576148996) (lf 16375513100) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 8707628904894762926116) (lf 15906676909) (lf 15906676909)) (lf 819744752580083736)))) (node (node (node (node (lf 1335429) (lf 864780749256523806) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 927833887449923624) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 1098969576328445964) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927441) (lf 9002812838871671652388) (lf 16040927441) (lf 16040927441))) (node (node (lf 7379382255801213173892) (lf 105557411708963) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304812916909) (lf 7600923349557583544374) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 1153014972625010702) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654823035114) (lf 1153051258119880742) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 3422724115) (lf 819734300642885648) (lf 3422724115) (lf 3422724115)) (node (lf 7852204069) (lf 140752454975524) (lf 7852204069) (lf 7852204069)) (node (lf 1826911) (lf 93469494558756) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7674674294856513683506) (lf 3211559) (lf 3211559))) (node (node (lf 1288081172555055126) (lf 864774695634288664) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 4094124077) (lf 9002803816279254106120) (lf 4094124077) (lf 4094124077)) (node (lf 16040911047) (lf 107764756545596) (lf 16040911047) (lf 16040911047)) (node (lf 3309933) (lf 1153051260938453072) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630585349) (lf 107213658472488) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 94561892679724) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 1044931877552914444) (lf 1663051) (lf 1663051)) (node (lf 1153052362330144944) (lf 936853187104210980) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 81000834017446539126980612) (lf 927847081589604387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810447) (lf 1144026463994478650) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556881) (lf 12751896596) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310388927) (lf 1153019372550635562) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3691192343) (lf 7379562399781945344016) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 134155385421940) (lf 101717107957911) (lf 101717107957911)) (node (lf 140752589668560) (lf 103365233573926) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 9003056040948131495986) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 9371954879332323426328) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1153052355618258952) (lf 1581121) (lf 1581121)) (node (lf 15638241481) (lf 127557308317776) (lf 15638241481) (lf 15638241481)) (lf 3359103))) (node (node (node (lf 11208302727) (lf 878307491996762156) (lf 11208302727) (lf 11208302727)) (node (lf 1053936882281627786) (lf 8265006130714777223212) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827885064449117683724) (lf 1062952873400696844) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007269) (lf 9003083054849314373668) (lf 2007269) (lf 2007269))) (node (node (lf 113810124955787) (lf 1144027568137027662) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390276241) (lf 1004399483054063624) (lf 97318390276241) (lf 97318390276241)) (node (lf 729111) (lf 6936723450620822208532) (lf 729111) (lf 729111)) (node (lf 3350935) (lf 1153052357899960362) (lf 3350935) (lf 3350935))) (node (node (lf 10330428896601853558792) (lf 7084261376612771282968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 93467615510536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 134151828045866) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 8781695115361749106744) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 864777994169073694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 11140382732) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040943787) (lf 7674593222366639472676) (lf 16040943787) (lf 16040943787)) (lf 1144021517400522768))) (node (node (node (lf 79791760605869320014209028) (lf 112163272884270) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416805) (lf 123151745237038) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 140753863868428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577798329) (lf 8560090982201348735014) (lf 16577798329) (lf 16577798329))) (node (node (lf 44531361882121) (lf 711647909854298128) (lf 44531361882121) (lf 44531361882121)) (node (lf 133052920774802) (lf 14966816828) (lf 133052920774802) (lf 133052920774802)) (node (lf 761931) (lf 1153019371074240532) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 8560136023695180660784) (lf 3375385) (lf 3375385))) (node (node (lf 2080595987) (lf 7527046284777389129752) (lf 2080595987) (lf 2080595987)) (node (lf 12416639129) (lf 1153011673687425032) (lf 12416639129) (lf 12416639129)) (node (lf 15638241445) (lf 107764085456946) (lf 15638241445) (lf 15638241445)) (node (lf 3375457) (lf 8781695117560772362300) (lf 3375457) (lf 3375457))) (node (node (lf 31339370061863) (lf 7600959365160463040542) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495621) (lf 792723697592205324) (lf 13490495621) (lf 13490495621)) (node (lf 69826438324271) (lf 6567833613938326896676) (lf 69826438324271) (lf 69826438324271)) (lf 864780748853870616)))) (node (node (node (node (lf 1335431) (lf 927848736225869854) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 7084369471799921393704) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614661) (lf 846770192460890124) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040730801) (lf 8560118002699601379364) (lf 16040730801) (lf 16040730801))) (node (node (lf 7379454317793767399556) (lf 109964249595962) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062946280693907620) (lf 8265060179407863906358) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388905489) (lf 1153024868229808142) (lf 44535388905489) (lf 44535388905489)) (node (lf 1711434936395464764) (lf 6789194546121779052586) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 12013756563) (lf 918813493921431568) (lf 12013756563) (lf 12013756563)) (node (lf 7852236821) (lf 122608298573866) (lf 7852236821) (lf 7852236821)) (node (lf 778271) (lf 103365099356196) (lf 778271) (lf 778271)) (node (lf 3195179) (lf 1153022671622438962) (lf 3195179) (lf 3195179))) (node (node (lf 105014032031887) (lf 1143997876692008984) (lf 105014032031887) (lf 105014032031887)) (node (lf 499757) (lf 1153022668803866632) (lf 499757) (lf 499757)) (node (lf 1908841) (lf 130854501072956) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 9003083092232709718120) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 927848736896958504) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 7084369473998944649260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 828760191729549324) (lf 13758980235) (lf 13758980235)) (node (lf 7852679219) (lf 140750240383012) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 8265042170506912530496) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027399313) (lf 130851816718356) (lf 14027399313) (lf 14027399313)) (node (lf 9445881518900173848766) (lf 7231970447087142141994) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10268893319) (lf 8265042144118633463824) (lf 10268893319) (lf 10268893319)) (node (lf 135802505339063) (lf 140753462091886) (lf 135802505339063) (lf 135802505339063)) (node (lf 106994141370981130044981282) (lf 130853024677926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 1153055656971763762) (lf 3359035) (lf 3359035))) (node (node (lf 3020234789) (lf 7084306415907579953182) (lf 3020234789) (lf 3020234789)) (node (lf 175926223011896) (lf 792711602964119564) (lf 175926223011896) (lf 175926223011896)) (node (lf 1908905) (lf 17181573200) (lf 1908905) (lf 1908905)) (lf 3473791))) (node (node (node (lf 13355835527) (lf 1008900885470511148) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 8265069181109560524844) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 17181425676) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800631) (lf 6936741474914936373286) (lf 8523800631) (lf 8523800631))) (node (node (lf 927820697673220230) (lf 6198790635077291409424) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 122606552645644) (lf 11879686289) (lf 11879686289)) (node (lf 974919) (lf 9002776801278559600660) (lf 974919) (lf 974919)) (node (lf 3293449) (lf 8560090987698906873904) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560988168) (lf 9371657641756916432920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 103363220307976) (lf 3825655833) (lf 3825655833)) (node (lf 1876069) (lf 103365904662576) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 1153052358839484472) (lf 3342661) (lf 3342661))) (node (node (lf 127004935774343) (lf 7084369466302363254814) (lf 127004935774343) (lf 127004935774343)) (node (lf 1153027620096901296) (lf 12348489740) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315742797) (lf 6494019616045590200356) (lf 7315742797) (lf 7315742797)) (lf 878288798956634136))) (node (node (node (lf 92919001325703) (lf 123158389325870) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 1008911876090232878) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 103363622961166) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248886969) (lf 1153022670817132582) (lf 17248886969) (lf 17248886969))) (node (node (lf 10035389090457605750792) (lf 9371657637358869921808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825623061) (lf 16376389748) (lf 3825623061) (lf 3825623061)) (node (lf 614427) (lf 9002839851673342902292) (lf 614427) (lf 614427)) (node (lf 3359007) (lf 140750240481328) (lf 3359007) (lf 3359007))) (node (node (lf 1269907) (lf 819738698689396760) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 855775197792616456) (lf 12416524441) (lf 12416524441)) (node (lf 16443547845) (lf 134152364916786) (lf 16443547845) (lf 16443547845)) (node (lf 3490145) (lf 1098992671039324240) (lf 3490145) (lf 3490145))) (node (node (lf 57728185999399) (lf 774711497971826728) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 104464610787340) (lf 1630279) (lf 1630279)) (node (lf 13503584176538449985582) (lf 7231916400593078714404) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 927848735823216664))))) (node (node (node (node (node (lf 90117) (lf 774708756708950046) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 7600833269868454576168) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 1071946878649925644) (lf 15503843527) (lf 15503843527)) (node (lf 16040911055) (lf 9002803831672416895012) (lf 16040911055) (lf 16040911055))) (node (node (lf 92919001325701) (lf 864791194952532022) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915728511147) (lf 1008919572671741998) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297806) (lf 6125057700878335901710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753864818872) (lf 1044939578295517222) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 114910844559497) (lf 7084306408210998558736) (lf 114910844559497) (lf 114910844559497)) (node (lf 3422855189) (lf 1004403882979688484) (lf 3422855189) (lf 3422855189)) (node (lf 2056395) (lf 140750240251924) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 9003074054247129382960) (lf 3522847) (lf 3522847))) (node (node (lf 1261716) (lf 927825091356901400) (lf 1261716) (lf 1261716)) (node (lf 11585104750433446281242) (lf 1153014972222357512) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047274535) (lf 114361557975096) (lf 7047274535) (lf 7047274535)) (node (lf 3178857) (lf 140753864474740) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 774711505823563816) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 1144006672785031208) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455598217) (lf 1098971775351734284) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248919729) (lf 855787294299750436) (lf 17248919729) (lf 17248919729))) (node (node (lf 11476787339) (lf 123151745310778) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 927847081589604410) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448525) (lf 90169885884436) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884832141406) (lf 9002803834970951778346) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1220755) (lf 8264961079325340647440) (lf 1220755) (lf 1220755)) (node (lf 31339772796967) (lf 1044957721042681906) (lf 31339772796967) (lf 31339772796967)) (node (lf 12986944728738600517712) (lf 129753378816036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 140750240497714) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552427150) (lf 9371810764144247308312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117023) (lf 1153024867827154952) (lf 140200686117023) (lf 140200686117023)) (node (lf 1621353597059530792) (lf 15839248492) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3219847) (lf 1153055660998295662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 94568939110444) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 864785690750566444) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 140749434142732) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 8781587017975575740452) (lf 16577880243) (lf 16577880243))) (node (node (lf 81604190059559036492267526) (lf 1144024267454660680) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605737) (lf 8265069192104676802624) (lf 35737416605737) (lf 35737416605737)) (node (lf 1999044) (lf 6567779561946705330196) (lf 1999044) (lf 1999044)) (node (lf 17249067201) (lf 140750240432170) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282224791) (lf 9371873810140984098832) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1098953083653816328) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876131) (lf 103365502009386) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1153024871048380472) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284316102818) (lf 774706001218994206) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421873) (lf 792714901499052044) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960491) (lf 134156391448686) (lf 7449960491) (lf 7449960491)) (lf 878288798419763216))) (node (node (node (lf 40133852274697) (lf 107214597963822) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 918834384642424878) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332400836) (lf 1062963868517138444) (lf 129756332400836) (lf 129756332400836)) (node (lf 17114783987) (lf 6789194543922755797030) (lf 17114783987) (lf 17114783987))) (node (node (lf 9346855575561) (lf 7084234350616960499728) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446778294416) (lf 122608298344462) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023623) (lf 9002803822876323872788) (lf 2023623) (lf 2023623)) (node (lf 3293453) (lf 6936804530807277813808) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 7084306412609045069848) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 134149546344456) (lf 4362543129) (lf 4362543129)) (node (lf 7315693637) (lf 129754184122416) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 8560172059089269456956) (lf 3408207) (lf 3408207))) (node (node (lf 8486322021408760414342) (lf 1008893184392511518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 15570108428) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 7231889378995314442276) (lf 15906726093) (lf 15906726093)) (lf 89620398587928)))) (node (node (node (node (lf 1106053) (lf 878301993499017246) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 864783491727212584) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 104464745021452) (lf 1646665) (lf 1646665)) (node (lf 17248936173) (lf 855781796741529636) (lf 17248936173) (lf 17248936173))) (node (node (lf 110512261177481) (lf 1008906383028650038) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884139) (lf 1008906378532044854) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523156041) (lf 1153012773601722382) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833403) (lf 1153035864956862502) (lf 8523833403) (lf 8523833403))) (node (node (lf 114361021636750) (lf 774698304637599760) (lf 114361021636750) (lf 114361021636750)) (node (lf 4094107669) (lf 1062939679261351972) (lf 4094107669) (lf 4094107669)) (node (lf 6510321741) (lf 1153051256911921172) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 1153055656837546032) (lf 3309861) (lf 3309861))) (node (node (lf 1540244) (lf 7084369463003828371480) (lf 1540244) (lf 1540244)) (node (lf 4362575931) (lf 855780695350837256) (lf 4362575931) (lf 4362575931)) (node (lf 16577798375) (lf 134152767569976) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 1153052359644790852) (lf 3342697) (lf 3342697)))) (node (node (node (lf 872488965) (lf 878301994170105896) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 9371810772940340330536) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 846773490995822604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638077617) (lf 9002857874867945439268) (lf 15638077617) (lf 15638077617))) (node (node (lf 909820593553129611) (lf 900827140743299136) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61026184060943) (lf 1008916274136809530) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448465) (lf 97866467393556) (lf 14027448465) (lf 14027448465)) (node (lf 141304358985919) (lf 8560090984400371990570) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1220741) (lf 918813493921529872) (lf 1220741) (lf 1220741)) (node (lf 11437512781245968597014) (lf 1062972119954849848) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1585320401457315920) (lf 93469628776486) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 8781587025672157134898) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 8265060162915189489688) (lf 352291) (lf 352291)) (node (lf 1144019871287656606) (lf 1153035862943596552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638257833) (lf 114362363281476) (lf 15638257833) (lf 15638257833)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 94568939208748) (lf 2617368583) (lf 2617368583)) (node (lf 129204227498123) (lf 7379562415175108132908) (lf 129204227498123) (lf 129204227498123)) (node (lf 59928551661581) (lf 882808885621522444) (lf 59928551661581) (lf 59928551661581)) (node (lf 958579) (lf 1153049058962374692) (lf 958579) (lf 958579))) (node (node (lf 87420906365063) (lf 1008918479804039244) (lf 87420906365063) (lf 87420906365063)) (node (lf 91880723694654925561987088) (lf 9371873840927309676616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16376168596) (lf 8707601874500905631764) (lf 16376168596) (lf 16376168596)) (node (lf 3162371) (lf 9003056036550084984874) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 711652307095502872) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 855762003652886536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 127554758180906) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 8560226100085774745656) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 7600833264370896437278) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 1098959680723648524) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906726059) (lf 6789149506826970382372) (lf 15906726059) (lf 15906726059)) (lf 878307490117713936))) (node (node (node (lf 79791760605864921497911300) (lf 107215269134382) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 105557411708974) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 140753058463756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 9002803832771928522790) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898505) (lf 6198817656675055681552) (lf 44531361898505) (lf 44531361898505)) (node (lf 100067571941522) (lf 14966718512) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 855781795667787796) (lf 6510288969) (lf 6510288969)) (node (lf 3375377) (lf 1153022671488221232) (lf 3375377) (lf 3375377))) (node (node (lf 101165338640520) (lf 774702702684110872) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526455) (lf 6789140484234552836104) (lf 12953526455) (lf 12953526455)) (node (lf 15906709733) (lf 101167015591986) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 8707800054874742849596) (lf 3359067) (lf 3359067))) (node (node (lf 31338833174565) (lf 7600923336363444011038) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940561512599404548) (lf 2097164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906480301) (lf 8781415881189735350308) (lf 15906480301) (lf 15906480301)) (lf 878301993096364056)))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 1008898681950552104) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 792726996127137804) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927409) (lf 1153019372147982372) (lf 16040927409) (lf 16040927409))) (node (node (lf 7379454313395251101828) (lf 105564055535674) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 8265006136212335362102) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523123217) (lf 6936768483318561112078) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852630077) (lf 9003083055948826001446) (lf 7852630077) (lf 7852630077))) (node (node (lf 10134659219) (lf 79168729890832) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 1004399485067329574) (lf 7852204053) (lf 7852204053)) (node (lf 794719) (lf 96768029491236) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 8560118010396182773810) (lf 3227943) (lf 3227943))) (node (node (lf 1288081172555055118) (lf 900803493190123544) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 4362575917) (lf 1153018270757289992) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 114361826410556) (lf 16040911015) (lf 16040911015)) (node (lf 3342701) (lf 1153052360450097232) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409392645) (lf 864783498371137576) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1008900880973807660) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 1062946276330831884) (lf 5302231115) (lf 5302231115)) (node (lf 1071986469257216176) (lf 1044939578161299492) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 9887797121270329483274) (lf 927847081589628992) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026049777679) (lf 1008919572671742010) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 114359142055956) (lf 14027432081) (lf 14027432081)) (node (lf 9445881521099734106334) (lf 8560118005998136262698) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3691241495) (lf 7600923328666862616592) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669491) (lf 17181696190) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 12752044070) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 1153049059901898802) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 6346436652957855711262) (lf 1400995) (lf 1400995)) (node (lf 35738222010417) (lf 1153055654153191432) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241449) (lf 129756331606096) (lf 15638241449) (lf 15638241449)) (lf 3383707))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 1053936882281627786) (lf 9371810775139363586092) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 140750105313292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 1153052357497307172) (lf 2023543) (lf 2023543))) (node (node (lf 113810124955783) (lf 1144037461594194016) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 1004403881100640264) (lf 11879686313) (lf 11879686313)) (node (lf 974931) (lf 1153012774004375572) (lf 974931) (lf 974931)) (node (lf 3547567) (lf 1153055656434892842) (lf 3547567) (lf 3547567))) (node (node (lf 10330573011789929414664) (lf 7526983234382605828120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 96766150443016) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 17181261866) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 9003056044246666379320) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 918821190502826014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 11408850956) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846250155) (lf 8560036937906308562980) (lf 16846250155) (lf 16846250155)) (lf 711652306357305368))) (node (node (node (lf 84122371432583) (lf 113260637044782) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350157) (lf 139646432919598) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967755) (lf 1153002877996924942) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248985321) (lf 8781451911086266007590) (lf 17248985321) (lf 17248985321))) (node (node (lf 44533509398541) (lf 7084261372214724771856) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 1827006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007709) (lf 6936804515414115024916) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 8707709976285125509168) (lf 3408153) (lf 3408153))) (node (node (lf 2080595979) (lf 7600833261072361553944) (lf 2080595979) (lf 2080595979)) (node (lf 106115288604825) (lf 6494001586253917896712) (lf 106115288604825) (lf 106115288604825)) (node (lf 16443613413) (lf 114361155321906) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 1153049060572987452) (lf 3408225) (lf 3408225))) (node (node (lf 26940786663433) (lf 8265042151815214858270) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369609413) (lf 801730896981164044) (lf 15369609413) (lf 15369609413)) (node (lf 69826438094895) (lf 6789194542823244169252) (lf 69826438094895) (lf 69826438094895)) (lf 878307490654584856)))) (node (node (node (node (lf 1597575) (lf 1008895937332641822) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 8264961092519480180776) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 104465013489676) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248919785) (lf 8707691955289546227748) (lf 17248919785) (lf 17248919785))) (node (node (lf 1138699) (lf 112163272884282) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025450) (lf 8265069186607118663734) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 53331750395921) (lf 1153035863346249742) (lf 53331750395921) (lf 53331750395921)) (node (lf 1711434935858593852) (lf 6936768498711723900970) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 801725406134829203) (lf 1008885487811018768) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7852040213) (lf 1004403883784994864) (lf 7852040213) (lf 7852040213)) (node (lf 1843423) (lf 12752027684) (lf 1843423) (lf 1843423)) (node (lf 3244331) (lf 855787295239274546) (lf 3244331) (lf 3244331))) (node (node (lf 105014031999119) (lf 7379562404179991855128) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 7231970428395444469768) (lf 12953559213) (lf 12953559213)) (node (lf 1621353597059760200) (lf 134153036005436) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424627) (lf 1153052362060709992) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 1008898686447255592) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 7379517379178834346028) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 104465550426124) (lf 15772278987) (lf 15772278987)) (node (lf 111830139851395719213236274) (lf 8781532974780047196196) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 25840603766799) (lf 1144019869408149568) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189365777) (lf 9371846814931498893376) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206673) (lf 134150351650836) (lf 15101206673) (lf 15101206673)) (node (lf 9408965512754617893054) (lf 8560136020396645777450) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12282175639) (lf 9371846788543219826704) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 140753864745076) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 17181229094) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 855787295641927736) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 7600815249972386922526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011888) (lf 801718802353078284) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638012073) (lf 129757942218856) (lf 15638012073) (lf 15638012073)) (lf 3506559))) (node (node (node (lf 11208417415) (lf 1008913530458210348) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350187) (lf 9371954890327439704108) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027697860) (lf 1044942872669356044) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023667) (lf 8560054953404329705510) (lf 2023667) (lf 2023667))) (node (node (lf 927828394321764490) (lf 6346364587667236257808) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751733905) (lf 122607894986764) (lf 106114751733905) (lf 106114751733905)) (node (lf 581655) (lf 1153014973027663892) (lf 581655) (lf 581655)) (node (lf 3326217) (lf 8707664940288851722288) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560971784) (lf 6346436649659320827928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558569) (lf 12751798280) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 12752126000) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 1153055657374416952) (lf 3424585) (lf 3424585))) (node (node (lf 127005875298439) (lf 8264961087021922041886) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 12616957964) (lf 565315) (lf 565315)) (node (lf 7315693645) (lf 6567806592340562624548) (lf 7315693645) (lf 7315693645)) (lf 878294296514854936))) (node (node (node (lf 110511187370119) (lf 139648916504622) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 1008916274136809518) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 12751847438) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753999134952) (lf 7231970444888118886438) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10035389090457605734408) (lf 6346436645261274316816) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852204083) (lf 2097375) (lf 7852204083) (lf 7852204083)) (node (lf 1007643) (lf 1153022669609173012) (lf 1007643) (lf 1007643)) (node (lf 3408159) (lf 1153029268558086192) (lf 3408159) (lf 3408159))) (node (node (lf 1269899) (lf 83566776401944) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 8560036922513145774088) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16443547813) (lf 17181327410) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 140751448555600) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 6715389554328785485864) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 882795691481792524) (lf 5302198343) (lf 5302198343)) (node (lf 13503584176538181550126) (lf 7674638258362913259556) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 90119) (lf 878296495940796446) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 8264916056523206393896) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 1098968476816801804) (lf 13893165191) (lf 13893165191)) (node (lf 17114718415) (lf 1153018272636338212) (lf 17114718415) (lf 17114718415))) (node (node (lf 110512261111941) (lf 878307492667850806) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304007577771) (lf 1144037459110920238) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125265038) (lf 6272631653468280750094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 140750240399398) (lf 2056315) (lf 2056315))) (node (node (lf 96766755192968) (lf 8264898028930557345808) (lf 96766755192968) (lf 96766755192968)) (node (lf 7852154917) (lf 122608298524708) (lf 7852154917) (lf 7852154917)) (node (lf 1663131) (lf 1153029266679037972) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 1153051258790969392) (lf 3178789) (lf 3178789))) (node (node (lf 12617728148) (lf 1008889885857529880) (lf 12617728148) (lf 12617728148)) (node (lf 11585104750433446215706) (lf 6567833598545164107784) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7986864231) (lf 127555697705016) (lf 7986864231) (lf 7986864231)) (node (lf 3211625) (lf 1153035866970128452) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 878296496611885096) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 7379562412976084877352) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 140748897206284) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906513073) (lf 7674692301558441803812) (lf 15906513073) (lf 15906513073))) (node (node (lf 13624270987) (lf 123158389325882) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060971) (lf 1008911876090232890) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027448521) (lf 91269397528596) (lf 14027448521) (lf 14027448521)) (node (lf 1720444884832075870) (lf 1153018273038991402) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10268876933) (lf 9371765723749927010320) (lf 10268876933) (lf 10268876933)) (node (lf 11437233557518980268054) (lf 140752455090226) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12986944728738600517712) (lf 130852890460196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 8560172053591711318066) (lf 3244337) (lf 3244337))) (node (node (lf 8191210140077751713934) (lf 7600959361861928157208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 1071961174046523400) (lf 140200551833759) (lf 140200551833759)) (node (lf 1621353596925313064) (lf 15973466222) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3375485))) (node (node (node (lf 13221798021) (lf 107213926809644) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 927836086473277484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 104465953128460) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 9002947946860493013028) (lf 16846315699) (lf 16846315699))) (node (node (lf 81605370723237347941498886) (lf 1144024269602144328) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941055115281) (lf 9371873836529263165504) (lf 26941055115281) (lf 26941055115281)) (node (lf 1605780) (lf 6789140490831622602772) (lf 1605780) (lf 1605780)) (node (lf 2105569) (lf 8560172049193664806954) (lf 2105569) (lf 2105569))) (node (node (lf 12282159239) (lf 9371954874934276915216) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 140746615259144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925351) (lf 12752076842) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 140750240546872) (lf 3375425) (lf 3375425))) (node (node (lf 8412490009117514285188) (lf 7084324430306089467934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 801722100888010764) (lf 141300197744829) (lf 141300197744829)) (node (lf 16040960235) (lf 17181868148) (lf 16040960235) (lf 16040960235)) (lf 107212047761424))) (node (node (node (lf 40134926016521) (lf 10939220014) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 927841584031383598) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 140751447654412) (lf 1695823) (lf 1695823)) (node (lf 16577880247) (lf 6936768496512700645414) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 122608298393620) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 1153018271562596372) (lf 1630359) (lf 1630359)) (node (lf 3326221) (lf 855785096081768496) (lf 3326221) (lf 3326221))) (node (node (lf 84122707067016) (lf 8264898033328603856920) (lf 84122707067016) (lf 84122707067016)) (node (lf 3825541145) (lf 17180983304) (lf 3825541145) (lf 3825541145)) (node (lf 7315693605) (lf 130853695766576) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 8781532987974186729532) (lf 3457359) (lf 3457359))) (node (node (lf 1035927981061849222) (lf 1144001175226892318) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505183301) (lf 15838576652) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 7674611236765148987428) (lf 15906726061) (lf 15906726061)) (lf 83567380381720)))) (node (node (node (node (lf 1138821) (lf 89620801339422) (lf 1138821) (lf 1138821)) (node (lf 57727649128457) (lf 900812289283047464) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 882796790993436684) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960209) (lf 8707664933691781955620) (lf 16040960209) (lf 16040960209))) (node (node (lf 110512261243017) (lf 1008913531129298998) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 1144014369366425654) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 6494019603950962294798) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114816755) (lf 9003056034351061729318) (lf 17114816755) (lf 17114816755))) (node (node (lf 936845489248256136) (lf 7084324422609508073488) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852236857) (lf 1062972118612672548) (lf 7852236857) (lf 7852236857)) (node (lf 794717) (lf 1153055654958497812) (lf 794717) (lf 794717)) (node (lf 3326245) (lf 6936804531906789441586) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 7674638242969750470664) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 17181376568) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 9003056057440805912656) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409359877) (lf 92362869375011) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 7527172394363048755240) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 104465416192012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17248690353) (lf 1153024869706203172) (lf 17248690353) (lf 17248690353))) (node (node (lf 42334217707533) (lf 918839888039215168) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 1144024264971190330) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 101165002326036) (lf 14027432137) (lf 14027432137)) (node (lf 141304358887615) (lf 8707664936990316838954) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 1008885487811117072) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 140752455139384) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101313232) (lf 97867675353126) (lf 15101313232) (lf 15101313232)) (node (lf 3424565) (lf 1153035865762168882) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 9371864807339775852568) (lf 417827) (lf 417827)) (node (lf 139650863194270) (lf 1153049057083326472) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638257833) (lf 129755526299716) (lf 15638257833) (lf 15638257833)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 107213926907948) (lf 9597689991) (lf 9597689991)) (node (lf 94569476931722) (lf 7527136367765052981292) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114947140) (lf 936852081955274764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958565) (lf 9003074047650059616292) (lf 958565) (lf 958565))) (node (node (lf 113809185431687) (lf 1144026468625399884) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215908654132681343016) (lf 9371954905720602493000) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729159) (lf 9002749779680795328532) (lf 729159) (lf 729159)) (node (lf 3252619) (lf 1153049059365027882) (lf 3252619) (lf 3252619))) (node (node (lf 31337759301641) (lf 6715326495137909162008) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 1153002877594271752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925315) (lf 129753781469226) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 8781587028970692018232) (lf 3522881) (lf 3522881))) (node (node (lf 30239724216359) (lf 8264916051025648255006) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171377) (lf 140747420631052) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 6936723459416915230756) (lf 16846282987) (lf 16846282987)) (lf 900827137522073616))) (node (node (node (lf 79791760605869319544422404) (lf 109962102112302) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538393350181) (lf 112155286781998) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 1099008059235991564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896633) (lf 1153018272770555942) (lf 16577896633) (lf 16577896633))) (node (node (lf 44533509398543) (lf 6346391609265000529936) (lf 44533509398543) (lf 44533509398543)) (node (lf 133053122240674) (lf 14966734898) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288921) (lf 8707664924895688933396) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 7231970450385677025328) (lf 3457297) (lf 3457297))) (node (node (lf 101165338624136) (lf 7084324427007554584600) (lf 101165338624136) (lf 101165338624136)) (node (lf 101717107875993) (lf 6936714436824497684488) (lf 101717107875993) (lf 101717107875993)) (node (lf 16443580645) (lf 103366038880306) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 9002947960054632546364) (lf 3391835) (lf 3391835))) (node (node (lf 22542605918217) (lf 8265006123018195828766) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963909) (lf 747687700647411724) (lf 13758963909) (lf 13758963909)) (node (lf 1067481769849749676) (lf 9002776810074652622884) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 89620398686232)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 1144006672784932904) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 801734195516096524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248936145) (lf 6936804524210208047140) (lf 17248936145) (lf 17248936145))) (node (node (lf 7379454317793297612932) (lf 105557613084730) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 846773498580123812) (lf 9371810780636921724982) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412305) (lf 1153018271159943182) (lf 53331750412305) (lf 53331750412305)) (node (lf 1711434936395595868) (lf 1153055656166457382) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013707411) (lf 864770297587679248) (lf 12013707411) (lf 12013707411)) (node (lf 4093943829) (lf 1004403883113906214) (lf 4093943829) (lf 4093943829)) (node (lf 778319) (lf 97867541135396) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 8707691962986127622194) (lf 3326247) (lf 3326247))) (node (node (lf 1288081172555022350) (lf 927825091356999704) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 532541) (lf 1153019370268934152) (lf 532541) (lf 532541)) (node (lf 15503777959) (lf 127555966140476) (lf 15503777959) (lf 15503777959)) (node (lf 3211631) (lf 1153055658985029712) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483134469) (lf 878307491728326696) (lf 2483134469) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 1144008871808188460) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893214411) (lf 1098975073886666764) (lf 13893214411) (lf 13893214411)) (node (lf 1153052362061512880) (lf 1062953976670814244) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 9887797121270128132100) (lf 927848738507571264) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 1144037459110920250) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 127553281785876) (lf 15101206729) (lf 15101206729)) (node (lf 9445881521099733975230) (lf 9002839863767970807850) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268893331) (lf 8265006115321614434320) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 1099005867393450088) (lf 105015777091751) (lf 105015777091751)) (node (lf 876645) (lf 114360350015526) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 1153051258925187122) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 756691601904173086) (lf 1466531) (lf 1466531)) (node (lf 1441187618913452080) (lf 9529573388) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241449) (lf 130855843250256) (lf 15638241449) (lf 15638241449)) (lf 3408255))) (node (node (node (lf 10134610055) (lf 927836092177694764) (lf 10134610055) (lf 10134610055)) (node (lf 128654337392778) (lf 8265042159511796252716) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939107644646129676) (lf 127556100358156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800691) (lf 1153055656032239652) (lf 8523800691) (lf 8523800691))) (node (node (lf 711647915559436422) (lf 1144037463741677664) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766673) (lf 1044957718224109576) (lf 106114751766673) (lf 106114751766673)) (node (lf 679959) (lf 6567806583544469602324) (lf 679959) (lf 679959)) (node (lf 3178761) (lf 6789203556619568693296) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560988180) (lf 7600770210677578252312) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543159) (lf 97865662087176) (lf 4362543159) (lf 4362543159)) (node (lf 1597603) (lf 97868346441776) (lf 1597603) (lf 1597603)) (node (lf 3227973) (lf 1153049060304551992) (lf 3227973) (lf 3227973))) (node (node (lf 100616656707719) (lf 1008893184392413214) (lf 100616656707719) (lf 100616656707719)) (node (lf 9445602264933595545776) (lf 11811553292) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15772246187) (lf 8781397866791225835556) (lf 15772246187) (lf 15772246187)) (lf 734173610880778264))) (node (node (node (lf 92918464454791) (lf 113262784528430) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477755949) (lf 918839882200645678) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858267791) (lf 96766553096206) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248985273) (lf 1153019372282200102) (lf 17248985273) (lf 17248985273))) (node (node (lf 44533509398537) (lf 7379409277394614468624) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094107699) (lf 14966980688) (lf 4094107699) (lf 4094107699)) (node (lf 761883) (lf 855785094202720276) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 1153024870511509552) (lf 3424537) (lf 3424537))) (node (node (lf 3959676955) (lf 8264916047727113371672) (lf 3959676955) (lf 3959676955)) (node (lf 12953526441) (lf 6789149491433807593480) (lf 12953526441) (lf 12953526441)) (node (lf 15906676933) (lf 127555295051826) (lf 15906676933) (lf 15906676933)) (node (lf 3440993) (lf 1153052359107919932) (lf 3440993) (lf 3440993))) (node (node (lf 57727649128487) (lf 9371846796239801221150) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758931077) (lf 828752495148040204) (lf 13758931077) (lf 13758931077)) (node (lf 13503584176538450182190) (lf 6936768495413189017636) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 900827138058944536)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 864783491727310888) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 882798990016725004) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906709713) (lf 8781478931584518651940) (lf 15906709713) (lf 15906709713))) (node (node (lf 1006739467) (lf 113262784528442) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 9371954895824997842998) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 1153051256509267982) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020074998952721350716) (lf 855780697632538666) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1220629) (lf 819734300911386640) (lf 1220629) (lf 1220629)) (node (lf 11363464596172407341076) (lf 122608298623024) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1827023) (lf 107763145932836) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 9002857882564526833714) (lf 3309867) (lf 3309867))) (node (node (lf 999886538786652302) (lf 7527136356769936703512) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12886450348) (lf 7674692286165279014920) (lf 12886450348) (lf 12886450348)) (node (lf 1621353597059760168) (lf 17181409340) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3252619) (lf 1153055660595642472) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 1008913530189774888) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 7600878308063751618604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197963) (lf 1044932977064558604) (lf 13893197963) (lf 13893197963)) (node (lf 16577896691) (lf 1153029267752779812) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 1144021520621748288) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622121) (lf 7600977398250670227520) (lf 35737416622121) (lf 35737416622121)) (node (lf 8265082710607389065360) (lf 17181081620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105599) (lf 8707709972986590625834) (lf 2105599) (lf 2105599))) (node (node (lf 10671546515) (lf 8265060158517142978576) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 9126903816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 96768432144426) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 8560136028093227171896) (lf 3440955) (lf 3440955))) (node (node (lf 95119098552453) (lf 8264898036627138740254) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926222979120) (lf 846754799297871884) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638012073) (lf 134155988795496) (lf 15638012073) (lf 15638012073)) (lf 3539327))) (node (node (node (lf 13356032135) (lf 1144008874291871788) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 100059450884142) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968260804) (lf 1071964470836232204) (lf 114362968260804) (lf 114362968260804)) (node (lf 2089207) (lf 9002776811174164250662) (lf 2089207) (lf 2089207))) (node (node (lf 927828394321764486) (lf 684626311284719632) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12953460905) (lf 14966833164) (lf 12953460905) (lf 12953460905)) (node (lf 974871) (lf 6567833605142233874452) (lf 974871) (lf 974871)) (node (lf 3178765) (lf 8781451916583824146480) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 756688303369289752) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 114358336749576) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 107763951239216) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 1098982775300456508) (lf 3391821) (lf 3391821))) (node (node (lf 819747502366670982) (lf 9371765731446508404766) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 1556492) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 6789167521225479897124) (lf 7315693613) (lf 7315693613)) (lf 774708756306296856))) (node (node (node (lf 110512261111943) (lf 139651063988270) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 1144024264971190318) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 114358739402766) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753999134904) (lf 8560136018197622521894) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 97316511015049) (lf 756683905322778640) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094058533) (lf 1004393987374891044) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608356753915930) (lf 855787293226008596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440927) (lf 1153035865627951152) (lf 3440927) (lf 3440927))) (node (node (lf 10671579283) (lf 864774695634190360) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 1153012773199069192) (lf 33539064487979) (lf 33539064487979)) (node (lf 15369543845) (lf 103366441533496) (lf 15369543845) (lf 15369543845)) (node (lf 3539297) (lf 1071984267414585448) (lf 3539297) (lf 3539297))) (node (node (lf 31339370061861) (lf 774711498777133096) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 936838887815544844) (lf 13893181639) (lf 13893181639)) (node (lf 17114718443) (lf 8560081973902582349860) (lf 17114718443) (lf 17114718443)) (lf 1008913529116033048))))) (node (node (node (node (node (lf 548871) (lf 107212987285534) (lf 548871) (lf 548871)) (node (lf 57727112224777) (lf 9371720700947792756776) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503777927) (lf 140748494503948) (lf 15503777927) (lf 15503777927)) (node (lf 1144045712696983758) (lf 6789203550022498926628) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 92919001391241) (lf 900827140072210486) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 864791188308705334) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 1153011674090078222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1040507) (lf 8560172046994641551398) (lf 1040507) (lf 1040507))) (node (node (lf 114358941237384) (lf 774698303832293392) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852154901) (lf 1004417077119418404) (lf 7852154901) (lf 7852154901)) (node (lf 2056347) (lf 1153035863748902932) (lf 2056347) (lf 2056347)) (node (lf 3195173) (lf 9003083061446384140336) (lf 3195173) (lf 3195173))) (node (node (lf 1540250) (lf 1143997876691910680) (lf 1540250) (lf 1540250)) (node (lf 1548349) (lf 6789194527430081380360) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 129754720993336) (lf 7449927719) (lf 7449927719)) (node (lf 3228009) (lf 1153049061109858372) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7158066364012550996100) (lf 92369915854888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 7600923341861002149928) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044949476249747652) (lf 801737494051029004) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17248886993) (lf 8560136017098110894116) (lf 17248886993) (lf 17248886993))) (node (node (lf 11476885643) (lf 139651063988282) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 1144019866924613690) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858284177) (lf 93468420816916) (lf 114912858284177) (lf 114912858284177)) (node (lf 1720444884563640414) (lf 6789203553321033809962) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1253525) (lf 864770297587777552) (lf 1253525) (lf 1253525)) (node (lf 11437512781245968695334) (lf 122608298688568) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1585320401457348696) (lf 134151425392676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326257) (lf 1153029268692303922) (lf 3326257) (lf 3326257))) (node (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 105565935550622) (lf 140750240153608) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908967) (lf 16376119412) (lf 1908967) (lf 1908967)) (lf 3391869))) (node (node (node (lf 1006706695) (lf 819749701120606252) (lf 1006706695) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 1008900880973905964) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535388872717) (lf 1044936275599491084) (lf 44535388872717) (lf 44535388872717)) (node (lf 1126035163149394098) (lf 1153035864822644772) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 87420906365067) (lf 927853686511222860) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605713) (lf 9371954901322555981888) (lf 35737416605713) (lf 35737416605713)) (node (lf 1998996) (lf 6936714443421567451156) (lf 1998996) (lf 1998996)) (node (lf 2105537) (lf 1153029268155433002) (lf 2105537) (lf 2105537))) (node (node (lf 6715326495144419672198) (lf 6198817661073102192664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 78074452492296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 107763548586026) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 8560172056890246201400) (lf 3408193) (lf 3408193))) (node (node (lf 1026913085091496068) (lf 7379472335485979164702) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691389105) (lf 828743699054886924) (lf 106115691389105) (lf 106115691389105)) (node (lf 16846266603) (lf 6272640672762163413028) (lf 16846266603) (lf 16846266603)) (lf 878301992559493136))) (node (node (node (lf 40134926082057) (lf 13086703662) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898317) (lf 1008906378532012078) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028331806735) (lf 1071984262045827084) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114783975) (lf 855780697364103206) (lf 17114783975) (lf 17114783975))) (node (node (lf 44531361898509) (lf 8264825971336519286800) (lf 44531361898509) (lf 44531361898509)) (node (lf 3959873587) (lf 140752454844436) (lf 3959873587) (lf 3959873587)) (node (lf 2023575) (lf 6789203541226405904404) (lf 2023575) (lf 2023575)) (node (lf 3293455) (lf 8560118009296671146032) (lf 3293455) (lf 3293455))) (node (node (lf 101165338640532) (lf 774702701878804504) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953443865) (lf 6125057697579801018376) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 134152230699056) (lf 7852564517) (lf 7852564517)) (node (lf 3539279) (lf 1153029269363392572) (lf 3539279) (lf 3539279))) (node (node (lf 1384489) (lf 7379562407478526738462) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 15972810764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 8560054952304818077732) (lf 15906676941) (lf 15906676941)) (lf 107212584632344)))) (node (node (node (node (lf 1204357) (lf 107212987383838) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 918826688060964904) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 1044926379994693644) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960177) (lf 8781451909986754379812) (lf 16040960177) (lf 16040960177))) (node (node (lf 6198790635083801870468) (lf 1144021519950659638) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 7379562420672666271798) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523155985) (lf 6936741461720796839950) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114816747) (lf 1153049059096592422) (lf 17114816747) (lf 17114816747))) (node (node (lf 114361021636744) (lf 8264916043329066860560) (lf 114361021636744) (lf 114361021636744)) (node (lf 3825508373) (lf 1071979317867429924) (lf 3825508373) (lf 3825508373)) (node (lf 761933) (lf 91270471270436) (lf 761933) (lf 761933)) (node (lf 3162407) (lf 855785096215986226) (lf 3162407) (lf 3162407))) (node (node (lf 10551960965571011592206) (lf 9371765728147973521432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499771) (lf 8560081958509419560968) (lf 499771) (lf 499771)) (node (lf 15638257831) (lf 12752224316) (lf 15638257831) (lf 15638257831)) (node (lf 3244397) (lf 1153049061915164752) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483101701) (lf 92363473502248) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 819749693805674540) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249731208) (lf 882802288551657484) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1153052362330144976) (lf 882809991575666724) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9887652990688889487364) (lf 918841539252813888) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 1008918473160097850) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724066449) (lf 103364025614356) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204578824383) (lf 9002812842170206535722) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2080579607) (lf 1143993478645497872) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 127558315655272) (lf 101717107957927) (lf 101717107957927)) (node (lf 17181712606) (lf 101166210285606) (lf 17181712606) (lf 17181712606)) (node (lf 3522869) (lf 8781695112063214223410) (lf 3522869) (lf 3522869))) (node (node (lf 1351843) (lf 8265069170114444247064) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656606) (lf 1153051256106614792) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1908965) (lf 17181474884) (lf 1908965) (lf 1908965)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 864785697394393132) (lf 10134560903) (lf 10134560903)) (node (lf 128654404575394) (lf 7600923344060025405484) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344237589254090412032012) (lf 1044938474622779404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007283) (lf 1153051257985663012) (lf 2007283) (lf 2007283))) (node (node (lf 113810124972175) (lf 1008919579315667022) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 1004392885984198664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 974937) (lf 1153011674492731412) (lf 974937) (lf 974937)) (node (lf 3293443) (lf 1153051258388316202) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 711652307900809240) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 90169080578056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 130853293113386) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553314) (lf 9371720695450234617886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 11006148620) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 855775199671664676) (lf 16040943819) (lf 16040943819)) (lf 1008913528579162128))) (node (node (node (lf 79791760605869320014209030) (lf 109964249595950) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 113254932627502) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 140753326931980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17249001657) (lf 6936777503711955402790) (lf 17249001657) (lf 17249001657))) (node (node (lf 26939175837705) (lf 6715326490739862650896) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 14966784056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 9002812830075578630164) (lf 5973286937) (lf 5973286937)) (node (lf 3522833) (lf 7674692308155511570480) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 8560027915313891016712) (lf 12416639145) (lf 12416639145)) (node (lf 15638241477) (lf 12752142386) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 1153035866433257532) (lf 3318163) (lf 3318163))) (node (node (lf 57727112241189) (lf 9371810767442782191646) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369576645) (lf 765702099425329164) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 1153014974101405732) (lf 1957999) (lf 1957999)) (lf 107212584730648)))) (node (node (node (node (lf 1204359) (lf 918841536971112478) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 819747495050919976) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 828755793682972684) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17248936113) (lf 855785095276462116) (lf 17248936113) (lf 17248936113))) (node (node (lf 7379454317793767399558) (lf 107215269134394) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709976289488486564) (lf 8265042165009354391606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395977) (lf 1153019370671587342) (lf 53331750395977) (lf 53331750395977)) (node (lf 1711434936395595836) (lf 6567833617236861780010) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 12013723795) (lf 900799095143514128) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 1044957720237375526) (lf 7852236837) (lf 7852236837)) (node (lf 1040479) (lf 101166076067876) (lf 1040479) (lf 1040479)) (node (lf 3162411) (lf 9002839868166017318962) (lf 3162411) (lf 3162411))) (node (node (lf 10551960965571011592206) (lf 1008889885857628184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 8560117987306438590472) (lf 4362575917) (lf 4362575917)) (node (lf 9076870068535266164902) (lf 129754989428796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342703) (lf 1153051262549065832) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 900827139132686376) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 819749694074175532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772262603) (lf 140749299908620) (lf 15772262603) (lf 15772262603)) (node (lf 1153051262549885104) (lf 1071961175925571620) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 9887797121270329483268) (lf 1008911880586788928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189365801) (lf 7600959383852160712768) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085524113) (lf 129752305074196) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445881521099197104318) (lf 1153022671085568042) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10671562903) (lf 9371810759746200797200) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091735) (lf 140753059438696) (lf 105015777091735) (lf 105015777091735)) (node (lf 876647) (lf 129753513033766) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 1153052358436831282) (lf 3506487) (lf 3506487))) (node (node (lf 1351717) (lf 756691602709479454) (lf 1351717) (lf 1351717)) (node (lf 1441187618913452080) (lf 765690004797243404) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1908937) (lf 134154378182736) (lf 1908937) (lf 1908937)) (lf 3441023))) (node (node (node (lf 11208351879) (lf 927848737165393964) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 130854635290636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800679) (lf 6567806593440074252326) (lf 8523800679) (lf 8523800679))) (node (node (lf 7600770206283894702214) (lf 5829855753602429288464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460909) (lf 140752454746120) (lf 12953460909) (lf 12953460909)) (node (lf 778263) (lf 6789167512429386874900) (lf 778263) (lf 778263)) (node (lf 3227913) (lf 6936777509209513541680) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252196339615170568) (lf 8264852997332330070040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655849) (lf 101164197019656) (lf 3825655849) (lf 3825655849)) (node (lf 8929278100447367282850) (lf 101166881374256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 1153051259327840312) (lf 3293509) (lf 3293509))) (node (node (lf 127005875314855) (lf 819741997492781086) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231119024) (lf 11945787404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941613) (lf 1153012775078117412) (lf 1941613) (lf 1941613)) (lf 711652308504789016))) (node (node (node (lf 110510650499207) (lf 123156241842222) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 927847081589604398) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 101164599672846) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443580601) (lf 8560118003799113007142) (lf 16443580601) (lf 16443580601))) (node (node (lf 10035389090457605750796) (lf 8264852992934283558928) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825623077) (lf 15839518828) (lf 3825623077) (lf 3825623077)) (node (lf 1007691) (lf 8707691946493453205524) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 1044939578966605872) (lf 3522841) (lf 3522841))) (node (node (lf 1302683) (lf 9371720692151699734552) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 6936723444023752441864) (lf 12953526425) (lf 12953526425)) (node (lf 15906676901) (lf 129754318340146) (lf 15906676901) (lf 15906676901)) (node (lf 3473761) (lf 1044949475510779984) (lf 3473761) (lf 3473761))) (node (node (lf 31338833174537) (lf 8265069173412979130398) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 846766893925957644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503516619794991923246) (lf 855780697229885476) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918841536568459288)))) (node (node (node (node (lf 1335435) (lf 1144003926154002462) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 918826688061063208) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614601) (lf 1044928579017981964) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709681) (lf 9002839860469435924516) (lf 15906709681) (lf 15906709681))) (node (node (lf 2885787659) (lf 123151745237027) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877965025444) (lf 900825483422728250) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12396576851988690042896) (lf 1153052356020912142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711431637323710524) (lf 8560081977201117233194) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10268876947) (lf 7084369458605781860368) (lf 10268876947) (lf 10268876947)) (node (lf 11363716799950966112276) (lf 1044957720908464176) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2089183) (lf 114360215797796) (lf 2089183) (lf 2089183)) (node (lf 3326251) (lf 1153024870645727282) (lf 3326251) (lf 3326251))) (node (node (lf 999903581552459926) (lf 7600923333064909127704) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691372703) (lf 8560136001704948105224) (lf 106115691372703) (lf 106115691372703)) (node (lf 13282128667113555558440) (lf 13960200272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 1153052362329145452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1144006675268616232) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 8264961094718503436332) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772246155) (lf 1062947375842476044) (lf 15772246155) (lf 15772246155)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 43433863553039) (lf 1008916278633300040) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 8265060184905422045248) (lf 26941189333009) (lf 26941189333009)) (node (lf 942163) (lf 6272631656766815633428) (lf 942163) (lf 942163)) (node (lf 17249067233) (lf 1153024870108856362) (lf 17249067233) (lf 17249067233))) (node (node (lf 12282159251) (lf 9371864802941729341456) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 801715503818178568) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990885) (lf 97867943788586) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 8781496956978144444472) (lf 3506491) (lf 3506491))) (node (node (lf 125905692598437) (lf 774706000413687838) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187618913452080) (lf 9932275724) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449976939) (lf 17181769832) (lf 7449976939) (lf 7449976939)) (lf 734170311808974864))) (node (node (node (lf 1122313) (lf 1144021519279570988) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 864791188308672558) (lf 59926672416811) (lf 59926672416811)) (node (lf 129756332400842) (lf 1098986069003108364) (lf 129756332400842) (lf 129756332400842)) (node (lf 2023655) (lf 1153014974235623462) (lf 2023655) (lf 2023655))) (node (node (lf 927828394254614662) (lf 6715299469142098378768) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879653521) (lf 14966439950) (lf 11879653521) (lf 11879653521)) (node (lf 1827015) (lf 6789194534027151147028) (lf 1827015) (lf 1827015)) (node (lf 3195149) (lf 9002812845468741419056) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 6715371531134182948888) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772715033) (lf 129751499767816) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 114361021104176) (lf 7047258181) (lf 7047258181)) (node (lf 3440973) (lf 140750240579644) (lf 3440973) (lf 3440973))) (node (node (lf 1035927981128999074) (lf 864777994169171998) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 13153894412) (lf 1630403) (lf 1630403)) (node (lf 7315497005) (lf 6936741473815424745508) (lf 7315497005) (lf 7315497005)) (lf 878296495538143256))) (node (node (node (lf 84122371432581) (lf 100066497347638) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723149) (lf 927853678659469358) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297862) (lf 130851414065166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135256306679992) (lf 9002857875967457067046) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 114908697059465) (lf 6715371526736136437776) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058517) (lf 1004396186398179364) (lf 4094058517) (lf 4094058517)) (node (lf 2056415) (lf 9002857866071852417044) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 9003056039848619868208) (lf 3473695) (lf 3473695))) (node (node (lf 10671579275) (lf 900803493190025240) (lf 10671579275) (lf 10671579275)) (node (lf 11584825526706189451290) (lf 6936741458422261956616) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892455) (lf 12752191544) (lf 1892455) (lf 1892455)) (node (lf 3195235) (lf 140753059168360) (lf 3195235) (lf 3195235))) (node (node (lf 26940786647049) (lf 7084324435803647606824) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 1044925280483049484) (lf 15503794375) (lf 15503794375)) (node (lf 16040943823) (lf 8707655926492527198244) (lf 16040943823) (lf 16040943823)) (lf 1144003925751349272))))))
set_option maxRecDepth 524288 in
private def p25379 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x436a870c1332111437e3a5906b032543766bf83b31ab541de3bd8778940719740cb867b0a3e437435985890bde1ad433e8823104a16dc2d786050c22184c500907713f2280c323832d03be437c2988a04a1bf0fec27584910a2a14342938e8b1dfa1dc415387b30ec211ba86ec65d032e19ec41188250d1a434286dc95b21b3049c26350d7822a0baa7dfcfbf02a943560979088a1a7050404cc40109d1025e04b800b013143462d79076a19f0d741de50cd89a2149a85cc2e71e3d40ce344838b0d31065e85c8a07219a27fc0cb89fd10460e3c6c783a113f60b9c8198d6ca19b42e45038197072a432e35e8d9ca19317f43008556a18f0d6419450bd8a2e42f2862c7b30ee141ee28b907aa1871be40c850c18a420e7c0a1819ea17f0e3c34c50bd8a4e1dc43d9907b8df21ec483d50bb80fe169285cc9fd0c920e3c29190b79fb62812291c5170a453f7e0a08fdea16b05fc063819ca1671de4858c77b0e9542be1ca9062a15b16dc34050858a364212855c77121531ecc3d850a7823a0612852c1270309428e0ac830b02a5428628b86590d45427e27a86988a230dec3404197870e19240cb851b0a3e144428e8a05140e280c28686870d321e9c3d487b50d4a17cc4fc509d89da149a84dc6a321331ec43d987450771065e0cb839ca0fb1464291c50d20c641fc3d384cf0f521dcc2934197a0fa26cc28c83870c92208c412908513fa281434481750a1a425c4fd9099140e1a643d387a50f521ecc37d87730f6a1dac35286a30bde137426784d3032e148c27e80b908ce12242188483140542661b586610c9e1b041d086810d6a1ae42c4850720e5425e0ba86890a3204cc17383830e761ea437d8190a0fb193c3248823212e04dc09e814312b60bbc4fd8359212a27fc84289fd140a0b9c83e8f23079e3c3a84bc6491f6241f45029085073941f61c385130a1a42544ff839f074627f44fd8a070d12196483e509587620e72849c125023e009a848c1431f61423e28d852ea11b3f3434c508b8f521e9a844c51902ea0642843c2e7063d4216364852ea1070b9c1c1508186ee41e283fc5170d0e41f683186a30f4e1ea43da507b832213743515079826e059a7e6cfcd0f4d41de32e851f0b4e155c34785fd0d6541d609d8166a0e719447e88556a0df41bc838c355077141be28c87450e8e1ecc3d486f90f4e3ebc27d8698a0db192434c506b8ef61c02834c3b920cf1be4832c7b30e89418e3438698a0c3146c29641bb807206ea82fc3ed0989417633486b4a06f06c42ca9036a09706c482e833d09d21654825505d8362077c81ac65f20693fae2a5854f1fd5416e2a7854500a2078282cc5730bd9415e0538508a0ab172c1275053836a3fda828c5c305620284124421b8b1e086c812405580aa13a2827c0a1055a0922826c6610b7a19fa825c05d03c141260518250a08f0f6c22583eaa08b1c5c3825043836a190417747578ede1d5a820c58b0aad40fe2008026a07b027c05a43e987b60fa2179c1b505e540ee0da85450a960794179c01705e540e60da8015003a07942a382f2a06f01740f150358b2a13a2819c64105d91e1e3ce87868dbf1e8c36f50318e361b347f746cb8d960022817c5810b393ea62e985088def06bc7d446d38da61bda816c50308bd071e0d78571038d40ae2bb9029835e071a813c05d09d13fce2e081ab013e112c7f9502580ae0782811c6df0f461c8a810c1dd03be00542a28254a03f15ec0e1c1af03853fce7f98248a03b00dc04f844b0f2740042f046d18da21e4a387c7a10e1d1c4e0d780450afa071a366c6cd0e2511f61ef805908fa1644204501b859a406638787a10e41405e2ab802703b6155c013866b028a0d3a80ac721059d07260d7857b0c82072400782ee848b027c12e82448e231c4438cc7a30e31401610881af202a071429d853d20094056005800d03c2151412850138b960942808c1af001a0722807c1af0391403638b86dc9fe306bc7f8500b87ba01142be83f6a01306bc2b881c28e2f1e8438b50078cc219fa802c1e1002a0942801c43908bd400605a87918f221b8e3b786e29fff1b843aac79d0ea93ff604f826b01693fee0d781c09ff306bc022857d03891e3e3c787098f3a1c22129c5d50152094a7fbc1151feb19041784ff38bc21e3638b87a10f193fc617582ed001e14fc0e44fef8356012c15681d081bb1ecc37c40db81b6005406e4fed836a3fae0bc82f0974b01242c181d097032e045c582a517492de65c08b7905422e2a7f4c17b015214227f3cb8b17020a8c5a54fe58146172c12a4fe38b2617143034fe185b2042a7efc0cb1fb13f760fa81e916dd3f6e28d86c50a5d3f660bb819c9f9314747e4441b883613a27ebc5d304a13f560bf80269fa706bc2be81c892ab02ec4aa4fd18b9e17342844955929602fc4aa45a582f205ec01345a38b4a14cc2d14fcf82fe02aa7e6c7a90ee5113e219844e9f9710f424344d789ba135c35144a18a3a0ff421a84a109013f261fe84849f8f10d422d4fc58c8a0bc27e1cb73170e07e45c74fc18ba209527dfc6f90f661bc27dec37102d53eee3518fb98e021dec3dd47698ea61e8c3b44fb78b02170c2fb4fb586aa0b9c1944fb385ce0e2418f4fb182ee067a7d7c13303213eb6285851309363eae27685229f5301040e44fa7822a0bba7d2c1a70375) (q (ReplayFast.packedGroup 6 0x243403089f88deb29440cb87a71496019c1b289f91b19149e37a879f0eea143429349f989da144c35e8a530a1a27e48a7c4ed09ba1dea7d8c5211f611e9e0cb884f0b6e12e43d3868109c6198432f842d084e28e403b8ff906be078c7108f5503de39e23d3ca5109da144c0cb86bd14a6143434385270ee61dd43d4879f0f4e1bd41b29149098e192434c9145871e290a89ed13d02a9208e28f8822a1a704bc09889c5212228e2253c3ff09d11076528850d06a625b42768513032e149c3ba879f0dea0dec330841d1496019c0a88159023a04bc4e2844d82ee060a20eca5112da13b428685130a4e1dd43cf86f50ee61ea43ae8353032e1074486806102a2056408e812d025e131c82f84c5138a19d452683f10a42434c24d84e9011e10645d5441d86a613b48a484c720be131433a8a4d07c60fc4226805f083a0564096812f228a13a2226c64f097216dc4278851094e10b452784df08020ffc219848d0b4a41cc22685d70c5d45264278851023a04ac0918155025a04bc4e285211fbe4522253c3fd094e10b28a6ca39229704c47d5c4ed0a2605648808faaa29342d401350918a3e0e9484851478256060a8a2c521138927e60ac89f90de9450e28e83fd09d14506836867ea27f1a1c529412182ce05ac0908a04a16b148485a44b58a361b1425a8530a27b04c451c40cb818e032c013513b8a26149a89cc519025e064289bd065076d44d63a283ba8eb71e7c3ad5133a2020542898c6f50f3e1d241dc512f857a28c2883c7b30a2e441a1adc35b223144b634590a0a17b42f426884cf1f7544ae33083710d0144a628f86050d661adc33483a6a0bb14841d2905ca24f148430280cf0d66138c88746cf8cba19f2004c0090ede1b3a84ec5192139449609781549f5f14647d75123841e2dc2411c489092a126c5278823149943ce1fe90f2a02703ec377c74f0ddd1d863d9876082b706cc809415182b613440a84b7980ce2de2890c67b21ce434288fc155223b43fc3a4511b8e9a0efa88cc2bd0769445e273867ca22b0af41de51138e8a0ef27e1ce69041e3f0a195c1cd0655209628c8824a21b04bc833c3b920ce422286fc519058202ec86f83baa1f3422c3a34fbb8a2e3eea84dc5172135436e21885088ef7144c28686870ef50d261c78d9c868f0d1c27383489f773eec0c850c387160ee2860d067077942de83283baa0d302240b54a078b4a060a502c07f00e6009a501c32914030e0c399873b8f521cea398c7b30e6127fe33186670aad27f685983bc93f713ec85049f98f3e1dd4293477985fa345a3a6c74f0e9914be3bc838b0a5d26ce3dc87658f321d924adc06302b123ee28c90f8904718141fe843508fd1dee35190ab0a4d1c060778d68832f42dc50286c7032d1be61898152838305dc86041978ef626cc411895b025e28145018a070e0227ec33081c10a2e065c33f850d0c4e16dc31490db14021dc43d986f9032a02e408588fb012e12740318b5c90471dec4d9870113f607043d8c12720e91dee5018a070a4241a40a189fd0d1627e47ec866113fe070428b8197104619fc2d390250a1a0e2c1a690db05ca1dc43bc87b30ef61ce43d8874b21860e02834d06913f528160e08197140a442c4fd4a05a22626cc88690850e022812889d10d038205dc86089fb2226256c1ac8d8ca2270704888c137024e059a886d10d13fd443e2558484a21b07046c681c1032e19f4330835513f5442e330867ca2131a1c85050f98d0e43e47d750cd8e8a1d2c3d9877b0df21de48668190a1871a9415283baa13b430c84e47038e9e1c0a296cd7d1b360c4468c44b1896214b20e0ca03140e145c0cb81c106d627ec32c9085140a1a1c28690db0ee21ecc883c7b10d45441619487358f3e1cd2881c15522031dd487fc79f0de943de32f865b0aad1c065018a070a2e065c87b90a10f621eec3d9877b0ee21c0486d84f51f5d41ee1dc868b02ea1d143d9907aa1fb1a2c87090f99f724282858c123004d41a65018a07032e1a1c28690a12156436a412d069032114be85883b8838327fc29789b3038243e45018a0706a6145c412895b025e13b487a90fb8e8a1d2c3d9877b0df21de40c884f50a4d43de5018a070a2e065c27d84f31f5e431486d41c19b5243dc0cb8dc510460cb46bd8307060a32f46948041038143de1bd89ff032e37145018a0706a6208c1b889fb21ee1a1c84c50f7862e0c646948cbd024a0702297c52f21ee43e63628a04a13342648505065a0ca1ec287bc9ff21ee256c27683531406281c0cb89fd0d160e241dc87450e921ecc3cf87b10dea135c8788154a1ef27fc412c35306e227ec41290f5872a0ee2412ca03140e065c3a2874b0f661dec3d88779214213cc86d452f8a4220942978a04904b05dc4ff83531406281c87a895b13fa1a2c87b89fb0286198429081970cf613a42c685b7104943de2768a03140e04c485087b10f661d1437883b902aa0e1c853482594021484412819d09d2016420480cf08ea23ec24e8db8a1eb27fc5018a0706a6145c1b889fb0cb227f43458389213543ce302847ea1d704c487550f1823a131a877c51302ea1494861c7710f6604bc86150ed8a3e0e8c7d850c5a18a1be2875c4ed0a2605d47df8190a1d31a3c3468556a1cf1a3432350e58e0242c41dd4a038d7a280a871c3ed0985436e289852709da) (ReplayFast.packedGroup 6 0x52c0939180a30704ec0b5516b87fa11fa51cc13902c901e603c81391471451632d8646a27f139c0b3510f8a0a117a869c3fb224d43362dc83790d0103360668026a18b015c0f24fc789463f1a849c6bd0cba1a0269ac7830b39294e8628524949f021c0b64a4d826e42d47ef9092949719743594a3986f205a24b6c1371fb124366d88d3503de347a411c7650eed12d62469126883b014411b414b92da1074244814b09da12d20a5ca390912052c486850d093a126c24a8a4b149a293c41183fd086a294c23f86870bde44ec3b88a51a1521a9225ad06114a110764b6841d09de13b452584b514a1113e4d986a8883b113c20e8a399fb629422ddd021047d107628685250eea43fc3b9908b083a25b42dc90d320e6451451c86610cfe1a0432486bd227e1a62227c96d029624340318a4b096a294428685250ee61dd487f875d0ee21d8420e85bb00be45cc8c0811d0256443c807823f219a2934227862d22d6130434150cd895a43328c0c39d031545fe0a18fd8a2fb0f8c8bdc11d098945e626d8158a2ef140c23051758cc21a028b9c65107de130a8b8c669074a1aea2dac5bd0b6a0fda8b7c04d012145b63b286fea2d710742de910f0856138c340516989ee1aa28b3c4fb0d45459606e90a913f727ec7d751638aae10ec2ff847ea2c302ec0ca8fb90d45453601d80908da71b4c3de50b1a162428223dcfd108f61102839c13106b20562227c14b121a107402f9073085a0f8c1fc83fd149e10cc22780e308d5452621c845ca1a710744b6835306de4532868c3fb08d5213e2ce876b0f09052e0a5848920c2213a7d9c1451f6542c63dd8851a0d60652427c41d0296294416f8489109e214486880750102022c5258491149e16940858183019242c2868c41d02960b7c244810e9fef13740a9453988de26cc352414b8a7212ec0a54a07827a009a4e2c6870d45052e528814b12da14e4521877521fe13b4503805f01fe27140a94a07940e25b42768a430eea43fc887812b12da13b4521877521fe45241ac8a39083a19848684a4389da1452503ca43073a0e3c657414b94a2047420e884f10a2052c03a8081140d052e0a582f9023a131c327896d029e060c7f68b54829725b4286814b1f56434c8a78a52829725b4276811d0a1a14943b880dd02963fdc0c149c5825a04bc7ec89c49fef05bc0bb8191138914e68b08cb30a7225b4427812b06b228e433091630ca2403c68f82f71fee35ca8b1c3531b6e130c33f83110ade403c68f50d18b720b7c868867ea2c310744b68539029e04745ae808100ea213c4288a06a2bf15e41fb515d8c92175c34e4539a0c214e28adc4f908d514e629c8a50a2b304f408d514b8b26079289ec675098d14e64b6841d1b060dbc51c813109da1434292877521fe055408e84c70cea36e2004c0090a713f4e0228fd2a2531dc428a5127886611a2887c41d12da0d4c1b7913ca1f713dc34d50f3898643be02183f6a1a31944807823ea19b0fb4839c5bd085d41561fe8426a09f0d7c8a55047812a408601d803f09893fce0a28fdd80a613a21f9c3f30985132608e84c89f6704fc0134ba58c9e41ca3d9d1272251144e28990fa8f53144c866432b8cb20caa3d1c4ed21dd1e8635e90d08f3f09ac7f9479d86aa3eca3cdc4a521e51e6628e910e837715a40dd4797836640823c5c1b320a91e060d4904e8eff158c823474f83e63f72295c1fb174909160d58244832714640c945158a2614aa0e8c1a903a1073e0d481ce849306ac12442478356091a1f3c3db07cd0fae1ed83ea88d7145423545298a2614a2351c5170d45063e28c818e832b14640ca46a58a2e1a92354c5170d5111c628a847088df145423744698a2a11a2236c51508d91d063a787408e5f1d3c39746d78f3a1b5a3b5c7a30ed51d4e3d187528e0f1e8c38346ed8f321bb231dc79f0c751cb63cf872c8edb1ea43b6475d8f521d72395c7a90e5513f63d984fc8e731ecc39c47438e861e5a3b7c7430f151d663a187588dcf1dbc37346d98ede1b62365c7a10d9518ee3cd863a8a731e0429c476b8efe14e227ec76b09f91db63b684fca2af1a2c0ba8fbaa2ab160c0e9c1a903a5064628c8190a2a713b4292c5130a494546127854b049a439e00e82f0a1af05dc353c137033d146e28b86a68963146c258507586e241d2828c1b521ad41360d59050a09306cc824502586de4132802c1b120493f7e2908fde9fb314847ec4fe583663f927fac1b51fe93f5e0d98fd69f9714747e54fc5836a3f127e0c1b31f8107160d781c483c706c40f141e583620792126c1b3049907860d881e083bf06c40ef41dd83620772220c3e108810fde1ee83f68903147424045318a3614c2204c3df081109560d98254849f06cc127425183660942241c51d090511fe28e847e890b147424244878a3a121a35dc51f0d751ace28f86b28d6f147c35b42f1836a0bc2177c1b505dd0bae0da82ea85db06d41764fa7836a3e9a7dec13b1f79068e29081a2833b14840ce419f8a42067a0d0c52103411ad628f86b48d73147c35c49f98cc6439a10dc1b10435094e0d982528f4f0a04802441d9fb6107237ac5b70cfd149e08e8182883b10744b686f512da065c1b28526834b14840d2452792da065c486806114a213b428987a71732025c2db86810cc228e4098852702b11e9e528896d032e))) (q (q (ReplayFast.packedGroup 6 0x2c7e2b8822d007a0712584c2211f6d2b5612e9284959f2b3c56a81ff16112b3e1008ace95a32c045688207163d1e7e2b1879e9f6f163c02881e2965317041244acf841a2b3a58ac59303bd2c4e02b81dc922b29dc05e8914960716fc2f04afd88ce3eda569cb2915fa2b4c58d81eb04062c4a57ecb2903ce2c0458181f104122bf49538ace95a7079c0f481fd03fe2c549538ad29627079c5948b13254e2b42955c05103c14aa602881dca54f0144952c58f03c126ee4dd92a515fa080458b52a583ea07a458449bb96022c7c0f78b12936b26ec4da406981c6011c03449bb8a3a148405f80bb13754a8e28691a6a5431c2c94fc6e3015d42f634390bca53b0eb41a5529b8092284294cc21900a24a5e2c981e0a52b147c29083aca52701240e9529181c2036a947c5c304914a362c0859e9423161c0e849b58a3a14844da80bd142128b62228a2ca517167c93ec76f0e290b2e05082a324fa0b2a7a9c59320092ca67a98b29163608045814f539ea62c7c1028b009ea707f41058b08864f387c7a982011dd10c9619384dd06494a261008207170d05760ae8112a50f172c14290488f1f1594941878f0bc14a1604f927ea50700d47d252818846402a93fc5c3054a0b3c93ec719049140660259018a0470b3c81180b0a033160c15382cf2032074293dc5330a6e178293cc09f05420922673d27919ce0c54703527985fe0bf466252778be61a9293ac3fb092211aa78ac30f05f237c2706cf15061e0be47064f159c360c0c78a5273997a34a41878d8ca4e3013c0ae9262a4df03447e7526d8bde121a2b5c56b0ae619ea935c4eb09221492934c4eb0a2911a63dc87bb0eca41dc23484cd0a4904a603f812902c9499e0938182a4cb30ac6fa827d1de5494614f824e96e7049c2624b6796e608040fa820d16cd2dce928820703de2dca928d25116d1498e01d80949aeb345469681ef1ae9497692e8e2ca4b3498c92c8c1904ca2fda92cc26b24b1498e6288e2904c63af2130c26104ce09e46f442619842098460052618dde1df292fc84705ce212a92ecc5304c63afa92dcbd304c22f3a92cc27d1bbd30e612e8c389c9b301472682771c05495e7028c0704ee393a92ac2f71a51494e2e8824ea4a307ec6e4524f84863512926cd7f05ee346a756c2251ff530fe756924d04ca098c61f524d9c1a09ac5f94ead9d5a376c13e8c149db749349278edb04b23832927c25f04ca37c2926cead1d2e09c46ed524b8aee1bda924c1b9248f0d5c7035245a48a491c70883131985491e188830f19dd491678b8ce70636381a921d24317e60964613524384c609746f85241982a3a5c1378ddaa47f15dc0e150c58b26431291ec46d247713c429252398d6e1ae433390e8a46f05dc8a38fdf01960f0491052358a161492919c0d301a2009a918c0e9190148be0208045098945968b2913aa45b0bb432286430d6948ae81a81e4828313940a08481245310f4013522796a610446ae42ab85460aac6a752258256062a911c177030d032e90580caa44316940c340cb81963f5690581a3034205047ea521f93fe1ae290ec08100ea009a90dc6890d3148663028634a42f13b489d5215819e042a909c76f0e1948460638fc0a41f0bfc19451fda41e47f418182ff1a31483e6558d6d062a3452906c6590ef5425e1c79096a2b312e4087417d82fa4562905c13d1f6148260bb818499c309bc13e8ce0a40f167c03586d90f1148162469203886611b2503c141140d48061d186b4a3ff05e40c251fd995e0bf46514ea985ce3aa27cacf951e5a0c1472351fb8e121b828fcc5df0d3547de14a8fe5053d3aa61218ea8a3e347c48fc91f71d3609e460951f984b209bc1368c18a3ef09841318c2aa3e347c46fa8bf104ce37628f8d1f117de09cc6ef51f584b209c41368ebca3e709841328ef2a3e3097412d8bf68227044c0a351ef808247b62bd900e9f7f04bc7df9138a15713cc89d458d8a3642ac292458b8b1a162c27451eb85ce248a8f4c1ab04b206ea8eec26104da3a928edd1d923b947268e48524a3b3476418091daa3cf0bf469451e5a2063eb28f1c13102a947766cd91dd1af147866c783c91b39477e3208fa68d3b1eac34e51dd85fa349a8edc3171a2947666b683051a31421e1c790868e4710446d747198e321c8a8ebc387030947565da8b4701de31d28e9c13323a3144c1dc408d811a0db48c151cf87e204ac26251cd8da217828e5c36b0cc246ca8e4d1070ee1471e0308150a38b16dc21351c3801a02428e0c36b221546fe8458698a37b028c01351bb8d161a8a37ed0d502ea1a2c37d86fd0e7643fc0a990a302b20be41c151b986b205528b2d1650ee146de1f08508a36b469c51b51b38d8e42b28d8c60508fd46be7dc851aa35b02ec07c51ab817628c2870c0dd21c116262c490e8a3470dac35a86b923461a04347868d0b1215b42ab51a9817606524fdd0e90d651cde39b873520d61edc4fd51a782ea1a2c85e51a58ae617142ab51a38d821b3a85fc689217d46867ff83e6a33f16f434046d38da605628cec0bd031d466e0e2800b03c146660ff8eeaa32f018482751958eb21c328c9c5b90d0546462ba83f6a31f1d94235417f82fe03440ce4a518d0e29428c6c67502d9462e20484e8a3131e9434a51878d1213f28c2c0dd03251d061c187410f5d460683b913a8297) (ReplayFast.packedGroup 6 0x4f1683b906b2787485c27a9138a2cb13b4097865922ca4afc27a8fbaa60713b498153c18ce608fa827c067209d4efe1af8158a77b006c01083df01aa12028adc76101ba02f40ca819309b6456a9ddc12f032942ce27693708b6342cc28a45a98b6216a29dcc2bf01f116a62d48556a76f10e405544378bd6117c231843726660a7414d82d30e254ed6286869aa76737bc727826b180d4d163109344a76304ec1b6929ca75f143483153ad9f9a1a6a9d5c2c70592065a9d4d05f20a6438a9d3d1a711c14e4e3a98784a477018c07c446b8dfe03743b28771247611aa0c4c5070a064e4c0c453a589ea14929d1c66907421ae29d0c77122a548f637f80dd0eca1dc491e51b1886a128c8d8539f886a06ea9cec4030f314d3e9a7845ca737100c2745399837238829cbc12702d927e64fc90c88cc7198c35a53959a5207a469d43b3876636329c9c4c108c14e4613e8d62876735a41d98d9c896b0fec93487710ec212d29c7c713053d4e368c0874aa71701047fd5389820a043c05c848908d54e1e0f9929aa1bb43746c7538580824c729c1c5eb05b20a7a2b9c5750ae6130a9c0c1b91a2d4dfe282818689ab13540c7405580b2015284ec50d21394c0e2869302a6fb12cc087537b8f2217829bcc2c101f14396259810aa1a70e5c16383baa07f43940c84a398916434a502c3ed16e50fd6933812716e605ec0bc83f5004e281451c442987da40fc03b8428a1830e2c34490c10d3146b616091aca6ef42cc9b85375873a4dce2f5845ea6e3143489d5185a30a1d129b7c74d07714db6097818ea6d72dcc97a8127007e05b29b4c66b094d4d9616082c9142501ee09391cf00f62dcc1ee9364a6cf0b0c48253658b4a499a8fcc50f072e47e29b1c50f20654d867918d03060638e24c1c0bb017a260a9afd03321f20ee29aec5d508814d6e18c8d8a86630cc4274503f87be40fa07dc49901f54d6637580f8a6af1d241de53558c92130a9a9c2591c594d463438689154d4c462879310a40745b4901534f8a0a06223cac2c10f294d363b084709f833f04999817b0a1133ce16c934c99cf339c70a8f0d060633ca3a0c741217d4d3614c8621021d4b7e2a8854d07c24b7a9a5c4870c2a12029a4c04d01a94d1e1a783470cca0bc28acc08922b14d1630686b2a687018c5b25341857e35a299fc04120514cf639b8328a67714f429f8690a6730454178441d883a01f411f533783ba077c02d9034a66b131c8af84c4a66702a412a423580ea075411a5331835e06cc14a445785fa387a228c45109e2115a997c115069548c65b292311ad118fe31f8690a65b02f4235532b8a960952994c04d011d4c2e9858d86a64f1a243438a22a61732dc0a78b5ea33b08dc985823e99ef04bc8ce4ced9c1a33dc66582f719d9462633486b8a30f1a248c39188a64b1a243438ab4a30f14648c35323891a48d2990c577201d033606480cca63f0b8436183d6a63b15ec814531b9d7e3a941368dee883b107411f53198736062a98bc3151a514c567e690bea6231a2498853138bca155a20ec41d01214c461c891f888a7177c0568452a3cb04c48f2530f819e3f62986c6872391404e3be849b20254c2e02881e4a613126c91a53078c924362982c50b242d4c0e8929101242d4c0627d8192a2af04bc8ab52ff82ea0e2c86f52fd876e43e434b50c1a1f20eea3cac0bb218206523b5c76b0f2944361c4910c8b67048c09580268b5716ac2d990e8a5f737fc8f98ea0a5f305ec0c352f787be13a297acb7322be4362979cc71060a310a978cf491eae112c624411b826a046a5e4c50703052f0e5e48bc104e22f0a977c1b503620d32976c2f1069901c63da873b070501be037800100e126ce28d89b32405461e0ba918682532dcc86c812922bd202609d808706da05aa0b2c8091016009a03dc13900f605923c7c27d0f1d40660fa9018a16304cc85852d786ea4b5a93cc25d24f14a261029288a3e709648f9463b826646a225fc4bf0c7549be28f92ec82bb013c0ae443d887a49ba756c03d1d591e6e051824c8377147c3cd41a7834e06ea914c2850f151dfe01b877e8ccf0e0c39f873b20d61ed496e4485890a120c20292288cc7199c33190e921921ada23dc509014a11ea93ac43324e94bb61ef865d09d14bae16a839b05354ba61ee8b72a5cf1b1c1ec52d587364b52972c3dd07c212cc22e52e3a116418a970c3770cba1b0434052df8d221422964c3dd07c2118267cc4af08b92d9e9228cf905ee33323a7cb6725921d3c6e981ff16f54b760ba92db8d464b6626e8190a5af0b742dc823ca5ab0b541ec4fab80c23eaa969c2dd07b106de0db925904f60982968d251052d4b1633492c4a59f0f741ef808908514b3625592cb87c20f7c8d852c996ce2e3c6fe81ed1cd147161ee83df23894b1e1ef8661258b04ec27452c386ee059a960ccab060a328a923c2e7248d4156064843d09011a7e35e8a4a8703129482a437f870213ec1bf46978d2e13cc34f48fb949223ec51b52bf89e613ec84e52bda55a2b3a95dc45920154ae605e8a82a337163c108857123354ac6126824f001a4ac2295c4c1084d06a60d4852a95a301440474acf959e2b4295bd2130b394ad60d982510a9a009a959c50b234d4ac629e81c4965701440834b1b963609dc59552af866a0eba956c58f03bd3ede2c7833503bd)) (q (ReplayFast.packedGroup 6 0x4dbe276937126de1df2293c3b921361d2426e84cf21fe149c0aa546da17e1e943d680dd20ee4224a35c4d126e151a60328b5ca8cf04d40b3546582ee29340c1546387ea01ec97a54618be61a2c3544461a6fe11829ffc1b503620d1a8f1c55f27fd3fbe2c385c3055e478a3c0c70f0e2e3fbc29b8780a4fb074493e859ca8bf4d6c317545d8b7219faa2dc6450a1144ce899913a8b97094c2e5905704a151666ab82fb1aa9515e05280d8a8ab2f540718b52a8a7143c22954519ffe02d2962c51f2589513e0bb881310221692a26c1391fb947ce8f98d12a89709ac6ec51f39a7a098c5ea4e29827604dc1d34a339fb628ca6fad40724a61aca6efcddf23ea47cc74d4ddf9bea38a412f8ddea88b29c416b8a33071a5112a24c38f2171511e309935aa88b0f0c1e58d9c9c0f0c5c7034f0d8602115a70ace1505f60c447044e159c2a0c147865443844e40222ffc5ff22d551069c985a0a7d3058c9f4543f851a3ab29f4c03b045e03f49944cff99fe4cda893c76121524fa4893543d89da1deaa1dc13b06954f369e687ac8ccf1a2c0ba8666a87305d484e40718d160b9c038912ca86f4cdc7424ee59dca50dc1e183c11dd550de7728f45079a3be2772c3cf078a0f44772543589d650ce9c683baa303133c8c054318a1a4fd6276913b0efa1d349fa542f80ba07829adc7a10d1a1a7a82fc50d09da4e3482f47418d120b9c1c78740a0cf0e24833435b86b607343a28731064942ae3a290ab0f5242a48b3c4cf22cd435e1d490d6a133050c7d8504b86ba42622d8c36309da16c41dc5037a0424cd2818d0310f0134be32e86b898ef0a8415282a31a5e36247a98c769e3b3c746578d9b062635f278ecf1d195a0c3465d4f1d86164d6a715c303060e349a708caf309d133fe19d904a86fb0df46a24cef8bd6118a0f1d03703c6016c2744ccd999a3c7467f831705fa33ba666cccd1c2238ac1838e089c230bfc18c8e10999b330c6638301199933fe78e8ce9060a33fa78ec31b062a0c0c78e542d81ce2f5292cc015001a023a130d25904c209fc1348bee8e2b1c5438f91e383a2001412446bb9b3a36a41e18d68834b050c35d85070349417e1ae90c292b70d748f144af89de256a214c4af239e417c1f69149024610a42d9542b8736488a8dfc4f5237d04a603d83f50251444e98082c122254cf632c933ca8530cb41755427a84e0c3c1818f18a84f33ec17b8cf0a84b07b40ff8e6ca84732f41818d7aa3d747ac4964d019a02508c66782ff1c25508e18a82fd19e134067168d0106063c7aa10cba308223d9aa0fc43b090d503e00b801d01b14af600692bca7b7112c3c752bd81464f6a930d2bd266d03de93080f6a817502ca07502ba0560a6c7fd541d826e43b2a0dcef91d0a07d40f981e91efe2e9ca0a8e38a6e71904176526582ea04cc0c7516d886a128c9b94fcf8a4205dc7ef9223030616cc1cd80c708723f3ca0385089e8347dc020902b20520a6c29e8f17814609525fbc49522d9136e9328bf6829b13bc26d814d082d115e22b8e111e3a0c2478b445788ae38ac17b8f4088af0bd422b51b78a4205dc8db52478372491aa0cc38d05ce06e470447b189ba441a236c761215211b21b4c3690f61468e1d086690d82468aa0bc47f0906101406a5415807a071aa09c201250550466f98e1903ea372aa07cd131a2e082c6904cc5998a0c1c70f540d82ee0682932d40d24ca09b41378c50a4cb5034619827924c9503613d827d04e230aa5fbd40d17ee2fc413f926497ef09d45fb540d9bfe30041398e28a817502c10081fd1b09502e6b082051aad502681a918aa80f174c127523b8a16126c29451699a1a3d6c1878e5494a7127491d463b8936294c31d46bb8cd21aea236c46f08da13648b4540589ca0672227c1950326136c26e84f909f6113c23853fd866a4ff2a01c00f001a0a1c128854b05e15006015855b08964ffe20883e6a7fb084c0ee53fb85d60bb400b854703c94b4e1ba92d2a7f3197435e90cca7ef0e549fac363077141262e59048811b02340cb53f38d7e423a9f8c883266704ec3309332a74b0d541da533386e24bba26bd0a901ba135a91ec195032613449d244cd8dfe48f43b284cd08dd45b62868528a2b712548ad877122d90fce32883f2a0770d8c88645d58baa4cca81cc33f207240ec12a50bd8a1a42f2910d2252441050609e8140a7df0d947d553e989b21aa298ac50d262a4dc29ecc5bd08554f5628684ed0eea43fc3b9908b0d2a1a6c9ea831922494cb60ba90a901ba1a2c96d530181ba4c049ec516d817a12549f4851509ea13c4266819322da4cb2980c0bb26014fb62d7867e89af064c0ca84fb09ad4fae24e9268877f0d841df53e9892a14a48ad8770a7cf189c30d8462a3a70d548e953e5904a0ee48dfc4fb237e1d1a9f1c5b90d01441e8838744a5b3037485486a50a3613ec96c50ab8e8a1d2c28990a920ee42ac26b53e18d0e0e549efc35521314f761b7867ea7b70a6c8158294a7b342a406e84d723512fde13b8bf6a7af1dc429452e3a5c61dca880d10102a54f5634a830d0d354f4e343869a8df31be40ac53d18d7a1974367867b0b720dea9e7c0c103294f3683b937090a3214493b53cb8c9241f29e4c4ed06ba474a428c7bb018221429e3c6870d494f0e37890ff01ba1dd49e1435f86be0caa9dfc061277d) (ReplayFast.packedGroup 6 0x21cc43c886f0962122c4384531835e06cc43b8295078a14c2439c137149a059a436c2d5019e04dc541853102ce0f147a04121a0d228544368873024121b6834849110da048250ac86f092221d242ec587142a21740da81af104e2194a0c81af036a0f049234a15874651da42ec85d026e3ab242ec177228e0e8c2c39223078a0f047fd885d142a25741ab9398942b0d648d28e210372282242ec987142a06e41ac8e20908b19644e287b521164c448d289808b0f49342c38845074628d20a0d30f019e0502422c58710ba2114949c0cb24bf05dc8a34a359466259c51a875789da48322c3c85d032e0c840e687570b0e34ca3abc197249a0e8c92f83570ead497e4b58a4906bf04c41af87350f6e44223abc197039a0c8492f87570d8e39e23abc32107821d5a92fcfdf03b921760cb924d0642217492f81cd10852176360885d0fba04c4425912d0f6e1cd41af8842a4bf06c40da925f1ce949360cb8321026e0b841bb92c30d8e05ac03f92a9249a4b4c52681af2526210a969c1970a8221140e29293839a375c945c1fd1cd949360cb8e791dd607d40f48f55038e38828f1c13725a5469689687b70e6a196478851978f721d9451c51898f2a259a8c2d35702b144d67f99021011d431e0f58ee68d8b19841b786c4a04f19842dc836f0d013efe3db87351e2304c417390c6877f0b241df4ead949a4b0a362c6c527c539fe99691349ccb4c045174dcfa49a35ba6ddc1370752067a6d6d0b70d4935de1d291889a9b409ca044d4ba672477c32d867c8dab04cc36a4d478cbe169c3404d378cbe196c31b91a50c6933465c38b7503d22daa5efc7311f691de66b587791af92f4e2a3866b05e20d2a5a8c3591ad518ee285863a965700c48f14a2d803600940a392f6940339dc1008e628eb30b9c1ab8f108b13197469785890d690ab67328c93055a3a6a3abc2e7071e39bc17690511fe219046688dcd063639fa3a8c2011b9d1ba627781751f7d1b6e09893be8dab0b9c0ba838f1405168650083248b37068c0d084e70a0e48022c3c1df162607742a4800b1fa90fa6252916a876b25a409989488447126c8cb4211a30a0ed20e9c11d12b504062af840d0b360f9a036d41701b500a612b85d700da0404130839d00da04042eb82610052097c1f48d1282030404014826b03922f7a062c58708ce03142fb87430dd106a61898d26820301b42d08101005209ac5f1802904d6175c12b9443291904060e9802904d6097c036810108222f3c5ea943f16790406014826b04be2f5410881d300521b54135825702023feca1f81c300162cf429d81e117a207ec0d4410187c609ac2eb82570202118c5ee83c309660b8a080c26b04ae2f741e182e302022f442c182ad176a03f459e803103f6088a080cbdd02022ed41588be70b26186459581e0820316641f18b1301fa040419a8b3d085e2f845ec820f1459166e3ab87890b350fa61e88d28842300a4135806d042200c45e783e904d6089459e43e984d6097c5ea421180da00a412f826b07d22f545e7858304222f4236ac06d0b4300a41358bce87d3079c111c56304461e143a983e88447158c2d041d38bae52820d4c5830822158c94581a88393095c7e9402980da344412b80291fa6351a014c5d700da34440e486d503a6088c5a883e30052354436d944117a5074e36a806d1a22095c0e994431a95074e0368d1104ae4e2c0e48b5100da344412b8ff91a8e329c5e994010ea21c3c7fd800f203e070c6a8853f0db60c1c69f82ef06420cbc69580490b0607ec0e946dba94e329a36ac5d7292107262eb81c929211b2e12b803d1ff507260368d1104ae3ab2088c04f02c2023a036c26504fa2f4a014c257203e47bc8f681e70052011401e94af291e52b4a21821104461b6c6a68cb71b5a528c6dd930b1a6e06ac04f83db0b06012403686d50e1e1b2c9498111064207246bb46db84d6329c6a38d4b1a8234ac2089401029e01243ac86db00d952be0f38257177e52345f28bdf167a510c10882230ac62f8c5e88bd90822160c024814f00da1b6c3b7859ea94352845ed8bd304d22f9293ec58324f952b65af826b16a13fb699c8fed030552aea558d1104f2350aa55c26704c63462a20c2570dee15642bb9440a953095c925818aa883095ca21802b00823fec0f38211288209ac6dd8dad294634dc2c180490b421e143c487530db20f9c056806aa88335346a58d471a56500420885832881529e1898d40a94b15ec12b922f201d528e6dd84111b595286a508d4d04ce365aa50c27f04d6350aa4fd49f17a609645e7549f84de0974688549d84b62f4aa4dc54b0bd9526691791eca92f102c04854959a3e188469454938f0e1c6aa48d48d291f523c13b826b1a79523e6a6825d1ac552365ea8be504be2f4aa45d0b50b654b4e04392d2a9130b045a952dd8f6a1bec34592dca90f19841b7919ea32b46540d35485a29a060aa41ca0709d15206996838b2269114605685df08a111be1fd849308dd14e62f9853888a710cc22952d386f205aa890c65d224143361bb92d3219a16e416e839b0cbe1a0c8f6919ca8ff0b041dd547d8cba1af49ad867aa8f7049c84054799fb2006c01080d8a8ef05dca3ac52125bd447688e81508d931b24298546fa8de1d12a39c4dd138951c61b083bca8df42a493b45cf8b9e11029abd0ff26ad)))) (q (q (ReplayFast.packedGroup 6 0x1b0412a87eb05aa0e6c96a829506ea40a23f5c54d25ca15042f6802125d209540098551004a0bc480782e10f5622bc98f836b06ea1fac1ba836b12fe23423f5c01b002602542a481e50fd6218c4438b79105525fe1738edb0b0d234632e851f145922be32e851f07460e8451645fb8bf6491417d830519891a6e9748fdb02ca0c7c009801b11721fcc3e587ab1156124445792c90bae1a2428692690ee6422c34d83870f46513c0c348af9fb6059445c88af0a160c7c3d588ab09224ba43f983dd0d7f454c35f8772916b0f741f08cf88557059415588b510261a84009801b289e51d2467c3a91f6122d6974816505561fcc7ed943911710aae15588cf116a201c0e08862916b469445a48cf916a0aac7ed943910f122d615592e90fcd0aae45a86a10a9215343038021063e006c46780df0be6233c2a6802104aa353c63f824301820aac40282d51ac9233e29086a1118f05dc96f48b5918e22d43e148c79fb61f3c97494390f8122d60e092e90f820c7c3e386591f7e518244ec0ef15a9222609b947890f7115c43d8e071c2921ee22b830d1c2921d61f088738302142241cc6c11a5d1fe668a879d861e35aa35fd08b0986192485f41659fb61afc0b2872fa5d21ff20b2c31f0e5e1e74344838b0a1a05940ba86fb8f521bec1dc84d126e21dc43b987390ff105960b2838b07ba20849aa852282cb49bc09683df258a0e2c00980250042006c37d816510721df43a6907090731434935852917ee205424492cf0f851bee286838b0d1205d441290890df61cec3fcd08b07060bec819479d8e5e1afc18f87d90a1a1fe4935879d0a511fe60ba877101ba064c06087e68e5f1afca3b87290e5e1a743f5472f8a1a1cba3cec7f509124712397c3dd09861924262811d20661e7439787ae8e5304dc93746bf8d7e0c7c3fc88390d123f6c394812f02ea214484e88788e531a2440e84ed0e524dc241cd03b10411fe62a886bf0a9a1a448db47ab89724712394c771215249dc40347238e4636fa35fd03b0d7e1ca49f9881c8e530f7428684ed26e21dcc84593552065116e1ee83e108b51afe3fc87ab0d7e197441c851f25ee04b41ee83e1023a1ca2432c2e71e1d1eae28f865d25ee04b441c87f9023a0f741f0908f0e5305dc26185090c921a14394888d09da0d8c396d10326e11ca61c5835d210e0b9c394872d0e721eac84f83828ff30f74262431f863e23449f98864863f1a1c18f88b507ba130c32483950ff21a6434b850f0bae4b2446347f9a5d21fe418f88b5103320643d7486d8cc24bda432c31f116a4ba43fc88cf10af13b49b8877d10331d349fb45fba48a2d9c17c83031c3d09861169414836f06dc130431f913a4214467831f11a24a8c40c85fb11121a7633088388bf70f748d28b730ff10c7e012855105e20e3c18f86c107aa42e444443d58cba1b041b583a127460f543098680863f4214467831f11120dac33088391032227495188d10d824e8c34086130bf50c7e44e82e707ba1a24012855106420bbc1c39085119e1434009854d004215041cd8b730986215c128900f0ff213143248359023a0c7c61f872d0bae1a7241cc52102864bda2fdc89d2546234428f817510ea15340108255031a006c06f86c7213a1fe497093f9258e4ab441c8889039a322c73682a31cbd17e627f84e881ef03dc29245378bf214dc2fd485da45e071a422c5e92625209e3a1871e818b16fc062475984524c72399c5c124f11cae08e86c9826246e2258c0e516790e7e98e867a863b30a45fa8259182d048684281208387070c4ae80631419070e030806512fd0486090839f0962070c18e8a5c8387070c36383488963070c0bb83a314e60e7c534818505ce0e3c8288d6c8387070c1cf8a5d074629cc18ec659287a51ec4bd41c3873e51ec1e086c703860c744bc905105ce35ea18ec50d0d8e13b48288d8d26e235ec3b982fb211642fa0e1c3c10d8e0e6c6c68cbd24e60be47f88d7a82834dc426789c4824329c4a22839f14ce1b1c1738121130a04dc1bb92c307b205ac6a5803b06ee299c36390cd0736284c5198ffb24910486538839f14ce0b9c1d18a850cb21a2c09094450a420d6478887330e6a05dc39587b70d5217bc0a083c106ea284c99b8185071e0474828831d1dae07a4737414194ce3c44399908b06b204c40a482e712361b1c1ec83870736280c27a81410b7216bc2db92ad012e284c0e1806119a10506341915d0c6104861d18141210a2a14538839f14ce46940908141210a26120a0c1210746050428684b112f6261c3f387e30d120b9c1c791090f6a1cec845837f0d3609042eb8fcf25d621144b344b1874612c40a08a7306b23f7c173887d10f60e7c91b9221078a3c64298d05126e6131a258c14122121eec83b86590d0e13b428691c90912469443388651f9e12c490a8a6d264629ba258c2db05aa21720a0c121073e25e42768a5d10c6218428681771fbe48848a38fcf0736298c51781411f9a4c420a0c86310c21494991848902822992090c13702424b0c9748a4c824321941cf8861036a04dc8f18377104e04843ac816b01fe3f62090c4b1024221dc43c946482430b8409b90690a6212241cf8121021e021c364849110ba2992364c39f10ba2982298c137261d12c624486c88243122409b9069216a0b54087810b010e033c090886d0a62) (q (ReplayFast.packedGroup 6 0x21c619b83390bf1135e26b87708d63138c358847e888b11146308f8508923e22437c51d08f21422222c4451f22111c6374445888a112c632486b8146035222bc86b1c2a115a436c017003a0352435cf0d10f503162e182af01891c46330865d075d031694d87110491012e02582b3013a0312433c66520810cfe19f93fa90c7145428693ac863b0c744318df304ba3772431c26f04c63a62403d49f23e51f9e1b782ec8f8b0b0498080bb26b11ca606b87c5095622bc43c83e107be008400d880710fa181435e84871a5e035443383a507461ca4431886b20be1f9a403c8af10f2035c3e284a510de13ac24484a310e248d43b890a9095614748848863116a21b440348b581ae0f841ef80210036063496c80d524d91f16457887911a24714437849d116a1f12468c88910fa22bc43c80d707be0f8424080b90a3a471443792690ee242a426b9109100e218c436c14310d922d64578879238a21bc24b92e510e122be06b84a989524182034c02b00d1114e28784528447142c111459b8746166a453c6691be9226e1379412885322d421443eb8ad20faa418c25f1061223e19682ec8bff10ec2ff488d843e3eda41ac3e110691d6601e8758815302a49ae4889a596035a440d2cd01ad217e16082bb029521469ff9016908317447e0483d89da479220ec00b083920de099933c906b4ef406b477789da44921f5c03907d51bb632f85ad0d011bae37586ed01ba1ddc91e483185460284594482b806a112407380b0823304647fa480f84e209dc5e747eb9c3609dc5fa41f783ee1fac7e1820b04122dea3f5c1f716ea398c1068e7683ef07dc3f581f303ea2e5a3f5c1f7170e07ec77341f783e207e40fb8b8e8f9b1fac3e6941103e207e46fe47eb8fd628040fe82051cd11fae6e58dc90416374a3e6c1e903de431a3cec5210a111ae60d9800d0042028c7ea45259b66112c6d544b5978e2f2c17d8bc488a7123c229446986061e7218fc28723dd074e0e98d39054a34aa0e9c2a90542353a0b2d20b05d635ba0a3c5f30a35035e7ed80d7028e229206bc0d703a61ae43e68469028e0c7c009801b114e1ca43f78165112e0e8c3608d2f263e166c908836b06ea431441888670f560b8444c809516f105960b287ab1131059639487ef09da123428585250efa1d343b88761096a49d42f780b902ca22041ae90f488d3035c3e6831f028e123423485f310cd1f6e23693d68f9b051c44d46b9828e1ae440747a38d0e47e235cc31f028e035c35c81d28d7f082c1028b688d731eac44d889909d64c8c3b8876124ea03044334611a4d24b643b841d3828e0c7c30881d30d7111a634384688d73456c40744698a1610cc23491270d521dc426785248d37157c42741d38d360c7c0a38611112e2fdc3ba90ff07ba2dcc34e87ef098a220427681d28d37051c0e088890fd622043f78757114d18460a387c8899b03042f984cd089d035e97281470f92004c00d869b11321ae444b92e90fde024403180d70a4205dc3f592de81af051c3e4831f0042006c06b8611101d1ae634d889907ba45ec27583dd16e61fbc286836300c644ca34dc4ad2389064e06081928c2302f45a3446b9c9e31bc1318ece85df050c0d142ab84ba2faa0d2c4b319dd05961d281a4828f0c7c009854d0042006c0b292e905560384177846b092a051c3f9850d22a61df4377861110d6095406c80bf0f46204c34d80f9056a1af435c9487074a02447f346b98fe61a6c44287f322a61dd487f84ed20e51a6e1ee83df00be018c9ec88aa8c231fcc18f849522a61df4377883500c221ac05f93b8828f0bbc93782ab01c24ba4009801b0d36024417786c1063e11ac24a865d0d72051c34086bf0f9a18445ae806300c220da3e6c2ef0cba1b040a393e28d7f0c7c24a85b90fea0384009801b01221f6c3089468828f0aac974801b05de00941b581470746038400d80210f991ae6012801b27461ae41d181468d370bbc32e851f25ee0aac07086be88d70bbc32e82ab01c24ba47ed8165063e004c00d88b90ffa1b0423583a30d3620ac0478375233d20ae1ee83df085616f441e8061174d1afe1ee801307be46cc2db8375022210aa34dcfdb05560384177816511720c7c974846b07461ff4009802100360244460806301b221e405f8b4a88d71b0432e851f08d617bc9d18a2c88d720743fe812f02ea02f40c786ff0eca28b423791cb11810df66c7837d1add0bbe18f8fdb25d20aac177854d0aa21a4423592e91fb61ff40b288b90d3607048d2888c8d374ba47ed87fd0d160c7c40e812f10a221e2235c3dd092a14348d386bf236e1f62177c80111aa12542a685510a1a1a448a9877101ba46dc410817519ed0aae34d82ab25d20bbc3e8851f0cba11ac1b58a2d0fd7008400d87ea88d71a6c15582ef0fa23f6c97487c1063e008400d846b0f861fae1d187cd81b25032235c7cf0cba1b0427690ad0f8a1f3486a80c107f6124423542ef8d360aac9748fdb0fd6200446a82ef10560e6ca158187104205bc84e482b8aa21534348854110be4b942f688cd0bbe217c2a6802104a2004c2a880250a820bc48078e0d196e2bdc43a81b685df004c2a68551004a00842a0835306d60dd4177888f108240a4173882b04a2217ca0c83cd25ca17b476d482b90024c641cd811d030e43ac0bb88208fd7004c2a680210a82) (ReplayFast.packedGroup 6 0xd743254e9989d240d4a1746e7a0ca32da061c6e7018539be0eb82369cd313dc1c1413586e2035c35e865d0a3e16dc33b912105d6005c09a918a9cc715bc1d38662820316040804e5986aa26322b7c3e10add395684693709c4743a45254a8386aa2a0a4adc35d2262256a70fc17f01a6009a237c0bf08dd1a3e1b291c68cc71a3c3314e17a80e292a541c38905ce2a0c1db4cf5871650c2541ca83070531461b8910a98031ab46cc4bdf81de355a437c3a50d1e417237cc2b51dc907c60f887cc8ae315c42bd867e834b069438993828c9b016406f4487890e035a325c4ed0772412c279938c82e716e4628417189a2133c5ef8744805b03743b89370801304bc34393f70c9619341b187450e8e1d2484d882501ba4b6484590ff099e195c0b8817327764f4c37c91250b7e011c016800882834c043b8814126e21eec268906b235116ee91785ba8f33030429c460380b21424437945687d746541f545118c064e72282c49724d104360678fd9026e033c3cc84ab1802042c7ec814309ce141430b86130a22234416f921d0219286650c836306aa257a50cca1906b2258a181ccf51c2e0c0c7874e1389da44ca600c799019e12ac2828c01021a0b7c30986171fb2139c0a181370a213006282801100321e6406784ab02160b7c30b8fd909ce050c09b8c0101291e6606784ab05c2042a282c0cf0956120c3cc8505280933be0b19036949f33bc78c8e1306223ce21b9c373149d386e6948d7b26e641446ffcdc5063632f2677ccef1c420c147ad4de9a48649026efc0490b06481a468c3e111a1338e74f8c3104ce3bc2584c25d04e63aea0f8c1f118422c246718eeb03d239e2671c1eb251507c67108e05041207c45b88b091bad337e6108e211c0a08245b84c2198422e640fe8b929843080c8cc4c19a63630649a98ef49833477412d8e0498270f7c1f0847f01ad09a66ef8c1304d2096c13a8de884d337fc1348dd89827377c8fa827b25f52d461738b50801b003498e48d187be304c06b48b5916a3064610825d11a1308660c8ebd04e6308260cc27504ee097c60c4cdd854e396266cc1971ad234ec66c81f5201236fa66cd3951ad1304e2558480822b4d1c1a78115227d203e609880f1a4609bc5f24c139a264e445ea487d90fa304a58fc03d163e47b43414cd784ba337467182fb19bd335666a8cd71d6a0c1c7534cd599aa336417c8eae99ab0c4c17d8cd49c330c4c62446f78dee14fc99c424f849e093429e901099933324a01900e999f52642614c3784b209bc6124c33986e3812609cc33182609f4a254c1397e209946094b67a84e2d9c6674e15961a09dc5804e0d9c1a385466f83031da9385618782f719b938366f98f15198130de7528263186d374e782827d186d33ee6038e0504ba37ba3f5c7eb1be533ae8b48ceb06220c4c6674ceb99f60c6c7104cc98a7a14fc8738250969733245a58cea99930bdc17c8cc89adb04642844c6f856a495c138826f18dd1de665882f91add0bfe17f87791c1a3c7400790428ef30bfc99c91df0a7e4cfc296430185fe0c0429690531c0d0c066e982ff85fe0c046b68e1506120c3468a93851af10c0617b82fb05ea0be46cd8d19270a32ba17fcd7d1ad61de417f8301195a4e146c54e159ad635b41858caa9c1b3c7498e8e069c1703447e54e079bea35f468c830f195d37d66fa8d17062a32b26fac3090616328a296c52d1bea0c5c1868d169beb362c1848d269ba7373478e8ff5001e4c726e6c041267214fc8144cfd9e76388c6e68311061e3d748298cfc9b9b3cec71182f71e35372e8f38d7a9a9f0bf46bd4d4b80fe05b20ffc1ff040608246fe41ff9dce07fc70c4d39817e14e269bc2ed26e6190c33e4d2b8ee248ea090c1210d4d30ce43e8dff1d42098c6194cf987761d143a58cf7a15241dc0a0486586aa2192677c2f705f63952668ccd119de3b7c17b8e0299df0c4417d8df099a33ba46f983051da933160ba87a9077132de1b0911898ff3f4487b4c518d8e464c16e8d370d0130fe26190ef098d30a61e78d68968f13bc3ad90ff22f21052075c0eb16ba31f40748d5e81d703ac07680f5168d03ae5a980eb18e9305e6af8b5d01de2f82600c37b21592f2e2b082071f492f1e2e182af0491031604f81ed04c603125e2c68721610cde19b84e88a4b14945f04ba7842e3d4a5c3c57705261bda38cc25f01d20a8c4188719059d1a3e346868f2192487a5bdc35705ce16860e685a096f34ccc4454b75823a05b4a13826116cf388417c8e1294df4e14542487994de2dda2b7c3df01ae220443c8605090d15b62b686510cf515b62b7856d09852d2e1878e0a9653003c0494a6f94de39f257bc6751e3d2b468628e80950b1c4c2624a838e721d12537c2071b9929a689b910894cb1a2c1dc909b23021d2a530c28b0f15297607982ce8beb170c51a85810e3e1d0c2fa4a4da53e1c7251ac2a5251d071e11581c6945b08745684a158ac207bc2c1859e941b040c14c4a038816025a500c2a9270d25fe93d859c8ed30864953449f87ce1da424f404b81ce012a468c25b18a122d645a88d1182609a461548d184fe09ac74d48b598663a841338ef290fb21f4137827704ba37a243ec87d18020964610487d84be09c45f746dfa70a130a05ac7830f0a1c3c36f9155000202d243dc3950a4521e600d802101a9))) (q (q (ReplayFast.packedGroup 6 0xf141e5465b8cb646520b5c37102d504d62d381348a53142c294417386ea05ca63fc1fb1bbd1b9e2708c7e8c070e5437345f589be180a2c3c2a50be90b5616a82db0b0d1ad62738e290d69374e5a3877499f7199c17293b120290cae195896698df095c619878b18de374c92b4c3799ee4f4a35dc3d10d7530ce6198c3719f5478e3c5880e99ef1e9467b87ac984b309413e8deea1571d1485580dd215213d427992da9cab143472a51e18a1a478270bc6bd24a6385a8f0d3cd243503de28580ad01ed0bbe1d282eea3bb354c1e88d3c805300a46e051d5845e1a0235bd2530d6d47365d48b4508962eba8e4c1ef16f9471e324907e81f7018c07d51c582760dc41a651c3858243028dcc3611aad46de093907486db04ec1b68166a367049c22651af82ee46bc00d9484a35f05dca428eef001600640268c8ea3430eb4705518d93460d6454a503f932244b44c54e2b9c5635e418d8d148e071c0c3de93c69c3f0eac705cd5b17ba03bc5ad4bdf96ae2f7c5ec476d82864bbc70f819c8ecf382c66e4763a1b2049c8c644d5a71204143b1876701721db438184d48a4f0d8c2934009801213d478e433984ae0e7219bc339066d36b6097903e87df0fbc6d650f996a635742088d60a1a747e487c90d2a33f4c043a2947ea3331a1c7794b9d93d627bc2f989d09047142c411440f881e2e72899c33b2265138e271856a9ed3123c24d8ac29ec306cc1d48fd4822f045c1754b9d9ed22e742088f60a32f00f481451958c9e19ea8bcc17707553b6e1ef83e11db53bbe00a91c29857451c938805309d214040c349fba2f22e2461580f11ddd1ac623f86b1080627ea827d4ab17b5000e0018a3495fb209c57e500184ae09425a4cb491ab10b2e07482ca9913013c7ee42ad99120ab27b6c03d26393dae024910a9ec701240354e2796b22f6c0788d929c130c447b64b9f8afa011481482d3201d245e800904e8387070c48b88dc881f103c7b184131735103e206840f173d33a619683a8998f2db470482f9198d2db617b830f19d12a062c185610b3a484c9414879950221e2525c5d314951adea0386b695032a040f781fb16d931362b08207256e2f2a540ce27173e07b473e4a7f9ed6389413e8c4c923329fc48c8495150146462c1859ca2f346448bc4cdd8a42520a647ca071fb1322666e8c8f0542322266ec2a319b9464607a80ef1899462e1b79174816f003c7fa40b38166000c05b51818cc20dea035c02b00d545e65a0916981e62d725a4d169168203945a4516981d203bc5de501b8d9a284250ac7171fdd280650082a92035078e2c781e2807315a401c83e727262852508c2a914210fde20583f6a07b038406a4b03960647ec9414b03806a40f23c6c78d1605458e29a9278a2bb039480c51558b820a848e68714a28f058c93141d185420742017c02f25422f2a89fc717146944de10082a10ac2160c50a87830f0a1c3c38381d100023e92899c33d09d1401615085830b3e1dbc38a42178b1e085c8025131806e03cc22391a1016d449e01b945107cd448612b93208ce3058c0c541e38ce2078a80ad3ab26ce243a72cc40b097920661b18e588013002440c90629e2f1c3c80a4933a8423dca2e9c5d31e2d0196471899b00ca258a48bc91700ce23f248ad121122a02ec0608932a24323cc4f580bf13a1447e324835326bd40fe0ba903e95a30a8415182a515a1446628793d29f5317547d4510b8ab649f2881c5d30d2143ae6a88d6704ba2fa2868c0291b2d43361378d1882ff365c0bf8d18a19307cc6eb4fd395a63a6229fc53f2935333e7e98ccea18f064c2f991aea173106427450b7a12e2ad2858d1e11af92f4e9a38bd303c12896512890300ce24c2512c06300c2289284fc7b70e6a0caa847c6c7204d36b62528dad228526ce2f9848f017e26ca846c2d725cd0f2e1e483cb1dc52b467ba8ad1193142262f58298a0070b04801508781ae033c468506984ba2f6a832d191053d41769b2891b05820af4482505585b24df280bc6bd202d06262f58188890b304c242504f8ab62c0a614c3cd1851027613e809c979700bc5e5504b80ae4ff244dc561113517fe25285fea08318042fe860501ae155a81bcb33286d1b5634486d4a02f304ca2f50118d7a4482415c1e72835027604e882a95fb0ac457e44b1a3aa515407484b09b5b138c3329162828f02fc2f982c128fe051c6d6874509b213dc9a6500381760842237c5f308dd3fee25990029fe31474335939a9fcf11d427445298be614a27e6d22f05313c6e2198f1a9f971604427448787be0f842434fc387da118a7e0cbd325551b9e37391089f7f0b440824fb7828a07541a64f5d9b4e346c1828d6e9eb70d8c3bb4d559aaa359c1828d129ea7035c2558c129e7719449f64f1d825e0d8c4124f1b8916434278cc4951a713c56302869e8a53123429492049dd30af44b2434b8cc23ba41a54f0f8cc20dbca2e410da0aa0432786c3631e0b426c1dc84dd099e447a779c5f3232e49da774c35106de33fa411c497209d14a641185289dbf139c88b821f0cf53b6e24080d689930f8c2644ed78c924c5275ec65f0cb621120bfc27d17b504de09b852102fe51340134ebba15244b44454147a16e051a756c5b707013a861b7919292f3237c4bc8e9f858233e20b5c661287504e674c834c80e704e4039816a8c97) (ReplayFast.packedGroup 6 0x285c0a581cd14b6291c0ba8095147e0b9c360897506b21a241c783830e7a1cfc39a906b064a49940ac8ee5054e28ca0e6c45712ea02540e68a3e812b115c50d408d811a243c42c885b012a07040bec39d1255025692f845712ea28fc1ac8131011a243c7ef885910b6025485a8027055a296c32c91090f6e1cd419482e5024605f2156c08d121e02547ec8a33261e296405c845712ea28fc1ac90ed0296291c1c486bd055a1d141db82d5073a2b4216acfd90f360e7475f42ad85ce0d6439887390ec23c44192837f09b20abc23884f91cd107368d28a46812b115c4ba8a3f06b21484046890f012a0b5416f814b1466065c1bd9337039a39e435e860314b50256046890f021a296442c885b0196066c7ef84570216041487284b9012a295c52a85b908de0e8c8498a331c2e291c0a5821d073a0e24156446f94b61a1c7798a3288af46cc88289cd14c60e720e5d1ed1725023622b814b148e0e24046897514d2206451f83b902620b9c3a287490e6243fc7888325095e133c0e58a5512b641cc36d811d00be065c2de8ccf098e08ec1ce937315ed023622b814b148e0e242378177011a1a9c8488a33147e217c9d2835505ce1d143988739064a0dfc157839d18023672534c46f21220232237c4570296291c4e68389148e115c0a5817521be28ca046ca5b148e023451f8457029604de345838927bd023652d8a69139a115c0a58a4714360e2433090751f7a047c092868b10b2216c09b8a3314b249dc3dc87bd0eca1d342378cb7011a295250dc4570296285c50d89cc94d3296c22b814b148e285c0c680e10cc20e2467d8e7e88af115c51f8a6912ea291c54091a514b52a063608457147e291c1738ccf1c35115e534885910b607044e684572346296a534ca6328f62732531c12714c51d060ba874094c70ddc523907502ce28fc08b82e721fa296c97086c116ea33c250fc355072a29a250dc9750382052c523836307161a241d8839d02ee424452d892912ea429c7824a1792ea40ec52349e1871636b222bc457071e291a22bc975025e115c0a58363104a0ee427a84fb0e8e3c14845811d098e1bc632490ae88af25d4523836b199e04bc333932d22ae0b9437884cf08ae2784262811d02aa0d94847819693c3333c26086c716cd115e1b584572382275e1e28dce937714341c58cc492bf13d42798382892b1434986444fa4ee3ee4227446d892a13b42369128929b018c9f5849d1ba524ae7ef922083f307e48c84929824e4822411c05d226507b65d681ed1d1d0ace1598dc70562320a159c2b3055e32123cbcb11166e081c56b466b8cd6151c99c834c8eaf15147f884408dfb1bf413d827917c91bf65e7827f1a451b568fa8cac85570aac6a9469b860a345a08ac13b1f820452136cbd517b609b45e7465f8622371231dc3cf18522d941068dbe8b4352ac92d904e868f34a46e0827d17d5045609d8115068d07c60f892a919bd14f64d780c11309105e6738b6d06160bd4661439b81764ae2088c1110736423220ac12f0df90d2620b869b08290b5e7d48254857f13b498a4203895a3f0a0fbc68303ee3db43e641a59c963d541018bac822350ac088837503490446842837506ee0dac088839b06a60afc4af82d7192a26da16bc2d71376286a16bc4ed192a285c4808a090c76287a15fc37505ae0e6c86442238a7a06fc540411183ce04440d2d31905ae0e6c0d28f410cbe3f8401d84b91856419433684c282231b1c842837706d6079c16b839b06a643240888349057e32544f189d7044627821a4c8f111de05661c782e716263c7a088d08502221b1c1bb835302b232543cb415986ee0dac1a990b126823c24030812f09da056484f86f114c643845364111a10a0ddc1b58353022216841a48945125a1b544914349a8720d222d0cfdd11bd0d26470892f0eae2472088c377210a0dac1a981110f2e47ac491891b0d1205d41c785a082231974363837706d60d240f388e11256247441189290b6e473c1cf8110857f079c4a5894d039a0afa882c127031543262f5938f08c126ee84b8a2092bf257c4dd8960a06f134488247978f2e29c27eec8d711c243f44744f09871e25ea752c1cb206d32561c790b0962741448ff82ea9377425c4a3400d8536095400692508dab196436a479783ce265c4f189bb12590afe15f87971cd9229645088a50cc51e5e3cb8b1516263a9478482b119292e4e7ee8b93284a43224ddc061057e02ec5a989bb18e93f765c98b7103d22df25c9cb93284a38124ddd25926910bce0ef81dd0a8e0bca088cd4f0e9e26ec0888fdd011d427e285909e8e5b04743964d2ba60234aa84fc49b1f553e9e099909f2211353e9549260997b367465e8d291f4e353a65ecd9d262e32f25afcb5916c61a4c5af510189da04bc8809216a40f414c7fa8b2902d1481668a82f91a2d47e63248e549653005c59443cb87963d0a8fac311194547ce6c682fb1af544de05f9136a3db19e43a751e7a4aa35ea191cd8d1af60c8c69d51e58a424cda32fcf410209129e32f84a6a33b2d946b480ef17d546568c985b905ba46742bd900f163e002c0f292d6a26f12542f987da821b12ac98784e5027a0432832d00b20c92a062f492d081ef126c07b4a0183de2a020f9c1f31401078e10f81e2a02b096489b4b6d86122db2525c6bd1495377e2ad928c8797)) (q (ReplayFast.packedGroup 6 0xb604681f1019a13b4016890b011a04bc276851306c60ef415a8a31012a29249e78a4509561af42dc9218819b07c4066877101ba04bc8d5819483e3031c04a8a492122270a066d0b30119031e06380cd03e2052c04684ed26e2417c3be83c10e9a433a0f8ca37019a2424063814b011a13b49b8838b0efa1d3416a40cd818e03344248847146e07c449589c083e340ec0a540cd818e052c1ae8131011a13b406681770e5a0612066c08d018e052c06680c7029602340b2c3952791033682f89c2818f033406392231381031e063809514922c4c66782e723b62d4433a8e1a819b025404680c728722922063c6c11b3a2c4c6678dca812b0334063864921b20594046850d234e02548b2896a819b031c32481f10d8e4702063c1f102ca02340fb80c706d20c92063c1f7054e07c40b280c7019a0d4c1bb837512d20ed40cb8737065503360668ccf02ca031c703812712d20ed432c868722c2259a153c08d070e148a066c1f1199e033446d90d9024e0da41bb8e07046b49cc9b989d683ef033404684ed03ee4c5448541f783ee0594046916509da4dc4732877083ef023427681f1199e05941b5868726e239543ba83871bea43fc296811d224a0c2417a90531a2907c60b2808d029642ac9fb814b03ee059404690ab019a236c0f882350c923c3c17f4235829621ec04641f782ca023486c81270c9242f483e816f23ad073685583b882fb508c6944165818e05944a48ccf024e4364327907513824f840a5837713860bb417387f91955059606380cd11da02342768165138e018c9f5877521fe41cc4e0817d023a05443478363032e423c0a5417d811a13b40be4165811a13b406381cd1392059487141cd818e023427680cd11da142c7d687730eea422c87f817d023a1a3c0cb81a11382409432490bf138506861ac883c82fb031c04684c702cb192498a89c2819b02340b284ed0342052c06683950d0e07da0b2c1a10296031c0b280e112920a9c0be89c08343031c0b28803100a03340d0894921b2518c1b9807f244a352c0cb86770c7506860638165019a270c04684ed1dae131a0b2c0cd011a059427691650a1a02540d08687011a0dac2638ccf0c9237d472a41a1811a059427693710efa1d340d04165819a1a84046850d234e25ac83a926702de23ea067c6491e1d033609380c7019a033c0b281cd100a200c9108145138246944e141cd824e03340678165023a02340e682ad2442013c11a9302855b0234972884d2566214a0e6c08d2872212a0d0d3f70295059606389490fbe1f7491081450789033e0638127019e0f244a440cf823a031c04680cf100606841564153a1fe1dd49b840cf823a02342869439109605940e640cd823a023406680cf05b60e1c1f584ed025e4f0c289815300be041415a83bb0d76052a1f5c0cf024e0f260468325a54625aa16dc0cf024e0b6c1928353079225a441b82e5199e476c33a864f19790f261a9808d06d6052c85590f4878b25a487e896a864b0b6c093808d199e14b4324850d19ee42fc4b542db819e047404684ed025e4c0c9e1815300be08d61a9836306ca052c0cb82db07b2333c9e0852c819f033c09380c7011a252440284ed064a48841e2913b0ee21dd485490ff0d0e02340638127129213b408e86a309ba19640aa89c1199e0d4c1b183650296065c16d8234878b14340464325818e049c4a480cd023a0234156c50d039b0234276913b0eea43fc0e6836306ca052c0cb82db020a1dec02f8ff6839b0234276913b0efa1d341c38e130772017c0a586f90209033605c81230256049c04680cf034205943ef8967019a25cc2668529092225c4214896e82cb05940d0c12b024602e4063808d100a26fc06689cb0be614a44e48429138e0fec248853909e61f6a0b2c08d09da02e401693ba819f049c08e80c7011a1f74401916527861ddc42383530cc24bba063c08d02ca3f7c34381cd09da4dc43b890a9055a031c98790b501ae16cc421927710a9031e156811d011a05940e684ed26e21dd487f8177025a050c0a9815500be031c0d0920d108e21241b1892b02960f0c08240c782863f7c06780c701ae16cc1ac8846855b02340e684ed0d0e05dc0c2838703ef395432484c6839b05dc0c1816524463f7c92f80e1031a049c09187df0fba009c06590b5028625a40be81cd029505960b2814b055a07dc04688db12ce25ac1c48e9e85ff25a409b896a82cb0ab4046947b0382236c4b4865912d646ec17387bb02ca41dc9f5923b12de25c41f693a9199e35c46bd8d15078a0f241f581e705fd0ab619281c1011a13b4156920d146d0ab619281c108ae0ab404684ed02921a2c8d28909145e11bc51d91af00c61b1c5b2446fa39e11bc3b890a924ee1a8c3528a3d0ca617bc1fe876688df4dc404644579092469442643c19216217c518432582960234276850d26e21dcc84586f1011a13b49b8877d0e9a14340a584c7023a0c94787819706c244547098061120d0c9604684ed26e21dc485491090efa1d34484839505ab51fc51742ad9096469442341cd9fbe0f040e642a796e604ec1ee81f7100604a447641f7873a24a20bec3b122121ed484581f70fbe1f744a4817d11b507de046850d0de243620f8c197275651c20e6c6c705c207343769194839b065c0ee81f1201207da04ad1b5011b3f6c04689cd08ae) (ReplayFast.packedGroup 6 0x5be01188b7072a0edc0b7874721162de426387fb0c9242bc27a8f1d089a206a0b7c18302de01c4450412180463f6c45b88d3072a04840d981af04a200b414c88a10bae096441d85eb119244643d2836f1d75096646988b70bae09642f588c884b30e5488c87af0e9a32dc43b4251836606bc40342359a0219d466641219fb604820fbc1af036a105c66341b786c64ccc3fd4121804622dc0d781b7005a04841b081b9058637ca0dbc023116e06bc0da81b716ce049c3fd8363036606c475b8e791dd607c61508876836f06cc0d781b102421f3430d8298832f06cc0d7933123e200b20cac29704d200b2090c1af0362048441d40238d8e008c088802d036606bc61941218b7208da011c121032a004c2a780230786004400f85430aa60f344288111005a0b7441481b910c2044401681b3035e21fc1218d10832b04841e681b1036a0c8a090c111005a06541cc8121022200b40d981af0d8e30620cac6c7022200b41cc8111005a06cc0d781b51c5a3c7c75f8c1905ee09641e383ca824306bc67e83d31ebd03ee32c89b281af1d2487f87452152037489c9167224902463a2874b01ba41dca35819480e7004c0d991bc804b004c039816d2176060a010d12d0f6a1cec088802d071a0b9c010837f02de090c0904021871a01c200dc111005a006c1e8834680370444407802c8027035c25480131102421c3d583dd0036230440a88c503e22dcc3fa401b802622041ee801b00422dcc40040218036004c01292e50041009600d80d700261cbc2758f530bde421c28e850f092e18442c687d90cb24b1c405402187ba2dcc3fb401b8026234405c8f530bde421c277801b0042207438193ba8043004c7a985ef210e07c497288170a1e44ec52887708037004c46880b91102421c46a882125ca4eec46680dd0a1e125c9d0401381ae004c00d92e9004206dc0fb8091004a03ec45788c11172018c0cb84a308b6304c394860f2911065e01288af119622bc07d81b7004a00840fb88c125d2004c00d8091268622e40318499032e18b4a448728832f304c5d586170e520b045c640fb804a035c25487ce804b06dc276802501f607c49b887c30ee242a4884869d0f8d03ee0128021036e13b407d8197241a1a74442419783ee008407d88ab036e018c28683dd102645ec88040fb832e0096010823503ee06dc06b83e107be23143e888bd00c61274934877d0dde00949a580b926f21ca2012c021046a1f440fb88c5093a49a43be86ef0ee6422c45e81b700c64ba4009801b0122035c1ee8ba91756128c4668729004a0b0422580fa846b14349748013003607dc04881b7004215442aa85490a821af444490410912121c05c8a4b046a454c3b8877d01ba1bbc9dd8251102622ac8488a530e5207940e94251a686205444c909120be221a11ac7cb0f92417ca1c87c71aee1f0a0fbc0d707ba3ab20f8c4ed278a4afc3dd86a50bde304c24384890172135c28a41b7a5d21f0401087f301ae12a43fe83e10e520b0428681b710021fbc0dd838b286a1fd20dbd2e900421fcc3e0819783e21ca20a5c77d06c60e5488d40258a1a0f7426186490d2a1a5c3448395112d008601080250d8207dc4444025a8ee008600d80250222008400992b5032e035c28e83dd0a9a15442b78691029621d4262414b822200b4009854d0a820b740e281b7029617b20cbc1110a9a00840cb8251022200b40098541201e21f20fbc0d70a3a05dc96f859b074611dc41c41978222035c28e854d07be00842a0801b0bda46c40cb88c701a907c61ca8e9e83c722d414d802c832f035c2518eda8297035c2518834818f350c8348d58811b0a740db802d805a031c0a5808d06ee065c09390d9199e08d20cbc0c702960da4046409585ce0ee43a2874b0e7241dc4af913a811b0254063814b011a25dc4b586c1032e25a484b82e7129243b408b8d7a832f1f743ef8095234625da046c08d012a13b40f181f106ca0d640cb908f1481078e016808d26e21dc406e83870cba1b040f1864923c23954425884d09f61a148d19201146e3ebc4e141e38d82197428f802d0d9e19ec8e083cd06ea078c66c41f1811a13b49b887730eea43fc845850d012a292485f8649098e04749818155139e04c40e08a40818f4254016c0c7005a2dcc49483dd03e223b4401813c83e307c40a5802d21b21924063808d072a07dc153890a83ef00b46678b7307ba4364093813d1b3a32bc68c81b50cea11a20f8c02d024e0da458981f0805b00b491181f6854f1434a36413da44a518a063c02d012a031c0bb813d214a25da09ec0c702ee4294046850d027a052c01682a70c920ab43b9908b206625aa156c08d24764fac5fb897112de4e7c4b942a7827a031c0bb852101c21974263812327a2050c1d284e903460d2c7e285f4827b031c0168095027a51ec4bb413d818e0704016941d21da0e8c09e940d0f3625ac175837c83e3333c8fe40c7818e07c401682a7129225a41da835523110a9e0f8812721b2333c9b991fc818f07c4063814b0d820a9c1bb8d371b3a363417a8d7a854f00b40fbc1f1129225ac84b896883e3031c0f883d5072a052a0f8d0cb018f0254016910512ed00b6063802d02960f5404a80c7005a052c0e089cf149250e4046402d805a33d404640cd8a5e4dc2016c08d09da07c40978513005a065c1b3912f0779))))) (q (q (q (ReplayFast.packedGroup 6 0x1be612b91948def095c70b46b784ae1ada378d05500591b9e7e6802c890f121c01646db84ae1bda127c257049d1b5612b8b1e8b97095c2e546cf941a00b20adc25702b51106220802c8d77095c82446b184ae41620c4c18900591a9e12b901e8d3b095c453466384ae501a32fd16d005918ee95e802c8c1f3d040164437886e00b2301ccf3005917ee12b924a8bdb095c3c545eb84ae466a2f4c2572561179612b923e8b67095c3cd45ab84ae47ba2d4c25722a1169612b8ff884a7095c129459b84ae3f5a149c29300590a3e147802c837b06f4016458d84ae403a148c29100590a36146802c85170a2c0164289851200b2143c28700590a06140802c850b0a140164283850600b2125c24b0059071612b81c485c7095c17145898bca00b216cc2d900590b4e169802c8adf17ac016455784ae17b214fc29f00590a6614c802c837f06fc01645558bd200b214ac2950059093612b824c85a30b44016455382864da22a8c37b1f7e0b4411482988a9f04ec094454d871a061a2a4c48f1366136469c454388d619fa13acbd504ea2f922a0c1a91fea0dda014c11100510bfe17f8ddb1bda0bec6ee452f8e1e28521eac01f07a9004e0099292827b004c09e4529802624aa289c013246513e6009876c87df004c1f744f380261ac226bc0131ec113360099238896b004c66e44a98026323a248c0131c45121e0098ebc82e7004c0b94479802627e2237c01310dd11ae00990f688d3004c373445b8026198a22bc01310cd110600988448853004c2c444178026281a1fac01328c50fae009947c87c3004c80843df8026511a1eec01326b50f6600985a887ab004c7e74129802604a21e9c01307e90f2e00985aa8793004c2d943c780263eca1e2c0132441032e00980ca8783004c7ea43bb80262e921dbc0130f410ed600989fe873b004c874438d8026169213ec0130aad009e009802684cb11ac9d98265184909ee53f827d04f609fc5fe41a5834a0e34102820717310e368918e20836f06dc726437d874e3d721b9c3731c1238921b9c309061a39121abca1906ae0d841b2898a861f40d41a641a986e60df418781a886fb362c18d8d1686ef0ddc234920486ef32ac65682f719450dce36a8cba869703cc56a432b9c0a3bac17b8ee0864b2cb458882f716490c8e6c6865f1a5104868758cd502420c8a155c2ab1ad10c761e88a4f267233aa183c3d1056a04440168beb1a52098c8ee42ad9bd2383418e82f705f20ab2090c313060e0482191ccd709690bfe17f8eb505ee3aba17fc311060a3a9a16dc3cf06f50b560098d4710890b0e088880700590a6e14d83c30222478c01642ad997e09745e0429b8d8e0a6c1ec429d853a05fa14dc111005a0a6c14ed2290b410a6e088817f005909f6720827918c505fe37e817e84e3237446f8ea911c109be088824e84b3342c17c8f3484a333845e1423b96362b6a0dbc1b704fa3c0c13781b683ef21cc70a8ad8836f31b41388c34836330ec62282f717f1048661c8ed4805300a401640cd8cba19841d4402380263f7ca45401f8046007c09080cd0fe213b40d884c70c9206da0d8c01f004607dc4088121019a1fc408e84ed26e21dc43ba90a921fe06c43648882836306c40da866104d2050c45d834d06a651cc0aa41f7803e008c06687f1024214340d781b103ee0474981910106a60d9402f88330b7208ea0fbc4c70c9213b40dbd315112503360668023003e4fc40908893260e14343a0911110210336093801f00460de44198353089a204499993f1035e06d44348fa711761af41d39360803f048400f80cd03ee06dc1c382510a1a4fd43ea40cd824e06da00fc1b703ee0e1c0908023073a060412c829b024e007c3f483630199007e290850d0aa6153c13481430d223f6428493f50a9e06cc0d7801f0ffe1f8c3308e9f09d21efc23c82d92112110214dc87f26660a7212cc1f7036e0e1c0908259024e0a7212cc3550642049c06641b784b204840fb8387035e06d415684cf036e1a1c43d829b213506de12c81b7089a207a156c50d070e06bc0d881b5227650cc3be82b50e9a0ee41a983610bf62d9c32486730a4608dc41f4259824214340fb8387055a0962066c3b9019a1d1426884cf09da1cc47da87e8855b06bc0da86bd098e447c5b34259836e113440641b7836a06bc09082590a1a07dc1c381b707721d1c3d484c7211613ec836429b8c920d4c2fd42359aa634a41318bea83ef07dc093812103ee094411a829d036606bc0da82ad05361ffc35e826928921fa2156c395035e06d427691d923c10a761ca81b726de1fb2128c11d035e06d412c81b72606049c3f64235901a049c12841f7835e06d411a81f685370e5467b850d27a633e42eb82b503290a5e74882af1f3d09664dd82a705f60c4468a425199ea1f520f8cd291af60c146e241b786c61fb4999835510fd048612881b50366048412c829710362284134888b05ce06c40db86bd1d6207c473a41b784a204840118259052e206c450826911161a241ca81b715060edc27a8747211640cc32490d927a10a5e450903b0ff6425c5bc42698cd206c40da83a502860d420fbc1af036a07da12cc023116e09469f9812083ef07dc673416f8c4a0232090cfdb11a6048415a8023116e06dc1ca8687076e1d1485490a116f21fec782811d02dd06de1aa81b71115) (q (ReplayFast.packedGroup 6 0x310c2538f268aaf3d242538c48846704747ed8a4f087216ec2b9835300be058c11982a9142625742868e1287cf0d3c30d829303d207f421c86771cf10d3e30d829305220cae3198677065502c614880b11db20c1417b8eff1dce0a4433a8f0081631cfc334828b05260a4400f8111069e2c5c7388c0f1cb60c1417b803501e6027c7468e7709823a1c2b48447094e02c40f3874f0dc2058c3aa837b07ce121c7f9840b228d0d3e39f8669051607a43a580f3094e0d3c15082cf0e4a1c8438487170aad0d3e7558305069d129e0798447094e069a3a5c1e90cd20a2c61e8c1f060a31a42608c5b23d21c142978c670c1631aa39fc73d0522187430d8efd1d16186c304861d0cd20a2c14981e91f2a3e4c76484c10a5e3e1438291e88e7b36fc3108db081571af42b7828b0522044439b85470c0202ac31a4737803e196c220472f9a3a1cb6206855f22611ca682e8a288df703bc05746f18d7a116a334c2930cd21bc41bb45718ae223aa378c67502f91ad600f83e10222435a334c2930cd11abe950889a8d3719d433446999bde336c18d8ed28cd70a4c12046699c564b0465d46339c0a3c2c1828ee08b7715cc2dd83051d62310c5ca80c51ce916ee7698c711d2a03145d945739e6e0c147d14571804a240a2abd1632505008e0a180228aa30ea46d44541875a2cca29ec1ff057a081c6f9452b9b161a6c6b545198c864ce2288cb2516220c1459d44f185ee3d3a26acf4d05ee3caa254c1790a81129e8fd80b2877f007c32082d4848f41442634245848a091c2e18c0283230eac0c843b1813e161a1c2c33506f50d3e76284c11d950ca61d58f831c720c1479142bd841a07fa120cdff1a51088668f8d73060a36da108cd5f17c2039463e41919ef238c41828f2082d73f6c49688e7124646944a241619fb626f40128a2882533f6c47b8025126901fe48e82431221009603f802502ea0e1c344850d0df504561e4933480ff0ec401281150cc201fc0ba801f1fb60e1c09489e1290226c435e89850ada409c4b283610422400c05c853d11ce14441ce87b282530ad408a807f1fb60af409486bd130a409c7744129804a3f6c03f868907620ce408a866102ea063400f8387136241ec333932d25ba0d4c1b082e505f61e9439d896520c64d8c34b83851f6e16e494e85bb09e226ac2eb8241071a04b41e3865f040606447dd8ffb276e26bc4d386ff09b2239c05c8493231d047e19683e0822b01fc01283291fb640ec4c6407f803e01fc08a811f02c204a208ac329022a3f6c03f8353004a05d41c389232006299a08fc115004a05d4194851907623f6c19c82d9023e1bc4344915915322a5c255850f15360fec21984d480ff4e5c08a8329003e3f6c0b5892300fe0fd20b5c115004a3f6c19492ff14cd045608a818d0762105c1d641159f7a0dc409d8661031a3f6c1a7811500a205ac74c8bd3164e21b41b08ae3136a24120b5c13b06e219841a78fbd02d60884803905320e90af681d8024812300f42b8858c804b007c1d88091094e0094253809127f20efc15e83871202154450443bf894e024419483bf082e24721dfc2bd01220efc286874721160e1c86c86490d3213ec3d444a7857a0244194801f070e129c546813b025224bc2a88a72877f0e1c1df44a7857a02441c393cb21b10f2e8cf8a70857b3f6c0488329236e2a2a0ddc50d186d024604881bb01220ca41c384a9131226640e6c1cd20fa0d843248f0f12c106ee7ed8387156a227c4518009132d02461d883390d7a0e1c1e59027094e12a44bd8961057a32dc28680912866030427589950376264a254c38709da04bc1b191d0894f3f6c4cb8a71144204bc1b18795057a24b416c8d6887971af40c683b1003e19742b68e6286530e1c25484a706aa04cc00f91d3104a0ee426784f50e8a1cc419482e50795135e86c88e08953425c2538321031a0ec47ed865d0d7a15b41d388a486b70d541c3835a804b43640938129004a2f2433a86b4894f4f847ed90b706aa04cc1c39067279226641aa8133070e10fe41284f5260e4f9221cce951bae0c1473a43cb87964f9220bc01f021b04ec094810c837706ec2818f1487ab1af43028d76823f0b64087411586e241d47de8809023e04521e5c64907c102ae32e86bd0ada007c820849108b6004c0bb85211fb6113409582e1015610f425384bc85c304ac1e484a900b212d20cdcd4d0cd61022055c143082e066c1d480ab2082140c34f40cd89ce03347d8410d8cd2147c09d93f906e21af462890ad240e04e2083c46b09d102a62dc8632805b157c2088c7e8027007c009817724ce0f547ef810d0a42060c01183c909ce050c0cd8107005a10e400f801302ee060c011819b1fbe0f2408683d524be499c2738143020e00b405585210a1212e408882d909ae0a2c08286ab0d5e498c1e58630805b12e400f83c90a0602a421f82e102220b6408292630a5600b414c822d21260ea2295c111268a0ea2170c7030672155c170887c820f007c00981770306008c0cd814309ce13947ef92670216041c17082df24c60dec2db852b0de9155e2b985568873142433180aa87ab05dc7ef801f0966060c1ea83c908724dd22a8c0bb012251fa016c5510059095e12b8cc88a7f095c29f42d585aa00b2006c00d00591c0e12b8cce8447088c01646fda3ee00b2088c1110059) (ReplayFast.packedGroup 6 0x433485550ade0a2c1498291015606040a1819d069a0dbc0118d290c42182c33a815e8047166400f874f0076008c99440ab80020a4c05580cb8d7a34a2055c29302220eb468d402f8526000469440038b32000c0888291052619a401781e70f9a1d3c0b1837a805f155400f8111005e032c055845a819700bc000829302220ea471c402f80020a2c14982910222188430586750d7a0ea401781b11bee03cc718402f875238dc0d88df715aa3782001c01f090e166400086690aaa15bc2c4828b05260a4408885430cf60f84310860b000608cc1bd81e7047200bc01d808b016243bc2d180010526007c08883a9019606442068e2e8007166400086690aaa15bc14582930522000c0f3815f805e02c42d1840b21e502c63b78727016237546f58e4318060a8452e40b1816237446e3834b17d902c63b787270f061c5c3878fef05522fbc52e8de4805f380c6ec8dc91c0215742c1852f1a69000e3348293052204441bd81630e9e000c0c08dba8007387c2b8400185260a4400f8111016216640008003005e069c0af874f047207441bd86b50ae20f8470f41d182be087c14980b10b320a440d38239005e0004145801f03a2121c33d83e1066a182c0e941d186e2000a0afc00303a207840af837103b9057e0f080030cd207440af81a7005e00040588291003e015c02e84b1069e0cf40ed85f90c8e11021a7c291003e04440ef8b1523ca0fac2bf83af0ae231341008b8a83c3000c1bc81d1834e000c00080b103c2041c0f3856106de07942bf8c4d0b3a1e14383928303a1041e2aa8589003e017402d81d90882451427f810683c3069c00080b10b3219a42aa856f003e121c0f0805d098619ec87786210859078600f85550222000c1c286f1034e00bc00080b105160a4494b81e10afe31345c0833517220c145c2433582223f6c2b785d7070e080439488fd141e257424d932709da218a0d3c02f000619a401d8163145a000c3348163007600bc058828b043e08040d38305069e0cd42c18a01188230542e190152062102c8b78bba866b39cc72b833518110d3e3058e750002182c1f392f2834f02c410f8669000215542b7828b034e182c1a78c7107cf2804058434f80020a4c21c41a7834e39746088e93066b027c1f3889a834f08042b08335034e4a0c62f8c2321de102c80a43358b064ada10fc001016215841458291043e0d3c1828ea3186a3c1c19a8e6a869f15847308edd184e3a5c19ac1ef0a5e0cae38292828467058c087421f80020a4c148860b0c6500be017800105260a446aa409b8a42154a017c02f0002026c97941d196860c1459f409b8cd200bc058820101c20a2c1498291003e0444310860b0c06042c02686bd00260f241d6809b183649fc62b4145843a33fa017c0b1040203840008561051600d4941870b0dc602bc04f8d3f060a3542001c0010162166400f84870cfd000605886690982051400086210c1619d40018561034e1c343b785a30b3a10342c084d4800735c417b8d808003051433484c1016215841488001043e1c343b7832a800300040a28669098202c42b0828b069e00bc2bf85930b3a1e0c3c287170e0e4a0c7d28c1d00063172017c34f0002051433484c1016215842cc858905160a4c14884a7066a07447c5860d04663b1c6308f85043a027c079802f1751129e7638c61013e4a0c1f3d04514690d3e0a280b10ac2069c386876f205e05140d3870d0ede000433484c1016215842cc858905260a442ce85a30afe1044206833503a20d3c3068233043a2eaa1a7cf3717620bdc10e8f58866b147c28e8607167107460f081df10460d3a000c66901620a4414584c1028a00042b0832a800315843c187850e1e1c1c0d392831f4a087c6068c1d0002160c0e8432b803e16742bf864f08810c9e7428a0118b102ae05583a6843f069c9418c2e828b19a4058859905260a4410081ef028a1f3433a8e6c828b08040f3814519fe353c19a8b1c828b079c2cc8ad305aa4a22058c66905260a4408880b1028a087c0f3832706562b4c16a81ff172e07f60fe8b8e85ab13042aa8589003e4aac2a38595020e0b549388621084d0cae1958cfe864f079c1f38327060a3c4c5918cfe864f079c1938b3519fd087e0588145043e129c18284f11f1a18847ce44f18162051410f84a7060a31a41488eff05163b2c0798ad51f32182c7ce44a7843e02c40a2828b05223cc461e8ed91d56159c01a809f1f4a1c1438b8a351e5e182c79943e785ee0c44798421f81620514334828b0522130410f84a705ee30f47928ed91d560f9c04f81a70c1a1c1489f8f2e894f3b9c7a38c471d66069c04f84a70e0a3d2c38b860d146a3d421f3cf29187a3c942538ed8869f007c02d8051047e40d474c863d0881087e0588145003e044410f832b069e017402d81d9088218f4274434f81620514148834f066a452c33a863509121cf21a7c0b1028a3682195c5210a3e4abc597421f869e0cac0f081dd0b2a0cec10f434f89c233fa195c05b00ba087e33a8b3709d1051614982910c360cac00f858f0882186c2aa85890522087c0f381df2556078422b805d028a0d3c33b8c20869f17e4323421f8c360a4c1a78a4f0a22087c67f434f8c36187433484c10cee08ce2ab84f11e5902c6334828b05261cfc05886090c360d3c1f38233098219dc2abc55705ee))) (q (q (ReplayFast.packedGroup 6 0x4860e281110a7e08cc2bb8b87294a17942c6800f06ea0bc40904233858607160888041038a0f3416e861f0bca0c7411985c90b8e1a04270850910e612a218ec1c502220b742f2853f079a0c720e2c111069615dc16e81c4870301046ce43038bca52948c942e9983e0c0c62742d597d22f3c1828bd681cb0394295420f841e1afa063c2e9018d010602083d107020b54088438180820f441a5434f8736275405f89f6869716840884341a416144c1e0404187a20d04020912102210d06088834107a252821a0c3d10222061c0bd824c838b01040e2433d9912023a020c04103150cd62cd85088653062c0c3803b07190c9e2bb8041038905be0b7821e8607096c61842ff84a6198c82b824c85e716842e5817e85d30ba4139949c85d334f41338bd485ab17b40bf42bd8c5618740ef42a58be611b214fc5bf0bb61dac2fb429599ee1e8a0f2cf150a061af4302901708fe138c0f242938bfe450c7f8866507de0f641c04291a23a0ef20b1c1f5221502460b180908517098c581422385a6088a144d02b043d02ae9288194806316b4055402d806200b2134c26908dd09b60b186d484bf0ce400042578c8a440a123c257050d091643e829884671ac4000421fa3e20a520dac1b50c8209f2108c25f22a907a60fa9004826b007c09a41e589e613320f0c0c10be6113a0efc4db053d07460e8829480130e5400441db94d602fc55141d3a3e20746311808c81af4fdc1b180d68397078c2fd91f0836325544c1894a80cb289403241ad809a01ca076c21101da2ed40798c7481db03b4a1641ab9f922ca424241a7834e09b413990cc834f09b46ac82791a25056e0ad8288833f2a5401289dc833b310c17c8bcc83232fac6e082771ad1058e11486ca812b0e2404a415f8302050c0ce85d50ba621ca0a2c4730b9d04fe129845e820f524c0fc4101889203cc05986e10dca1e1c368897e81cb04040728d2702030c4417b8d7881cb0bec68a40df9b262f8413c8d1e81632c1459082f7164d01ae5a583028067410c8ef946680472ba457782f715d9001e8f38d8c80073c8c68182f91e89000603580b10b1200040118641003e155400386f10d221104001856f05160a4c14893731fea005c00e813f0eae3fc46b680df15c62c645728add160a2cbc58e80a101ca00cc35740b18002414c01140ab86de39ba011c0030aaa162400f8543004600041b7824680d7001c0008fb10286045a011c01f090e00042aa856f00460bcc19786f5187d008e011860b0c42001c001828b05260a440358ec11dee3ddc7418e3318aa3df40f4834a80d7001c149829100d630b46fb8a011ccd01ae011860b0c42001c2aa856f05160a4c0358c3f0816168c3c280b10e0e226c60d9015181501ae0fa875080470a4c00080070006008c341832f005f38e41938f7e80470bb4321867a800f001c35e800100460cb4447864120a219aa011c001000e008c14983230d7a001a011c6bd077d001e00081110ade162400f83a9075a0cb41a0852102ee001c3208ff50c7e1424220801d0ead001e803800380020444001800719d2001c00f85a70882186c304861d00020a2c14982910222008c77c8f7b1f0231641a58ec28047079c017802306f500be0f386410046077c0e581630481008e197882a800f0a4c30d8001003e169c22086410645000e304801f07b900062aa8589003e000c01183b50002182430d858f073a1aca000c0230d420a4c1458001000e02ac01182930002001c3348555003e183423c84c1179e347c3978d208047000c01780230b26182430582930002001c30685890c0e1194334806b149e13047258c071c8e38f4079840d006e157c080402f85220a4c14580010006001c03581070cd215542c481e7005e0af40a292a905aa401a0a2cb6f04162daa017c1e7003e4a94956805b08ae3f4a011c06b000219a41458293005e2fbc17f8deb0982378c01b81450c42186c6f280231bcd0516149828b005e00046f7402f80020a4c0a28e53052600040a28c030cd2383c0358e1d05f6394426080070516188430d8e43005e39220a2c1ab00d6001c000866905260a942e18145180e2fd45f9861b05f62ffc602858109822fec1ed855f109e167417487830e2e09120a2c00700020a4c1a59494820f147c28e8ad915a62bfc7f18b0f06962c1c3108b1080d7000c0008293022201ac290851f255e2c12080c447093d01ae003800300020a2c149806b0cea19dc0a28cff03ce1cdc2c98def180e2dc4729809f01de49fa035c007000600042aa828b0526007c03586a10d7a116c23c888d015734446908bcf07623492035c00319fe01ac0018669052604447508edf03020ea40cf832880d7001c00180010cd215542b7828b0526188430d860b028a33fc0f3836f020e07942bf8595085a43bc0358e3f17fe379c1a58e4880d701ac0178de51c8622745ae406b980a300c5fd8bf317de157431c85c307b606b4427402f8e5a03cc6f192851c75001e00180010cd20a2c149829116022fc46ec8df103563814310861b0c1637ec6fe8e010b02170c01780ab1c06157431c814519fe2da40f3841301e2213c2ce80070f121b6403540ab85220a4c334800117e238143108dfb0c3637f43058e010cea00be66884c11bf200dc011c4470201000e001861b005d000e14980011a42000c00f8487238a) (ReplayFast.packedGroup 6 0x59e19c80010a4211340af829880f701ec8d986bd236e00941d590d90c9219d49b9816727c221944f24167804a3f6c1c389db0a46067a03dc01f00f63f6c15191b313da059c20b8a93212e2a920b3c2a31fb62b1c8d989ed02ce04ec54990fd1549059e86c81270cea059a151d1b30d7a0a8c2868387037246dc86c864905d6279c4f7849d25c649a2175c50d070e148c54a8741154d0a8e50286bd070e436432482a30a462b02151c50d070e06e491d877321164ebc90d8aa684af2e5c9448b6a84a313b404a4247870e41c211dc389210501ae1d5806a83ef0fd48109396836f19cc33c81b68167158c22585e10f2202ca0dbc1b7069603920dbc67304ae04441e780410c360bac1238253036e094499c864510e607dc188823a84a309443f5831305463302175c2570c360104a48811084af1af412b411782ce04ec08b42578c52095a15ccdcd0489095e12b861b0ce6131c82882451e1e373212bc2eb0ce619e42638257048e0ae42ea887284a30c6c12842eb8c520d443398679048e0d6c176801d85d6152c00e825486b714840af81a886a3186c1228673069716e438984c2863b3fac12a4303875a3d72161cfe905310ae61d68b05164e0c4459842b780561bea0d1c47d034501ee1e9807b26d633bc3b142ad88ea107c25e42a3978609dc66540c59d9a2eb47cd8e8f018a392a14dc3c706a109ee1bc86ec84f341043184153871e13b48f093710c921dd426390ff0e5501967ed893504f2010c276829b023a019448f81530d9101967ed893504f2010c276850d00ca09ec787406585460a6c08e827900863f6c49a890300ca0d9470942a3a2e60a6c095811d1fb624d413c804309da24dc0dc850d26e21dd487f86c9123e198449391a7262a0e3c47986490a42050c78784c3067a3a644819029083621e214dcfdb126a09e402184ed098e09ee3249315124d09e67ed8935126e06e449488f30a1a469c4934125824a41d2138c6bd1a5d096e316862304f5090e64080e717d508ce723827918c9072e7258dd703f62dc20e2d0d9038319ec8c086828373006c49b41959fb6006c4a2418f88221e143c487530db22cac0568f6282e72ee45de825b176d05ae11891d482c709843ac868082b30e541c78a9e8253010c097813111dd02ae09480aa826f1d9423841298ba217140ca40e9872a2452021c0e911d2010c47180211fb6239a021c043210a239a021c50d01d223a402186c70382237c07488e90036056447040e981d2424446e812911c6238407481770f7e237c1738137067200041ad88d90cba147c35e85b905a618c430083bb0cf504de47088df05ce04a447183950a621af478f412981d204441d186c10d6e0704916827081d303a408888e311ae009435e8d9d07162382074c8dd02520ae415b88e311b21b0c0744129825204dc471804111ba058c1e188e10d6e493a0b1c399026e0e04471413791ae00941cb90ca8253235c28f88dd11c205d4121839102520ce417f8e9a825323841c8868911ba090c36186f71d3a0e8446f80e916f62362033c0cd05c10086033802080ff32241c6407182760a4c97a402180421434021d3a711ad0086010804327c2237a021c01b125100862868395236e2384532852306c2192478788d8803704a41c385170036010c345802102ea01c4286943911be04dc3d287ad01ba42a483b89c50d4a137426784d30bde063c28a84fd0172119c244843109062482010c01b0042058c46f88ef0a42010c0948cf5123e044403f82ff0e061b1c0748def037223fa0b1c01b004246cc477402180860e1c8d2912d00e21ed427a908b0042235c09bc387260e486a010c04305ce0e1c89687b50e760dfc09b8243234a006c46e86a10042435a09bc01b0d42044486b81110086469409b88e28087010c00d891d02520e1c88487b521164ebc32484d68087006c48e86590252007c1c384ed0c96249c489835f1202125424481728037006c0218927236e23840948155870e50c2021c01b025214343458387008613b472a93710ef64fd4324877509ba131c78790ff023a240c1b2815480870e1c094868b0036058c8db88dd11c6050c7ec81770a42198419c80010a1a1a8427485f50086192431f903320fe3f443d687af099e41dc3a68515196e122446c82d30151010e46e88e302863f6400f83870986131c7878043024623642898cb728de23920b1c01b025214340b191a711e5058e094802519ea235c033d30710f5006e09481c102221a1c28683690e06019c47888e1242e4f542eb801a80cf04a41b583690a1a07040b191a70d8e472c84788f5012e23ac03383651731058e094850d0382469c46b412982523f6c0b188e7125a0ce48d289230e060dac0b5890506ca4e020b5c129211e0ce20b1cfdb0252049c19c9081125a23dc87e8369124504a67ed86a1070e24b4094892302d6196403884f5238e4362094c111025205dc0c18661022204a47ed81431fb202e448d85210d0e007c274812b02460b841fc8513014a250493b85f30a721ee4244876526ea11c4219893c82430e1c78640e982220dd48c982dd294a0f5c37686f923960a6c12281210bc6179c08885b906ea464c16e83030dda08fc20e81b51dde453480082ac81870a840248162808f0a8c41880e9008e030c38e4121824217b408841218222071409081cb0316)) (q (ReplayFast.packedGroup 6 0x356061801d050e045400981b71ace36f46a88be9013e0eb435086ad0b0e370a061c0a501aa030c6bf40d58062048400e805d037a0294009801f0e220e9c7db80a8818700c402e877881530e340c140a584be007409082290426045400981b702a60ce414380c2806304840db803120a2414c28c93dc806300c400e80e5063e2e1c08a8013036e1af433a83ad1b42356c5ee8d451a66368c6bf807b8ab6041c3994031803a03942bd807b02420454009801f042a02a407084b100ae036c06a851d014a21cc8d0839d03ae00c2054c01d0b560c7c5c3812103ce04540db80a91b42356c5ee8d451b46156c56a81011b4a18546cf40e582420074089821301c9044e00e8b8701ca00740908229022a004c0db8339050e0dbc061c3a71b42356c6a28d331b46030c5ad40e58242004c0db8095074e35bc6d382fb1afd02561b79006804714747f3401d8242008c1b78675003a004c828837c806307641d38af3022648aa011c01d0672000409081150026007c0db8237047e014404a90530532008c018815d206a0392018c23f046e014400f803101cb193c32883c9049609f204ac0e5200e414200ec139024204ac04a836f003a1f9a0a9c36f024104e619c8001022a0a62095c69b06ed0486009807b025619240908161027200944a382bf136d04860958121022a06dc537940a828f4e14262412b8672048408a807b036e04ac0a38001022a0a642ea81a903020394577945b1fd904ae00082870e26132c38982b90256051c6c38bd91a82360463b879e828f401c1ab412ba8b2359a090c07b022a004c0db86bd02420eb46d08d331ab607d40b08139004a251c67a89b6824301ec33782db070a0cec67f84df1c21045608a8339051a0a0c009807b036e185c31682d305b619d435e8303065a00040908da2822b0ce41698339051a0004009807b1fb60e1c08a862d0256051c1b08365134226444a886890a1a4ed40ba87a50e720e0c17282fb05ee33b471a8b0b161a06041d686ab21b6461a0a3c161027200941b18946827328744b19439137104ae19c828d0506004c0db86170d7a04861d68bdd1a8a368468d8d9f1b4a112404f8035122d04566bf80a980261af41d6409586ee06a402ec1190305004e02e807b015219d433786bd003e131c170801306f60d4c19c83a9012a000416986b9048a08a470540a980ba050c33780a9002605dc29084e90bea3f62066c1430a42007c263812b022a13a2054c0a90d7a05dc99d80cd267e060a066c05d0cde050c2fc86bd0cea033419c8001003e45fc2268fb105320cb416c862d27d240b409581150442048400d8943032a123449f412185aa03c45aa8b4f060a2d8a066c143019a174c7ec40cd8baa02de0bb879c81530dbc02e40958372010c0ca801b125e0944492405d836e01ec35e8147012a017419c80011fb6004c80380430c9e054c32786610a42050c2748177003e3f647f6830f0776033202ec6bd012a051c0db81210672401c327800102a6050c330852109d20174054820303361132054c339200e193c00081530286198429084e900ba004c0bb801f070e02dc04d83bb02aa04e416980a90912107c2d88bdf03710556803864f1fd902de0cd8409266a02dc18741538cc23cec290814309d200040bb801f1fe209f421d85092206045400786e705e20b4c09c4121812a050c7ed86bd0cc2148427481b7200e193c02e83390002004c0a38177003e06547ec85f50c7e15142e680cd01a20f2422640cd80ba503c20482f1040604e416980a9055a2f7a02ec01700ba4bb204ac6bd012a033454a8fdb158e01ec0a3812102a62a9a066c1b700f61af40a3809502420e1c0aa84ed26a2395432480cd0cfd055603d86bd028e02547ed812115264694552412193463f6c4d0898b0cb240fc4c8920d0f6e0b9c81b4095828e3f6c35e807b036e04840aa89b1131e266404a8171218505560db8fdb070e055454e8131264a2ad412387450e8e1cc439c908b1f6a08ec32984f5228104861c3819f0d0e048427681671ca904863438fdb070e4f84009801b15160ee484d81210e8e1d2432984dd023a422c87f867f095e13143248a9726c60fb454c419f9fb6067c9f0898c833f1a1c1c382930f4a42a4850819e85270e1c9d781678c921a1c1c3867f0ca6426a0a3cfdb0d7a01ec0db8387028e059c1b183551032263c0cfc01312f1059e8c68167131619647ed89a10d0e0e1c35187b521164ebc324867f09ce233a0b3c6871fb60e1c1ac8a9309da3954324867f0ca650f20a3c6bd00f60e1c3308167033e051c151829313464d44152429380f61af40b38661033e0ce40de814705460a1c0a18521003e4d44149897d002613a40dc83f9022a3c644cf42a589da47e478742938026059c330819f05263c3a05fc0bf05490a4e03d86bd02ce19840cf8147054613b429081430cc213a43248177070e3f642fa86851ca904560a1865f052610f4202811485470ce40de80010cc2050c2908fdb158e1a1c00984e91e1e06e41fc8a79028605dc7ec81830bea1304091917709f22afc5618f691a71051e19c8fdb06c6004c78780430c920a8c4d88997130a0b047ed8387028e43044d7850f0cbe26aa151c87b130e266428691c2833f0ce4143828d00023cec373902882cf0ce40b382d30cc2050c29081b71d320d342269053200d) (ReplayFast.packedGroup 6 0x6e0098bea801f00540098c330189001e00a801300f603f400d803500020a64003822f001e2bec027400f802a00d4000807b0532001c117804b01fa004c019866d15f60334007833c800f01ec00980070096190403d9339002649ca025c015006a000403d82990222006c025822f012d012e03d8013064500d6009807b002a08d200dc07b002a004c08a807b002a000414c8613002a000403d8299046203f400d804d006a00fc2128092806b0054000807b053218ac00d804d043603f400980351d9e37bc7688e5f1d8e16fc9ed81eb1d6e4fa433b8698806b004c000844508c6044400a801f1fb600d40258a75123200944e9843d07921312025c0010026027414b809f0b82012a04ecf8b055e3a22025c563006e1e4a01acf911f263e1474582af0f3d006e00a800100f60a6407e80130c5603fc3b4803500363b44764804b1cbd00d600a80131922321c64d8c9f1916027c2b284490f1a2f1a00dc015000201ec14c80fd0c56004c00d80e71b71006e04f8013003602747238f93006a2934826409d8b82112408b8e530aca4dec04e41178562413423388270a6d03fe000801500263b3c7cf8c9d1f220ac4826846701ce1c7c00d87430a6d03f607e8001002603fc6e040fd81fa01ec00a8013022b30cc30f826481fb045403d801301fa098c69440fd822a03fc03d80150026000414c86cf1c9e3e5c07e8f910ac2327408b8f9f25323a440f787810655045e57e904c822b03fc03d801500263b3c11a800081ff01ec00a80130bae091413282d8816b1b843aa877e80f703fc009943f007a02d4000807b0e2640a42ac8dc11b5e170480e40ff802a004c6a9407b802a004c6a9943f002601ec6b440b5a242026203dc12105420974000809f287e08a408a81e704c2004c7ed807b1f2e45742c18c9d0256092451a85351f3e02d42218117088a03fc23b84bd0816167c3c1876f0e1e1c9c08d412b8e361c5c36687210237073c1aa82cc816b02d4166811b0e4902d61aa80b503f1045e0008261287e004c22192810c6d01ee09082a104ba50fc1148115042a079c130801300f61ccc38d871f0e2e1b343688721059a0d540e78533022e49ea090c215002634ea08bc5c104d6110c224900b2502102c7c78e8b03d23bf203dc2610026085408b8efb1f0e01ec744411b8f0e07e208bc26b0b82158c80e4115802a004c7758eb704ba000414c8f57007a09847aa811520521c4c29d8f490f3e0a849558e78822b3d5c2ad85c103ce085473c858303d20844205844320164bc2089c0131c322f32058c229232d029e1898eea813700dc3bf8fff015d0076053831c802b00740c085d50026048c00a85191fea4ce433e864528522ccc284401581620a1c00981f1003a06042ea80b1050e007c009864f002a0edc33b9103064a142200ac64f0ca202c400082830222005200ec0b1050e000414181110026131c00e865102262d9c33b801581360052089c0b10222004c08c90e705ae4a5459940cd802609047fa817c816303341298339079a0f0c137824d0cc616a405380b10a110336530824f101d02660098190812f00cc00981c0809f00ec0198111011e025c02780990cba005204dc01f002609e202cc059002619742b6865b003e410400080130c6101660888014805f004c6c64015805e0ea401780130cc2462c3408015075900be009802f0cc21a048c58015013500be009805905a60a34017409b875a004c6d4405980260164290854080b30004009865b013618c402c80cd14de0912066c013204e1542062c0010489026e00080130c6218dc32d801f0cf6071426384e103023f442348691037e0fcc28482c30289019e26f811280b3440c42040158672005408a8283051a0b640008677028619840bb8521003e00cc00984e90c9e44d474c81130c5e019c062809b22fe008c02c840908160334694409b8a8a15fc04d8691189a070c2fa82b31ca504560008677028619840bb8521003e004c31884e9022716441dd40c5818a31aa066c20717961c343b785a280cf2d145be8b7114022eb200ac0130cc219ec0a18521003e130c26384e902be162c20d8339019a102400a8066820f46143d883bc81070a34191407980263702035c1ef1a7500ce035801300f204ec1b8912b21b200cc00f8fbd03ee2dcc212920680f343649b9806ba1b200cc537806a805f3a94017406b824e004c0be403380260de409380330d06445c0b4822d19d500ce093837902da004c035826d024e0de41b6803316cd01ae093837920f2004c088806b04c2058c895865d0756041a035c06b00f20de409380130c822d9a035c11106f2049c83c8013046205ac895865d26e601aa03cc001024e01e400f8083071a004c13d81130236009c14c824b0ca209f2089c12706f2045a083c379024e004c69b80038026000a080c1a309d10396129833481ab05cc64682671925030e1748b0919c50296026886a808301040888013018e004c08880410062069c0c3817b02b500c60188d971ac609cc5f24031806209fc13a40319ab209dc5ed40138d8e004a00ec64f098d004e19c80a50062030c0098cb11b4e0c4c6bf4013814a00741438115036e035407283131aae2f646c28d41013e004c35086ad0b0e3622072c031003a0a1c08a81b7196a32a45df8ca7013e004c35086ad0b0e32e2009c0130759)))) (q (q (q (ReplayFast.packedGroup 6 0x32c813865d003e0f7c33d82d901d21af4813865d0d020dc433d851f02860e946bb83d504d20bbc08086190af200a421740e98d7a00ac0748f150a0e1a3453781112672372a074c04101b603a464040cb8d7a00ac00f82450d7a19741ef868106f2051c06581ee828f1af432e801f07be1a0412283790cf62e7c0a34023808219740f2860504e20e9c714802312d907be0208395071e2872065c01f0d7a19741ef867b0d02091428f8379266e091c06582fd062a07bc6ba91df1969091e68782fd062a34b48ef8ca4848b010435e865d003e0f7c340837b05a608ee1cc802a806b0e6401a423180820dea111c041074d088628381128097197428f804b092101b6051806c80030004207421f80024d3a0b7c00102dd035600080d480630004018421b8002489210bc0010765030e00080c28423000412d420b80024972104c0012209080e000854c83f3000419441f780020bca06fc00101bd069e00081a683eb000415e41f1800219c20f5c0012951074e00081d283a300040e841e9800224ca0f1c00125f1077e000843683b3000414e413d800204f20ebc00106e5065e0008196839f000429441c580024dfa006c0010019070e00082228383000437e41b980022d7a0dbc00113f5068e0008c2a833f0004713419d80022d220cdc00121a10666000852c832b0004180419180020a220c5c00103c5062600094aa830f00040c44185800211820c1c0010c750606000860e82ff00040ef417b800243720b9c00123f905c600083c482db000473e416b8002312a0b4c0011ecd059e0008b9a82c7000475c416180023bb20afc0011b2105760008e7a82ab00047b2415380022e820a7c0011ee105160008f748273000479f412b80023662046c001011904860008d188237000465741178002363a08ac00115e1044e0008186822300040c240ff80023bc207ec0011e79039e0008d9a819b00045a040c780022f6a062c00116ed02d60008d58815f00045ac40ab800235f2053c001171102860008b7e813f000463c409d80023b8a04dc00118a502660008f6e812f00047b9408380023a0203dc0011e8501e60008ba280df000464c406b80023bd2020c041000204441cc8d9c80d33eb4056901280bb00046c9405b8002087a02cc00123b5013e00080c68097101c274805b0b2d011e000818a806b00048654033800234c2017c001015500ae0008d9c8053013492c80d8804b028c0cc82d6800b0aa481182cf000a406c392401b8002365a00ac0012445004e0008d94801f00040bf400780025282001c53d04ad000600a8001000e00040888003079a003a001c00102225294001801300520002009c00102220b742f24003803600040888015002602642fd802500063b4a012c01b0002044400980a1018a0974053400f81320dd42f24007860e003a000c01317d6000403d8013000e13046e24007802601ec6e280131b5e004c00a825f005e099401285630896001c893809f1aa5001e0098001002a00bc82980070056009420880331bde3ac476682f70cee3ada019c44b016a3ff2003c0130002005412f802f004a01ec0038b8315ae2ecc5b89053098215945ca91cd05ee0a2c5cc81e70cee2eb467f806a805f001c0098b6500260ce4146870106720094000807b002a004c6e28d530982027c04d8dae804b097c03c4001867200940008a8504560a3402c402580f6004c6e2805d02f9000619c8000800709747854001802649cc000802f00f60054009828d000600cc0ce806f013a013c012803505f23ac404f80970dba1c5c3998a351cea2e9c79b4035809e0a3400080150026336c10b8082804b0824000806f002a004c01a82f919b600946394035802a004c7588c97004b170401a8025059500ce03d802f000601741468001000e00540098d0d1da62ecc7858c711f42053c04f809704121b8436e86d70e2e01a43998a3519423a545d38fa280070a3400080150026000c6868ed31e163e747d082f91e7200cc74a833f1f05000e009800322ea4dca001c013033a000c0278047000201bc146809d0416005400980af05f2336c5738719009631ca057c04f008e0004037828d013a082c00a80131d622c9438c804b192d013e0038013009e2d32025c047051a0274105800100de156c077804a813b004c67282f91dc101be009825880970a3400a801300de0be466d804b19c901be146801500263ac4770804b8b82012c04e40478026011c684404b813e00ac05786e10dae0a3400080130886112c224804b00de18c2025c28d0002001c0098083047a1c4c025406f802629bc86281bd06860d14066814f009601bc205915e819b341468390b922bd01ee19c807a818b004c0508ce504ba044a050c01500263adc189831105f6336c6f786db1d6101ee00a80131aa6001c009807b16c9020e6728d0b018a334a03dc07b0c92004c05080830002004c6e08beb1ad234ec062c5c1012e403493c40a180f6004c050833f1b51028600991f280f7001c00a80130672000403d828d16ca354c6e08beb1ad2025c36e871710621ccc6408d3b209636a204ed37b012f027c15b407b8c92004c12081f120a20cb46d4404f800e004c5cc82f91729012e0098f4905f23c9a023c0131eaa0be479940358142011a019c55b0b82082c15085830e2a1dbc0fc4029802a004c0144007800e) (ReplayFast.packedGroup 6 0x402c01180c501ae00b405380cd02ce00d401b8004805b01240bd80ff005a05820bdc2a91e2e28420b2c1550c4218b4018415582aa043c0aa81b7004105560aa816482db025c03c81fb010505960cf802082bb039c0f4415585be0b6400085a50c46003a0a9c629005504ce12781c30be6096a03bc077032903b608580ed004101de09981f1008e00ec1188661034601dc19e8501022501de0cb807702e1053e2d9818b064e016a099c1050266011c2d9818082670644917805a825305fc7f2805a820b04142588020824f0384143817b051631ea08ac41102c1043602e815f081a004a06bc15302aa10440a740c5818a0574208816c800310bc000802280cb12e401140438822008a010c021002a01944778043123a435406e877121663f6c4914065821a035c021806506ba4fcc88681651259043606b804300ca0054478905f27e623da06bc06527c20194021835d002a00840a4812911f20e5414b864901ad010e021802100ca0054086850d072a045447788f1260e0d549af411580ca04341ca93070a1a008403282a720de2472086c0151fb623dc0108923026601941ca8355087d01f603e802280970a3c2314021a36e010c010866100ca00541ca8363022a00ac055836f0cea19e40099135098602bc3898121040e23ac48293f301ad0086032850d009600841ca93f5024e035a010c04b00ca005447c802119ea23c2025c51f00ca198400a801f021a010c10d90b30eea43fc1ca804b06c600ac055836f0cea19e419e84c7002602bc08e820d1eb623aa032c00d00c90a66073865e851327f4521418d87fa008a09dc0e70add049e021864900ca049c09d839505320d5483a892482773f6c0218065031a0e54010892d21fa248c1b886610276199c172828885333f6c0328945052e0ee4268937681af019486c804306c6131c08e8065221a035c4974297904a46fc1dc42938942008a020c04125290196020806483b701040ed428d80822e72145c04112290a26020929c850f010438842838082513a13ec04126a109ee02088b284f301044584277808228a213ac041116d09c602082e284df0104560426d80822af2135c04113d109a60208abe84cb0104456426380822b12130c04114ed097e020899e84b70104513425980822a8a12bc04113d5094e0208a9084a30104561424f808228aa126c0411339092e02089a0849301044d1424780822872122c041112908d602088908403010454341f780822a820f7c041132107ae0208aa483cb010444941e180820eb20e7c04114d507260208a748387010450541b9808229e20dac04114bd06ae020897c834f01044f64193808227620c3c04113bd060e02089d082fb01044a8417580820eaa0b9c041158d05660208aa682970104549406d80da120a049c093009a06aa0a3c1c900b504de30d8c6e81cf072408c80e6826b2ba408a831715f1039e0e4805901ce191409a811281cf0724073933900b104d628081f682331304088811902e5046e015815f018e186c31080130e5a0172073c13501ce048418d811a826b04d46938319194504d618b83151975047e01881eb034d04060dc862116b90226044802281d310bc01140cf83c213ec06081e10326431c27b86ff09b204da037d16b004700340118fdb00dd008e0678aad00460e2402080e9031a0eb408b40e9819e230c4fa80e9039e24ea074c0cf13ea008c06791b3135213b4556838b26e21df43a6947f14f9033e06782b500463f6c1ca806f19f2008a067c04100460e5435080cf022e45e408940cf80460e54067836f005619d426187130051033e0118fdb00de0654067887a819701041d4817a8097052c8594023802a01044f38fdb00de2a7c01192a31575008e02089e7153e05d406589311fb601bc454915b213a012c4cd91b70045032e02089e700823f6c03788a9153e05d484b909d151e153c4cd40bd817a46a42f9920280df2aac037800d159901be45f806f1272032c0e789f28197010455c80cb00de24e445f90fd0a9e2a5a037c04115720e24074806f13e503a68d980411572269c34580e913e605dc1c4852681d3010481d8ab8819740ec4d3406fa33e29ea035c3630155012e0258fdb1591012e5548041156e0e2c286804b13e246cc9fa89a480972aa428691a7001a2b2a01ec1770a4245c423d82ee806b059c22580cc805f00f40bf4029824202d40bf80c70c36182c009812b0ac2080444d9213205d003601486bd0cba00342dc867b003e00d40e1813480531af432e800d0b7200a400f86310ad6012c0b8400d808200a400f86bd0cba4fcc065835301d20dec080867b005e0034138869f1aee18c431a83850d1a29bc43881870ad611041ff8403023e012c25e904701c21d3c5e4811d028e01ac04b806f2032020a0a3c04102b20e544b189b90dd22872006c0410d7a197400f80cb01d20dec080867b005217f4006856b0082032c074837b0d7a197400f81010cf604d63279040823f060c326402f8d3a0aaa006c02f0d4e0032080c6bd0cee16bc08f842881d3032c35e865d003e03a41f5867b0c0a04d2074c0e90d3e141c93340e9824e17f430080e900521af432e802f0ad606d40be40e9819619dc35e865d245e0e7a065c01f21260f743048029005e217484940298d7a197400f83df0cf6032c81380290d4e1a7411a40298d7a)) (q (ReplayFast.packedGroup 6 0x61c092937080d700f404e800902aa3f6c033806b06de16e411f4083807a020c06b8066810700f4045809d02aa03ac035836f047a075400f817080d701ac07e88570401002600a89b7105e20b412380fd0106019c9f980091445020e07e8857048d00f67ed80670272023c04281f701fa3f6c03384ed26121dd487f849b0a1600f4123806100d6080433093ef0d1e0d94096812f023a020c0c384c50a420454274408f810a07dc07e8fdb00ce126c01e824700c22d7404281f71fb6019c24d80fd00d60804330803d02922bd46449021011d021604a80fd09da02449b8877d0dde00f412382c5021e018405f808501f2122407380d5029e087a06acae105fe035205fc0fd09da02449b8877d0dde00f412382c5021e01840a48165093a294c5c684a303b502460e780fd0cbe003412c80bf02b1021605c829303b500f6042803d0122003407e8fdb00ce197c09c817502b102460358a89022e07da042c03d00d21b14033800d010a07dc55883971d3e29b2042c0e700d216e41b78661028600d40a9914901d2139426f80db010a4bbc1c680e507320244081414381ce03f403486c500ce4fac3b9908b028605640ae8fc702eb096405f81ce82bb1b14033850d0bae0e649e9414380d2045e362814280d301ac0a68200807b00f407e809d00be045c0348094822f0b1c08b414d9fb6050e09c8066807b025401e813990ae03f204acfdb00cd00f62dc8139093203f403184ef046a09140f3814300ce48ec3b887730eea42a4845875b21fe0254324803d0bb2176c041800d02b209f49d782f5214613740a6851b097e3f2a04ac06b012a080201ec50f08861a5434b8685007a09f209cc06b040204e43628066827301ac100836f0cc219fc09c805f0c9203f4276923b0ee61dd484590ff001a05649d7914f214500f607e84ed00d60804851812f007a061a0a1c06b0d8a080209cc06b040219841b7867f03ca04e48298fb702e104e6035820106de0794262814705a608f40ea80a880d703f40358fdb00ce13b4006920d02b1049695f93d4822f0aec0e741078e261b7c26240fd841203f203dc10900f503f600680fd002a253a07ec99903de3f6c033806b13120e540e640cb804e0f1c99740b782ba418204ec399001d01ae1ca801500d501c6111811680d700341908175022d019e006806b03d62ad40338a21059201c450f8a8a80e3019c51081eb00e2265c1b3806b05922ad43438061020e0ef4267910680e32ad4343806700d601c4559809d016e043c3168a710a92077c557409d80e22acc55a868700d644ac084849307f634e45384071813a01c205bc06b00ce07ac51082c906e246e204ec43509460a6422e4071824a2284038407b828a06340a94067816e265c55a889f114607ac033800913c5019e0bb8521016e265c0f5836300d6079c55a889f11462284343839527c22a2c1b7866102863c3c274807b14e2192433980670582426c07e8139013a4bf42c286550be20b4c2ee884e816f02dc8d989e2816f01ac0f58ab5072a0f2a035c06b010f001c03b406b810e05540358a8b03d6003455a932521421ef43a680b727ee265a05bc3790195021e0358a8b03d60e64007805f010e022c4cb84ef016e003455a406b86de05b44cb81eb072a01aa0b6c36f010e460a06bc0d720c105ae0c6802281ef0b1c07b4169831a1202070c0e1292d059e0708e58811f038404740d981c203620b2c0e11405043e07082708043043c010410b82160082032c0650041022e0458020811302240104163896600820b0c4ab0041057625d802081030204010415585a2008203ac075004103260648020800f001c01040bd891e02f203fc50100fd008e216802282a7109c011414787e2008a0a2c4a5004504f621080228253108c01141158832008a084c5b70045022e0458022810b021401140db8802008a05bc35d221204c436940a5a2ae133c20a4093827a0082036c007004201b40cf862d005501b601580070c5a185c049806d03a1024e31681c50c2e011c01d82d3000e06bc049801500420d3c06d809e81270fa4049406d8442071405b802100da02941a7809e8207074c105400583ce00ac0558229042608ac00240ff839607b410391c881d716f401140d7804612dc0104087810e0082067c5f3019d03160628d64819b03ac0848020818b2d840778be681870ccc19840a796a6305c0788bd4813308cc04c40a19f2e2ebc2088f8881370e4c0074097820608941384043885e010a041d0ff168e45f40a8405b82520412027c217038e18c2024c72316c9000e001820f03fe07f45b7400785b2013c311800705b20b7c2f48048809f08ec16c404983b20b62016c1af245e080a007c02d0bda003a016c0c7005a0622007c00f005b039c01680490c4a187c000404981ce013c000802d0c3218b400d8049015e05b40ae8169012e026c0418145031e377a027c1530059012601687a7033600b407385eb0c4a000201bc42b004500b601885ed00b6012401b92bb006e008c2f6804f018600b40538411014100de02484b9006d013e30e8049809217b402740a1819a097405040a782d609740b1404f8c360aaa024c0010bda051a01bc0210062067435d804e806b12b4011402d814e045407f400582aa188400d86150c5a05fc0b28005004202bc05a80ef018d001607084b30972) (ReplayFast.packedGroup 6 0x846ae8d690caa195c2f8802707ca189c4278d60803700f40a284eb08ca006c4c387e50fc2184424a86550cae0a7c1ca81ba803713ac003803d058202ec00d80f7004235a2014c001001a001c4d6895326022602012c001000e003424d89ad12a605044c040218c5a18ac00382d300060594024401b800e02ec01e86eb0c5a46b402f8024802707040bf862101d9001e0108395000e047c03b85b9005602d406380130052005c0af811b0e5a006c01e80b30c2a16fc095402180120054010838f00e100860038197002a00d40c18047023a024c0d58fdb0002072400381b90a164c14880877100be1d84010810502c2019405c8f1b04c100d60008015006a09ac00680b704de09a428691a7001100d60068047000e065c00380350042001c01c80350cc2005401d807706de01d408580c903c2032a01cc035016e0054003803904a2095c022849700790116131805d04be4c143b8802725b2037409993bb011602e40664039806a02dc00a800700720424022848d007901162198015034e05cc06085f3278e1ee43b2847107f2008c04580768073122c1fd80390ec21dc428281a702e61a1c3cc4035816e0584032803502e64664128403580ca05842448015000e13ac28287710eea03743b090a90eb600e412b827b04f2098c34384950d4a136432b86550be201dc01a816d01724eec12f403580ca12240038077020a079c01a40399e3628e4060828c806b017c1a44033930a26bc06789b080030004025400f896a40f2000c035001e039c1cc810d023e013c1cc810f001e039c01a8001044a086401a84430242004c019803902bd00de1c980b4806b00dc022803700aa00dc007813b006a15bc8a4815b055501560078054806f003c30f8037011a175422f404b801e077a01bc00f009e089c087804a806b04dc2b7401981d6036c01b401180320044070400f801e000c2b78184801f047c312862d068e047c07380350c5618b43128097001e028413f8c6b168a1044630404f82c6013a005c00b03aa40a202ac18b027e0152025c0170095015602b8462809f001c02740458c3601149f3404f832e01dc010804f03f101160738056805b3224070401f800600f200ec38b0011000e104802d00aa000c00f801d028e04540a280590462198402d804501860cdc0f1829a80b714844da929115bd016600b8199002e0462016c017005a0b4c0bf4057802e05fa016c01d028a007409480550c4a188409e8017246205bc05180d900ae00b2001c01d027a04a400b805b003a04f408a8129002e016400b801d025204f4567800303ce0454022405b8e9e18b407f405983ce18b40d287970089015600e8064808b44cc99b402d847201da00ec01d0aea116410d83f6803b01ac00b808d0226007402c4017802e1624147802d0afa01141fb8713035e05c4089807d0a02021408240178e26016c0aa818b00aa06bc022857d005a005c1fb806700e6036c2da80650045019e389805500b60554082405b973e016a00bc017024602a202dc02500ab00b42be804507ee1c4c0d7807d02e1013e03a8020805b011438982d3005a005c027856f031606b4089910f004a058a027c71305a6197c01680450afa06bc0898105002a01fc03a80b1024d0106084814502d500c616981bf02fd0096044804100ee019c02d8081010e03140278aeb006206f40df81050316028c8ce8627047a35846ad8025028a03643378054804b2bac91383f709460094948404f804e01dc01881bd01de2f945e881f30552013c3138f6b17c5022602086212339021e02086152339021623580548103041402b802d00b5019e082807700ce2d4c0578b3d04e60702033c08116ca0104313818b16a602bc59e8273037a01042448067047a19d40804081808218845b24067820a028c05781970426015c5ef80d9207a0bd41a0903916a9010601e8067008203d40104069807a01a46b4808101e62faa041c499093a09a2040c06915f6011c11081c5032e0084085803b009a0e342844069800e00f400a8beb0486078c0788b65009a40f202ec0891f7900f66dc803d1a3e017418b83091b6e19d46c1404381b63224011403d807a352402e804304ce2f82021c069008608941478db300ba011c9c28082808701a4040804305a61c4a040c069044e2172021cdb116ba010c6d5406980d201dc02e82291b060c3418582f51b6e32cc8298d72807b2f8401e8c7d01da001c0718b5d01020a04112810e81032f8401e8c7d01da001c0718b5d01be0a146dc8db301be0b4c5f08d1f00ba18a430b8db11b6a16fc18b8db701021e3c486820505fa01440ee8d83065e35ca040c52500d71304023403d97c201740358d5f250e36cc13f828105a6347c0408db50b7e36e4314803d0f1e011c29284c101071a4c6db403d9b62347c051890d040e00f45ae40818c2e36e2035c2b5036601a4076804d03f101a660b802080cf2cf45a99169004101060538020807b416c12a402783ce01da004c00903ce00f40434009807a00240138081003e01d4101402783c6002404e806b037a007c0348067007a05540c5836f0cc2020c013801702f2032c02082d6804f007c034800906de19840138fb726564ce2041c03d001202740aa8067031601ac0de806906de198400f8111015200747db40678bae00247ed806701fa020c2778015029a))) (q (q (ReplayFast.packedGroup 5 0x6c5a3875f08a2007a007c0010042003c0138011002e130a008c0010022006c003800f00c63f6c00280830a1a075c70984c912990046007802700360524003816505a60094031850d002200a40fa823706a6384c08e82408053003c00d8149000e0594116800f00360524003816504521a0a008c00f004e000430a8007003605240b282d30c4200bc070804d1fb6059c029941f0a3a0044018846b0059009e0008fdb000e0014041801b029202740b2811f044a009c0144025803605240038051042a0874070803b0351008600d8007001e018c7ed8005010600ca007c00f0cba1af4084867a801f000400d84ed000e0014286913b001e00843b88109200e0dbc0159301004a0054135402b803613b400380050a1a44ec3ba90ff0386131c08e868e804b001c24d80248043006c2768007000a143489d877100424c0490680150325008600080050036001c0e481b521e20682007c00f000210c400d84ed000e0014286913b0ee61d74137849b28a6007c261400f801e00ac010816909f6006c27680050a1a44ec3b880dd01724db428e8685008201ec026803f05061422010c02b0a1a008401a402b801e1a1c01c400f801e14340a28035021200e4244801b09da0014286913b0ee242a401b920d04a6401c004836f237600ac12d4037803613b4003850d22761dcc3ae8036807300142868145006a006c276800722761dcc3ae8263006f114c00184c2801f000400d84ed000e0014286913b0ee242a4010826504de072401a930102d201bc13580d101a617bc3548653001d00860108006806b0004003800504de09b489b81c88057143400d80070ca6137433f83531f55007600080051fb6001c0dc826902e615241284005803a001400d8363005644f40554005800a001c01a82c7021e00da01ac01b06c6047400280071fb6002403b8389056a031c036829101e20a22009d3150011001601a800900360d8c1698389005600140094035800e0b1c00d83630726026c055822f016900ce0808b64805b00b4003402984220262013c62d012e18941a3401980fa036c00c80030045009626180e7003d003e003818d008201ec01f800e80370054104801a8043126c01e401b80023f6c003800d0036092c0be8249049a34ac0d5401b800200340038fdb003626c44ab89ab0042123c24c89af021201ec4c280bb22262f141a9898d00d6401a010c001000e3f6c4d589b10d0e434c003803d00063f6c4d88033130a051416087c5004235a402f862721f1006e003801b252206c41ca809e8037001c012803d028a49a43b890a909d60034014801b0fa61f5c4ac894b052a0b0424a93c70006) (ReplayFast.packedGroup 3 0x400780031fb60014006817304d2006c003813106b2196407d910916ae09443db8675008243fc39a807909de483c0ab400b8b720b4c0018651000a3f6c13a836f047e08f40058170801f00147ed82750036001c0318061021209dc00c8170800700147ed800f04ea006c00380170022017c031806104ee130c075809d0006008c06d8170802f003c002801b1fb60d641b2814b1e1e09da008c4c30002131c08e80051fb6003c134850f0036001c1f1801102a21bcc3ae908b002e177c1cc80ad21f6115200bc0051fb6003c13a8003002e066409a817100d204243378042802300047ed8007000a020c1f1800f04d2)) (q (ReplayFast.packedGroup 2 0x600680051fb605cc0008fdb002e00141288269000e00440074017800200147ed8251000e09a400d81a7001a04bc0b980bd0371003e00781b88023426400480051fb60e940b9868b0039003e07d814a801702740078003000a006c7ed81b90022052c005810704ee0d945ab86750cee2b5c67f80fe8023) (ReplayFast.packedGroup 1 0x400d84ed000619240094001802a0004005805f000a006c7ed81a704423c5400480a502e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25379 : (runProg 6 (evenMask 217) (s25379,get4 s25379 0) p25379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u106 Z2271 106) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s25379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1002,Z5318,Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z6942 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2818 120),Z7431,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z179,(R Z4472 u93 93),Z179,Z179⟩,⟨Z1122,(R Z5561 u87 87),Z1122,Z1122⟩,⟨Z2044,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2044,Z2044⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7538 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z389,(R Z4788 u93 93),Z389,Z389⟩,⟨(R u26 Z1314 26),Z6304,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u109 Z2321 109),(R Z7264 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,(R Z7681 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z703 78),(R Z4971 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1488 u31 31),(R Z6810 u31 31),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u49 Z2576 49),(R (R Z7355 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3773,(R (R Z7816 u31 31) u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4252,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5368 u93 93),Z1025,Z1025⟩,⟨Z1875,(R Z6967 u70 70),Z1875,Z1875⟩,⟨(R u120 Z2880 120),(R Z7452 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4534 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1149,(R Z5709 u93 93),Z1149,Z1149⟩,⟨Z2076,(R Z7172 u64 64),Z2076,Z2076⟩,⟨Z3211,Z7574,Z3211,Z3211⟩⟩,⟨⟨(R u106 Z489 106),Z4842,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1360,(R Z6504 u31 31),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7302 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3545,(R Z7706 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R Z774 u80 80),Z5016,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1605,Z6853,Z1605,Z1605⟩,⟨(R Z2652 u60 60),(R (R (R Z7372 u16 16) u31 31) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3866,(R Z7851 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4312,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5453,Z1042,Z1042⟩,⟨Z1939,(R Z6989 u70 70),Z1939,Z1939⟩,⟨(R u113 Z2928 113),Z7475,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z320,Z4604,Z320,Z320⟩,⟨Z1209,Z5767,Z1209,Z1209⟩,⟨(R u106 Z2201 106),Z7190,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u124 Z3297 124),(R Z7607 u31 31),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4884,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1398,(R Z6722 u70 70),Z1398,Z1398⟩,⟨(R u113 Z2509 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,Z7739,Z3596,Z3596⟩⟩,⟨⟨(R Z930 u90 90),Z5210,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1652,(R Z6902 u70 70),Z1652,Z1652⟩,⟨(R u49 Z2688 49),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3976⟩⟩,⟨⟨⟨Z158,(R Z4374 u87 87),Z158,Z158⟩,⟨Z1100,(R Z5523 u87 87),Z1100,Z1100⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z7021 u64 64) u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7501,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z353,(R Z4740 u93 93),Z353,Z353⟩,⟨(R u120 Z1247 120),Z6124,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u107 Z2236 107),Z7234,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3375,(R Z7642 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4941 u93 93),Z599,Z599⟩,⟨(R u26 Z1424 26),(R (R Z6776 u16 16) u80 80),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u49 Z2526 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,Z7776,Z3680,Z3680⟩⟩,⟨⟨(R Z985 u87 87),(R Z5260 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2757 u56 56),(R Z7415 u31 31),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4065 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1006,(R (R Z5329 u87 87) u93 93),Z1006,Z1006⟩,⟨Z1833,(R Z6948 u70 70),Z1833,Z1833⟩,⟨(R u120 Z2867 120),Z7435,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z185,Z4488,Z185,Z185⟩,⟨Z1128,(R Z5655 u93 93),Z1128,Z1128⟩,⟨Z2049,Z7086,Z2049,Z2049⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7551 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z402 u70 70),Z4801,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u26 Z1318 26),Z6332,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(R Z7286 u64 64),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,⟨Z3491,(R Z7686 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z4991 u93 93),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u26 Z1520 26),Z6820,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2602 113),(R (R Z7359 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3799,(R Z7829 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨Z1029,Z5377,Z1029,Z1029⟩,⟨(R Z1885 u108 108),(R Z6972 u70 70),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u120 Z2884 120),Z7457,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4554,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z5718 u93 93),Z1155,Z1155⟩,⟨(R u120 Z2083 120),(R (R Z7176 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3237 u31 31),(R Z7580 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4850 u93 93),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1383 u31 31),Z6552,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3563,Z7718,Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5028,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6868 u64 64),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u120 Z2660 120),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4324,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,(R Z5463 u93 93),Z1065,Z1065⟩,⟨Z1959,(R (R Z7000 u64 64) u70 70),Z1959,Z1959⟩,⟨Z2946,Z7480,Z2946,Z2946⟩⟩,⟨⟨Z330,Z4630,Z330,Z330⟩,⟨Z1218,Z5797,Z1218,Z1218⟩,⟨(R (R u106 (R Z2205 u105 105) 106) u108 108),(R Z7194 u31 31),(R (R u106 (R Z2205 u105 105) 106) u108 108),(R (R u106 (R Z2205 u105 105) 106) u108 108)⟩,⟨(R u124 Z3309 124),(R Z7622 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z565,Z4922,Z565,Z565⟩,⟨Z1408,Z6739,Z1408,Z1408⟩,⟨(R u113 Z2513 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,(R Z7753 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R Z934 u90 90),Z5214,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1658,(R Z6913 u70 70),Z1658,Z1658⟩,⟨(R u113 Z2713 113),Z7399,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4008 u93 93)⟩⟩,⟨⟨⟨Z162,(R Z4382 u87 87),Z162,Z162⟩,⟨Z1104,(R Z5531 u87 87),Z1104,Z1104⟩,⟨Z2017,(R Z7029 u70 70),Z2017,Z2017⟩,⟨(R u107 Z3044 107),Z7507,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z359,Z4750,Z359,Z359⟩,⟨(R u26 Z1261 26),(R (R Z6236 u16 16) u80 80),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u108 108),Z7239,(R (R u107 (R Z2241 u105 105) 107) u108 108),(R (R u107 (R Z2241 u105 105) 107) u108 108)⟩,⟨Z3390,Z7650,Z3390,Z3390⟩⟩,⟨⟨(R Z615 u108 108),Z4954,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1445,Z6781,Z1445,Z1445⟩,⟨(R u49 Z2532 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3690,Z7782,Z3690,Z3690⟩⟩,⟨⟨Z990,Z5269,Z990,Z990⟩,⟨(R Z1755 u42 42),(R (R (R Z6930 u16 16) u70 70) u80 80),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u120 Z2773 120),Z7419,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R Z5333 u87 87),Z1016,Z1016⟩,⟨Z1853,(R Z6957 u70 70),Z1853,Z1853⟩,⟨(R u120 Z2872 120),Z7442,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z189,(R Z4513 u93 93),Z189,Z189⟩,⟨Z1136,Z5665,Z1136,Z1136⟩,⟨Z2054,(R Z7106 u64 64),Z2054,Z2054⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7563 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4814 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1322 26),(R Z6348 u64 64),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2382,(R (R Z7294 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3500,Z7691,Z3500,Z3500⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5002 u93 93),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u62 Z1528 62),Z6827,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2613 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3816,(R Z7839 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4272 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R (R Z5420 u87 87) u93 93),Z1034,Z1034⟩,⟨Z1890,(R Z6977 u70 70),Z1890,Z1890⟩,⟨(R u120 Z2888 120),(R Z7462 u31 31),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z270,Z4561,Z270,Z270⟩,⟨Z1164,(R Z5731 u93 93),Z1164,Z1164⟩,⟨Z2090,(R (R (R Z7180 u16 16) u31 31) u80 80),Z2090,Z2090⟩,⟨Z3255,(R Z7587 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u43 Z522 43),Z4859,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1389,(R Z6624 u31 31),Z1389,Z1389⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7311 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3572,Z7725,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5050,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z6882 u64 64),Z1625,Z1625⟩,⟨(R u120 Z2666 120),(R (R Z7383 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4332,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),Z5468,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1966,(R Z7005 u70 70),Z1966,Z1966⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7486,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z341,Z4672,Z341,Z341⟩,⟨Z1239,Z5984,Z1239,Z1239⟩,⟨(R u43 Z2214 43),Z7206,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3328,(R Z7631 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z586 u16 16),Z4927,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,(R (R Z6766 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7760,Z3632,Z3632⟩⟩,⟨⟨Z959,(R Z5225 u87 87),Z959,Z959⟩,⟨Z1666,(R (R (R Z6918 u16 16) u70 70) u80 80),Z1666,Z1666⟩,⟨(R u113 Z2720 113),Z7405,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4048⟩⟩,⟨⟨⟨Z167,(R Z4392 u87 87),Z167,Z167⟩,⟨Z1108,(R (R Z5537 u87 87) u93 93),Z1108,Z1108⟩,⟨Z2022,(R (R Z7036 u64 64) u70 70),Z2022,Z2022⟩,⟨(R u124 Z3087 124),Z7517,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z366,(R Z4773 u93 93),Z366,Z366⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z6260 u16 16) u80 80),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u45 Z2299 45),(R Z7247 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,Z7655,Z3432,Z3432⟩⟩,⟨⟨(R u45 Z631 45),Z4958,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1449 124),(R Z6792 u64 64),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2552 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3758,Z7788,Z3758,Z3758⟩⟩,⟨⟨Z994,Z5278,Z994,Z994⟩,⟨(R u106 Z1772 106),(R Z6934 u70 70),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2802,Z7423,Z2802,Z2802⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,Z5353,Z1021,Z1021⟩,⟨Z1864,(R Z6962 u70 70),Z1864,Z1864⟩,⟨(R u120 Z2876 120),Z7448,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z193,(R Z4520 u93 93),Z193,Z193⟩,⟨(R Z1144 u70 70),Z5682,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2062,(R Z7144 u64 64),Z2062,Z2062⟩,⟨(R (R u62 Z3181 62) u64 64),Z7568,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4818 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1326 26),(R Z6420 u31 31),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7298 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3519,(R Z7696 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z764,(R Z5011 u93 93),Z764,Z764⟩,⟨(R u62 (R u26 Z1537 26) 62),(R Z6847 u64 64),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨Z2628,(R (R Z7367 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3830,Z7846,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z5444,Z1038,Z1038⟩,⟨(R u109 Z1925 109),(R Z6982 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2902 49),(R (R Z7467 u31 31) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨Z1203,Z5756,Z1203,Z1203⟩,⟨(R u120 Z2094 120),(R (R Z7185 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3262,Z7598,Z3262,Z3262⟩⟩,⟨⟨(R u107 Z547 107),Z4871,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1393,(R Z6708 u64 64),Z1393,Z1393⟩,⟨(R u49 Z2505 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R Z7732 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u26 Z894 26),Z5198,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z6889 u70 70),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4350,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,Z5489,Z1096,Z1096⟩,⟨Z1981,(R (R (R Z7015 u31 31) u64 64) u70 70),Z1981,Z1981⟩,⟨(R u43 Z3018 43),Z7492,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z349 u87 87),Z4735,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u120 Z1243 120),(R Z6044 u70 70),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2222 43),Z7225,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3357,Z7638,Z3357,Z3357⟩⟩,⟨⟨(R Z590 u16 16),Z4936,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1416 26),(R (R Z6770 u16 16) u80 80),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2522,(R (R Z7334 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3641,(R Z7767 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z972,Z5248,Z972,Z972⟩,⟨(R Z1677 u80 80),(R (R (R Z6922 u16 16) u70 70) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u62 Z2742 62),Z7411,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4056⟩⟩,⟨⟨⟨Z175,(R Z4404 u87 87),Z175,Z175⟩,⟨Z1112,(R Z5546 u87 87),Z1112,Z1112⟩,⟨Z2035,(R (R Z7059 u16 16) u80 80),Z2035,Z2035⟩,⟨(R u124 Z3096 124),(R Z7530 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4783,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1310 26),(R (R Z6288 u16 16) u80 80),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 Z2310 45),Z7255,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3460,(R (R Z7666 u31 31) u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4967 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u124 Z1459 124),(R Z6798 u31 31),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2556 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3762,(R Z7806 u31 31),Z3762,Z3762⟩⟩,⟨⟨Z998,(R Z5313 u87 87),Z998,Z998⟩,⟨Z1784,(R (R Z6938 u31 31) u70 70),Z1784,Z1784⟩,⟨(R Z2811 u56 56),Z7427,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4194,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z5320,Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R Z6943 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2819 120),Z7432,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z181,Z4474,Z181,Z181⟩,⟨Z1123,(R Z5567 u87 87),Z1123,Z1123⟩,⟨Z2046,Z7068,Z2046,Z2046⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7541 u31 31),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z398,Z4789,Z398,Z398⟩,⟨(R u26 Z1315 26),Z6312,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2325 109),(R (R Z7271 u31 31) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,Z7683,Z3467,Z3467⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R Z4972 u87 87),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R Z1489 u31 31),(R Z6817 u64 64),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u49 Z2579 49),(R (R Z7356 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3793,(R (R Z7817 u31 31) u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,(R Z5372 u93 93),Z1026,Z1026⟩,⟨Z1876,(R Z6969 u70 70),Z1876,Z1876⟩,⟨(R u120 Z2881 120),(R Z7453 u31 31),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4535 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,(R Z5710 u93 93),Z1151,Z1151⟩,⟨(R u120 Z2078 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7576,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4844,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1362,Z6516,Z1362,Z1362⟩,⟨(R Z2456 u64 64),(R (R Z7303 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3546,(R (R Z7711 u31 31) u64 64),Z3546,Z3546⟩⟩,⟨⟨(R Z775 u80 80),Z5020,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1608,(R Z6855 u64 64),Z1608,Z1608⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7373 u16 16) u31 31) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3868,(R Z7852 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4314 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5454 u93 93),Z1044,Z1044⟩,⟨Z1943,(R (R Z6991 u64 64) u70 70),Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z7476,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z321,Z4618,Z321,Z321⟩,⟨Z1212,Z5769,Z1212,Z1212⟩,⟨(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),Z7191,(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2202 u105 105) 106) u108 108) u110 110)⟩,⟨(R u120 Z3299 120),(R (R Z7611 u31 31) u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4888,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1403,(R Z6729 u70 70),Z1403,Z1403⟩,⟨(R u113 Z2510 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7740 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z931 u90 90),(R Z5211 u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1653,(R Z6905 u70 70),Z1653,Z1653⟩,⟨(R u49 Z2694 49),(R (R Z7395 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3984⟩⟩,⟨⟨⟨Z159,(R Z4376 u87 87),Z159,Z159⟩,⟨Z1101,(R Z5524 u87 87),Z1101,Z1101⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7023 u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u107 Z3037 107),Z7502,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z354,Z4741,Z354,Z354⟩,⟨(R Z1248 u87 87),(R Z6140 u31 31),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2238 107),Z7236,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩,⟨⟨Z605,Z4942,Z605,Z605⟩,⟨(R u26 Z1425 26),(R (R Z6777 u16 16) u80 80),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u49 Z2528 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3682,Z7777,Z3682,Z3682⟩⟩,⟨⟨Z986,(R Z5263 u93 93),Z986,Z986⟩,⟨Z1731,(R (R (R Z6927 u16 16) u70 70) u80 80),Z1731,Z1731⟩,⟨(R u120 Z2763 120),Z7416,(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4066 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1007,(R Z5330 u87 87),Z1007,Z1007⟩,⟨Z1837,(R (R Z6951 u31 31) u70 70),Z1837,Z1837⟩,⟨(R u120 Z2868 120),(R Z7436 u31 31),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z186,Z4494,Z186,Z186⟩,⟨Z1130,(R Z5658 u93 93),Z1130,Z1130⟩,⟨Z2050,(R Z7094 u64 64),Z2050,Z2050⟩,⟨(R u45 Z3121 45),(R Z7556 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4802 u93 93),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u26 Z1319 26),Z6333,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2331 45),(R Z7289 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R Z7687 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),Z4992,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u62 Z1523 62),(R Z6821 u31 31),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2603 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3800,(R Z7831 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4268,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,Z5381,Z1030,Z1030⟩,⟨(R Z1887 u108 108),(R Z6973 u70 70),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u120 Z2885 120),Z7459,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z244 u70 70),Z4556,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1158,(R Z5720 u93 93),Z1158,Z1158⟩,⟨(R u120 Z2085 120),(R (R Z7177 u16 16) u80 80),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3241,Z7583,Z3241,Z3241⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4851 u93 93),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R Z1385 u31 31),Z6556,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7307 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3564,Z7720,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5031,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u93 93),(R Z6873 u64 64),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u120 Z2661 120),(R (R Z7377 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4326 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1078,Z5464,Z1078,Z1078⟩,⟨Z1962,(R Z7002 u70 70),Z1962,Z1962⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7482 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z331,Z4632,Z331,Z331⟩,⟨Z1222,Z5801,Z1222,Z1222⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),Z7198,(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨Z3317,Z7625,Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4923 u87 87),Z567,Z567⟩,⟨Z1409,(R Z6740 u31 31),Z1409,Z1409⟩,⟨(R u113 Z2515 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,Z7754,Z3618,Z3618⟩⟩,⟨⟨Z936,Z5215,Z936,Z936⟩,⟨Z1660,(R Z6915 u70 70),Z1660,Z1660⟩,⟨(R u113 Z2714 113),Z7401,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4012⟩⟩,⟨⟨⟨Z164,(R Z4384 u87 87),Z164,Z164⟩,⟨Z1105,(R (R Z5532 u87 87) u93 93),Z1105,Z1105⟩,⟨Z2018,(R (R Z7030 u64 64) u70 70),Z2018,Z2018⟩,⟨(R u107 Z3045 107),Z7510,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z360,Z4768,Z360,Z360⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z6248 u16 16) u80 80),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),(R Z7240 u31 31),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3392,(R Z7651 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4955 u93 93),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z6783,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2549 113),(R (R Z7343 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7783,Z3733,Z3733⟩⟩,⟨⟨Z991,Z5270,Z991,Z991⟩,⟨(R Z1756 u42 42),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u120 Z2776 120),Z7420,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,(R Z5335 u87 87),Z1017,Z1017⟩,⟨Z1856,(R Z6959 u70 70),Z1856,Z1856⟩,⟨(R u120 Z2873 120),(R Z7443 u64 64),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z190,(R Z4514 u93 93),Z190,Z190⟩,⟨Z1139,Z5667,Z1139,Z1139⟩,⟨Z2056,Z7109,Z2056,Z2056⟩,⟨(R u62 Z3176 62),Z7564,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4815 u87 87) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1323 26),Z6356,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7295 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3501,Z7692,Z3501,Z3501⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5003 u93 93),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u26 Z1530 26),(R Z6828 u64 64),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2614 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3817,(R Z7841 u64 64),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4274,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z5426 u87 87),Z1035,Z1035⟩,⟨(R u45 Z1892 45),(R Z6978 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2889 120),(R Z7463 u31 31),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z271 u14 14),Z4563,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1167,(R Z5733 u93 93),Z1167,Z1167⟩,⟨(R u120 Z2091 120),(R (R Z7182 u16 16) u80 80),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3258,Z7592,Z3258,Z3258⟩⟩,⟨⟨(R u43 Z531 43),Z4861,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1390,(R (R Z6628 u31 31) u64 64),Z1390,Z1390⟩,⟨(R u49 Z2490 49),(R (R (R Z7312 u16 16) u31 31) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R Z7726 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5193,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1636,(R Z6883 u64 64),Z1636,Z1636⟩,⟨(R u120 Z2667 120),(R (R Z7384 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4340,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1093 u93 93),Z5472,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1967,(R (R Z7008 u64 64) u70 70),Z1967,Z1967⟩,⟨Z2999,(R Z7487 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z344,Z4706,Z344,Z344⟩,⟨(R u120 Z1240 120),Z5992,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2217 43),(R Z7214 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3339,(R Z7632 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z587 u16 16),Z4929,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,(R (R Z6767 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u113 Z2519 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7761,Z3633,Z3633⟩⟩,⟨⟨Z960,(R Z5227 u87 87),Z960,Z960⟩,⟨Z1669,(R (R (R Z6919 u16 16) u70 70) u80 80),Z1669,Z1669⟩,⟨(R u113 Z2725 113),Z7406,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4053⟩⟩,⟨⟨⟨Z172,(R Z4394 u87 87),Z172,Z172⟩,⟨Z1109,(R (R Z5541 u87 87) u93 93),Z1109,Z1109⟩,⟨Z2025,(R Z7052 u64 64),Z2025,Z2025⟩,⟨(R u124 Z3089 124),Z7519,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z369,Z4774,Z369,Z369⟩,⟨(R Z1306 u93 93),(R (R (R Z6264 u16 16) u31 31) u80 80),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2300 45),Z7248,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,Z7656,Z3433,Z3433⟩⟩,⟨⟨(R u45 Z633 45),Z4959,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1456,Z6794,Z1456,Z1456⟩,⟨(R u113 Z2553 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,(R Z7790 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z995,Z5280,Z995,Z995⟩,⟨(R u106 Z1774 106),(R Z6935 u70 70),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2807,Z7424,Z2807,Z2807⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,Z5358,Z1022,Z1022⟩,⟨Z1866,(R (R Z6963 u31 31) u70 70),Z1866,Z1866⟩,⟨(R u120 Z2877 120),Z7449,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z194,(R Z4524 u93 93),Z194,Z194⟩,⟨(R Z1145 u70 70),Z5688,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2064,(R Z7162 u64 64),Z2064,Z2064⟩,⟨(R (R u62 Z3182 62) u64 64),Z7569,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z455 u105 105),(R Z4821 u87 87),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u26 Z1327 26),Z6456,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3521,(R Z7697 u31 31),Z3521,Z3521⟩⟩,⟨⟨Z767,Z5012,Z767,Z767⟩,⟨(R u78 Z1559 78),Z6849,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7368 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3837,(R Z7847 u64 64),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4294,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,Z5445,Z1039,Z1039⟩,⟨(R u109 Z1930 109),(R (R Z6984 u31 31) u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2916,Z7471,Z2916,Z2916⟩⟩,⟨⟨Z308,Z4586,Z308,Z308⟩,⟨Z1204,Z5760,Z1204,Z1204⟩,⟨(R u120 Z2095 120),(R (R Z7186 u16 16) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3263,Z7600,Z3263,Z3263⟩⟩,⟨⟨(R u107 Z548 107),Z4875,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1394,(R Z6712 u64 64),Z1394,Z1394⟩,⟨(R u113 Z2506 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z7733 u31 31),Z3591,Z3591⟩⟩,⟨⟨Z906,Z5201,Z906,Z906⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z6890 u70 70),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u120 Z2673 120),(R (R Z7388 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4352,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1097,Z5502,Z1097,Z1097⟩,⟨(R Z1990 u110 110),(R Z7017 u70 70),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7496,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4736,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1244,(R Z6064 u70 70),Z1244,Z1244⟩,⟨(R u43 Z2223 43),(R Z7226 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩,⟨⟨(R Z591 u16 16),Z4937,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1418,(R (R (R Z6771 u16 16) u31 31) u80 80),Z1418,Z1418⟩,⟨(R u49 Z2523 49),(R (R (R Z7335 u16 16) u31 31) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3654,(R Z7768 u64 64),Z3654,Z3654⟩⟩,⟨⟨Z982,Z5253,Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u62 Z2751 62),Z7412,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z4060⟩⟩,⟨⟨⟨Z176,(R Z4418 u87 87),Z176,Z176⟩,⟨Z1113,(R Z5554 u87 87),Z1113,Z1113⟩,⟨Z2038,(R (R (R Z7060 u16 16) u31 31) u80 80),Z2038,Z2038⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7532,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4784,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1311 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u45 Z2311 45),(R Z7256 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3462,(R Z7672 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4968 u87 87) u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1460 u90 90),Z6801,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u113 Z2557 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3763,(R (R Z7807 u31 31) u64 64),Z3763,Z3763⟩⟩,⟨⟨Z999,Z5315,Z999,Z999⟩,⟨(R u43 Z1789 43),(R Z6939 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2812 u56 56),Z7428,(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4196,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,Z5322,Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z6944 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2821 120),(R Z7433 u64 64),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z183,Z4476,Z183,Z183⟩,⟨Z1125,(R Z5580 u87 87),Z1125,Z1125⟩,⟨Z2047,Z7069,Z2047,Z2047⟩,⟨Z3105,(R (R Z7545 u31 31) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4794,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u26 Z1316 26),(R Z6320 u31 31),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2326 109),(R Z7277 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R Z7684 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4974 u87 87),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R Z1490 u31 31),Z6818,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u49 Z2586 49),(R (R Z7357 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3794,(R Z7822 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z5373,Z1027,Z1027⟩,⟨Z1879,(R (R Z6970 u64 64) u70 70),Z1879,Z1879⟩,⟨(R u120 Z2882 120),Z7455,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4536 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1152,(R Z5712 u93 93),Z1152,Z1152⟩,⟨(R u120 Z2081 120),(R (R Z7174 u16 16) u80 80),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7577 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4848,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1381 u31 31),(R Z6532 u64 64),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R Z2457 u16 16),(R (R Z7304 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3547,Z7713,Z3547,Z3547⟩⟩,⟨⟨Z776,Z5022,Z776,Z776⟩,⟨Z1617,(R Z6860 u31 31),Z1617,Z1617⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7374 u16 16) u31 31) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4316 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1063,(R Z5457 u93 93),Z1063,Z1063⟩,⟨Z1955,(R (R Z6993 u31 31) u70 70),Z1955,Z1955⟩,⟨(R u113 Z2937 113),Z7477,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z323,Z4620,Z323,Z323⟩,⟨Z1213,Z5773,Z1213,Z1213⟩,⟨(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),Z7192,(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2203 u105 105) 106) u108 108) u110 110)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7613,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u107 Z558 107),Z4897,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,(R (R Z6730 u64 64) u70 70),Z1404,Z1404⟩,⟨(R u113 Z2511 113),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R (R Z7747 u31 31) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z932,Z5212,Z932,Z932⟩,⟨Z1655,(R Z6906 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2708 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z160,(R (R Z4378 u87 87) u93 93),Z160,Z160⟩,⟨Z1102,(R Z5525 u87 87),Z1102,Z1102⟩,⟨Z1996,(R (R Z7026 u64 64) u70 70),Z1996,Z1996⟩,⟨(R u107 Z3041 107),Z7503,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z356,Z4744,Z356,Z356⟩,⟨Z1254,(R Z6204 u31 31),Z1254,Z1254⟩,⟨(R u107 Z2239 107),(R Z7237 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3380,(R Z7644 u31 31),Z3380,Z3380⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4947,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u26 Z1427 26),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u49 Z2529 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3684,Z7779,Z3684,Z3684⟩⟩,⟨⟨(R Z988 u87 87),(R Z5267 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1743,(R (R (R Z6928 u16 16) u70 70) u80 80),Z1743,Z1743⟩,⟨(R u120 Z2764 120),Z7417,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4067 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4210 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1008,(R Z5331 u87 87),Z1008,Z1008⟩,⟨Z1849,(R Z6952 u70 70),Z1849,Z1849⟩,⟨(R u120 Z2869 120),Z7440,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z187,Z4496,Z187,Z187⟩,⟨Z1132,(R Z5662 u93 93),Z1132,Z1132⟩,⟨Z2051,Z7095,Z2051,Z2051⟩,⟨(R u109 Z3143 109),Z7559,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z404 u80 80),Z4803,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1320 26),Z6336,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7292 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3496,Z7688,Z3496,Z3496⟩⟩,⟨⟨Z724,Z4997,Z724,Z724⟩,⟨(R u26 Z1524 26),Z6823,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2604 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,Z7835,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4269 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z5382,Z1031,Z1031⟩,⟨(R Z1888 u108 108),(R (R Z6974 u31 31) u70 70),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u120 Z2886 120),(R Z7460 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z263,Z4558,Z263,Z263⟩,⟨Z1160,(R Z5724 u93 93),Z1160,Z1160⟩,⟨(R u120 Z2087 120),(R (R Z7178 u16 16) u80 80),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3246,Z7584,Z3246,Z3246⟩⟩,⟨⟨Z512,(R Z4854 u93 93),Z512,Z512⟩,⟨Z1387,(R Z6568 u64 64),Z1387,Z1387⟩,⟨(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R Z7309 u16 16) u80 80),(R (R (R Z2483 u80 80) u108 108) u110 110),(R (R (R Z2483 u80 80) u108 108) u110 110)⟩,⟨Z3566,(R Z7722 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5035,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6877 u64 64),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u124 Z2663 124),(R (R Z7379 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4328 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5465,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1964,(R Z7003 u70 70),Z1964,Z1964⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7484,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z333,Z4648,Z333,Z333⟩,⟨(R Z1223 u56 56),Z5810,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2212 43),Z7200,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3322,(R Z7626 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z573,Z4925,Z573,Z573⟩,⟨Z1410,(R Z6763 u64 64),Z1410,Z1410⟩,⟨(R u113 Z2516 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,Z7756,Z3619,Z3619⟩⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨Z1662,(R (R Z6916 u64 64) u70 70),Z1662,Z1662⟩,⟨(R u113 Z2718 113),Z7402,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4016⟩⟩,⟨⟨⟨Z165,(R Z4386 u87 87),Z165,Z165⟩,⟨Z1106,(R (R Z5534 u87 87) u93 93),Z1106,Z1106⟩,⟨Z2020,(R Z7032 u70 70),Z2020,Z2020⟩,⟨(R u124 Z3082 124),(R Z7511 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z363,Z4769,Z363,Z363⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z6252 u16 16) u80 80),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2249 43),Z7244,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3395,Z7653,Z3395,Z3395⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4956,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1447,Z6784,Z1447,Z1447⟩,⟨(R u113 Z2550 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,Z7785,Z3735,Z3735⟩⟩,⟨⟨Z992,Z5272,Z992,Z992⟩,⟨(R u106 Z1768 106),(R Z6932 u70 70),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R Z2785 u126 126),Z7421,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4078 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R Z5339 u87 87),Z1018,Z1018⟩,⟨Z1859,(R Z6960 u70 70),Z1859,Z1859⟩,⟨(R u120 Z2874 120),Z7444,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z191,(R Z4515 u93 93),Z191,Z191⟩,⟨(R Z1142 u70 70),Z5671,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2058,(R Z7117 u64 64),Z2058,Z2058⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7566 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4816 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1324 26),Z6364,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7296 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3506,Z7693,Z3506,Z3506⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5005 u93 93),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z6838 u64 64),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u113 Z2617 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3820,(R Z7842 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1036,(R Z5430 u87 87),Z1036,Z1036⟩,⟨(R u109 Z1918 109),(R Z6980 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2891 120),(R Z7464 u31 31),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z272 u14 14),Z4564,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1201,(R Z5746 u93 93),Z1201,Z1201⟩,⟨(R u120 Z2092 120),(R (R Z7183 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3260,Z7595,Z3260,Z3260⟩⟩,⟨⟨(R u107 Z542 107),Z4863,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1391,Z6684,Z1391,Z1391⟩,⟨(R u49 Z2491 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3575,(R Z7729 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5194 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R (R Z6885 u16 16) u70 70) u80 80),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u124 Z2669 124),(R (R Z7385 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4342,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5476,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1968,(R (R Z7011 u31 31) u70 70),Z1968,Z1968⟩,⟨(R u43 Z3011 43),(R Z7488 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z347 u87 87),Z4708,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1241,Z6012,Z1241,Z1241⟩,⟨(R u43 Z2218 43),Z7216,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩,⟨⟨(R Z588 u16 16),Z4930,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1414 26),(R (R Z6768 u16 16) u80 80),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u113 Z2520 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3635,(R Z7762 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z970,(R Z5230 u87 87),Z970,Z970⟩,⟨Z1673,(R (R (R Z6920 u16 16) u70 70) u80 80),Z1673,Z1673⟩,⟨(R u113 Z2726 113),Z7408,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4054⟩⟩,⟨⟨⟨Z173,(R Z4396 u87 87),Z173,Z173⟩,⟨Z1110,(R Z5543 u87 87),Z1110,Z1110⟩,⟨Z2029,(R (R Z7056 u16 16) u80 80),Z2029,Z2029⟩,⟨(R u124 Z3091 124),(R Z7521 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z372,Z4775,Z372,Z372⟩,⟨(R u26 Z1308 26),(R (R Z6272 u16 16) u80 80),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u45 Z2301 45),(R Z7249 u31 31),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R Z7659 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 Z634 45),Z4961,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u124 Z1457 124),Z6796,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2554 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3760,(R Z7795 u64 64),Z3760,Z3760⟩⟩,⟨⟨Z996,Z5284,Z996,Z996⟩,⟨(R u106 Z1775 106),(R Z6936 u70 70),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R Z2809 u56 56),Z7425,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5363 u93 93),Z1023,Z1023⟩,⟨Z1867,(R Z6964 u70 70),Z1867,Z1867⟩,⟨(R u120 Z2878 120),Z7450,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4528 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u70 70),Z5701,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2067,(R Z7169 u64 64),Z2067,Z2067⟩,⟨(R u62 Z3183 62),(R Z7570 u31 31),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z459,(R Z4838 u93 93),Z459,Z459⟩,⟨(R u26 Z1328 26),(R Z6464 u31 31),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7300 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,Z7703,Z3524,Z3524⟩⟩,⟨⟨(R Z772 u80 80),Z5013,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z6850,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3854,(R Z7848 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4296,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z5447,Z1040,Z1040⟩,⟨(R u109 Z1931 109),(R Z6987 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2921 113),(R Z7473 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z4588,Z309,Z309⟩,⟨Z1206,Z5761,Z1206,Z1206⟩,⟨Z2097,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2097,Z2097⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7601,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4878,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1395,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1395,Z1395⟩,⟨(R u113 Z2507 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,Z7736,Z3593,Z3593⟩⟩,⟨⟨Z921,Z5203,Z921,Z921⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z6892 u70 70),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u124 Z2674 124),(R (R Z7390 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z5521 u87 87) u93 93),Z1098,Z1098⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7019 u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7499,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4737 u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u120 Z1245 120),(R (R Z6072 u31 31) u70 70),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u43 Z2224 43),Z7227,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3372,Z7640,Z3372,Z3372⟩⟩,⟨⟨Z593,(R Z4938 u87 87),Z593,Z593⟩,⟨Z1419,(R (R Z6773 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u49 Z2524 49),(R (R Z7336 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,(R Z7774 u31 31),Z3672,Z3672⟩⟩,⟨⟨(R Z983 u87 87),Z5257,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u62 Z2752 62),Z7413,(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4062⟩⟩,⟨⟨⟨Z177,(R Z4420 u87 87),Z177,Z177⟩,⟨Z1114,(R Z5558 u87 87),Z1114,Z1114⟩,⟨Z2041,(R (R Z7062 u16 16) u80 80),Z2041,Z2041⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7534,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z385,(R Z4785 u87 87),Z385,Z385⟩,⟨(R u26 Z1312 26),Z6296,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 Z2312 45),(R Z7257 u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3463,(R Z7677 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 Z657 109),(R Z4969 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,(R Z6805 u64 64),Z1471,Z1471⟩,⟨(R u113 Z2558 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3764,(R Z7809 u31 31),Z3764,Z3764⟩⟩,⟨⟨Z1000,(R Z5316 u93 93),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z6940 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2815 120),Z7429,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4200 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1005,Z5326,Z1005,Z1005⟩,⟨(R u107 Z1830 107),(R (R Z6945 u64 64) u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2839 u87 87),Z7434,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z184,Z4480,Z184,Z184⟩,⟨Z1126,(R Z5653 u93 93),Z1126,Z1126⟩,⟨Z2048,(R Z7081 u64 64),Z2048,Z2048⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7547,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4799 u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1317 26),Z6328,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2327 109),(R Z7282 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3489,Z7685,Z3489,Z3489⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R Z4978 u87 87),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1519,Z6819,Z1519,Z1519⟩,⟨(R u49 Z2588 49),(R (R Z7358 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3795,(R Z7826 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4258 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,Z5375,Z1028,Z1028⟩,⟨(R Z1884 u108 108),(R Z6971 u70 70),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u120 Z2883 120),Z7456,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4552 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R Z5716 u93 93),Z1154,Z1154⟩,⟨Z2082,(R (R Z7175 u16 16) u80 80),Z2082,Z2082⟩,⟨(R (R Z3236 u31 31) u64 64),Z7578,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4849 u93 93),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R Z1382 u31 31),(R Z6540 u31 31),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3551,(R Z7717 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5024,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z6862 u31 31) u64 64),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z7375 u16 16) u31 31) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4322,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1064,(R Z5459 u93 93),Z1064,Z1064⟩,⟨Z1956,(R Z6996 u70 70),Z1956,Z1956⟩,⟨(R Z2942 u105 105),(R Z7478 u64 64),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z328,Z4624,Z328,Z328⟩,⟨Z1215,Z5782,Z1215,Z1215⟩,⟨(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),Z7193,(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2204 u105 105) 106) u108 108) u110 110)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7617 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z559,Z4921,Z559,Z559⟩,⟨Z1407,(R (R Z6732 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u113 Z2512 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,Z7749,Z3615,Z3615⟩⟩,⟨⟨(R Z933 u90 90),Z5213,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1656,(R Z6907 u70 70),Z1656,Z1656⟩,⟨(R u113 Z2712 113),Z7398,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4004⟩⟩,⟨⟨⟨Z161,(R (R Z4380 u87 87) u93 93),Z161,Z161⟩,⟨Z1103,(R Z5527 u87 87),Z1103,Z1103⟩,⟨Z2006,(R Z7028 u70 70),Z2006,Z2006⟩,⟨(R u107 Z3042 107),(R Z7504 u31 31),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z357,Z4746,Z357,Z357⟩,⟨(R u26 Z1255 26),(R Z6232 u64 64),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2240 107),Z7238,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3388,Z7647,Z3388,Z3388⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4952 u87 87),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1430,Z6779,Z1430,Z1430⟩,⟨(R u49 Z2531 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3688,(R Z7781 u64 64),Z3688,Z3688⟩⟩,⟨⟨Z989,Z5268,Z989,Z989⟩,⟨Z1754,(R (R (R Z6929 u16 16) u70 70) u80 80),Z1754,Z1754⟩,⟨(R u120 Z2772 120),Z7418,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4068 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4212 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R Z5332 u87 87),Z1009,Z1009⟩,⟨Z1850,(R Z6954 u70 70),Z1850,Z1850⟩,⟨(R u120 Z2870 120),Z7441,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z188,Z4512,Z188,Z188⟩,⟨Z1134,Z5663,Z1134,Z1134⟩,⟨Z2053,Z7098,Z2053,Z2053⟩,⟨(R u109 Z3145 109),(R Z7560 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4808,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u26 Z1321 26),Z6340,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7293 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3498,(R Z7689 u31 31),Z3498,Z3498⟩⟩,⟨⟨(R Z746 u16 16),Z5001,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z6824,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u113 Z2605 113),(R (R (R Z7362 u16 16) u31 31) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3813,(R Z7836 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4271 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5419 u87 87),Z1032,Z1032⟩,⟨(R Z1889 u108 108),(R Z6975 u70 70),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u120 Z2887 120),(R Z7461 u31 31),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4560,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1161,(R Z5727 u93 93),Z1161,Z1161⟩,⟨Z2088,(R (R Z7179 u16 16) u80 80),Z2088,Z2088⟩,⟨Z3252,Z7586,Z3252,Z3252⟩⟩,⟨⟨(R u43 Z519 43),(R Z4858 u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,(R Z6612 u31 31),Z1388,Z1388⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R Z7310 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3570,Z7724,Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5037,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1623 u87 87),(R Z6880 u64 64),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4330,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5466,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1965,(R Z7004 u70 70),Z1965,Z1965⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z7485 u64 64),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z335,Z4656,Z335,Z335⟩,⟨(R Z1224 u56 56),Z5972,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2213 43),(R Z7201 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3325,(R Z7629 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z579,(R Z4926 u93 93),Z579,Z579⟩,⟨Z1411,(R (R Z6764 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u113 Z2517 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7758 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z958,Z5221,Z958,Z958⟩,⟨Z1664,(R (R (R Z6917 u16 16) u70 70) u80 80),Z1664,Z1664⟩,⟨(R u113 Z2719 113),(R Z7403 u31 31),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4032⟩⟩,⟨⟨⟨Z166,(R Z4388 u87 87),Z166,Z166⟩,⟨Z1107,(R (R Z5535 u87 87) u93 93),Z1107,Z1107⟩,⟨Z2021,(R (R Z7033 u64 64) u70 70),Z2021,Z2021⟩,⟨(R u124 Z3085 124),Z7513,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z365,Z4772,Z365,Z365⟩,⟨(R Z1304 u90 90),(R (R Z6256 u16 16) u80 80),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2251 43),Z7246,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3399,Z7654,Z3399,Z3399⟩⟩,⟨⟨Z618,Z4957,Z618,Z618⟩,⟨(R u124 Z1448 124),Z6788,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2551 113),(R (R (R Z7345 u16 16) u31 31) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,(R Z7786 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z993,Z5276,Z993,Z993⟩,⟨(R u106 Z1771 106),(R Z6933 u70 70),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2787,(R Z7422 u64 64),Z2787,Z2787⟩,(R Z4080 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z5352 u93 93),Z1019,Z1019⟩,⟨Z1862,(R Z6961 u70 70),Z1862,Z1862⟩,⟨(R u120 Z2875 120),(R Z7445 u31 31),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z192,(R Z4516 u93 93),Z192,Z192⟩,⟨Z1143,Z5675,Z1143,Z1143⟩,⟨Z2060,(R Z7127 u64 64),Z2060,Z2060⟩,⟨(R (R u62 Z3180 62) u64 64),Z7567,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4817 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1325 26),Z6384,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7297 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3517,Z7695,Z3517,Z3517⟩⟩,⟨⟨(R Z750 u31 31),(R Z5007 u93 93),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u62 Z1534 62),Z6843,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨Z2626,(R (R Z7366 u16 16) u80 80),Z2626,Z2626⟩,⟨Z3825,(R Z7845 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4280,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R Z5443 u93 93),Z1037,Z1037⟩,⟨(R u109 Z1924 109),(R (R Z6981 u64 64) u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2892 120),(R Z7465 u31 31),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z273 u14 14),Z4570,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1202,Z5754,Z1202,Z1202⟩,⟨Z2093,(R (R Z7184 u16 16) u80 80),Z2093,Z2093⟩,⟨Z3261,(R Z7596 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u107 Z545 107),Z4867,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1392,(R Z6688 u64 64),Z1392,Z1392⟩,⟨(R u49 Z2495 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,(R Z7731 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z883,(R Z5197 u93 93),Z883,Z883⟩,⟨(R (R Z1647 u31 31) u64 64),(R Z6888 u70 70),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z7386 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4344,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5483,Z1095,Z1095⟩,⟨Z1969,(R (R Z7013 u31 31) u70 70),Z1969,Z1969⟩,⟨(R u43 Z3016 43),Z7490,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z348,Z4734,Z348,Z348⟩,⟨(R u120 Z1242 120),(R Z6028 u64 64),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u43 Z2221 43),Z7217,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3353,Z7634,Z3353,Z3353⟩⟩,⟨⟨Z589,Z4932,Z589,Z589⟩,⟨(R u26 Z1415 26),(R (R Z6769 u16 16) u80 80),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2521 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R Z7765 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z971,(R Z5247 u93 93),Z971,Z971⟩,⟨(R Z1676 u80 80),(R (R (R Z6921 u16 16) u70 70) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2734,(R Z7410 u64 64),Z2734,Z2734⟩,Z4055⟩⟩,⟨⟨⟨Z174,(R Z4402 u87 87),Z174,Z174⟩,⟨Z1111,(R Z5544 u87 87),Z1111,Z1111⟩,⟨Z2032,(R (R Z7058 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u124 Z3093 124),Z7526,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4779,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1309 26),(R (R Z6280 u16 16) u80 80),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2309 45),Z7253,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R Z7662 u31 31),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4965,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u124 Z1458 124),Z6797,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2555 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3761,(R Z7803 u31 31),Z3761,Z3761⟩⟩,⟨⟨Z997,Z5293,Z997,Z997⟩,⟨Z1780,(R Z6937 u70 70),Z1780,Z1780⟩,⟨(R Z2810 u56 56),(R Z7426 u31 31),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,(R Z5365 u93 93),Z1024,Z1024⟩,⟨Z1870,(R Z6966 u70 70),Z1870,Z1870⟩,⟨(R u120 Z2879 120),Z7451,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4533 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u70 70),(R Z5708 u93 93),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z2072 u56 56),(R Z7171 u64 64),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7573,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4839,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1330 26),Z6476,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3525,(R Z7704 u64 64),Z3525,Z3525⟩⟩,⟨⟨(R Z773 u80 80),Z5014,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1604,Z6851,Z1604,Z1604⟩,⟨(R Z2651 u56 56),(R (R (R Z7371 u16 16) u31 31) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3861,(R Z7850 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4310,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z5449,Z1041,Z1041⟩,⟨(R u109 Z1936 109),(R Z6988 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z310,Z4602,Z310,Z310⟩,⟨Z1207,Z5763,Z1207,Z1207⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7189,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3296 124),(R Z7604 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4882,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,(R Z6720 u70 70),Z1397,Z1397⟩,⟨(R u113 Z2508 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,Z7738,Z3595,Z3595⟩⟩,⟨⟨Z922,(R Z5208 u87 87),Z922,Z922⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z6901 u16 16) u70 70) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3974⟩⟩,⟨⟨⟨Z141,Z4368,Z141,Z141⟩,⟨Z1099,(R Z5522 u87 87),Z1099,Z1099⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z7020 u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7500 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z352 u87 87),Z4739,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u120 Z1246 120),(R (R Z6108 u16 16) u80 80),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u107 Z2235 107),Z7228,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨Z594,Z4940,Z594,Z594⟩,⟨Z1421,(R (R Z6775 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u49 Z2525 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3674,(R (R Z7775 u31 31) u64 64),Z3674,Z3674⟩⟩,⟨⟨(R Z984 u87 87),(R Z5258 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 Z2754 62),Z7414,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4064⟩⟩,⟨⟨⟨Z178,(R Z4470 u93 93),Z178,Z178⟩,⟨Z1115,(R Z5559 u87 87),Z1115,Z1115⟩,⟨Z2043,(R (R Z7065 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7537,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z386,Z4787,Z386,Z386⟩,⟨(R u26 Z1313 26),Z6300,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u109 Z2320 109),Z7263,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,Z7680,Z3464,Z3464⟩⟩,⟨⟨(R u109 Z659 109),(R Z4970 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1487 u31 31),Z6809,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨Z2575,(R (R (R Z7354 u16 16) u31 31) u80 80),Z2575,Z2575⟩,⟨Z3767,(R (R Z7811 u31 31) u64 64),Z3767,Z3767⟩⟩,⟨⟨Z1001,Z5317,Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z6941 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2816 120),Z7430,(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z4118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25379 ok25379)
