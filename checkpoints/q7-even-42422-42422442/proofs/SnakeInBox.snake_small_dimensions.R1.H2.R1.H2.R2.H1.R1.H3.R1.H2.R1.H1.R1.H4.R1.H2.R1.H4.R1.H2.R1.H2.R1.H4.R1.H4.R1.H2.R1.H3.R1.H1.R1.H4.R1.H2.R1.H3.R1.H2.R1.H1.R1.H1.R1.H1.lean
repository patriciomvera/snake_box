import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 114361557975100) (lf 57349)) (node (lf 8486322021408760414342) (lf 900803496411463704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 950357387842568212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 12349390886) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454791) (lf 819744752982736926) (lf 92918464454791) (lf 92918464454791)) (node (lf 15906250925) (lf 116558836432926) (lf 15906250925) (lf 15906250925)) (node (lf 61028197523471) (lf 1098994319367241776) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090831) (lf 17181474884) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023082331250696) (lf 13423370312) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 8855301943827363070096) (lf 8265069181109560524844) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704738771093) (lf 828755799051681800) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 8560145024297365651492) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850651272) (lf 8265042144118633463824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 67624059232307) (lf 8265069192104676802624) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056347) (lf 936826793187835918) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 8707718980185845383210) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1062977067757174888) (lf 1335443)) (node (lf 128104447402149) (lf 131951596797976) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 14966980688) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 129753781469226) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454317793297612932) (lf 1008913530189774888) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819193999) (lf 8264979106917989695528) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 1071972722542493758) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 828753601907441700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 1080987068958376032) (lf 1220629) (lf 1220629)) (node (lf 7852154917) (lf 105565330604086) (lf 7852154917) (lf 7852154917)) (node (lf 1827033) (lf 936849886690279432) (lf 1827033) (lf 1827033)) (node (lf 17249034485) (lf 6494019617145101828134) (lf 17249034485) (lf 17249034485))) (node (node (lf 1269909) (lf 1008885489422041104) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 8855365006862502707272) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 17181081620) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 101166881407024) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1613957) (lf 878288798419763216) (lf 1062963868517138492) (lf 1613957)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 1004400584444756004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 104465550524466) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021445) (lf 13087637548) (lf 11611021445) (lf 11611021445)) (node (lf 62125695672361) (lf 109962437656616) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 1153014974101405732) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 6715326490739862650896) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 7822284280641524072506) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 8707745983091911983112) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 140748628918310) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 7379454317788934766616) (lf 352291) (lf 352291)) (node (lf 35738356260913) (lf 1080987063388209228) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 7674647256766074994708) (lf 1990891) (lf 1990891)) (node (lf 3424585) (lf 8560172052492199690288) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 878296495538143256) (lf 1153051259730493502) (lf 13355835527)) (node (lf 1417261) (lf 864777994974527518) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 140752454991910) (lf 5167996939) (lf 5167996939)) (node (lf 13429734148749316948012) (lf 12751192124) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 13892722831) (lf 1008908582051905594) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 1080956277599633448) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360086160) (lf 828752500516749320) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818463007429755056) (lf 9002812838871671652388) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10330573011789929414664) (lf 8855211853688846254096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 8855446063959214129210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 104463134605326) (lf 761931) (lf 761931)) (node (lf 3522833) (lf 1153018273038991402) (lf 3522833) (lf 3522833))) (node (node (lf 1026915284114751620) (lf 100065759117336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 140749837844530) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 134152767569980) (lf 1106053)) (node (lf 57727112241189) (lf 1080947480969445400) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912860231) (lf 14966636582) (lf 6912860231) (lf 6912860231)) (node (lf 15638257831) (lf 127554489745446) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 107212987531294) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819243179) (lf 1080950780041494558) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967755) (lf 1099000916571226162) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 134154378182736) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059465) (lf 123156241842252) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816619585683) (lf 8855446056262632734764) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070630109332) (lf 8560054936911655288840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13872496543863466164312) (lf 7674728330355460833316) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959676955) (lf 927820693310636048) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 116561118134336) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820749) (lf 1153025967741452302) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 8707746001783609655338) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 140753327554668) (lf 1409359877)) (node (lf 128105521160359) (lf 756691603917439006) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877828) (lf 15839518828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 12349472816) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 11275624488) (lf 2885804043) (lf 2885804043)) (node (lf 16040583335) (lf 7379562412976084877352) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 140752455336016) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 8560036937906308562980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677893637) (lf 131954482544752) (lf 1677893637) (lf 1677893637)) (node (lf 7852236821) (lf 1080963973643862070) (lf 7852236821) (lf 7852236821)) (node (lf 1728711) (lf 855758700152324104) (lf 1728711) (lf 1728711)) (node (lf 140754267570412) (lf 828759099599880230) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10551960982613777399830) (lf 9664659472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405495) (lf 116561655005256) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668560) (lf 738671706776043540) (lf 140752589668560) (lf 140752589668560)) (node (lf 3350935) (lf 1098979475960266800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 837759150552727568) (lf 1071984262045827132) (lf 1105927)) (node (lf 10994520700901422022666) (lf 7822239229252087496734) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119311039013001) (lf 950363985986175012) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 130853829984306) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 954870335600754742) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 92367030419496) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 12349145096) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 7010555471708161441828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671562903) (lf 711647914015047696) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669479) (lf 7822320309438543102010) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967257) (lf 1153035862943596552) (lf 8120967257) (lf 8120967257)) (node (lf 3326211) (lf 8560226090190170095654) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 8855193843688383250456) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 954876378753957966) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 101165002358804) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 1153035865627951152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 900803493190197272) (lf 1153049061109858372) (lf 1122313)) (node (lf 33538124898341) (lf 105563719991326) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772246155) (lf 1062965521945559082) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 15838576700) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480967) (lf 12483584058) (lf 10671480967) (lf 10671480967)) (node (lf 16174686377) (lf 100067101294636) (lf 16174686377) (lf 16174686377)) (node (lf 696403) (lf 8560027915313891016712) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 936849888569327652) (lf 16846332147) (lf 16846332147))) (node (node (lf 1261056275853246472) (lf 819734302119346192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115288604825) (lf 131953878499386) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 134149948997646) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 101166478753834) (lf 3424537) (lf 3424537))) (node (node (lf 10847144904496058220550) (lf 8264979098121896673304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 12349374500) (lf 16443613413) (lf 16443613413)) (node (lf 3473751) (lf 1098976173398392882) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1062953978012991550) (lf 1597573)) (node (lf 26940786647049) (lf 113259898847256) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512007) (lf 14966718512) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 10940039198) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879637135) (lf 6863008542915004121128) (lf 11879637135) (lf 11879637135)) (node (lf 131405532717199) (lf 122608297689148) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 134155988795496) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1335372) (lf 14027202705) (lf 14027202705)) (node (lf 1089973376620322978) (lf 11543707692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 974937) (lf 792708305234821128) (lf 974937) (lf 974937)) (node (lf 1693419988264484952) (lf 8560226089090658467876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1269907) (lf 9664299024) (lf 1269907) (lf 1269907)) (node (lf 1126004372998013082) (lf 131954281152576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 97866467393556) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 1153035865225297962) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 1062953972912341052) (lf 4630683653)) (node (lf 128104984289445) (lf 8855193846986918133790) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 2097363) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461640) (lf 114361021104176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1663115) (lf 900814494413422636) (lf 1663115) (lf 1663115)) (node (lf 1071961176731369638) (lf 8265006128515753967656) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62127843434513) (lf 140753059438696) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363565) (lf 6567806592340562624548) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108257235091) (lf 16107724912) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680295) (lf 8265096208204882935862) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 1062924286098374664) (lf 2023647) (lf 2023647)) (node (lf 17181868268) (lf 101166210318374) (lf 17181868268) (lf 17181868268))) (node (node (lf 105014031999119) (lf 711652309108768792) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 1080973869785677896) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 1153011674492731412) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 1044931877553012784) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617434119) (lf 1080971122617221136) (lf 140753863868476) (lf 2617434119)) (node (lf 12550774955) (lf 100066161770526) (lf 12550774955) (lf 12550774955)) (node (lf 7969930299079227113608) (lf 1044957720103157796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 12752191550) (lf 15772246187) (lf 15772246187))) (node (node (lf 87420906365067) (lf 12214362166) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 113260972589096) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573265) (lf 114358336749576) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419314353) (lf 8707655926492527198244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12282159251) (lf 756683907336044560) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1080966172667117626) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 1153051256106614792) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 1153049059096592422) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 7822194189957278826520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744825) (lf 131955220676686) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 140749837598740) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 8781713125362212110384) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133852274697) (lf 1080971123154092056) (lf 8781713142954398154832) (lf 40133852274697)) (node (lf 59926672416805) (lf 927828389892030494) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 122607358148656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 107764890763326) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600770206283894702214) (lf 107215269232704) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751766697) (lf 900814488574951468) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 140749837729828) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 102264245534736) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040758936) (lf 8265042170506912530496) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827019) (lf 738668408241160206) (lf 1827019) (lf 1827019)) (node (lf 3359007) (lf 855777391849996330) (lf 3359007) (lf 3359007))) (node (node (lf 15503532199) (lf 864774696439644184) (lf 15503532199) (lf 15503532199)) (node (lf 46734412128261) (lf 116007604027400) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 1153025970157371442) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1044949475108126800) (lf 1597575)) (node (lf 10920940892388331929608) (lf 116558433779736) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1646665) (lf 1827000) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 11408998442) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110512261243017) (lf 878304193193394216) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468623) (lf 819747499211669544) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 17181597756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 17181802604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 13826023502) (lf 12013707411) (lf 12013707411)) (node (lf 4094058533) (lf 8855274924974350483510) (lf 4094058533) (lf 4094058533)) (node (lf 581655) (lf 1153018270757289992) (lf 581655) (lf 581655)) (node (lf 2056427) (lf 8781695104366632828964) (lf 2056427) (lf 2056427))) (node (node (lf 10671579275) (lf 113259361976336) (lf 10671579275) (lf 10671579275)) (node (lf 4094124077) (lf 1008916274136842312) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600517712) (lf 114359142055956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 801737494722134064) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 1044942872669356092) (lf 11074084997)) (node (lf 101716705222793) (lf 7379472335485979164702) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912455614601) (lf 1004396186398179364) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992019110232232) (lf 134152230699056) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187979) (lf 1008913530458210348) (lf 1187979) (lf 1187979)) (node (lf 1071961176328683662) (lf 900812289551695912) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192781) (lf 639585917903945736) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7231889378995314442276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108257235077) (lf 8264825971336519286800) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023575) (lf 8560145008904202862600) (lf 2023575) (lf 2023575)) (node (lf 141303419248833) (lf 882796790993616934) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552427150) (lf 711652312061558808) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325087) (lf 1080977167783411788) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 7674638249566820237332) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 140749300006960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 1153035866567475262) (lf 11208302727)) (node (lf 129205167038635) (lf 8264979101420431556638) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 950356289538883622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722662989) (lf 15839199340) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956871) (lf 900827140340645946) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 116559507521576) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178546321) (lf 17180983304) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014896) (lf 801730897652367396) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6715326495144419672198) (lf 92368640737296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 113262180548666) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 96766553096206) (lf 15101272265) (lf 15101272265)) (node (lf 3408145) (lf 7231916403891613597738) (lf 3408145) (lf 3408145))) (node (node (lf 774711505958748292) (lf 7379517368183718068248) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1153027620231119024) (lf 123159530176596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 140747420958740) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 855785096216035378) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 1153051262549065832) (lf 79791760605869319544422404)) (node (lf 130304007577771) (lf 8265069173412979130398) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285802504260) (lf 1044951123838697520) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1648379043718709350) (lf 130854635290686) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 44533509398543) (lf 927851487487967304) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751733905) (lf 109962706092076) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1044925280483246116) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 8265006115321614434320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 1008911876090331200) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8707628892800135020558) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 1062942977796046890) (lf 3522847) (lf 3522847))) (node (node (lf 12282290311) (lf 105563317338136) (lf 12282290311) (lf 12282290311)) (node (lf 117111478853765) (lf 14161133582) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 134151425392676) (lf 7449944167) (lf 7449944167)) (node (lf 3473761) (lf 1153051258925187122) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 127555697705020) (lf 90117)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 116008409333780) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 11140562982) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 878301993499017246) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218149) (lf 8855446048566051340318) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465414) (lf 140752455073840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 127557308317776) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956873) (lf 113262784528460) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 765686707470549000) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 8707718976887310499876) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 8855337954478412857360) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 8855365002464456196160) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021966727823514) (lf 1062927584633257998) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3162407) (lf 1153025969620500522) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3482023) (lf 140753059119208) (lf 1597587)) (node (lf 101716705222823) (lf 10201530392) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120437257) (lf 15570108499) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 130853293113386) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 1080956280485314600) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583339) (lf 8855274917277769089064) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 1099000917376532542) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 747687702123823140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677893651) (lf 123158389522528) (lf 1677893651) (lf 1677893651)) (node (lf 7852154901) (lf 8855337975369133785142) (lf 7852154901) (lf 7852154901)) (node (lf 1777863) (lf 1044936277747367944) (lf 1777863) (lf 1777863)) (node (lf 17249034477) (lf 765703200144965670) (lf 17249034477) (lf 17249034477))) (node (node (lf 1261716) (lf 123154966773776) (lf 1261716) (lf 1261716)) (node (lf 35738356244511) (lf 113263120072776) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564909264) (lf 6493992585651732906004) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 936849889374634032) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 878294295977984016) (lf 1071971067906097212) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502109321) (lf 122607895871524) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 114361155321906) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417361) (lf 837769597188259894) (lf 1417361) (lf 1417361)) (node (lf 35737416605713) (lf 927833887450169384) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843385361) (lf 93467615510536) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 6567833613938326896676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691192343) (lf 7379409277394614468624) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 864793391090106426) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 1153029265873731592) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 8560145025396877279270) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 756688305382555672) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 15033172044) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 8707664924895688933396) (lf 1925315) (lf 1925315)) (node (lf 3457353) (lf 8560226095687728234544) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 837759151089598488) (lf 8707800059272789360708) (lf 11208417415)) (node (lf 26941055131685) (lf 7600923336363444011038) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214667) (lf 1004399485335765034) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 13153894460) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480971) (lf 1008913531397734458) (lf 10671480971) (lf 10671480971)) (node (lf 16174686381) (lf 131952670539816) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898670224) (lf 738665109706276872) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1990771) (lf 1153019372147982372) (lf 1990771) (lf 1990771))) (node (node (lf 1261056275853262868) (lf 94567664025616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288719529) (lf 1008908579166224442) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 114358739402766) (lf 1007709) (lf 1007709)) (node (lf 3178773) (lf 801734196187250730) (lf 3178773) (lf 3178773))) (node (node (lf 1368103) (lf 7379535382582227583000) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 15033368672) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 93469494558756) (lf 16443580645) (lf 16443580645)) (node (lf 3539285) (lf 855781789896507442) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 17181376572) (lf 1138821)) (node (lf 26940786663433) (lf 83570937397272) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302181895) (lf 14161362986) (lf 5302181895) (lf 5302181895)) (node (lf 16577847527) (lf 129753513033766) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 1008913529518686238) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879669903) (lf 131951999451166) (lf 11879669903) (lf 11879669903)) (node (lf 114912858300559) (lf 140752455090226) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943823) (lf 17181573200) (lf 16040943823) (lf 16040943823))) (node (node (lf 114910844559503) (lf 123158389325900) (lf 114910844559503) (lf 114910844559503)) (node (lf 133603213631667) (lf 123156845821996) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 8707628889501600137224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1693419988264583272) (lf 8560172045895129923620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959644179) (lf 1008885487811264528) (lf 3959644179) (lf 3959644179)) (node (lf 855786745484361882) (lf 1008911877701107776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 90169885884436) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 8560226092389193351210) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 140753461772398) (lf 2483101701)) (node (lf 128104447402121) (lf 7600815249972386922526) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 15973736558) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 11811651632) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171595) (lf 13087604776) (lf 1171595) (lf 1171595)) (node (lf 16040386703) (lf 864783492532666408) (lf 16040386703) (lf 16040386703)) (node (lf 44535523123217) (lf 1062977069569114216) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 8781397866791225835556) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5704458261) (lf 16107044899) (lf 5704458261) (lf 5704458261)) (node (lf 7852040213) (lf 12214435894) (lf 7852040213) (lf 7852040213)) (node (lf 2023635) (lf 882780298319200264) (lf 2023635) (lf 2023635)) (node (lf 17181917428) (lf 792724797909237798) (lf 17181917428) (lf 17181917428))) (node (node (lf 10551960982613777399822) (lf 6198817661073102192664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575611) (lf 8855446071655795523656) (lf 12953575611) (lf 12953575611)) (node (lf 876647) (lf 7010501419716539875348) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 855780690384879664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 878307490117713936) (lf 140753058463804) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 8264961087021922041886) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035209) (lf 1004407181514620964) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 134152364916786) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204107) (lf 1008913531129298998) (lf 17043571204107) (lf 17043571204107)) (node (lf 62126769446953) (lf 11274911784) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 9127297032) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 7231916400593078714404) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893319) (lf 86871082516496) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 900822188109135930) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 8707908112678497615880) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 1153035864956862502) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 756688308335345688) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 116562057658446) (lf 175926223028272) (lf 175926223028272)) (node (lf 1597603) (lf 936849887495585812) (lf 1597603) (lf 1597603)) (node (lf 3440973) (lf 8707908134668730171440) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13745036271623) (lf 107212584878104) (lf 8707908152260916215888) (lf 13745036271623)) (node (lf 59926403964965) (lf 8855337962174994251806) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053955576127045770) (lf 140752455024682) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177957) (lf 15972810812) (lf 16175177957) (lf 16175177957))) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460881) (lf 8264979109117012951084) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 8707601867903835865096) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 1044936279626416164) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 100065222246416) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 12483231802) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679963) (lf 17181032462) (lf 679963) (lf 679963)) (node (lf 3473689) (lf 855785095679164458) (lf 3473689) (lf 3473689))) (node (node (lf 88859811120682653817520134) (lf 8855274908481676066840) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1004393985495842824) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 11006345252) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 140749434224690) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 140750240546878) (lf 1138823)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503843527) (lf 14161428530) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 96768432144426) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 13087522846) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468647) (lf 7379517376979811090472) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 122609505796156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 17181769832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248256136) (lf 1597516) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089971177395601554) (lf 7379535399074901999670) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 7231916385199915925512) (lf 729111) (lf 729111)) (node (lf 1693419988130267224) (lf 8707800041680603316260) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1269899) (lf 8265069165716397735952) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 12885884992) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 12349243412) (lf 1827023) (lf 1827023)) (node (lf 3244331) (lf 8707908131370195288106) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1098982770468175932) (lf 4630814725)) (node (lf 101716168319113) (lf 756691606870229022) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 2097375) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461608) (lf 127555160834096) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476787339) (lf 900827139401121836) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 8855301938875533361192) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 1071986467847127148) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 828755800930730020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408787) (lf 1335416) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 116560447045686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826967) (lf 1071931485487333384) (lf 1826967) (lf 1826967)) (node (lf 17248952545) (lf 1044936279760633894) (lf 17248952545) (lf 17248952545))) (node (node (lf 999886538786652302) (lf 7600770210677578252312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 131954818023496) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1153014973027663892) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 1062946276330930224) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 79172890550288) (lf 8560226103384309628990) (lf 4765048839)) (node (lf 11611234443) (lf 7084387480700872769566) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 1062965521542905892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 13154844740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 13087719478) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161333661736) (lf 8265096200508301541416) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178595473) (lf 127552476479496) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 9002803831672416895012) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546503) (lf 8264898028930557345808) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 102262635069498) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 90169483231246) (lf 15101272277) (lf 15101272277)) (node (lf 3293449) (lf 6567833617236861780010) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 8264916047727113371672) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744817) (lf 13825409102) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 855765297222090772) (lf 7047258181) (lf 7047258181)) (node (lf 3440975) (lf 1153051258790969392) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926016521) (lf 107212585238552) (lf 1153052360450097232) (lf 40134926016521)) (node (lf 59927477755949) (lf 1008893184392658974) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249052440094493458500) (lf 950363986791481392) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080994218402152620) (lf 114361960628286) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 7600959372857044434988) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 855774093315112996) (lf 8121131093) (lf 8121131093))) (node (node (lf 119309428007061) (lf 7379562399781945344016) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532782744) (lf 8855337980866691924032) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 882798990016872490) (lf 3440927) (lf 3440927))) (node (node (lf 100616656707719) (lf 7600923333064909127704) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 122604673794056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 1153029268692303922) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1062963873617641552) (lf 1204363)) (node (lf 97318121824421) (lf 1008889887468552216) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 1728572) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 104465013653546) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6198790635083801870468) (lf 864783498371137576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819194023) (lf 100066832859176) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 17181696060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 17181818990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 1080980469741125716) (lf 12013723795) (lf 12013723795)) (node (lf 4094058517) (lf 837769594302578742) (lf 4094058517) (lf 4094058517)) (node (lf 974871) (lf 801715504489578504) (lf 974871) (lf 974871)) (node (lf 2056379) (lf 1153049058962374692) (lf 2056379) (lf 2056379))) (node (node (lf 12550660251) (lf 8855391997673941401616) (lf 12550660251) (lf 12550660251)) (node (lf 4362575917) (lf 1080973869248512072) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 127553281785876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 7010564485504485965872) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 1071964470836232252) (lf 13221568645)) (node (lf 128105521225897) (lf 774706002426953758) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595147913) (lf 950356289404665892) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 17181311024) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11611021451) (lf 1080958479508570156) (lf 11611021451) (lf 11611021451)) (node (lf 1450033) (lf 7822320299542938452008) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 666607515668217864) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 7674611236765148987428) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408773) (lf 684626316250775568) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002143725928598) (lf 8707718961494147710984) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303352131776) (lf 1044926379994873894) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8191210140077751713934) (lf 86871619387416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 13825065036) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 828760197903564820) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 8707718983484380266544) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 9003056047545201262654) (lf 13355786375)) (node (lf 12550758539) (lf 837756400163045406) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 1004399485067329574) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 15973417070) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113809185431687) (lf 102265520750650) (lf 113809185431687) (lf 113809185431687)) (node (lf 91882494649641645356941328) (lf 8855446054063609479208) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132506252353681) (lf 6125057697579801018376) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7010564478907416199204) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 8265096210403906191418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 97866064740366) (lf 15101272217) (lf 15101272217)) (node (lf 3440913) (lf 7674638261661448142890) (lf 3440913) (lf 3440913))) (node (node (lf 1026915284316102818) (lf 819738700165857304) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140750441922744) (lf 131955623329876) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 9002866873271107174420) (lf 7315693605) (lf 7315693605)) (node (lf 3375445) (lf 936849889508851762) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014209030) (lf 13087473688) (lf 1153052362060709992) (lf 79791760605869320014209030)) (node (lf 11611234469) (lf 113260301500446) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 1044957720908464176) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 17181425726) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398537) (lf 1008916280780783688) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607913) (lf 1008900880974053420) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726248130400632852) (lf 8707610875103090622472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1062939679261163556) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 8855301925681393827856) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 67624193466427) (lf 1080969471202000960) (lf 67624193466427) (lf 67624193466427)) (node (lf 1728667) (lf 1153014972625010702) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 1071950177185005610) (lf 3178789) (lf 3178789))) (node (node (lf 15503646887) (lf 900803493458673688) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276696404162) (lf 14966439950) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 17181212708) (lf 7047274567) (lf 7047274567)) (node (lf 3490145) (lf 1153055656971763762) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 129754720993340) (lf 90119)) (node (lf 26940786663461) (lf 927825091357147160) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 14161313828) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 104464745218086) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325703) (lf 878304192522305566) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062946280693907620) (lf 1008893186003435550) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100948774286038799349235726) (lf 116010422599730) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058063) (lf 129756331606096) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456911) (lf 116559171977292) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 8855392013067104190508) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 7231889363602151653384) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781943) (lf 9002866882067200196644) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080595987) (lf 900799098364952592) (lf 2080595987) (lf 2080595987)) (node (lf 94905178124558541550665754) (lf 927847084408291392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 140747018305550) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 7674728333653995716650) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1071986466035187820) (lf 7158066364012550996100)) (node (lf 97318121824393) (lf 7084306415907579953182) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 15570985064) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 17181261866) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793767399556) (lf 1080971124227833896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040419471) (lf 837761897721184296) (lf 16040419471) (lf 16040419471)) (node (lf 44535523155985) (lf 140752455237700) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 7010510435711887654948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46730922074131) (lf 15033720928) (lf 46730922074131) (lf 46730922074131)) (node (lf 4093943829) (lf 109963377180726) (lf 4093943829) (lf 4093943829)) (node (lf 2023641) (lf 1062950676256882696) (lf 2023641) (lf 2023641)) (node (lf 16846332141) (lf 8560054953404329705510) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302559) (lf 1080943083460100112) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 8855392028460266979400) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958062288) (lf 6567779561946705330196) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359035) (lf 1044936280431722544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 140751447654460) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 819741998700740638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 127555295051826) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417349) (lf 864791194952532022) (lf 1417349) (lf 1417349)) (node (lf 62126769446957) (lf 1008898681950797864) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 96766150443016) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 828759099465662500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691241495) (lf 711647911062257680) (lf 3691241495) (lf 3691241495)) (node (lf 135802505339063) (lf 105565599039546) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 8560226073697495678984) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 8707718977986822127654) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 7600815246673852039192) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 16107044940) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283)) (node (lf 3539273) (lf 8707800048277673082928) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 1153035866970128452) (lf 13356032135)) (node (lf 33538393350187) (lf 7822284265248361283614) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772278987) (lf 122606955495466) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 13959299132) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124955787) (lf 1080966176089964602) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460905) (lf 11275272232) (lf 12953460905) (lf 12953460905)) (node (lf 8855446076609906933904) (lf 7010501413119470108680) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 101166076100644) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573011789929414664) (lf 6863008529720864587792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 123157785346106) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 127552879132686) (lf 761883) (lf 761883)) (node (lf 3375385) (lf 8707664936990316838954) (lf 3375385) (lf 3375385))) (node (node (lf 10846928731713944436742) (lf 837753098675372056) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1614019) (lf 16107110512) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 96768029491236) (lf 15638241477) (lf 15638241477)) (node (lf 3359063) (lf 936846584397135922) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 936853188446388286) (lf 1204357)) (node (lf 57727649128487) (lf 10201169944) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 14966669354) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 130853024677926) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 1080971123556745246) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468651) (lf 10604183582) (lf 16040468651) (lf 16040468651)) (node (lf 114912858267791) (lf 116011228921918) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 129757942218856) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456905) (lf 131954482479180) (lf 11879456905) (lf 11879456905)) (node (lf 133602945163411) (lf 1080958476622889004) (lf 133602945163411) (lf 133602945163411)) (node (lf 778329) (lf 1153014972222357512) (lf 778329) (lf 778329)) (node (lf 1693419988264583256) (lf 8707745998485074772004) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3959644171) (lf 1080943082922934288) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998078634) (lf 123158187999296) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 91269397528596) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 8707800044979138199594) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 882809985133166652) (lf 4630585349)) (node (lf 101716705222821) (lf 7822176178857304195102) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527523827993837576) (lf 16376291444) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 104465416306736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1269899) (lf 819749701120606252) (lf 1269899) (lf 1269899)) (node (lf 16040583311) (lf 7600923341861002149928) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 1071984268823871592) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 1153012775078117412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182981044251920580612) (lf 16107462768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1387172460260261908) (lf 8265069186607118663734) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1728663) (lf 936823494652952584) (lf 1728663) (lf 1728663)) (node (lf 17181917420) (lf 8560081975002093977638) (lf 17181917420) (lf 17181917420))) (node (node (lf 10551960982613777367054) (lf 7084261376612771282968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 1008916275747618888) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 7674584206371291693076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 882802288551755824) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 107212048007184) (lf 1071986461069115452) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 8855256897381701435422) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668906121) (lf 950373881590972452) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 17181327410) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204103) (lf 12214255651) (lf 17043571204103) (lf 17043571204103)) (node (lf 62125695639569) (lf 7822347321140702724136) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858284177) (lf 104462731952136) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282175639) (lf 7084306408210998558736) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 109963645616186) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 8781695088973470040072) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (node (lf 175926223011888) (lf 8855446074954330406990) (lf 175926223011888) (lf 175926223011888)) (node (lf 8929278100447367282850) (lf 1062950677062189076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 8781695110963702595632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13745036271621) (lf 1008913529116033048) (lf 8781695128555888640080) (lf 13745036271621)) (node (lf 59927477723179) (lf 900806794946347038) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 122607895969840) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 16375513148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706439) (lf 900827140743299136) (lf 13892706439) (lf 13892706439)) (node (lf 16174817457) (lf 102266124582956) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 8781388844198808289288) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1062950678135930916) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 837748700628860944) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897448) (lf 900825483691229248) (lf 105565532897448) (lf 105565532897448)) (node (lf 614427) (lf 6272631653468280750094) (lf 614427) (lf 614427)) (node (lf 3490073) (lf 1062950678538584106) (lf 3490073) (lf 3490073))) (node (node (lf 12282306727) (lf 837753101628162072) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 950356287525617672) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 104464611000356) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 8707718984583891894322) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1044942878038360132) (lf 1204359)) (node (lf 57727112224777) (lf 8855392002071987912728) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 14966734898) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 97867943788586) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187435657) (lf 878301994170105896) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243151) (lf 7822239234749645635624) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 129756532932668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 130857722298476) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 7600896327959819272246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680007) (lf 8560081958509419560968) (lf 680007) (lf 680007)) (node (lf 2056315) (lf 1153035864822644772) (lf 2056315) (lf 2056315))) (node (node (lf 1532059) (lf 8855364976076177129488) (lf 1532059) (lf 1532059)) (node (lf 4362575931) (lf 927851479636213832) (lf 4362575931) (lf 4362575931)) (node (lf 1826975) (lf 9932603412) (lf 1826975) (lf 1826975)) (node (lf 3326251) (lf 1153049059365027882) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122437) (lf 3187075) (lf 140750239547452) (lf 1122437)) (node (lf 128105521160357) (lf 92369580261406) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 1004393987374891044) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 129754184122416) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 94568939356204) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369614) (lf 864783495485456424) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 140753462091886) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 765702100633337892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876933) (lf 1597560) (lf 10268876933) (lf 10268876933)) (node (lf 11437512780695877238806) (lf 8855446061760190873654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023623) (lf 1098953083654209544) (lf 2023623) (lf 2023623)) (node (lf 17248952513) (lf 1062950678270148646) (lf 17248952513) (lf 17248952513))) (node (node (lf 999903581552459926) (lf 7822131139562495524888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325111) (lf 13422755912) (lf 12819325111) (lf 12819325111)) (node (lf 1876163) (lf 792714902304587796) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 1071953475719888944) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 79172890812432) (lf 8707800055974254477374) (lf 9597689991)) (node (lf 15772000427) (lf 7379535385880762466334) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 1099000915631702052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 13960151120) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 864793393975787578) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914660876304) (lf 8855392010868080934952) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353737) (lf 129751499767816) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 1153018272636338212) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282224791) (lf 8855193839290336739344) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 12482871354) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 91268994875406) (lf 14564368585) (lf 14564368585)) (node (lf 3326217) (lf 792726996932493354) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 94568200896536) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695665) (lf 8855446078252865290324) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258149) (lf 936830091722719252) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 1153052358302613552) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926082057) (lf 10200834072) (lf 1153055658985029712) (lf 40134926082057)) (node (lf 59927477723173) (lf 1080950779504328734) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124497688531386436) (lf 950367285326413872) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 127556100358206) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 747672308961034248) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 882795691481989156) (lf 16443662549) (lf 16443662549))) (node (node (lf 119309428007049) (lf 864770298393133072) (lf 119309428007049) (lf 119309428007049)) (node (lf 1531963) (lf 109964048269376) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 8707601871202370748430) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 936842186350624810) (lf 3473695) (lf 3473695))) (node (node (lf 127005875314855) (lf 7822284261949826400280) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 1044957718224109576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 129753378816036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408225) (lf 1153035865762168882) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1098992670636671056) (lf 1335435)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1826876) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 114360618450986) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379382255801213173892) (lf 92369916100648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 837761894768394280) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 1044951124778221630) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 6272640672762163413028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 14228414548) (lf 12013756563) (lf 12013756563)) (node (lf 7852236851) (lf 102266795671606) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038938879508502) (lf 101164197052424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315707) (lf 1153051257985663012) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 116557896908816) (lf 12550627475) (lf 12550627475)) (node (lf 1423172670715281452) (lf 13422395464) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1585320401457348696) (lf 129752305074196) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 8707664940288851722288) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1220741) (lf 1597475) (lf 140750642249788) (lf 1220741)) (node (lf 128105521160329) (lf 774706005379743774) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013061) (lf 1004399484933111844) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 12349489202) (lf 1925227) (lf 1925227))) (node (node (lf 1417355) (lf 1080971124496269356) (lf 1417355) (lf 1417355)) (node (lf 35737416605737) (lf 8265042157312772997160) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843418129) (lf 1153002877594271752) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 8560054952304818077732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 954846693886673028) (lf 83572547584016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 12214796342) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1153025967338799112) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1062940778772791334) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 6862945483724127797272) (lf 303139) (lf 303139)) (node (lf 864796144299327646) (lf 1080980466318344268) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1892547) (lf 801722101559345172) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 9002866888664269963312) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134610055) (lf 878288798956634136) (lf 8781713133058793504830) (lf 10134610055)) (node (lf 15772115115) (lf 102265185058846) (lf 15772115115) (lf 15772115115)) (node (lf 5302231115) (lf 122607895887910) (lf 5302231115) (lf 5302231115)) (node (lf 13429734148749317144620) (lf 16376070260) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671497359) (lf 107214866579514) (lf 10671497359) (lf 10671497359)) (node (lf 11879686313) (lf 1008898683561574440) (lf 11879686313) (lf 11879686313)) (node (lf 1080987069898670280) (lf 6272631650169745866760) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 7674647265562168016932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13745439023113) (lf 7600833256674315042832) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 8855392020763685584954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 12349194254) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 8560081977201117233194) (lf 3457297) (lf 3457297))) (node (node (lf 8412490009117514285188) (lf 8264961083723387158552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922736) (lf 14228062292) (lf 140750441922736) (lf 140750441922736)) (node (lf 7852564549) (lf 1153025968144105492) (lf 7852564549) (lf 7852564549)) (node (lf 3391829) (lf 1062950679075455026) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869320014209028) (lf 774708756708950046) (lf 1153052362329145452) (lf 79791760605869320014209028)) (node (lf 15906218155) (lf 8265096195010743402526) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 1062965522348212272) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648379043718709326) (lf 114362363281476) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1225023080250851336) (lf 1080973874818842696) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 132503030800529) (lf 1080958476085723180) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974708232082422267924) (lf 8781397851398063046664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147507) (lf 1098968476816998436) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822186296669536392) (lf 105562780467216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33539064487979) (lf 12885524544) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 792711603769704462) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 1098971775351881770) (lf 3195173) (lf 3195173))) (node (node (lf 15503515783) (lf 8265042148516679974936) (lf 15503515783) (lf 15503515783)) (node (lf 954873085387358340) (lf 140752454795278) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 96768163708966) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 104465953177660) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 130854232637500) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1008889885857775640) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 14966620196) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 114360350015526) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370119) (lf 878307491057238046) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879669927) (lf 123155906297886) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 122607492366386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 130855843250256) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940559) (lf 116561319460940) (lf 14026940559) (lf 14026940559)) (node (lf 7718002739) (lf 116559775957036) (lf 7718002739) (lf 7718002739)) (node (lf 972894631594852500) (lf 7674611221371986198536) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135805928259766) (lf 1153025969217847332) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2080595979) (lf 109960827043856) (lf 2080595979) (lf 2080595979)) (node (lf 105015911276715) (lf 113262583201856) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 8707718964792682594318) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 8560172049193664806954) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1099008063799459948) (lf 1089541)) (node (lf 101716168335497) (lf 7379454321087469649950) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 15571083368) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 97868346441776) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1138699) (lf 107213658980392) (lf 1138699) (lf 1138699)) (node (lf 12819161231) (lf 102265856147496) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412361) (lf 140751650029648) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 7674593222366639472676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704425491) (lf 15033983072) (lf 5704425491) (lf 5704425491)) (node (lf 7852236837) (lf 1008906378532192310) (lf 7852236837) (lf 7852236837)) (node (lf 1777815) (lf 140749837500424) (lf 1777815) (lf 1777815)) (node (lf 17248985325) (lf 1153014974235623462) (lf 17248985325) (lf 17248985325))) (node (node (lf 10551960965571011592206) (lf 131951059927056) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576148511) (lf 954873080219074632) (lf 34638576148511) (lf 34638576148511)) (node (lf 140752589668568) (lf 828752501322055700) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195197) (lf 1062950678941237296) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 1062977062656868412) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 7600878300367170224158) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668971721) (lf 122606552842276) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 129754318340146) (lf 16846266603) (lf 16846266603))) (node (node (lf 94567664795780) (lf 900819991971561526) (lf 94567664795780) (lf 94567664795780)) (node (lf 62125695672337) (lf 1080956277062467624) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901283135817486237712) (lf 97865662087176) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856689) (lf 792723698397610020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893331) (lf 8264852992934283558928) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 900822185156345914) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 8707800026287440527368) (lf 6510288969) (lf 6510288969)) (node (lf 3293443) (lf 1153025969352065062) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 8264898033328603856920) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 983116) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1153019371074240532) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 8781587024572645507120) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7305658333200028598407) (lf 900803493189935128) (lf 8707908145663846449220) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 8265006123018195828766) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 1004417077522071594) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 15570108476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892706443) (lf 102265521111098) (lf 13892706443) (lf 13892706443)) (node (lf 11879653521) (lf 8264961094718503436332) (lf 11879653521) (lf 11879653521)) (node (lf 1080987069898621072) (lf 7231862342004387381256) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896691) (lf 855785095276511268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853262856) (lf 7379517363785671557136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107875993) (lf 1080966173204283450) (lf 101717107875993) (lf 101717107875993)) (node (lf 778315) (lf 129751902421006) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 1153019372550635562) (lf 3408153) (lf 3408153))) (node (node (lf 10847144912192706764834) (lf 7822257240352062128152) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630403) (lf 14966390792) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 97867541135396) (lf 15638241445) (lf 15638241445)) (node (lf 3408215) (lf 1062947375842558002) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1044939579503476798) (lf 1335429)) (node (lf 57727112241161) (lf 927825094175735832) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 14161412144) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 107212987891742) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243175) (lf 94569274638376) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967695) (lf 116011227922492) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 130857453863016) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940553) (lf 13087211596) (lf 14026940553) (lf 14026940553)) (node (lf 837769598262853778) (lf 131952938975276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729159) (lf 828759097586614280) (lf 729159) (lf 729159)) (node (lf 13872496543863466164312) (lf 1153029267752779812) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302683) (lf 79172890886160) (lf 1302683) (lf 1302683)) (node (lf 1126004372998078618) (lf 1080969471739166784) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778271) (lf 96766955749396) (lf 778271) (lf 778271)) (node (lf 3162411) (lf 8781587021274110623786) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 1044939574134423612) (lf 2483200005)) (node (lf 97318121808009) (lf 8264898036627138740254) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 2097235) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 107763951239216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1400971) (lf 837764099630121004) (lf 1400971) (lf 1400971)) (node (lf 855780697633505422) (lf 7822284270745919422504) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750412305) (lf 140753058463827) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 6494019616045590200356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876947) (lf 16107044931) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 113261912113206) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1044909887320457224) (lf 1827015) (lf 1827015)) (node (lf 16779215084) (lf 1153018272770555942) (lf 16779215084) (lf 16779215084))) (node (node (lf 86441664369572064459407374) (lf 7379409281792660979736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 123158724870216) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 936845484885508144) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 140753326932028) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 819742001653530654) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 1004417077119418404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1507388) (lf 16040943819) (lf 16040943819))) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 8265069178910537269288) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 107761266884616) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 8560081973902582349860) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546515) (lf 7379454313390888255504) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 1008908577555447866) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 1153049057083326472) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761))) (node (node (lf 3020234789) (lf 6862963498122637312024) (lf 3020234789) (lf 3020234789)) (node (lf 106115691389105) (lf 123159127523406) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 1098979474081218580) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 1153049059767681072) (lf 3539277) (lf 3539277)))) (node (node (node (lf 22541666230281) (lf 1080953530968047640) (lf 1153049061915164752) (lf 22541666230281)) (node (lf 33538393350181) (lf 109961766567966) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 116010288382000) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 2097212) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892837519) (lf 105564055633984) (lf 13892837519) (lf 13892837519)) (node (lf 16174686353) (lf 105564659515436) (lf 16174686353) (lf 16174686353)) (node (lf 1990867) (lf 1153011673687425032) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 1098979475154960420) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462601) (lf 7822257235954015617040) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 7600959383852160712768) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608356753915930) (lf 6493992582353198022670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522841) (lf 140749837778986) (lf 3522841) (lf 3522841))) (node (node (lf 11342766215) (lf 102264782405656) (lf 11342766215) (lf 11342766215)) (node (lf 55531042086981) (lf 1004399483054063624) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547845) (lf 107763145932836) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 9002866889763781591090) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 140750643200068) (lf 1335431)) (node (lf 57727649128457) (lf 954846691940007960) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503777927) (lf 1728696) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 12349423658) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 837761900606865448) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583345) (lf 8264961092519480180776) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 134155384815676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 134156257230956) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 113257751363619) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 7822257256844736544822) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 8707655911099364409352) (lf 974919) (lf 974919)) (node (lf 2056435) (lf 8707908128071660404772) (lf 2056435) (lf 2056435))) (node (node (lf 10671579283) (lf 927820696129224720) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 954873077803089992) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 104463537258516) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 1153051258388316202) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 936856480001851452) (lf 10000343173)) (node (lf 128104447385737) (lf 6715389548831227346974) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 950352990869733412) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 130853695766576) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624500363) (lf 1008900885470511148) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731336846) (lf 105564391079976) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535388905489) (lf 78074452492296) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 7010528450110397169700) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295441557) (lf 7379382255796850196496) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503480342) (lf 1008906380142968886) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1630359) (lf 140746615652360) (lf 1630359) (lf 1630359)) (node (lf 17248821441) (lf 855775192826740774) (lf 17248821441) (lf 17248821441))) (node (node (lf 999903581552459918) (lf 8264852997332330070040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911309471) (lf 1008919572671742028) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 7010555462912068419604) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1098975073886765104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 107212048367632) (lf 8781587032269226901566) (lf 10134560903)) (node (lf 102815948431499) (lf 837756397210255390) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 140752454975524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 15570763880) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87420906365063) (lf 900822190994817082) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333661712) (lf 954855488033030184) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085524113) (lf 134149546344456) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107210014928) (lf 828760198977306660) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159239) (lf 756683910288834576) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 7822347331036307374138) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 93468018163726) (lf 14564368537) (lf 14564368537)) (node (lf 3375377) (lf 7010555475006696325162) (lf 3375377) (lf 3375377))) (node (node (lf 125905692565637) (lf 6863008534118911098904) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115624272048) (lf 1008922872817385556) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 1098959680723976212) (lf 7852630117) (lf 7852630117)) (node (lf 3539279) (lf 101167015624754) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 8781713156148537688168) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 10603823134) (lf 11879686315) (lf 11879686315)) (node (lf 12249124504285802504266) (lf 1004410480854859824) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503521126143666995278) (lf 129755123646526) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44531361898505) (lf 109964249628744) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607917) (lf 900814491527741484) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632900) (lf 7010510420318724866056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 936838887815741476) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 7600923328666862616592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638710399027) (lf 927847081589702720) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 765690006005432334) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 1044928579018129450) (lf 3490079) (lf 3490079))) (node (node (lf 127004935774343) (lf 864774699392434200) (lf 127004935774343) (lf 127004935774343)) (node (lf 125908377215173) (lf 140752454746120) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 130852890460196) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1153049059901898802) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 140751448506448) (lf 1597579)) (node (lf 92919941079177) (lf 1080947481506611224) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 14161674320) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 127554758180906) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454313395251101828) (lf 1008898686447255592) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 7822257249148155150376) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 1062965523287736382) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 6494001601647080685604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 864791189114060854) (lf 3422855189) (lf 3422855189)) (node (lf 1777875) (lf 882806691161735176) (lf 1777875) (lf 1777875)) (node (lf 16846250171) (lf 1153055656032239652) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 8855446040869469945872) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 8265069196502723313736) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 134150351650836) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 1153019372953288752) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1351813) (lf 878285499884830736) (lf 1044949469739221052) (lf 1351813)) (node (lf 6789194545579406164104) (lf 94568603549726) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 950357388916310052) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 11945869362) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187973) (lf 11544059948) (lf 1187973) (lf 1187973)) (node (lf 26941055115281) (lf 8855337967672552390696) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192777) (lf 90169080578056) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 8707628904894762926116) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 6198817656675055681552) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 864793388137316410) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 8560172030501967134728) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 1071947978161750054) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 14227767372) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 7010564470111323176980) (lf 1892515) (lf 1892515)) (node (lf 3408201) (lf 7674728336952530599984) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208351879) (lf 774708756306296856) (lf 9003074061943710777406) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 7379562407478526738462) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7181279307) (lf 1044957720237375526) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 2097336) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124972175) (lf 954865386523361338) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 123156577386536) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322158224) (lf 6493992579054663139336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464106941382832) (lf 8707664933691781955620) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1261021641035644936) (lf 8264916043329066860560) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651826838) (lf 116560715481146) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 9529950222) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 8707655929791062081578) (lf 3490065) (lf 3490065))) (node (node (lf 1026913085091496068) (lf 8855256894083166552088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140750441873584) (lf 1080987063925211232) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778560549) (lf 1153049057888632852) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 1098979476094484530) (lf 3424597) (lf 3424597)))) (node (node (node (lf 84122371432583) (lf 878296495940796446) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686309) (lf 8855392005370522796062) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556295) (lf 1071972721602969648) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648378493627318350) (lf 129755526299716) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1225023082331250702) (lf 13423108168) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 132504104607889) (lf 11543347244) (lf 132504104607889) (lf 132504104607889)) (node (lf 134704738771141) (lf 6494019600652427411464) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 140748494700580) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684850667656) (lf 900799095412162576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 33539064487963) (lf 7822347334334842257472) (lf 33539064487963) (lf 33539064487963)) (node (lf 1663131) (lf 101164599705614) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 140748897353770) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298439) (lf 8855337958876459368472) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026930679425286276) (lf 950349691261059092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 97867675353126) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 107764488110140) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p32919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf2a8ffc095217947f62c88739239947ee85c8828a3f3022c03f8024a3ef1cd48fac2ff07bd47ce379870c81a316540c781b301ae0344084916b02f143de27590f6a3e313a41f684f6a3df00d406351e9a3d20cca3cfc83b0f3d4596274858521261bcc8b251ed82a602ac01251eb8e1a47a688b879ea3cf101c3f2c83b0fca14728f2c7fb0fee1ff441688310ed242541948162a3c713ac09b85098aae14228f0c6f10e19477e2c884d50ab2168a8eec1950779476e18c8de8a3b304848ebc5850de645728eac2cf1c511ed63db87b48fab208c3ea51d38156031a8e8c07102cd473e3809098a39b136c2d451cb8e6e169a8e4c54d0c321c428e3c591236d47161d483d68763063c1d851c18e3647028e1c4ef0b0547061da838f07220c2c8b8518d89d646328dfc4c100e233428ded089004946ee03f91b9817245aa8dbc155077642428dac3af07b546ce2698498a363145c21751af87da39f28d6c6650e321ca28d5c595075a426a8c1c7ab0f6620ec3fe87710ff6460c0d447798f6e1de28d4c3271dc5469e0b191a58fee468e4168768a29f453c0d451a18e361caa8cfc7ab0f6620ec3fe87710ff606a42b2859ca33b0c7441d879f066546662ca9198a3371d948ba8162a3330ee484d514b8b2a0ee48a5519782860e9c8bb517fa2fe1dc28bbc54b0b1606248c381a88eef1ddc8bb83c8a32b13ac284519380d2059a8c8c4eb0a09463e3fe87faa31b04dc284518b8c8a1abc89f518982320c3a8c3c18102c546160a09162814b104429d40a38146002405251838a2616728c0c3051fc545fe41d87f2876316541d881550369035e0a980d68333066406881b2a2b315142749158a2fb424c8bdc3c722f31fec8bbc7fd0f651f762748545028204ac0b187650ece20ec41c87710fba06a42b284faa2eb04840d15173826e068a8b8c25d0b9945be1db8155213545b62a5859ca2d704d40978024a2d316442d35167881a115a8adc54509d216148ad5165a17613ea8b1c58f074606240d4515b8256456a8b0c43122bf1f743dfc8390f7d1f7e41687dea2bb13a429f915b89f642ec849515989f6058c8abc7dd10721d9a8aac7fd0eed454e38691518ff61ff4418514f878e45363b8883b0f55452e0a4909aa1d3164487441d1806607428a4c5550a0d451e2a881668c27184c308853aa237071c309911a823b17042e2811d0629451641891438ffa1db28a0c5e30c6544fe2f08672a27b192c057827d04bd4436886877c902f072c40b513b8c8644e6054824ca26f0d4429d51358f1e1dea899c1cb0dd60c4a898c1cb0dde0c4a897c7830ef544b62078456a2571904331512984ee097a890c693224120063498800a24f1044012512587c613d41fa51238396005418950838c86420a890c63f0cb9447e2aa853aa23b1784319511b80ca0802281c0450a0544660cf819d0049445e41d8826904b1e4c3a290e68e7b1cf400347418e82001a40ac82510290b663cb82d8a10b0714842476f82ce1d363a6876e900318fc2fc880083bf07140ef48018cba16b440888351001077e2f381dea22b17b4889c1c503bd4446030853a88070f94201510f9026443641b879883b707140ed4817823243ca3a5c74b102d1e0e41a878283b3071413081d8a217071402385f303bd44260e281d9807e07623c3c1c50be200fc0ef473f8f061cfc408865c8e8b1d143c348078b5a1d2c40351078c8e19242c151058dde1cba3d3c2d30f2f1e0c41a87968e87173401281ff0b9a0094382815706bd0e763cc87430f4e0e72881c7850f2320dc3c85101832a0e3a87fc5f121fb071487e41e1838a078287ec03f03c143ee1f280470be60ffa0f3c1bf03cd43e60e285e703b51e3e41a878ea1ef155428450f5904a1eea879c6eb062943c611690ef838a07620eec1c5008e17cc0ee477f904a1dfa876c651016e097a875c78f106a2042874c5530b49439e0e0804f03d143963ab90e390761dc2870c6eb0df1437e19c836ea1bb072c0c881950629436e25a861920d532ee193832b1975436602685fd03d1435e1e58a6d905620b43d74a339466289c536861b14d5435641187c2a1a716442ac84d70b49035e06b90cc9467434c51986191461434e30e861f151118ee36786398c7616bc31c50d18b2213ac2a9853aa19f08341028ce8a19b063c0d950af8b2642ba63bc1bf037a070474e4c7598ee31d429d50cba1961a943519020a1973e9434f8fa6a193193434750c78726431638f871d0b99430e85481bb08b30664012445388b2148c229450387ca140c2f78402a18307142f981e08c9b193c3268582a17f06440c98024a17b15740bf50bb8fea42e641c87dca16f117423950b588ce126a859c71b216309441c850af881a1262856c40d0b22132424a438d8e361cba0c0c77110761d920bbc1810a4e05da1c5c38d0b020e2a855c5f90c8619ea854c14f032e06ea853c1d50c5a0902852c5e30c61428e1ca83c6a14316e42d7909f818619ca84ec6690ce2173284dc19b036942661828332a12f026422a50958aa21c32847c3a5211d157e34c8695208d1436274850d0abe13ea849c58b0a7e16142ce5091831e06d2847c145035142362c584c50a961682845c5870b1612ec2ccc54b0b31422605680b10b05421e2e285b1210b010c0f0508383820de4125508182320c4a83fc1bd03a1) (ReplayFast.packedGroup 6 0x4adc8a2927e8ff71fec27b52bd8a32059a95dc035018e004c04e52538de2494a248c64d092211aa95cc12b25214ade0a18166a56b101c24252b38c321c22860c15721814ac60708112a55f1bc439750bba17613da956c7f321c6069a955c3ed09f211c43e6c7cd0fc14a462c29290a55313e485c87f50b351db62c483ed0eda13e2953c0d7017e041c05c90cd254b053c01252a38a960932950c52721994a7e2839195253b17bc1ff529ba3f613da886d07f221a0b6a94cc45d09094a5e2b68484a52b175483f5293832a068a948c59b0fea42e4890528f829e047a1c0c3810add4a363a385aca51717941ff52698cea07b415b525d83da0d7a920c619086144e63f8913923660fac378850a8ec707b4122473d8e7a1d8a8cfc1672346467a906c70f0a2e10a28d9c6190e25467e3fb824ca307438c8aec7f3049944e63e087f10c3210a428b8710a253117424151218de613ea3a8c04507fd1d0606e920c824b00a409280770e821d4286cc40d089d433e01b803b0a0d430e02d853aa1830544012483b8b1a49a241cc4eb248120de2c5919e906b162c8c1482d8b2a430a415c55d24b9208e2c2915c8fbb163c3ee481d807e430240ac329102905a615e81689033164c8d941d18bbe0742409c5cf2241203e0e49128900b06fc89c47fd8416433a2d0c20f21b106ae2c781aa83cb06fc0f2424d8b1616820f4c1bf03d107060e0824c84930704124424f8382093a125c1c104950fce1f183f287eb0f8c1fa44fd89d213f2242c58d090913ee27484fa89ef13a427b459f8b16167a0d7c58f035d069e2c781a6835b163c0d644838b1a120a243c58d090d1f9e3fe87e68ebf1ff43af47eb906e1faa3a0c8370e811ee641b87b88efb20dc3be4803906e204a3e6c8230f991d76411875c8f1b208c3c647f1905a20aa3f4c8390fd11f2641c87c88f3b20e43ce456f907615ba3d2c83b0f491ea63d4881c8fdf1ea440747bd8f521ef23a9c7f10ea51cf641a873c8fdb20d440c45ad900a16b23f5c8030b5915be3f6856e8fd31fbc2b7451d8fd214723f3c7eb0a391d263f3851c800f1d2400341eb837e07aa944c1450353163c0d4459b8b16166a943c01b06294a16375811b067a0c4a941c18f250305240da527f8e024252847c58f211d46260e59188a29313ac8a451cb8b22472a89dc1c12275035e2ca80d6a19b1654866527d8be24382879c1cb21e542d62c990b487f70f941fd440187ca100208fc4f1023d08060e382008b5316442d445a58b2216922d1c5910b45142e275850a8a0f13ac283446b87d211aa1fec3e507f90ffe1f283fe892b164c24a425f8392097a24bc593092d124e2c984928933164c24c449b8b26126a18ac1cb06290c5e0e583168627072c189430f83960c3a188c1cb062142060e59080837316540dc41b38b2a06ca84dc595213506d62ca81b4a41b0edc906513d839244f2876c1c921d942a62ca90a8a4f702fc05c9279804a45ac93bc14702f149d62c884db0e6616a2939c03b013549c60aa83bb037716540dd51b78b2a46da848c595212149be0958162a4db103c29d526b8b2a035c05c8103004a053c8665269834e15b424245998a96162c0b391a50b31499e3b787fea2ef05048bb526581ba066c1dc81b78b2a06da931c1fb0c29498601a809aa4bf16ec319521989d61bdc90c525b825648fa91ec1a3027604cc8b6442d8c3e10b28b6c0b90049457e2c9840d0a7520561958ee4833316540cc47fb87d611423e1c39f071d1aae16686aa8f77197c40a87ba8f7f101c85b842b0f7e1f223b6d15f08511da62c5916d0ff61fdc3fe882d10621da491e4505a3f61c4a216c4eb00ea154492d851b0a2e059c3b5876d10461ff43e18831085a1c4c1f586f10a0948f62a880750c3e48f22cec58b0b39497626c809502f214dc22b525b89d6154430f92590e221464417883110461ff43e1876d085a057c1f581210a0d49662a880750c3e059c8a28710a4af163c0a081a8a473129c91c525594da0f12929c1212329445e28987708fa3445c3e852518e321c5c2e6524f8b021cba3e0c82d0f8149368d2815ea49319ac924524b8ed220b43d783c6a47b48f40b352498cca17322d3c5910e66169a923d1510e2147362c891cca48b1c0438844f989d213e2921c5950ab6169a920c50507ee19ca910d221079948fe3799158a403163c90047718b1e0f2c3d587af107620b43b8882b035248f628d8710a4770fb48345239880e10ba3abc9610ead207e356882b105a207a91bc3ed08511d1e00387f10e8d48d60a08162a4670814714450989d61422918c2ef09b2044a917c06f02cd48b60bb922b82f205341b652298a6e05e2913d0d50ed51ede31c8e928ec31edc3b04cfd82be468c3ad4ced9a9a33b41048cfc92c320ec3e8416985960b244b0415f82d2144c0af52258e66477a911c79f0f5548860b1921fa3461eba90ec61f0a9a01cc20384ab085d486e3ff87b5079920864118820a4330fdc28252179cf648561e08e6ea427132c857514f8b1e453a908c3a3028245361e3914d22c50d662a88358a41f47ec386520d8b2a05540cd81baa4171bc48d052098e6a0bb41ec51538a92424c379915286b3058c8a2870c86af0d5c29c8358a36305048ac4709a3621c22903c137240b05342ab817aa2df16548b7520381b2044a900c1a9229a)) (q (ReplayFast.packedGroup 6 0x27640a289db0e022d2e1828189074e0ccc3d191552511276e5ee8369137227641b189da965306440d149dba5261cdc8e581a30b524e0c29e858103221274396872b061e195437889db1402473450549db82562ca45a989db16952ca609583051b2127661b18b3d06c626e452289d9166529160c781a293b326e494986f30a8626e41b483630e6e068c2d493830b02064424e872d061e19544ec812b1652290c52289db8b120fb499c93c293b327644ed91cd8b120fb499d4b2983461604395872d03261bcc09593cf16524734644803f278d2ca60a093b916514f3e09585e90df21704348867305064f1e6c893c59b2a0c646c553b383120e9c0a29187251148fe31784d908a5465e06181e09427284c20e8b3c9427284c59989e114a22ce42c28141247d284e3808a1322a6465a509ca1316c94e2e131827104de3de29c3c26904d63eca0acc11702b14dc62dd86f8a6cb010c7fdc5f103c126e61b48ffb26ca26e439b938aa6cb063c9c351b18016006c09e49b986d24d94090836323622f8c59e8bdd0a7e26e49e3937113d946c61b4936506c64f141b1936502420da42a493cf27a24ecc5998a510b0a46c29e8c5490e024ec48cb5371a6e2058a9e7c6f3232f2ccc5af8a81232e28629e2c121278a4f363798bd8a78b2d9459c93c514270e9c543470f8a92284a20dc4e908361f6c3f190b90fca1d344148165083e1c3a9e5c66f05094f260a0918724ad143618283991c7d13f60228402883b2f8c9e38b6a883713a428684fd083a05943b2874d0fca20cc20d441d883a10943f288270e1d26e60a2814313714f1e546919714454f165098a8717b22d940a291cf0f4242e49e18bc29427150c2a88a12a787162427d53c18c0e181429d53bf8d1e0aca828d0510929458625a9160a0a30ab42494ffb87a241447fd93bda76e1cb43988717277717c437c53ad8b1247ee8fd84faa6db1f2423b47cd8b1211dc3e684fa9ff70d8c7fd51a98bc64db2828c36300863fee9b2918907a239341e8839f275a4e9a78fc26904de3d8264bcc971e3e46a47f54f1f863a0c8477f4c979e3e3fec8284c5598aa325a644c66f018d315662a831d19114ede2f693b6a77316248ac53b7850607829dac70112d54ece9ca8a192763161497753af8286473a9d6c3191bf5469e8d3908aa757050c0b14c979cda325c725536586d2065438d9364a7531c6c1c753a79cc20f4473753a58a864e8e379858925dd4e862a1939f8b121bcc38092eea73b0fb427c539b8e022cca9ccc70d272f45442cd53958e0227829c9c70116714e462a887f123461c4428d8162a71f1bb4840538d8dd642029c5c2e507b9325e18c8df899130c9c6f34c5598aa38fa643c4cf0b5131561908dea9883310464b8c470642321a620cc5519120c9c6204c55863a0c6462a4c8b98ae326c18c8c8a9ff70c647fd538984a20e4a9b2c03d027a04649b25387836a053c9c2c03d02794e0e2ac9168a7031e443cc537f881a132c22b537d898a167a9bdc3a5028a20dc1e3537981320d9c0a690bca6974d2c2ce537787f204ec8a453758932148c2d15361a6c2113a9b9c6750db14dc68d187f721254aae005809c8f7b1504955476385ca1d8a003c7bd000d4dbe044802487b30ea41ec536d8bc21cc29b5c4cf0d121b7a904c3af241149be0a0926f21254da6199879f0ec94d9e02c9260a6cb0eac1c753638626006c00680c6a6c300ec201535f87d2160a9aec36305f60f6220dc41b0e1d4d6e3f78006a6b30e7c1ec535785da0eac1ec53558b0a166a8bfd17f21254b0e038861925854d4e0fc8024a6a30e9c0c487f321c64a22937c7f7234649ba9a7c5ed21f918b6313862d0b994d360f7823ea697454493f534980de16628a1c06f264620c48a18166a68f09741c85345819e069a9a1c7bd0f014d062f583fea67f1c04387533d819e4ad299dc4f726731f3423c53378b1242dc3e684f6a66b1fc438853338fce20c2981d303034d1de63bc8832a66320c4997d18f0b394cb609b8557253d4cae33583fea65314d422b5327881a124a992c085029605e2991c61b0e254c8604a81768adf11742b7531f80820ff298ec53902f54c6e2039128a553161429f84b307da4aa206dc0db00494c660dd931781c603a40125315a17e068a989c40725b51c26039861f0e114c468bf859aa61f024c0bb41998292066406b916aa61b17cc201530b8e02454a984c0cf01f94c1e3ff876101f94c163ea87f8a60714642425301894244a2282c6f30a0a13ea97fc3a703124a2297ec14b24f14bee1d391ce81a3052406852f98c8a19ca97bc3eb0de2464297ac04125994bce2be872ea5e30fac239516187da16248b084f8a5df483c27d52ed80820ffa975d1a325814ba607590cca5cf15642d252e587d6048428352e38242057a970c54f0de2142c1f592bda57a10aa0fac1f50e0a185296fc03b01391dd60a0855108ba033c0d387730eea1fc48d187d502c61214090851723c2465296ac1950e364b5296ec14125b7033c41d52d98faa1dd2052c05d01494b5e9288582a5ab1cb439585830bd2192433952b98a964ae2969c16325a3146c38652cf8ada11ca8abd15702bd4b3684480c68a3b147486a842ea5971bcc0958358a593154c2d152c78b9a1a06232868109254b16401880aa5874adc8a29244a5831dcc3e9883aa57f) (ReplayFast.packedGroup 6 0x2aca1354478c860702a13c103284d511634d94438bf21882a20c04f287950fe30185930c8a1abc347543d8bfe07a2168c64305a150ee337873aa87302ac0785437809e17f40f454358b3e09342b0850f09094d5629f9354a623161c988543383d250c6310942f8fde1e2aa13c05501e10b46054942705a144d689a81c0a85b156c8b44d0f84260854687542b805641faa14c44121f5509e9c081c09b77509c6dd83251dad509e18d83191b4d50961d98866a847033c25791830355508620384a70909241648389050049507e17583d6a83b372c774831f1fb52e865d08b9b094e2ee2a0dceed063e3f725cac4b9172912a625184a917312e5625684bf17292e8625084b3174105ae02b816b01415066342841309254c262529308a82f151c253859aa82b151c12648018b9e200209cc557011604e40bc5413826e155c28391950bde02fc05c83ff012a4bf40bc54118076179422283fe9f47406c7d186a12031503e30d86191579503674a8e370d423a3aa05c1370a0d50267758d23040e3ccaa03c2ff07b95016007801d018d4fde13080c699e717ac2f7873099b733cc109820d042e336a679d3f7042a082467953f7a7ee337a7aecf5d1eee3be41318fb09ebb3d74132826f1d793d7676782691eb9500e6698e09040e37ca050c03701415006082811109294ffe104820d1d8d4ff6357911c91f7248c30c88faa7f73d5c76482691f553e0e7c193fb1e0609cc77953fb84de09c48184f839d923eec13a8faa922b0df47c148fd922a4fec47e84b911ed4fee25f84b31219245649088fb09522452573cae7060a2baa457c7610ffd22b64568305115d4fe60668370a72f4e5c38853f7841e3a7a9fac22f21dd3fe616081cf1bc93e767cf8ee304e23fe276fd3f527ee3e741318edea7ef099c1358ec2a7eb3d947a982711d614fce2f681daa7e3154c8b453ef8c0a1c1a9f6c44f047a11429f5c3b307b94fa633586f70e514f9e317937ea7cb149c1d99090a7c7161c2cd53e18e42160a9efc5870972166a9eec0d726714f6e07580e500494f6607a8d6aa7af0a7412153d58a961304038824d234a4ada9e9c7f72115001e00383f4a7a3071c0e28242a78b010c0238506811b023401f8242866b1fc48d193c4838706fc0e18334a44f15549bf44318aa218640388167244e10c29e7c55102c54b0e2a892c2a78b15449e2927ea78f097423553c5a4a6058a97dd09d0e5947b652a92fb2122063c0db813b23d94ef61288284a77313643178456a76f119c01253b38932125c29b857f03754dce324846aa6b7155422b533f807a0104283533b8bc2090a99cd0bf2479116652a81b9036e054c22c533381a6036401252fba12229540c7852702a606dc28380ab00820092965c08d01020092952c03f276d4a3e40e8242a51b152c2ce526b8b660c4291fc113017e49aa907c0970225479e3f78780a2ff4d6c31049fb8c5e1b7a4dcce271c560df4709470fa2fe4a2220ec5d520fe44bc0f440cd883a27ec1b480cd0e1e26e48f386f30b0a04ac27d90b910521f8c3a692d2a3cf26e41b4841d13f60d8c9ca9152a3cb26c44f751cf8192078c15951cd8b821be28cec097247d36466c893c5063e0c6c6f54d919b2238fc1928de693730d8c20e89b9148a4a4c5998b5f13622a028b6c03f27793e668f2859c883b2f744dc929308392f5e05f916c883b03344dc836906c6288c59e8a45025610724fdc0cd13720da41b189fb166e286c5eb812b0a8a2914542929327662d8a5aec0c500492d6e9a183f2832f065c9474b4784c63e62598c3a7028a049c0c487a322aa06ba509c14f235527ee06689b906d20d8c4fd89dd148a26dc4d8929313d127ee06689b906c627ec5098a4514f929560a79090942729541e88a13166129560958da0942704fc0a19091149527ee1b480cd0e1e0d8c0d2814113f62954379812b22b2058c2b2876521c6284c92b4b31a7264b2a52acb3113622d6a4fdc9b92525279e31089e580ee20363a9880c93c7123c27149db8942117424349d98cde1cb24d8c12713ce4bfa4b7c251071524de8ce876490d3054c952486781ba06da3f3c3191b7d1f361d583dc8f434ccc38846e38e2e0c422fdc65526e5159e2c691e68a3b1634203851c883703bc0db43f187da3a02066c36306d226e44ec89db12de106c18280cd02564a4c0d18191061e3642066c41b148a03321f7d20f09ed049e0a292fa819b1bcc2a184e90e021cdc5ae81a30b524e0c0c18581093a1cb439586550bd21be43718567135e219c434893713f6163c0a283a70b12473c3d087a30f3e1f2485c91550fce209c23c8477278606bc99f83f107de117c2308127019a17ec94645678b521274379854309d21c048e689b10b1e05141d391cf0f461e7c3f38827080e4cfc5028619190e282220dc543148a4a4c39b81a30b524e0c2c0849d0e5a1cac32a86f10836278c8e689e48837150c380812b02862d1c52a8a570836159c3e64b478a86163c20d93b9168d25be4dc896f16bb47f439b81a30b02030c396872b0bd21be45abc5c10ce52d2e0c8846b0b0525be4dc8a4512de2a025a4c191061d25be39b89d9028a276c38089b925264e0c4b78b4b1691279e8aa87a292df45a429e85a9093a27640a289db13724a4c1b4933913ce25bc03892b70eca438c4b0931316ae321c9618b5ca673))) (q (q (ReplayFast.packedGroup 6 0x155ca6c54f180aa00d404f495f909e257c06290bea9df15740bc817b01320db2a76c19103960c5c2e390bea3e7150c8f954eb832a0ed4a6949938aba502c09b844102f11fee25e84b90946264a03ec5430de64e8c3868121105205e485c85370ff501ee03d800100f91c2e38585110e2553a62c485430c320fb494dd29b0e2547ae38091eb024d04e6a05918d02724a72a73cbb316762f6c38083eea3671bcc2c4854309f64e8c85c8701105246cc59254e5829a024ca71c36702fd538607390b4a9bf22044418024a9bb052c0438178a9b7096c12880c6a9b3502c8c686f725d90fbe2a6858907da1bcc1f751cd8b624732a6bc689215d53561cb82c50789534e949803d299153462ac84c90b49533e0ca839101724f1aa66c55102564e8aa65c71b032a0ed41c783090279532638d90b30722096c06354bd85de07b4a5e520f89b2483aa63c2c3072e0f12a62c4d10b4a148c29384950afe06ca9cec5892739530e0a98117004953062df81c70392171434782b09383186c30c89c0a97f0e8452854bd8c5e025c8ce8243011a17cc8cb54bb8a9a1fc43e087110e26145c37886f308522864865c3eb29352fa65f48c5a9f47432c7d154b98aa248ba8b0c54122c14afe2a892bea96f1544991476d8a821db2a5ac5472365311e3258c46a8bb071ca2e4ba1972a2e82254c4ad09514e1e1319386a7fb154492252b78aa24ada9b3c22526cd4fd630193fc83a300e49fa41bd837a0742a59d0e324ad46ae0a491aaa963154c28354af8ab6472a90cc555243152ae3bb81aaa76f126424b8415276d447e275911ea95313ac248c583016a1242a10c45d2841529e72883c11c51219e0c78866a84b063ca1248998e6e4fc2168c2d123ee3cb494894af113235361f283e70b7a16d42aa8d4c913347dc16894a9018652aca5285c3003e097c79688fd294d0b462da8011018652ac0f094a50b86007c12f91f71e5a4a4407985bd021e044408383df07ae52bc16884cd0c62091c1d7889885a30efc1f283e90b8613b41f385bd0b6a1a3c26e8555229211548c881a10c661c842c1820328de0b42a57c0110b8e008c2da813d0df252b6a49872ea9571cdc2d4811107bd52a61f483e72802124c24a82ad07ad529e70e8e651d0a09b446054a585d65282948c3e50b8e16d4a0591f7294a1c6c7969290a94b0f94a05949f8b8e16d437c949ea947409c80283271dd952861d583d69dbf16f42da863719b618ca44cc0190b7a08042da801103c2171c01183150b86007c12f87fd151e225444c83051dbd527ea4f80110b6a465aa4fc5c70046527618a8c54a937154c8c84eab87ca0f9c2de85b50ab2135c6a6c44f08a2025c3194ced9a9a33b410782151d55526610087fca7c3164ca4452918df21cba836d06b1f861a5c8364f4f8a924a42796c5c30b6a427a754c5810e5935366a68f4f040e3c6267cc3e507d213b49f0919091f723ec4904cdb89b243623feccdb1e5a1ff4754821119f1525e1f283e70aba1152a4ac2f507bd524e2c081a2a9230ebc1ee48b991c622840088023003e006445c94750732073c75a8ee51db20e0c1b883af1de5523ea4283dca91b1c6c3964b47968e3b62a45c55d07ca0f9c3179096a9130fa42768903832a1c6c2c148f99206128425988f89207240c25388f6a817155ca05548787d213b40c78582a1b30f941f380950aba1142796ccdb1a2a3b3c1038f2c98e308c487c4c65a54a3642631c0cf1ab5311e13c8672987b0c1471f4c2b83c20bc48894c0d922624041f6891e901f02bc4074b0188ce125257ac4d10b512bce26590d892bb07b41da835e92b7164c2c8895b12ba2c042558af492bb12bc2608af292b7164c2c8895f12ba129c4ad4bfba30606b2168cc1117f630341688c2a987330f46238c6504de30e2623c265188d30f66388c3d04d2318aa42c3ab2279520e2c98591021e138aa40c00928ff004c063547d808251ee2f58402a8f325e45bc84b716e14d36040934c9927315c64d826f19051a0e34386830b99319e0f6835c989f313c63382691925317e4b883a712d531462c9859109c530d60e581c907252fd6057839297d7304460e826f180d16860df85a097d32fa43688c6118ae081c5fb4be997d630d4628820f17d12fae62f8beb04122fd262fc207042a317a9b3c10d26cd51de41b83caa8eb072412f85c30049311e1318c46a8e7486c8495471874627baa37cc07185209c4608546d85420e4aa35d12f03c951a60c49256a8af08aca2b54678b7219caa32c5750ae642c2a27c25504a65174a278200a8c71824a2f54618c1e0802a2fc6c3223951762de81fd0049516e02c805505654d4e1299352a8771caca1d872e94bf29941f68a5ea8b3252ca29c3a312e151360678bfa98bb1654a298c5d18db51345344c5da8a62c82621cc6d18ba081462154578c12302602c820097cf3024603820717cd316ea2b8c5b17de081c61e5457a8ae08141058be8a8af2fac1088c348cbf18fc32f545588fa42aa9c0c037013d0b5e9c082d698f731eca2a8c350426317aa2ac20d040a314263dcc3d18f6082462d43818ae627621bfc37f0701514e2ca9453163a0e8c52854538b2a0e841d28a5ca8a315d42b9859527120ef2a27c0190b9950f6026943ca89b0e9c5a2544b815207020f5c04d03d5509e2c98595284d512608389e2a84f) (ReplayFast.packedGroup 6 0x21bc38d872d071e19ac18586f88253553c3fb91a30fe6438c09181290282496c59148d18e6a4d72094d54f0fee468c0a0854902512336378886e8b5b1fdc3f885490e1904a61d4925b02ce2674037873526ba2b62091d3dd13c2155487b914907d6050437893770b0e15242ce87f723461fc43fa87c90fe6438c5fa94c30312069c4b588cd11a24b4c0b3870d0e16048c09486ff0dfa16b25fac1950e6a1bd438d872d0cde32249b18bf4a98705042c385490b3a1fdc8d187f10fe6258487189650976059c386870b00d2145c30b937f25ba2c529eec9e10282496c59951938282553c3f987f721c6468c0d380c92326044a333c6670b994d4e146839092cf12cc25d896697ab0ebc1eb4ba5856e4d4c15a4b23933a28645af814128d20624a5c839f034e2b6406480cf05da07b45918bca9707032415b4b238d120ada3b1c0690ec52c2617683dc90df1cd48d047478e8e21bc5c883b129861c045228121026e2c2409b81210a922f52437c74710de2e424efc4a1170521be4ef8be112622c8ca618a4517b604842a48ba510de5564aae4ba59646530c5228bdb144204842a4955927b92c8e1d884f3148a04849548ba51645555e37990ba93bf2f844ef86f12aae2914a6185492ab62f6c2aa919107ca557649693dd807a4f744d3555b82422884aacc143234d555e37989dea9870ec459d5425831e530c84849df8a92161c522812113be1c043868831231e4f8c25d9425134d530e0db80ab2985277e1d889df2aab15242ce87f70fe2468c969554d8e022ceaaa1d37924551d1e3a38b90aa83161c259954ca74717ac27e4ba58e0215249d18ba4aa13038415b539f8e021c3285dc4b307da42ec2cd530b87160cec1585207892e126c20684e6957f25540388abe93d743ec285474793d61d1a8e2c0950aba537493d51af89764f8a5eacb3b273e2f6a526c4b3130527ae4f58365240e05345f0858717aa04840bb817b0aba4c7c526810f09cd2f562a4859d0fea42e48908bda96c30d940ca871b25260ea48e2813515070e440578277283e031a526cbb317b612cc8d749eb93d62a0c52685870a921c042ce87f70fe2454c3868a7f166b1bc48f149eb93d62cd438089b116c20654949917302422c269d28bd493d7161c2a4859d0fe6438caa0819522e62cec9858bda925f0ebca0f47478e8e2a2a3b1c3630ec524ae20894f68e8f28843a381412a862f84aa787f72346554c9e7474793d62c245108be12a9e1fdc8d187f10fea1f243f990e3028215449e7953302ce0484091812900d22da4496892f125624c45ed818926ee15548a481a7232a0fac06486f10e161c3437f86fd0b5a269c99c81572a1116b602585870976032c23c84730e8e173c22f85ac961327ac510871b032a0ea41c7830b06120e44aaa953317aa13ac9bb92190aaa555c1b1833d067e444c8af871b032a0e446bc825d04b62c24339846b0e5a160c1ea8beaaaaf24840e4825d04b61d0aaaac5512a9e1fdc8d192352aa7048494955518aaa20e2aa6c42508f127ae4f58a8aaa872f84aa787f321c655065b492ff167527aeaa095432a9a27aaaa7c587251955365d98be1028215442c384b3282a16643fb80712346269c91a81210186068ca498191017e0c3c6c881e1254a17c439749eb93d626c44ef554ba10244cc2d985c10ce61cbaaa0d54314422eccaa08be10b0e1da40618b69161e2b8c1cc83631c9d550e94981212a8555261b182f92389550eaa18bab13fe152caa3c587246a55168d2928caa87550c2598be0aa8715345109543246955065d98a2102821544aa089a700e2059caa1d1a30fee50545f05541896612dc4cf553f8a4a149c4ae553d826e4cb48678178aa7720843d8553996be2d34a9bc6f329d154d630c861b129d533e1d283a3163952fea5f8a5ca99702fc949871b032a16441da94cb09d643a42c184d1299d54cea66851b24b554c62ac84c922cd445e0c483a3222e5482a97c16905862a3aa96c45d019e069c96c8484aa570b2c1628a8eaa5306548599389073e0c0c1e59223a4460ccaa93c395242154961cd82c30799548e1d28141257e49fc413883321c61ed4a915389832a1c6c9c45523835a03d41e5552183120e8c900551f862a0d8292dc58924b55476382841321a1546e099813b00494dbe0ca83b521651fae31687eaa6db117406781a701fe15949b687588fd71564264840d089e115c01d936e8cb3196432b87eaaa330e8c0a094690302451a9dfc18907460e5ca5553858b4a148c24c4fed896a12f44b94fe7a70a068a7afced1270e3d7a7eed0051eda0df47ee4cb38e022c82655cc7d19561a6c6594d79832a42c26bacd831aea09a46bc4f798b7e07242e293be9ecb3d947c08fed06fa40c27b2cfe71ef20ddc7b24fe787060de47f3551784be16c40f0551587ce13b429d4b4b803613c45a555138cb61aa2a88c5b70b7e18c49e852778aae04c493b529b8a864a6aa87d11d0bc2519aa86c2c50cb63f2a97ec52725f9542e06c950983f253e2a83c147023d541628f852d02f54c76292931caa07517410055018296019a915c55d012a48ac99054ff85de134c9584729a7e6076c2f88728a0d30fb430f9068a9fb072c0e3835ca9f714ac277831506b948a62919228a9f310440334edf812a3b7ca4b54bf874652faa7bc45708a253d62f28402a9e7)) (q (ReplayFast.packedGroup 6 0x1daaa61c119071d501e3c181e4a7d30c6478e501d84a6546a65dc69109ce32ec80e53d999b24f6471d53dd85ee0f7a9aec2df17a911c6293852506ba53f4238535982820d629a5c1ef04854cc62c881a12112160c06384d108d54cae0678484a577015404d520994320fb450151e5aa662f6a8f0c7011535464e2f8827f03b540960f78244a0433e9c810869b2049461e13b88cc997712d465d51298bde3ece02084029f3305049a247798aa205043868779035d0d361a7834d0a7532f62908582997712f44c04c5fa1e63642591c5e90bd6142a589c2df07ad1e761608fb28ec70bb41ef472983121d8a091c41108ad036e3a380db0f3a048c2c385490e021ca2091c12301b61e7409089eb23c9292625093e293d70514aa791a5279d1e7650e87470246036c0a2870102421e7406d8123024206060a28b6525fe06049e7486f8bda0782196cb65060a1cd40618feb07322c2a06dc123065a21bc06d89e093331cd44cc40db81b61d1a394c59d0e521fda466c0af018d036e39a82ed2921035606a80da90df15240909546865b28743a3812313d60504090832c8f3b23341ac47678d0e1852196c1950aa22ce41d4873510de1c6c0b1935d0de21cb41c7876715be19bc181879d1616073c19649eb93d62d92523c717146d27ae17689eb0e6a0e7c1ee4a438be2444a4f5c12113d528de18a8c9693d705042a8918728d1166639a94068247048c2cc8a868e13422464445998b32048c9498708936b43dc4f549998756501a4b3cf7f1ec209bc7604965a34652e2468c4150935220e87b83ff0a151c264d88b648b33048c5438123143a048c3a38b390e1217ec1d489a30b5a1cd438d859926ba1cb45d780a3254a01c469b8cef064a32f2384c5fb16ca268c49389250b5a1cd44418b0b070219bc398872d0de21bdc9288705017a03148608709175e103c88f47098282154425b807102ce1d943b5874d21c6435441994690e120e7c9ae8ade91070e647374881896e1d8e203952c8dc7094415845adaa662f622ccd3771645162e30f858907da4a6a238c1f30049107e3448498825303b401241238e8e161c2a48123065e1c04094841f08e226bc25985690b3626d43fb87f10e1a1bc42c544718a92161c998870d23e61bc4441441f8a92161c20f85990b361fdc3f8847124fd16662598a6e8b17142c87d87350e5621bc3718c96883f050c380832f0a92107c87b86f11101107e2a4858727f21cd47cc900a8253048c2a48747083e04a42c593e30966280a2c5c7010fee1fc438684718de21d8a094c32f0a92161c2c584710de243dc094458b8a92161c2ce85ad0b321fca20fc8d10a92553c3fb91a3256e1fc493f86f127fa1c040a287f30fea1f2487185870b162594259841e92cb4bfc4378b4c91a3553c3fb87f124fe1bc419790f727f21524aa787f7234648d43f8927f0e6a0ca48054883a1ee26d2440c58726951d8e39a94930e55166687185988b5b233438085490b0e1d8c49e4599a5fe27ba238c59d0e0216b2091c471137611c43a381230b3217ec2cc80c30a92161c5218881110628dc259873523ee524c949859b017e068c1b8872b0e5a29043fb90bf26561bc41cc87f1010240f438584251a6d16662a4858714de12cc2cd87f50fee1f243f891a30b321c3438886f10e6a1cc432a866f25764a94aa08cbb19dd16662a4851b23a2252a238c747024611c44f085990bf6280c39a88d10de2142c67992ec91a3161c2a484b30b361fdc3e087f10a920ebc49e87350e124d744e647298fe225922ccca03143215a62a485872aad11c63a384710ad20bfc39a91f72926030c1ee83630e520ce46c845698e8e11c4aa787f723461fcc8718141024615242c381670ad216643b4807105da25644b883630e6a4d64a344599930e553c3fb91a3028252e45608363241115a6aa787f7234605042a481670b0e0ea42cc876900e2234220fc41f084a1f942b4847291a323444ac4599875216644c34965a3c221ba2ccd54f0fee468c0a094b911a22b02238d54f0fee468c091854927ba11c491a87352926030c05f8e6f27d207841928dfa88e3553c3f990e30282161c4b3859912ca11c4a348c5f00e22c924b2c7350fee1fc43fa87c910de1c6c378872d0e161954aa08b2488e32c4c03889648247048c23889ba8ec712ec9cc4471824611c43b185fb85fe17ea3b1c99921ee1bc42a48587129612ec84587f70fe21c34385851b0c2e4d242cc876314692666a998a8088e32204441847112820bfc094937723ee4ce41b880d9241d11c62a485870976422c95c87f50fee29243e487f12346155487b91490de20fac386870b0a36185c0b3806926fe42dc523412382460bfc23885fb8e6a5242238c12309b2278417f85490346060c8c94129a7f247da091c1230252155487b91490de20f941f583f708e21bd439a85490b0e24f443b859d09761fcc3fb90e312c21fc417686830e1a1c2c28d85170c2e4b6c36f84cb142111c637885490b0e0504aa787f30fea1fdc87189610f921fc48d181670e1a1c2c03485170c2e4dfc39a94c313321174250912908e20bb42fd54c3828212eca5c92dd24120d8c5684b23832a0ea4a644129824604a4591893d0b0e15242ce87f70fe21fcc87184bb143227bc0c491f30a36145ca9681a7142203245fac4cb29ad2c8e1d481950e6a) (q (ReplayFast.packedGroup 6 0x7bc89e82ae8f3b02fc0b283bf034a036c1b1879d018622e24f4c5c7293922e680c813306c602fc88a869116ae0c5445c83552672004c1d781f901b20adc157864504bd0d562db85c50ce505961eb83ab1fba0f5c1cf82210de20efc0d280db06aa048409d8fd9017a249480a901713d20ebc493951b143a05940c48b6493d3444c90c89e8a02f4a9480a416583de4e4c2a88165048a185caab871082cb0504034816529661d9280ac2210de23f741df81a501b60d545ea918918a90d561aa94ac9fb30efc0d280db1616196c7ec886f1cb13f6611086f107be3f6409983bf034a036c7ee8b0b0cb62494a518723124e51fc2758025119a3fe661c90889fbb528406180bf05a23f740e290ef03c24ce404085e720493f7611086f107be02fc7ec82d1077e069406d892f2312249499c8013269a2c2c32d87430e5e2a847ee8fe18e32097a3a1c6910e46543c3a14fd9910652b2110c89904413ea69b290fb2935374607680669857154c8ca929d29611de616f92cc87b3110486783fe85eb06842c14221877e069406d8691044204cc17a83d90ef2271a4e9d133071d271e38d81951272552c89991a10e5e0f4413e83908ef30bd4a7582f50e360f640ca822102660efc0d280db0d22030c49c954b05d61de249cc71b07260e3ca4283d10e591de606183d9044204ec09083bf034a036c1b190ef0ef2274c7fc89c68ef315440a081630e9a2b7c41994b687b30bd40ca8221026604ec38d94a507b2461c1c9839107520f4c89991a087b30efc0d280db0d22088417a94a50e36065409983d907560e3c6bc954a87b31c6c1df81a501b60ea41ec8d7913462c2c6e882c70e4e3ea217ac22102420efc0d280db05ea1de46158363127130ae110812105ea1de409d83bf034a036c5ea8e5d102e1bdc7ec8c2b1fc2402c18c8ef09fb31c9c72c865b16160bc449c4779a7264d643bc4f9d8aa205040b24dc38822447a5abc5b316ad0bd617582f5044204ec1df81a501b61a446e1918906e23f64061901507a21cc49b28b0b0cb63e749f4904ea02b4294a549365046a417c7de86a120b53f661b890a5018621bc7ec8c970dee19cc2e285c30c8a192c80a93389fb30f443938fef20660c647824dc385ea088409d83bf034a036c1b18dc30f3b030c877879c9f4f09bc78e4dc381860d8c348950f29221c8c393874316152b9e325825e8e8704ec88a869109d6068489e8c391eba160ca0786492aa10bd6110813b077e069406d8dc3202e24bc85291890e860be417a83d321de3b9c7fe83191fb11d0e11083bf034a036c6e1892f02761d0c06190ef1f4e2c2a3a1c2d1018646243a190091f523f7c813827315cd1d0e9b286f5269a1d0a80bc73107be140c0889029202e11bc80f4fa78cb640147d3826f1dd91d0e9b2813b0172546c2e28691292a1d0c45b839911c11d0e99c80810e85525634890051f42196c35188b72002043c3a14dc39b861c9c49791891fbe40249528dcd86323bba6e1c69107be52541ed82f92a1e4fcc14490231de23dbc805861b04d22a3a575c1cb06964ce4040823e84434a4c11049e98d22370a3a1c2470c5a373223cc1cb06121d0a23ac4750ac211e2110c221077e069406d8aeb12720d8c9c990a50346060c5a4955913d12d264d88b3895d708845a483bf034a036c06180bf29261cb439783d107aa1bdc0f094a906c61e763ce8aa195d62a8432d81cf05823b423cecb0b15be196c1cc879ca9534294a0ecf83161542965b283a716712d261df81a501b6088480c8b49127324e450e4ddda06a37741928f06927305042a88939134540ae62f872a969308841b18b4898cb0ac4a5482ae9693068c5a48c64a0332c8c34880bf0346427c44180b9227a3cb40c885c50c8a009480a837105d6524280ac2f901b207bc1594dd18cb639626e1c4e713bb18e47d14939a2862b7a3bcc9e913622772238c03f03c21bdc2f9850a86a7374480583251de1088611081a3032606442c0818306a60efc0d280db06aa1cbc8798471018e290c16f87791272271c6dd82cd1f411de61eb839f17aa1de2238c69100824ddc273940f0c72396480a846f20310d561aa80c5050211c2110c1a303220efc0d280db06a6370c2c0819320560bc439790f30dee0f5c1cf80c5214a28740c182210ef34e4caac4221838a064c0c1822122920f9485f90c103e602241ae94f90df603243bc42218d22139c1ff8fa30a0e0884292852706b942960d18191077e069406d83531b861604348819320560bc439790f307ae0e7c0c18285214a4e4c14d8241047e5044aac91491272139c25e941caab315443869557a966209a852c2f117a940ae34880c7007e010401a93770a160b946e6c247047e18248524dc386aa0bc4062847191060f7a1aacb230346064c2bf8691018e19cc020933f26ee1914285852309ce124c39387fb203d0d4e1df81a501b6030c05f81a30b0206441a9835521de1cbc87984710cb62c2a1aac0bf01861a44a878b23110619cc1ef8645022240ac80f869920450d4e0d181910b0215d405c80bf01860be41ef83d705a2220c39786f721e607841a9835488e3506c6e6435596162d9459c865b28360c146e1435388e2141c1ff8097048e08fc21a835506a6447a441c7271646220aaa3c06f19a5550630d8abaa51710fc94554fd83f20d82a6bc6ad1042) (ReplayFast.packedGroup 6 0x1c1ca8a4779838e3de2233c5b50b7a18c2196c3e908ce45aa10cd18705be474c15c405b81b6016c09b878d0431016e3c6805b01b60efc19687472526068c2c0872d03220c3c3bc83690326249c56f89250c36257c31c950f0aba53745ae495f9bbe412c18d8ff6865b016c06d81a30b021cb43379293254a1cac2f4877906d2064c0c8878d124e429456f89251bba0f3c196855d29ba009401a8041245211543628450865b4bb4a0586f90b7618dc0c8830f0b0215d42bd895f065a4b324afc009006a5262196c32d16711e3602d80db06ca46d23bcc3df02ee068ca828035021a15d42c092cd05021cb202dc0db0e6a016c1b28779252604bc4e3477981b6016c1b2895f077e1cd43a380db00b60da41b28adf0c3642941e883d5034639d431c855d29ba249c0f190bf018a00fca87941c83c716dc2df863280b7036c657805b03c6086609087b683c727741e982bb01b6016c0978caf077e1cd43a3814d16c21ca40f182e50ef242f40348adf0c3608643c6882f279a1c2a3bccb61025e0534394877906b614940bf8059283e4e023bccb61025e05343948817062a171c38b872f03f21de255fd54b072527a685c882926462b7a4eecbd501b6016c4afc121195e1eda47dc27b26c91de609781cb062a45ac05e8b5680b7036c65793cd01b6068c2ba8177006a5414a49805b021a1de202dc0db0346064c0c88177006a524c94983bf0e6a1d1c47d805b0e5e44544f4895f19761574a6e89250049257e0bb80c306aa2afa02dc0db07ae1cd41df87472926068c47d857f0aea05dc01a950514861c9c4af92cd124e0a140e482a1054642fc02d80870936139ca0786390ff641b24afc1772642043c4ee48fb8aea05dc01a9505261e026404292cd04c223ec2db85bf038e0714318824091f7139c0c98191004a257c2da85bd11f612f43188e82995f502c2ab813722e653641f2937729ba249485f4c418a864bba591c49b0d7a125257ac31f1fdd2afe94880b923f12aee18d91e88f6f4e4c9d28bd88b5b16b409781ed0e530d7c1ab8703062916b60a6931d24b9147609b940b06d205dc04c803b2659036e06d85ad0e52147439b91cb0ab21a4455d89c10f6d2aee06682e51505291e06682f9150527260398d3e8a3b1ca428e91cb0e6e15644e480cd0146291c80b9014948f1a4431c90151f3a261a4e4c6912396156439b8a8305ca18e474986190c3654cc55d499b808e4c3228ec2eb21a6154439486910e6e2a0c98f85a907ba2bd4066849d0c7214744cd8a471581147634886391752050430c8caf0c32154456c8bcb00ea14741d7939a9337186491d498387fa0fec87d803b0bca091a394cb230e52260c8e587370ab22a844cd8a1513fe0b94620499b8e6e16a417b86cd0e5a16040d1803d2362031a4c1c2ff21a60be450a89ff139218e439b8aa120d11ca659191cb0e6e156455082e505d6028c3948983202e2afc66c49839336260c7ec89548e532a842d486cd0e5a1c6c3944b23964640648e58737150615640668aa10146273449e9209140601cc6a15019a3fa434c50a89ff0e6e2a0c55080cd1883272431c906896472a0c0668c4123961cdc3a1855901462a8406687298b5212745918c87202a1ca47ec8987202f01bc66c472982822d7c4ce8bcb0e522ea280ac95915823f760388cd89fb30fb403a8d429f3b187c03a8d4e99e7028c66c4c41950603348fe90d30e6e2a84591c63915c62ecc8348bda954333cc1fd4a838e6e0f7a3a1d2930e864fe2523c6f302564eb499148b98b6216e4319479d8086444a3a1c71b032a0ea4a618fe68b5b287406d85ac8d4f112c31c4221899a4ac20c0c04310dd036e44c80da82cb046418a40db84421bc40b280db032a4a4c38d91a102760f541e98a8281b7059411086f1077e069406d81810e620f5472c865b05be2c2a0c0c16504421bc43ce8121027604cc0c086a707aa0d8c3959115148d1a9e0b282df02ca0884378879d02762c2c43786a707a60a247788f6f04d2402a353c2210de20efc0d280db0d221e74099813b10de27a45ab8315124a13ac1ed83570e4607e40128c412111059611086f102ca1a9c3a181952526468409d83d129911d0e11086f10e861cbca49812103021d0c11086f10e5e1c5c398949302660c5409d816507a21a9c49283bf034a036c1b188b9017a2a848859113232216d4292852729fa546a550c72f0e2e524c099949c91732c2c87788cd0cb63d94550474384421bc43ce81210e86060650e818116711d0e11086f10f3a04ec0b28363222a1d0c1e88339192d1d0e11086f1124a0efc0d280db0f3a04cc09d816506c644544f48743146e02f4a8d90c10cd20f7439181f911720d8251bc7050e06427245cc1f902661a4418a85bb034244f41588c650b261a3a3a1c79d02764454099869116162d5c3a18a368f3b142c87b8b2325d91a9e0b282210de20efc0d280db0d2202fc3ce81952526030c38d91a1024204cc39783d11272428479689c70caa0d541c8833d06764ce41b1864b2382036415b92190cea1a3ca07841500ce01a43538f9d14391a9e3b588210d4e12d45d7479d82ca088437883bf034a036c3ce90a511721cc439783d10e32030c05c8b0b04be196c7c08fbb04ca40c245cc1650f3a088437883bf034a036c9528925017e249c99c901923120dc464b83d101b2))))) (q (q (q (ReplayFast.packedGroup 6 0x186c385501da1ae1c327f6c3911b7319442354c2b859e0f32440c961085920e63f892d08e9b1294242442d896e117499e433d867a14ea05ac553232902960528881085a30ac912871b1fda36e4378872f016a20e455d874c9073434ca7540b5859e05042ac81950b2213ac87b8583024219249e7883923461ebc05a83ca9b730294440842d1fda434ca918db929d61d3280cc559081a13242284db9814a36e4216446588ca54742e64fed814a2204216859129121c6c86981951fda408427593772432160c3f5cc350fd530ae2169225110202940ca871b186a1644a4491e509d64ddc90c8abb0b062cec3f5c3b523820e3c1c885b904b61fac235474daa662cca218c3e7224d10b644080a5214a1d340a08abb085a48ec218914726de46c480e442d82822aec25e842d2032048459293cf26de46c457c474da14a029438d8881032a05043a68fed0186068c7f3901d0242046416293cf071e468c3b5c39f20bd1d3685280a5028215442168121279e1dac3a690d51066497461580c3130e186425a91c90e26145c37890cb085130ae38d896315f230ac30c8655255e1c4a92ec881028210b409093cf23461ebc8f4c2c507360f32852c881214a02940a0871b23d248ec8a391b1203a4dbc8a194e6a47701c4a998ba8a3d31c6c0a0842d02424f3c3b290e312c248ec8d891e922862aec59d523b8eca2584871814123624dbc8f4cb0f15f21ccc25b93132592133c58151b1a3461ebca9250a5814a1c6c44091b1214a48ec8f48fed24ea47928f4d1e9085948ee1b791f98736393a8f4c1950e3647a41da8390a3d304ec09981950e3616442758583186a5224328825b2996546c23589a701da133c34493b6a363030c4d391438e662762852cb0f24ea258a218cb2508622cca812c5eb0509408655d896aa03b54cc5834fedaa6626723e7c0ff0ec21f3a440c88118c91fae185830908f21fac1b94881814a22046dcc19509d6164438d8583186a52249bb855929a2068c8448133004a11ac20886490ca21cbc1c88393069a44ca65dc65508e922064408c65aa662e22440c881014a31947f68141197640645ba4cbb814a22044be8c658e3606542c880c325262bbc05c80bf0cb630ac7f384f10232160c1c783930ca24cc423582a305424e12615c0bf2526065406186910e36164427590e90b06044499885b10b721924328864f0c620e4c1c890df20412206241897d2a662e242a8814117222dd439984b700e24b240b384cf0eca2e1c8718961080e4b723b9d08908d5120e93a8b90885b154c99f8c2a816b0e7c6bc40a5890646c4216902521a623a44758773157654cc58e8b5f2432029405a8775a4a232ea05ad37723d102960a090d312e20b3ca998b5f09d62aec58e877311d623a425e85590b2247e405a90f70e5e048432a8a37279e42943b591a3154e20843d782dd03da1aa41e58675073e0adc15880a5203902d6a998b5f09d623ac47484bd0ab2434c0a085510b2206943789143154e0b740f68e2b1c5222045ac8775019e060c2c18d5926ee02d423590c101e219446e1834518c9220616e8559081a13249f68503110236e4a98832504663b328fcd377243249448f4c705081e416c8685025885a40940a08971097a2d3480c9538a04b10b40a09024a36b209c8e450258aa22d34a9c8619096a02fc8748c2b09a204845ac93cf080e1dac3a690d5106610a481287128ee705045768971058e196ca9284bd0f561ebc3d890e3234620849b691470d5a1dcc5ac442d885a48945b4442da36a47a45b488e911d62d3417187330cde54cc396873116be1c5c38c86f70aa610b434185cd154e189436c51e9828225c45a68aed00e2549490f9146a36b49d45b451b1aa4e120a8a2c4c9081a15649b09530a1cb17ac2f0844e8ee7185c0349530886312f4218448389062d1233fc81b0cfd10c61f68430890706240a0848312fa54cc5c485530ee62e4425e901916ea1dd4a688b8691034864313925126ee43dc44186f50c5a119434582550ca51dce912873316ea168c44084cf170d120e0a0855121a649d45c891450aa643a424e84d1170e2dd44d8845d080e18642168b2121ca2adc3b987d3258251a424180c9073e19d40f682e7056d45165ba9537171143963f887c10e264bdc21450a5a972186ca6b505f8f5e0f2a82dc0bd218140ce34486daa05312f432d8476a04f439407f501988624064812c3eb0de2526a80cc55100e2186480bc167228a1c2a80ac2631dfd3fbe1d28b389fb302e405f90c09f3b03640f782e7227a0aca6efca1d1bbe350c59c8abb874a05040b18abb078d3de637b919495771c040a08abb06520c749b493ce95771c040a0927f15764d626efca1d1bbe54cc7bc819500b61cec5ec8927124a468437b936f238216e47ce4f799bbe1c6ca99819517b2249c4928eef076a47041c783910d0e07ec184825b1ef13e7638d91a10e5a1bdc3394f79a9a60bbc15b80d9017e0092777c6f70cd61cba0b1c7010aa21eac3d7879f0fe2468c199927f0646058a6efcddf16c901ee03d804d280e1d3a6efcd431b77549c50e4d4380b62e3265dc72d0e561bd484e4caf81862bba3eac7d50fc12d865b283a317192d768608dc293bb40241928eee81b736ec7728fd7063e372202dc0db295e016a4e3c6130401257e0e291130b6a49e23c6c5bd0b8e) (ReplayFast.packedGroup 6 0x150c1a5807d0ab6169424e83c517221d345ba94d126f22e1c55b845d264620a43e490b920524f0c5778121018a537498a43c589aa133c5ba8b8707da10b43ea895c835f0d2c03e855b0b4a13ec26d84d109ae0f1427994e72a6e150c27984e917462c948d98701074a051409080c325262be40d7953889f71bcc1e2834b00fa156c2d2849d09f6169c288874d0cb22c92288c4f329cd13ee2c5807d29a20f142c4854309f625ac9da92ef0e1a048441392930f3e049c4b844fb8b12150c1a5807d0ab6169424e82cf0cb214445978b1d019e4a4c09084fb01fe1d843f1458b80b60d2c03e9225078a16242a1954d25de1c340908827252653bc871813f0cb2458c58c43c58de60d2c03e855b0b4a0f1426d84d729ca12742c5874d0a862b043e8865b01862be22c5cbb30b162b8a1e2c6f3105e2ce41a5807d0ab6169424e874d130e20bc59c834b00fa156c2d2849d26f2150c4ac82cb0fa24c8c32d883312c61ed49b7897107460e541e2482f8de62ce416784f30a2220bca759538905f0d2c03e94d126f22ce416785110a86156c2d2849d29d62a9c5ac9323019e20bc3ae80fe9673260c37994eb0fd62da24c1c34b00fa207e399942c8fc32dcc2c58ab28fa30b2c40f474d8b120fb430c87e08cff11743a64659874a1f4232bc6570cb219fa4aec5430b1213da3e8c1450e02150c2c492ef13061c32288c5110a265482288c3a321a901f603e8b651a860d2c232807d16ca350c5ec83378de61faa03ec51100fa350c1a58baf12ba439459c81451fde4e4c2a6912721ae1f44386901d05d22f3c41382c30d12438c3cf8b0b035a0cdc12891ce92bb0d2c4ae90e58de2478c9e6495d8a222ebc1a5895d29e62f624aec14d0a9a16242c583ed15be13dc1b390b910522574386505f876a07b417482b68a230d2c2ae905f0a22350c3f58b64a1ab548428d901c8a230d2c2ae851120bf1bc48c693cc93d31c14936451180fa350c1a5805b13d2144c28785110a8643547f7905f0aba439404c8bcf0b264f9c39d8bd917c22ce427582cf2a524b5282fc0cf08ba417a872c55d01e60db45ec8b3915be4ddc8c681370dea0b24a948a4326c6036a86ac54321a927a66a1807d13d24394893cfef272640741678be0a1cb016c4f4873b23421c6c39685e9032a01f487286f909e64352872c5e9186a16ec2e391c093d30d2c2ae807d1a8627a49c98fef21ae0264317937f0e1a209c8718b39179e051406781aca1af3fbc9c9901d05922b7a4aec6fb12b927a603e89e921ab06540798bd926ee377e1da94c895e709ec46649e98696157403e8d4313d216243d587ad0f5e438c4b090b90fe213dc8f9870b07d6146c28b861715e62f3c25292da93d354949b78b0a93a30984966481fa646186c40f4983904e20cc3cf87b506660c6c1e343fb8bd60fea3f0c54d0fc1120609b922a835f0624251858f29aa0b143d587b121c61f9441081af0902544a440d40b07ca504a3dbc40d099a53da03ec07d13451c4e1da8d788c6348ac317882a80fb18c402d834b0e262f642a185890de601f439d8be1110204843db84fb26f227a2440c0950aba0694949954302f22d845b28b39077a051c182830f1fe101f602d834b0e262f642c48925124e18c404a855d09b201f49c99543026a53dc208927a8c630d2c38986308f9f0d9c987463197b22ebc37983ed07de53a4318939317c20d9c17e89831ca51c4ea0583e5124a504a318c58907da2b7c30f929a88cb155c8c686f10fd50d2e02d8ddf0696119486a80a5110218c43898a03244a286450889ef1442162422e80cf059e1f3c4ea936f13c24e540a295288e27435c44091270c6322044e890e5140627bc38d86310c2e286451085430b121bcc25e82cf0e264a6c41783eb0eba40640348100a1cb489450149d1910212dc4f7871b21ae106439984cf22862a84822906507360fb44e848818fd61bcc50c47eb83120e8c1ca90e50a26453a232c0a521aa22042329145140648944f7871b0fd545161d18189072a428c8a787ab142214644b0845d019e1d32232c0a521aa22042328fa90aa6164450184c90b4645143f5c0a521aa2204501921926ee13ac2c88a2110f627bc16781950b061fac4f0939506de0514a9491b19c9e0e6c4ea5145a43215f42c0871b264e33e4431868d24a111961d181890aa613ac1ca90a31362453c3d589e110ee21ec501813f21c648648af81ab0e06032423290ac9103435405290d7014a220486a50e5874606241ca90a3229e20e43d74881a1ca2204893ca1113de10b438d87d722861ed4a9289d491030e8c85187ab11022842872cfa921af288430c82cf096e52ec88b87af13de0f2ca92871b073e35e44ea4fa98e66133c9644631881a13242ac9145089e17bc872872e8697016c6ef90d7014a24f486980a51406029489391b1014a449c30c927521a6164427590e9246e0654061871b29124a4c05f85831f52044408793310b6216e42e086490ca218c41c883932a1a420486f8aeb06961ff45475237a24e12d430c89ef074652ec3d794d501862752906c1ed0485479625a9236a36354dc50c5127a4ea288286bc05b1bbe435605289f88f9f12f43e79028a197156426485a2a14b0a1432a8476a04b43ec81283fea0bf06b496c874c8fa3153421687d10e191f8627b87e121724354414920ca043)) (q (ReplayFast.packedGroup 6 0xf2a5b0c14d08320af45b0514f872a428c2c5d14f0b161eba5b0c13901862bb419b8b0695c7175c0a6927500f6187c20c83a316c204e45af909315c61fda59cc04321dd2b8e3f887d09387016c50645d78bae2ce4571859700b6270a59ccae30bae02945654ae380f610642eb92750c72187c1b98e568baf01ec20c85d70e7618e474986190c3e2b8a33ece5f0d22187c72b86cf0da21adc3618e551c52396c72c84a709660af433e45d780f6175c1b982ef1c52273450e8e5f0d22187c15e8e570d9e1adc3618e551cb6396425384b30cfb18fc33088110fda19f22ebc07b06e646c472f81410d22153430f92591672395c37f86d10d6e1b0c7148e5b1cb20af431f85d70cf2197440dc803103546c606191f9151d097693a825c80f746c403d51bb812a18bc9e8855d012a473c9dc80ab0861451639d8e5e972f157499f40d3a9ca0d9ca9f407b81a61c6c03d9293032a030c09b8135025e02e461a90e5172e016c8a28afb0aba10c41cd94f709b204445e0873b058a3ee25cbc07b01a6439438d8195186a02e4949812f026a04dc0618b970aba10c4a7b84d9231b1cec619922a972f01ec0698b9721cb1c6c0ca8c35252605c48dd8c1929112e5e03d80d3252604dc2a490e521262e5c2ce50e581a602e406181950e361ffc3da90e522cb0e6c57c50e5878e307460d8e6f073e160c39d839129fe4f1a318c5430de647aa069c07b01a6119487287ea88cb016c5a740d380f611940698631137b1cec1ca8e6e8c630e8c0c48095246203244de40d3834a034c39d863112bf0ef4a678e7a8c6348ec2a49543024245945af40d3a47618c44af918919b6025491880d301b245ac2db81c524b9257e318923b26f204d466d855d012a48c48c680d312be45ac0e585b724bb172437c8c54a4ab1ecc2b2932ea477120444093790f46230a5cbc587172d119603d8b4d08ca1fac3798ba88273155c09c523787462d3203dc07b2363434c2cb805b1739458e34e8e5480f701ec56dc05b17852aee105943c93fb54ac15e8ada93af016c503805b2a4e2d3a3f1c5490f66463c4eb407b8fc62aec4fe871b032a030c05c80bf22c601ec1da836f236101ee03d8e50a2c730d41cf83a5071e278443d830922c501ee079836f06e60cbc101809703da333403d8e04a45730c496a520faa3643da3f1cabb0a921f8c4e789d78b3a161c50649cf8ffe1ed40d749bd8356438c3d581ae8fc727f455d80f30f46275ca3887e30e76397c73d83730682080c04b8e1100f633623f1c2ef297a0dcc4de8e29057a273a3d1c549074a4dec3f1831d0f45273e06189cea39f0bf490751b5810646360ab950a957727f42a4918d157546ce0e581c90715463638d9293032a048405c80bf186a48d43b291a321c61fdc946954f0aca4f24847839f071e04644898b2b22c700947ec80832a152aeea938abb163a463439d8b691cbe0dcc1738e3b058a458a8c6c2ef297a0dcc5538e29057a458e0618aeca2ab010c521514580b62e624fec9fd175e280ca938b4d2526048491a91a30fee553c5ce49fd8a9215444fe442b880e127c2155127856a435e02f820084b7096c15c50d58bd617a48c8502780b62dea80ec2151bf5405e22e92f09fdf0af41658afc9a870e940a2920097b3409c0d54bcf8b6a00925b9c4bf22712d76090939082d305a4a97952b12a92ce603a861f202d2cc690f83cc96330e8ca5547778eee06a24c9c49f2635260e30f870a92bb0ed41b74839a4aa1c2a417c82f1736187c563482f8c36186455c482982fe05ec1af81f927011f869bb8b5d2a351e8e380814506661e8c8c791550fc11f8e9cf88271062438c8c787e1a11e15942ce47d58a924e623e8c6f30e15196628992d08b17146c99a44fb9c7633641088dfa87b3144c41c434b864e37ca0d7c3a32145049e16483ca80fb128494c405b80b60d2c03e855b0b4a049c0d7940b026e46541f285ef07b205e40d194d903264ddc47992fc835f016c09381af17110f160ca839f29a5049e0d7834b00fa156c02d8983078a1964a6c939b09f609745ed8b3316be049c3cf91b5175109762ad85a50b22065494980c30e36522409a812f2a9630d48dd80b9020e49ec1c992fd02fe0db40f7825d00ce14a499844fb869601f42ad81af0cb253644c184fb1752162c5ed44fb835e0f141a5807d0ab61964a6c8983032a13ec9494659869601f42ad83c50cb2502c09b937707ca068c94994dd29da42fc0e28d908cb306bc1e28b330cb226c45af4659878a0d2c03e81af252606544c190d309f704d4097865917b613ec59946598e36233455f44fb835e26740a281af078a4e6c1679528878b0d2c03e855b029a0f14a9e8983035e164427d836729ca05ec0bf808517b619645d4858b8c32162a32cc1950e36522461a916b182e422227dc34b00fa156c0a683c52a7a260c0d785a5285a18ec5ed84fb0cb2156c2d280c32a561d360888e328cb313eca75858b933a0b3c88b8b5e89f71864aa043c5869605344c1807d0ab616948699379132606bc56c899d17b60b2430d911729d62d7a0d7c05b035e0f1427d8cb307de2dd2288c19529a513ee03e94d121a6016c0d783c519662c844be8b87274a033c0908b3125262d121e2c1af069601f42ad85a500b61bcc1e2897d09ae539426d8b752a6e1f821e2c6f300b606bc47a88f30b12) (ReplayFast.packedGroup 6 0x1edc5c48b8709423d3a03dc0d900a201ec477888080f7014433080d90902161c2a4825d0972166c3fb87f11102478c03d88c4890303645cb809524ee120417e91ba8903120406c466181b24de4240465180a22dd2241c5490b0a1bcc8fd9020834f12e44ef415186fa387a09cc61b2489036606c805113f2014409c80a516f904e6348873b186230cc09c80c325a904e602883370d221cec619855116fa12e43308e8b0fee468c0d38151246a2dd40908b7281b3120c028813904ba27e402880d9034e025c17e80bf018618bc90c81e1048e52f41b740d980a203640d3cc6516f9036602882fd09d6069c38d9293032a030c05f8eef026602e461a8aef03c22faca448583247a020406c811309a611ac2dc86650ca21cbc863839121be2bac89941a780a20cdc0a082fd16fa2dd433084b30fe61dc487189611cca134c5a28189136251a40d38b8716420e7c064926913251f8e2c2812b0de65552386c5870cb6117423b41518a92127412687f723461fc490c93770aaa05040288335246a048406190f722922bbc0f086f10dea10cc38686fb223e1f8c0a88c5e8fc704841b78b1f0622397c32d888328351e6e0ca8c348907120c028879b0b2e1e8602d8b7c8f370dcc348914489070144241837300a2397c39d8e4f018602fc57790ef1bd209bc1778e288ee301445a28399195d18061358e18866f016c5bc425d8e8e2dea09cc0510b2e49d4813408d9bf60814708407b8de24e7a028c1390c020144046805b00f6030c12e873b15f60e6c737425d8ab6539412e407b811a016c300805100f61dc430c854d066e2d523b8c05b0ee1023609c860100a201ec0d285970e76397c1b3808d12bd1dc65a887eb0de21bcc8f18bbc8c031804028807b2526030c090877100a2270c4ea859707361cec73747718a9a48d48d187af0fee19845e291e915fd1986aa7805a8c03014403d86011442270c2a68053139e27ba300c13900f6180402d952716a918062eb86190a9a165c029873b0fee397c74987f1272208d4385832b1bf5175ea938b6881a70464aa54053897e0932028d27515b6014c028813900f6034c046d293024204dc3d18b2b25522cca029c13900a249d404680530b172d245b2408d8272014403d81a5011a0ef4a678093199a10642c584d31ce602fc211932d263e39c22c5c093199a10642eb8137026a162c21283fd1ce1162e061858a8baf10646cb80c30b1610942138e71282a1ffc3da90fb078e0c946f6458b9cf6153473a858b0d9e0e6c73984a716050236028813900a71f3c1b3809305fa04d40f68245047e18ac8cb4051a4ea2b6c029805102720bf403d854d06de38a494981211c9e0f042eb87a313c1014e02881a5299e0ef41b78e5080a304e4028808d0c2e014a2ebd3c9246a1594aa24053876a07b438d82fd25260654061803d186a0e3c1848fe71dde07841218053010216f491e408d8bae1dc41da808c8baf0bf41cf808d114638ca046c2fd011a0b56a538e4e811b189431582fd046a014e38d8195018630d48e0948917d62302028d27500a236ec5b2405180f6014430b81390a9a014c0468395078e48443f1408d93de0504061883715da0e6c1e3405385fa0e7c1d19471028207b40618053093a134ca0a8b5516b21fcc571840721c6258433a8b831075014e0a083a3011a01a48a391a30fee553c029408d85fa023412194ff10de2d6436d8b55094e19d45714051a4ea275c09c82fd0d22080c03d854d01e6014472f8e571c521b3c35b86c31caa396c72c84b30c7e014c2c5839b05aa443c330405387462d52028c32f02720bf4348820300f61534079858f0bae308c71988a31cea162c1a08e0907360b543cd874503ca079c02980510c021e82451c3c11ccd175e09c82fd0d22080c03d854d01e608f411482350bae38ec66c8e111bf6013490a858b04de0b543cb81e48baf04e4312862b05fa1a44101807b0a9a1b3c35b86c30226175c45182a10b160e541cd828515d9162e1e392550b15228e7028ccd1ce639dc73c85ff009a0794253863f0cef19dc33ec7a90f15175e055839f07460ac447488eb01b2030c05f9251217e2bb4a3a90ed28de13c42c141af87462a9a09cc07b027219f42eb81af114610643a6855b0b4a18e4061805b02222a3c563882f058a38ca451c597018646320d7c1390cfa175c03d81af00b62b2a19bc1890746453a0d7c337282a1fdc3ff87f10f6a06bca5a88a30de20e8c8f186f3153d06be0d78aa291471ffc3da83cb018654aa19bc4bf114622945519413066e2b5209cc67d02720db48d8413980f6175c33e813915bd2d8698f8cce95bf19f403d927515be2d84a0a87ff0f6a06bc5534b6189662b2a571c407282a1fcc4b093008e9b016c5624139a4ea10640a68adf252604e40908ad925522b2a2c5c58b078d19f603d84190cfa18e430f85d71d261cec2ad874d0b491dc61da8e748e9b165c061805b1fde1d3233ec07b24ea1dc456d836d0cf91dc603d85d715c649d456d8be7029a187c2a68b610ee12f9e93a8adb073e19f488b871b21ca4a4c0ca80c3026a05cc61a838f21de0cec5f3948924f6036417782b702261af471d5117829a2d8615e84192526030c09c8121160e4aa457f4ae3a4ea01ec30f85d715c62d848f5911716c947ae93a82bd01862c2a5b0c61f0a9a2d843b8c77124aa))) (q (q (ReplayFast.packedGroup 6 0x4a0a960ca450292433409a812f262d193e327846a8ebf1d7c3d94f85a5fa05fa21dc53b087605fa753c1cb038e0d5a402c5ff0c864b022d5c7830f1e439c2d5880489fb3e14753820f09f93e160e6821509f9341e7c284251a0d4e067098e2b04d237929bfce7b21021bbc2c150bd813242f29bdd31705422952974c14b25d14db6926859c8d57186c35553698bfa19044125361828a54829afc4ef06294d660a490cca69b221c02d88f090530534414533d80b24e02163c975059a2dea0b4c16915de4cf455982c712994cf615f82c112f54ce630e8984a09b052c86147738ee6160a821c1c703920aca12ec14704b93d56326848908d53bee2a793aa8abf3bec2af903f0d26410277dd04320921a7c8264da79b4e4e2c9c38f549b4f3b1c77d82671d6927760908a44902b369c40a89dc9daf0c9c76b5335863a37327ebcee506423f5a0f5c02b03d644bc83f5331807a5092997c4b90b3d2c261d98b08a6470ecc1eb532185be0f7a98dc19b077242ca989c3b929a545361ca914ca623156c2d251578776455a986c3b325054c0e0a5808721794c0609093aaa5ef413c77f826b1efd4bc60ca90b2a19f433c94f456f89424f8c2b787f2a5df0eac12f4825904a201296ece4f1b260ca472e52db8c82512a96cc46f08460fca969c6390bc64a1437586332782155437c52b184c219ca263c69508fa131a77ec527068e36f2770c31f064637e26ebcdc51cc20ddc1c18e189b9f373c8894dc586ee0df470d4dbda2360804031853a9b5f11149584da99c5608147014da59b4a3fa46de8327063237126d2cda51b523bf41918ed89b530c6c1948ee09b4b36946d4831d1b5d36f67f48dbd0642375a7f4c32b064a0c7c7f4465f8d2a197a968c1710345111e22386388f171e2c3ca92c183d200140e052b381de4eca958c5e50c6d168e2ac85a2a3a3153c8e84cf381e601c4679441b8766106a497c365125d48ee3e4923aa2af055407781b896c313cc1f68b60a257455c8a74dd9826e4a4a6e3c26b225536866d0831f1c9936c66ec8dc71b620c6c7714dc7864a0c646e34dd99dfe376418f8feaa55f34dc212903ca537103c22a5297803e004406352778bde4bb283ec69b0d4241f2936c30f2312046c0bc526987562c4a92ec58724a949660e281c706d208fa92ac549272d491688591130bce11528fcc4bb23d222be45780fea20747e46f442498492440c0f35241803e00740099056979f07145e79112a47b1bac188523b87da11ca918c5cf0bfa109c34f8620a013174c2d083f30f721e126e4c5df0f7237227efcdeb04c63862217c5130a3210ba6e6cfdf1b9a40225aec17702fe04d4296853302962d72915cc1f1842160a90ac595290d06660cc8a44a41315241265203831e474c0d951ff8072077a8fdcec51dd6083475041b7831e06da8fcce290426395a4aec3ab12b91cf617186830db104b639e812ca3d70b3c07f51e98b0e12ec2cf456f8b1a161c2b751cfa4122832509c3bf00f514560c783ad14264a4c7f3813b284911fe28a847f0fd1470e06f94c4a37714dc0d951b186ca47fa6e7c00d00120c4c2dd82009b9304ac1fa4da79b92373c1938da6a2bb0e8c0c485492a32495c5de90e301f645728d2c3a30355467e5ac83a3170d465e25781ab9b2e1fcc0d5518d80ba05628c1d18328d145469fc836e95c7533ca5f419d833a2b8a8a7c5412739451608194f0a2731574a6e51218a9a4cd288bc1c7289d42162a892d2a0af02fc99c50538a864ec23dfc4ab2625158624f87be8a1f415c82a869320a506ae06784af210a09342b285610a1e06ac96c932aa21f51b41c750e58f6a0f2a86fc4af1b2d425e2609414a10b12bc2cf8d970fe5409e346849a9fdf179c8424f4983e209120b0d1a502c13bbe9b281810e5d11e618584789cf713c427783129cf31bc44114dbb8eca468c87187f7251a159492b4d9792c2438c06781ad0356146494b4d45898a3512551c549154535168bc824c995f182c3834c238c52308a633c3ed24812bce01f8af298cb152491a4c358a4e0d82611c6230b992f9e1d283ca89db13b49af4bbd828254825cbd1792a492e0e262824c96e71f8c5af4b5da17e160a5a4c973095e2dba4bbc4c1094e25da58fc14d06ce319a57dc5b50b8e1be2575c4ef0df12b8e184950695bf1bcc9cf4adb8aba425a551c58522412a7e0a093ce93f707bca8049df85860b2454749d78aaa113a4e7c62f089d04a62608071233d014e2a4861900a612fc3fb8b5d2271039e0738128930714d4033495f83f60ada477c62107e61ee440548c5a5fe12e498848a580e24aca17dc2fb13f520ee2c994191075228e8d486d8910712bc2c3859b0fe6438c4b0882a9077173486291c29057117406793028f6f1cb4395866b0df11dc631184528cc3050492d46518de64d548a8898289fb351478882071e9112061739202866f07e4a80407b80a201ec5be425d8a5a052c8de407b80f6016a06cc4130a7501ee0288b7d0b2e01ec02880d90ad22e2206cc59700f61064a7980d880f7014419b80510ca22df42c380d900f6120427e80510a92097425c859b0fee1fc465991f3171113f604a84d90cc20bf48ce91cf0c5e20aca3e84fd0db617cc15582428cc315741b6922d02fe14dca7b804508a112060288b7d00f6036404a855d029a05e40908051026a) (ReplayFast.packedGroup 6 0x6fc2ff8806904f49ac889476b99c6082c751414f917e23040a743efa256508c41c92750ed650c44138b0d117622f406b8afd07de415c5824827a8621dac588926501ba4724413879f26b2219c1cf89d520a62bb2422d3b922d120e69d6912b22a21cdc57787330b221dac961855b02921e344228b11161e4a0c9d882cf0c320e7c58386f310720e548a58aec908b106442280d0a2a34eb489593f124864542a18c70116211aa6a9d86a8a8474eb457452c38ed61ccc5888ae912c627549618b0ea2a3454472f53ada38e44ae5888597147e016c57f509980e244aa2b0c5890ac1414e0a1909895ef0b241e64af18de61c0482948b38ab61ce48b4476b91661dac2cb94af15fe2bc402d8b1095e3230445f93ad147d22ce3b588b111662bc40688a388ed72be44ea94230ab22bdc2cb90d315fe2bbc4b182cf118222fc588805b147e46dc57481432a662c1c19a876b23d950be14c8297036d44be89785a0a84748945874af795ee2be2a0fc3b3036d2bde2ac91ca95e3165c57b805b15e14bae06784ab080e050497591d0a83b4f147fd51db838e07141205171a2e20ad2799ce3d23b6393a1adc5bb0e0a0c541ad4f299e66084c794456187da1582a0dcde104263822a0cc2111bc1504e27884eb0af63f9a01bc0370279503e0a191d0a25704ac895540782e2140c22a53f99bca4fb618c8e268f9b0bb43e65203831e480c01e81a29a7f0fb469f53e982562a8a815d293034616040c8902aa7cf04846c85181874246029dfd3f101994e069bf8392a1e3191435a867297cf2f9c87886551b8d484e2f292eca1e3484c878826d04c2207473153138a760d244e350e78bfa439a3eec5f90c421f7440450e78c4250bc873513f84c244fa96bc5572321488e1079222a4ff00d408691d2a42743c4133826d17ce19546e38e2b2426080c11782310436332c7338e03244717f4212802d0bb240242d0865b2861484e32a8be703b2371a908c26121dd43c65f382611bc6385c70c803f04e643c4709512580624492905c261103944fe2f390fca243098487fc03921dd074613081d0a1d7015c0b7809a9fbf08242fe804f28653ea613090fe9b8f378c6fa826d1bd52fe62c8873a96472c8c5f3c2750c012c8e71082691cd12c66363913e957f08e40b88372922300ec9a0474f8e9e1f763c185a08f7f1efc3e1c7c3270209947ef47c38f7e384c6f1826f1c311efe95286fb8df61efc71082651cd11efe13982671c311d9637783148df7384c71a826d1c550c0e5e380cb86062f0c1278bc501962bfc90589910586244453b86fb019e2eeca688b9d0c321d945aa83a303120e5ca6387770f5e146c8904765a416093c065871b032a4a4ca69803d076a031c466801b157d1bee1818bc30b22032c57f920b13220b0c4888a77277e2d5438d9293007a031c96680ab17f10c0e1278bc501962bfc90589910586244453b83bf0b2e15245c184c50e761ffc37d8e8b1c761ed450684e706022f9c9bc8b2a849f032c57f920b13220b0c4888a77049e2f0c2a4830316aa0e8c0c493bf298e508c06487b31776463c344909724262e72181c9910e364a4c01e80c7015602c41818765259a14a45fc8b23019e2eea3b2c593289a2eea181cc3318624b32127d20b1322244453b8733244a50b45ce8a0d00e20504127914716aa1d9438d81952342438c4b087bf17763ea45df87b70fba1bac3e140cb81960c0c1ca8b5486071c6c58c891114ee4dbc9c48d7916560c0c1cf81450e02488c5f34b19a41626441678bc50cde2c649088b5496330e54065424f922229dc8ae9519178601c49128b9c8197482c4888a77163203140658189030e09847159187050209fc70c8e691bd6190412785db21d6371a58cd20b13220b3c5e2866f16324846949936f27124e341c64b19a41626441648acb122229dc1df8b55074639841de9211141a0d9c72740cba41638ac0629187050209fc70c8e691bd6176c3208dc710221e3c905899104c2244453b81c10496032c58c520b9222284c53b51998cde5232217c071098618641e587af0f82468c21791d082c7050c0b149119222063c8cc931316a946668db9199077e0dbc1ca8e4e9223244c488814f81ae0374866814f17ad46669058bc325060e7c0a483bf122624448cc93ad16aa53cc1ca917d177d482e1df891312224eb4068515f81ae2f5a37dc7f723461f043f887e3177e1bec5ce80710982474497086588df7155427587ff0f6a1fdc8d187f116fa165c2a8891312221bec0908a9f279e4eac8428a77027e2cac37895250b2a27a48c88aff07ee4944a1d46fb8fee1fc43f990e316fa43dc8a486f10bde49fc84a8b2b0df6145c8af8a77230a4a4c5aa515f8aaa13ac3f98961122624442ca818f02aa0eec4f4915f03762eec06484af090a116c96b47dda4161f729e8c14306694ee629393b8a6874cb41fe43f58bbe0fd49a181bc813b00d404e5397a72e453a4ecc73513b14f3603884ab01f94f2609b855702f94f1e0a493b981ba43329d8c18f22e54eb60a490cd236e038c074916b29dd4e762ca91b70f190346988855b01a2169c0a490cd09c24ba4072916b148932b634b86a119594e660418bd6a72f1f6c4b08992a43f487c0af5395a1020e3a971c7370b514b8697192e0a70f10641f684b7263e39f2415c4a510554e160a490cd052a)) (q (ReplayFast.packedGroup 6 0x336c48987491201070e4598926831700a44598927003204940d2801f01e603c41f2940b031224642a48883031606c606783750b8e008c18a8c6306ee357a0c5c919095e437c3f9824e824b224c0c58124831b3dd47ad826f1d75062e014873516110496449812500520ec40c6837100520ec42ca818b0f1a070c1eb81b1283d070e01482d1076216540c5878d0b7a063400c80110402170c34781c3036208620e1d41f00510636014818d031648541f291910e420b949f5418d8046063c7f3418ba7ca00a2092d30d0053049449a88f50052014602d80ca8053213c0928029126a014447a89190316063402d890b1d5621320c6c18d13622cea0c6c0cf03120e8c25882cf17b1062e4698125005224d402888f50e020e840c5888d1242063c2ac888f10e215440a1919b0f3e414a0c5c8f500a224d4014812503160e841bf87af2346224c4938559111e485443d94930aa24c020c5c85b1d56249a092c029126a014447a89190a92062c092840903861574447824d0fe61ffc3da8333031a2234420837f859e0f2a199d0e307464bfc86f88468387102445388d2824b062c49a854911ea00a4028891901e610bc0929209149212b4486412588320f943fb87f12346049448f85552292464409086f10cb24f3c43d412587c221ec469858509d21ffc3da87f723461fc43f9879f0a92163438083a127fa050c95b93ab0fca45f41e581c30666085c205837f08c60492217c54907ca502c04a88f9292e185c21787f70fe21c2c38886f30e022322217d3e3049f4d54483418d8022008c00f8019073e0e8494194de831700a449a805111ea24640c6818b0a92102412687ff1262216c167842f234a224a0c6c18d10f624d42a488f5123200a4204824d0fe6438c8c2824e881312bc2568850849f00a449889350a9223d448c84ad049a1ffc3da824f10820b3c1ca83cc849f055449a854911ea2464256824d0ffe1d841dd81b9019247ac42d418d923224d403d8549005224c4256824d0fea1f2449880c3236e12b4444870d10fd062e2ae94e51dbd00a649a805111ea24642338843111600a442d948b0a9212bc12687ff1156215c3da8127085e0e8c449402990f6246447a8051126a119c421888b114205542a48691083216341f092150e2a216c41e824f095e11742c38a490fe61fd43fb89610fe2468c1dd81b90192121c24285190a2e1024205847f279e451ca5c8711212a062c0c680290ba245fa450c8f5126a210c48c805108ce222c449915d10b5222e66d854910f6093c52487f321c64614427d1b71125210e0289225124d119e02888f51086119c2ae92252916336c46588a1109e0b2444793611115223e2ca81490f19119e49390d308cd210e49a805111ea246442188d3111e229c25784a11099229e1d087010a9209343f987f70f3e1fc48d1939f10f6050c9d58323066522562aa9190911f1c042a483e50022008c1f3801f0032136444787af0f661fc48c787112126292430b89d71209223e1d090a2908724d402888f512320f94a05948b19b6210c44787b3231e424c90484af1339223e1d083cb10b6215e16488aa90870f94a0580110046007c00c88c9112a211c2c284af0592167c3ff87b5085e049c1d194de88cf0f9400883e7003215644e784d5239110be941839f21c90cd68b487212429014649a842f161a01442178467066a249a253c88b00b6242a233c93110f6014c480442f866a014447e84dd07ca1cec6069064866b014447a8335126a24c423384a7236e44ac480885b11a621ec16783a1085d129e2e185b5018619cc1f782c50606240432d861921b604447e543358b2e014419a888d1252016c4864335926a224c0288467066a01ec48c801f003203c430c8d650853033c42d43358b2e0cd2028c051120249d43998429285a21ea214c9190852129c42b849f1085215e42692eb1111210e2cb884300b62102421c4072176224a253c407121e215c447849f217510a648c91b722d216a4293849d219a03242038429090a117448944298fa6468c42d940f11a50cd602d88f680a324044939239123223d421489350a8e29243f98961284203243fb87f508ba129c02890cd26b2149c09f81550b0e48ec48f88d3066a21ea028c051112510a649392391232151c52487f70f82129c20388f507ca004400c84df24d6027c453921d1086187c57e842900ea0fb441f940b1339487690e88aa914f215c453807319a149ae42d854714921fcc4b089930cea1fdc3e0845d094e101c1f2932b11260ba490a926b0e461b6c30b8afd085201c460692c3a81621ea935cfc90dba0b0c33788c0a47348e447a52439efe3ee4133904ea473093c48751ff8ebe0f2a8e4c09b08a1273e1f283e70ab213544e750bb83120504a964e418a7e42ea6e2ce611b8a39027ccc1891f3146b63f98a489c9b39bc712837d1c993b5e6e68ed71fad45460c4832f22a106ae0088023003e006459d884729be12c40d55151924e247c38788d289db1c6c276512b8ab605249ce44ed8b2a066c2764dc78b22522211bc23723fd2c8e5918dc6961b0f94a0548f9893a436447c4b058af215cc29d4afd8a8e48e2457c8af0b3522f61d18b68917746b48c883e50b99199e336866690cf1ea43ca48398466290a403ccc3198e0df46654749893e101c274858907da1d243e490b6837f) (q (ReplayFast.packedGroup 6 0x40c45a92cb11b63b1c6b88ebf85b250da46dc3990d72235e47088d70966236a726c7352055375e29185250c29259e38d8392916f0f9c1f4802909a6414245ac3e91bad049639a82ff024a3c841ef48ad8d060ac2092c12523ed1ae60c682651d9913ee7ba82631f5d049617f8dc70e6a049417dc96705f640547dc42fb9e3e099476a41258d72049435786650e6a17ec17f82fb151e0234a2b84fa85f70fbc45887352352033417d86251dae17340e58999115922c61f383e9092600a2456c8ad116222dc45a84b31fe9049635c85fb05fe1cd436e8371047a04942cc46b99b8e0bfc39a86c5021e0f7c79086b91c9a369e6d38f291da209941398ebe9da33b441368eae9e53369c9c582751ebd1ae617f873507be041c35c8dc704520aca790c23521f13bf60578edfa27a3f843964dc781861cd44cc8edf1b8e1cb2775c0af04bd3b7e39a82ff291d22362c4888c9daf1c5c37a872a9d3f3a7474f82651d453a867508eab9e46098c7954ea184de09a47904dd787ce375c01446838d1200a43414e9b8cde4ef2726c4fb151d39062dd87052a3d02360468e3a9baf134c24a481d8aae20722d6c14d0b591ca6394835f02324c726e6c8ab239537262a4859a903b2074a0e91909b8f02bc7f04dc5a50e097a385c45d0e1536e60ca83909a8f380472b82091bd1351665f82091981289e0388a268d5b13143564d438a4e45a2629ccf918a6319c40b8c6898a7314c67cce4f1c7a3ccc18d831d1b26455472e4cbd832a1c6c13b8390996f0e2c898839098d3393c6f483251b25319e7278e5d064e37a24aacc6712aa12e44a84c67898a12ec5634c6388aa1382629cc3725ba43cc0068a42986f010c0b285b32225278e6e28dd713c60de470a4c299f4a08447754c0d8fe647a25d2d08b02824ab25cdc6950d3a38d25ccd0031f4a0f04807483583120e8c41a83c696b705541dd9318816b526c3a880b4961b153c3e091a325792c2658480f901f632da584ccc501ee356257ec9871746033c5374afb891e138256fc5d5042a41fa524c5af28cd0d0e1a1853a93f720540b2887e93c7375c71f4995a06a26547f549d7838e072415849cf806644324cac3831efd246648c8cf492534f443fb4921829a46c248cc9191e75247e2f6933a92330854751490f89e24d7a31dd3e10051112e225863a921b0834a1b490b848210bc54743fb89d614a428f947b07f600ec22b4907846a077a482c03b28f523f62ea82090bfa188247cc419014523de20c84e6806f05c401b484d884a2132469c04b01ea01da465c6c909cd23264648c5304da30da464c27504d231a2455c51f1979131e07b846f098d229e2ff8677288122961818b7c914313042628b9a911f13ac2c1488d8a8247c2445c343068a2c12444c889097a12e44c0488992fe13145cc487f90fe3f5c6e6487fa66a3b5a3ecc5e30df1131e420842321ea1f642634871884a351a42bc5cf0bf2204c962862090a31b044f1484f8a723bf2426c02d201100be0178dc88e9312d43a441298a9e04a2243c033090d211e2a893aa8f9b1cd43e64843810a27ea1fac03307e921062ec92d8907f161c720470d89e21c3241ec26725b520e62ee91248f7b00e441c479784fe31c23c6c28327e502de05b8db88a9b15344524777a0862e923a4c54318cd1c562a591a68e230ed4985470d8a5a53ea385c5890f7916362a18ade8903152c91a408181021202289c2cf0eee0f242898d448adf0b3c6a183cb0aca1ecc8c7937c8a8f07ec1af44ed846a290a243c5df16b606f2242c005000651ac83f447f808251f49ad934088cf176c83f4463841e3a82217c463085e47ea231cf291d4110be10282091f4910a6250899488170724005801f01661162204c5db28550f86a0683e10d2e1a6c74643e19c6a1a4c71943338aba023c0bc42d185a61e5c0f34219831e010c0e28a550b2a06d49408527027a33e4a1241c39d363a2c34a8e98835716cc92f4029805206ac0d28919003e00640e1821905a20ccc5779489018603c4a26884a86671cd4619948885a3070c01481ab126a0b44130929685a3266403d424f8e36450a10cc3bf005206ac0d289351232007c00c948900f6093a0e1c1c30356069449a8919003e006410c83bf0e7601ec07884291ad508660e18219126a1d1c486421991ea00a438d81ab034a246400f801929120eac6bc88c10432093e078944d10b5086679689130cb630a20e1cdc7005300a447541b18b0e23720d5c029112613b4475418b8a8e264c4b091ac805300a449a4125855a044a014c1b10316049401489190e6a15240c48c2f0356276438a856f122506ae1ba85c30b8e008c00f825f062a39320c5c931024a24640d884ad031648243f990e325fe234a0c5c1ab123206c425681250a92062c90487f7234621ec01483750022171c01185b505a20d8c91a831522264f9a0d5c919036212b409281ab0316069400f801901e2138c6b180cf107e12b490487f321c63e6442d41b1924e06ae0c580291132008c57d87370e5616047f3418b8052062c948836507ca502c092891f0c62234a0c5c18b024a06940148919003e006407881ab10b6033c1b28d5c835752bc1f2940b03560e9c8a841ab834a211c0d881ab1195062e09280291232062c0e183652522216a0e1c1c30a920f94a05858d123e234c42d8701028a) (ReplayFast.packedGroup 6 0x1d363a68adc966f2f0c02d8be2964f2c9c02d8b3693ef016c4c5454593e2016c4fb412b825615149e14f5b94ee2a041f68a6e9437016c4c8411d823a160a163c2c7155525ce50d8973146a252c0378f5a92e725cc4d64a1b940e06bc91b80751eb5281e4b989f8917b2a2c45e8b90936f281c4db805b1435297e52f8a60a17709841c6872f1fc2369a858cbe71cd1010e87f90ef008605da767c2c11d9d151e382854695534e9c72749739552253403a8972955301c40378aa8a12b0f54737509187a20f4c7d050538c5e090a536c3c714da1ebc28d91a3279d414676690b2a08708741594f2f8cde3cbc28a467d8bfe07a433e8678a057187c5d5501584c2098c9a78deaa01f1bc481050098cd24274316929a9fef07c44564ff58e662a2a536c3c714da42527f9c07100e6273242bc69310ad3fae2ff867a83d7081c0f54f558aee3d521d6d1ab075922c645893b6916f16bc9b842ff81de0bfa428c735116d131e01684c68217042c4284fdf8d325152427c52d109d3f5e1079230948f22645234adf80562b7a420c02d10813eb6020928a9f4b13cc9c3443b8aba10ea5b0c41916c133ce20c8cf28a9b130c2a647dd841e1f727cfc173280d0976299825c814b056c0524f7f8baa3f7a7afc1c926f51c0e38287029e5b10c422b495f8d06257c7964f5b93de0e8c4dd47038a6a1c0c96348a788fa229a7acc1ed05ce090a27ec4fd19a11d5e794875727990676098819c9ea3032479440d98b261c1406c4f2988ba3ca245ac3e707d222d2797c25119b515be1d2856e9e5b1a0c8b84e4d84a23932794c49f25693c864b0867e9e3f45ec8f449db8942276c982859e9dc712540144ed3838e07241574ed180524cca766c5812875183630690c89d57180c1594e79829601fc0bf419b83360ee48584407880e127c4b092989c9b449c371476d880e127c3b64b3196624eaa4ccc2f31331371e2f584529a33485c71d44f59b2a398c27a8e6c9073398c6ca88391cd933fe6fe8e33041e331267ec1df0509336e3c3828493cf048473c49cfa4964eaa4ccc66d0c561b82127c24f07dd1d7e3af80fe8f8b33f407e476f8ede1f12495c14b02fd236e90384e291af15f42bf838e918f4d445c148b785ee0f7245ac49b00510ece52283b3266120668bc837e8bf70b3c90d45998e7640d228ac66f0719125e0aa9090875b14541d691b283bf00fc0ef42ff87721a249d941f78a964db206fc68901be134c24b88190afe46ea092c8b50e6a04942fd82ff23ee0da40fb866b0c6e19bc9f98599192d22d609285fb05fe47dc1b481f70cd618dc2dd836513320c422ccc66b0b311ae66d183291da513ee2ab8171219d0e7693b940a831b063435c826909f50bfe2fd82ff0e6a0f74a42873505fe04948fb85fb0cde0da49f982fb07391ae635c8ef690df1b9c38345fb824a1cd48fb873106d21e1c17f87350bf61b6409283dd23ee0a8c1b48da727960e722fdc7350e6204948fb836903ee46a431b8599a9e64dc216dc369261d07de092809509b215744908cdb0e6a030c4cc80bf24da07dc16c85b70b920b6c91481370df2325a16dc1250e6a2484061899909b202fc0fb855d012a49b4a7b81371b610b6605f80950aba49ec440892a824b030c39a8125007e07de4378ffb0e61049609282db05fe3792092c2db024a0bfc6e3873503ee0e747ae83bf0d2203cc45b82d9021e040c1ee86df1ada0aa474f820d1d7d0b6645b82ff1b8e1cd409281f7073a3d7416d83bf0d2203cc66e82d9024a0bfc6e387350bf607dc1ce8f5d116e0b6c66e82171b4e19ac2cc8e9f223622d426c8ac0916f1cd409281f7073a0b6c1328dea916b11fc2298ac085b3085c16c85a08b331064976859904ca3bd421084251dee043c67145999d721084212818d021e337216dcdc705fe1cd409281f7073a369c3358f5d05b609bc131859908324bb47b98421084a06340878d028b331cd409281f7073a0b6c131826f05fe371c7ae86910b32136436f88b51d420aa41ee48b58426175407988fd10121e0ca1b8d770206340c01588c68b33049417f8dc70e6a07dc1ce8f5d05b6084c56042db824a0bfc6e3873503ee0e747ae8da70cd60b6c45b88b50b32136497688d7084a2b0246bcfad04d23d622ccc2ff1b8e1cd409281f7073a22dc45a802b1eba0b6c2ea8da70cd61a4407986df11ae231c75082a90b31235e20c8427084a4bb47df48c7809a17f44f348b78e6a371c17f8f5d05b6369c3358691021e040c1ee86df05523a8470985d504d235f427d90e7083210849768fac85b70bfc10482151d420b6c45acd1104d233fa1cec2ff151e0e7445a8fcf0412085479782db1a3122d617f8213042208146a782db1ea10e7617f8f1b1daa085c1068cef1d5a0b6e08783dd05521b7a0fbc2ff0e6a04946e385fb077e1a44079820323ea033476b89990622393409981f7192e140c45a8ec11dfe3b5477182db06fa0e7245ac8b706323ee482588b5207922de7cf8ff71fe622d62ea89ce83ef17ec39a91f5019a3b5c4cc83110b3249049f882ff1b8e1a446d38f5d0cd607dc12188db021e025c08192ed116a4b2c45b839904d2235c0c648b78baa13ec46b8eab116e098c7d68d7d08423f7a45bcf631ee60c1421088c683ef071c45b924903ee415a46dc2ff1eba080c1df869101e6090c74f810f012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4082241c70f13410e9e3a3898c85ef0da41d382f70e6a19bc4ec88511d521cc466d871722e60a8c45186f8874f0b7c06290db077e0da41b294af09060c3c1d38947060a48c4090813713ee2f7c4d08add059a389a4fbd393166e29cc9d28a7c928f2c9c525470f93ee251a1d3c3bf06d20d94a578483246a048409b83a716762cf44b584c51e9e2a549cd87d8874f28b45468189074e1c3c5ee4a2d95221c0457889b114fe28b45df84c50c364972548caf11339120e2329235024204dc5b591a524722a442418b16a4732bc45af5235861e48c60d1923114863642918d24f222a3692893c739277d422e9a8908a96c71ce49f84a59826e4ddc893446596c6119452c521d8282486e2a5806f24ce42324b2d08d0fb21fdc28d8964a34b1d1c5a85095a11a4f7c4a24985933a263c4c290951a7d449e89c90be861f4624594830e9fe312ec8934fd79cca1a9473348279fae209a494c55512512a661b28a98922b24547f847d98a92186c9238b82835706ac3ec4fe3a34a3f8c65f82171be5366e6c6820d1b35485e8b88cd89387270c51152158e9a28ba8fac14123e947ee565925b15b147de3a38ac6a3eb161c25d934887b30f643fb51f1841a33027f1d1a5042608446694aa99de60c7c7f149699282016c4b44a1b9436252a49bcaa906b3050c423893706b147be0318dc2a3cb0c4c43f41618a9605040b0928ca24f131453a50ff93de288446389e0969303b45a45091a122402a5a4c415108525de4bb8b48a1d71be46d250df898a449a86cc73527b92f3e01c8bce887718e40d593ef08754256a9a93389f8f1a4c7e34f559dfa0bea5d0d0951c552aee1058aba8f4f08343d34227844e43aa17ec2fd21bd234e13188d28a8315048f249fd84c227f21f4c3e9247d16ae10385aa895312a45d0488981e62222696c4f11a59203610b880c9d43173c87f4e9b85c63a6a5cfc5711ea9257e0818b9e909f14cc42748b59da6257a10cc3d104311dde45a87768b5b0d9c2d642d9a1b20b62679c15b19e5276e2c389da9d3f3a8474f5181872a46028f5c0ef00524c5a38fc71f268d2cc62a58b30a3cf2f9c73b51dd895e2dda8e4c295055a1b6a8ddc05315f146c61d083c6a35b07c412151ab898212ec5b6476f97ce3a622a6c4c300e21fc43e091a325c21532354c05b141d158635483cc880f101c3e3454f8a821582215c54f0ede10aa8d4d52714e131b65718c6ca34f05341b3817a813b469c00c809ca34f02747ef8009002e015465c49c3938626ea57dcafb07c11e863d08b92a34b331471982151bc91de6088877898db31b4590519baa4e25c28c2c29706ad45fe8e38b3a86870d141a1517b998a38bc2128e32935b0534a7147a18f4229a22a2c545135945e695085a4a2e345c40378073140145c64c28075127545467f98ac0a24f12e44ba4637883218da5cad48f05f5253e25d894e96e334ac5ca4347868e449a5b7c429133d12865bc8b71096612845b75135894a12ec5c0503784fa3caa5d0cba117562f0424f8bcc9a5b06442c14b95a07e34b4212903689532e5425450058072444a771c18f23b90fa61f383e91dc53f960ca93949fbf004c9554fd7801a0c3a795c0af23dd2dc65b8849f170121367018e63109a399a6d4cda91bd51dae7f2876b1e552536558894d10cf12ec555467b90ce19ea486d1351d8e344410a8fb08ddf1bbc4868d109eff219c7ef45ab84d616aa33ec63f0cf9260e29c89829b07360c1338d76921b3dfc7d74389871238aa204c40923ce3f5a2d5c5ab0ef6102202bc05721851e9e3d3890c9fcb1dac7f28ec68c9b1934305868e9dcb3da4802826b1dc922262618888a08f3cc468e82071dc940e61ba923c9a57411c81c84271a55411e21084231a5d3be677c9046a083338c698826b1a053cf679e8f309def3bdc8204f759ee23bcc13590309e7b082477249199eea2462791cf231e793be677c826b1eed3dd67ba8209041e338a8a1cd7104d635da7bacef91a5e081c79d48a7840e229a77bcf7504d63bda791cea304d63c8a445c88b07793f961038d109eff03dc6be4dd59fca3bdc18f8dd4997321a486647b99bd6357c7338f7f1c0506ee43481ba8ddf1ee469680f919710e268a18d5e862f0e243778316a22303c48a89110a2bb148c24d5155a85a4e0c051515180ba03c2402c0fb1cc91e3e3c7880495771e9c55d514381ea332a875c059006a043c8755135a26a338c10b8ef8a26b084c1088d2e8ed71dac108820519e944c623d841909c144ae6f5907f84e239a2401c803102536062fc85ff1e750ffe20c83fe901b109440647b981f603d46c046778bfe19dca1e4621839243147f041e982e24c52000c00103d10fce2fe86211012202c3c187b903d200041f9410980aa042275fc43f21f523f63528ebe91a7084c2ea85fd11fa202440587830efa07a4000907e901b00b42e988d3101a5112893c3490a7543ae875809f08721124989512588de121a25fc4bf114312ec450442988522632886c5fd0c421fbc3c550ff8d26510a526c22f221525fe89a81bc8213042404f44bf897e12e452644bf931a12fc4bf50e78bd64bb2872c41909bd437e04b919d0c5e4a3a86dc3ab25e12e7e01a92ba944f098418044b5a55e412a254c4a9173e12d45db49af896a262a4d5ca27135e01cc4d54a2780de289a867cb37150d) (ReplayFast.packedGroup 6 0x16f42ab84eb1b4e439c96b85070e4a04c48de42498e0a0534275855703f60d741af80d90b22310c1248a8f121608fc31286270126256c2728ca9075e1cea124d46f18720e1c89e400583f60d9c1b28003103a155c002824905e2120c62d8c7b02e2111428344838b7616f42df8003103a0d941b38005049216442d78729151e30e4649913d015e1cec0ce83b5116a4ccc64442f1903a0bc45478c9321ce120a178c4fb18b509262ba85730b2251bc3968a8f0e764b445f440038b5e05342ab84eb0006092428492d70e5e15cc4f487508493000c03987050b7e16ec2d78729000a14bc2b9872d17f212141b382f1067609240398bf90aae16fc2de85bb0b721ca46118f2f102e4a7a178c36719b615d40a6870503f60d8417885bf015e16f4012852f05420cdc043852f0b7e16f401284fb066d1216382814d090a07ec1ae448583f6001403980030ae61cb45fc8705029a0d7c242862519fa0e1c40b9204890b1c140028073000615cc3968bf90a5e1d9a124c6830c2900162ab84eb029a1ca400241e783ce3f0c7e586951f99079e0f3869f0d323f420f3cfc71f890706836869d0d4641da03cc69b0d4a41c2001c2830cde01cc394814d0aae13ac13e800325ae1e7c81240038cde1ca40a6855702b613ac3938003000b27a4996400384fa09842fb832f1936315c6418c6b049232d432184850c12318410281e7104a1e143c48bfd0efa1e443a99427037a07045fb8ca500060014812841900f11216297870524c509266418c570bee50fc3078cb118f631842ea81eb090a2fdc124942729062ff465483950d4a1e9a3cfc9e90ae62fe439547298aae4cfa250c97709411bfe2dc80d908d51b9e1368d6c8d5b0ebc2d6454187aa15042cdc59b04de09d471a459b9bca09cc6fa458d98d2279c633456b9c52085c6644541a2562e8228ed15112b112fe0a6872906ad120e39392d680e7030c039443b81c23b421d3c4cd1a990b7e3ea84bf130226bc4cf4219a5c64e0c27041ad85021cc20d4d25125f504fe2ab910b278a290c96b41398d5a2f92039c073035204e437390ce827306b409f807321b20b7c9ae86e724d23fc403983d7073e294453b8a8b151a29742c385490b361fcc3fb879f0fe204e451a8219275e26ea10cca510a3a163454041ad827e1b9c4a5413f80e64d7403981a9035a04fc5f141ad827e2cf41d3813f21b62dac97f90e3181a2f1a09fc073027e06a616f8a82827f06940d68947074e152403990d9035a2cec262824d0fee1f043f990e321b62c740c482df07ae0e7c595919724ae06a459789e1027e14642c9843b153642f428e8b25166618642a041ad80e643641df86ab074e2cdc3808145017a163c03990d9098a152490488c70fe61fdc87187f1234604e410c839f251206b40c1856b0192068c3f28121080a211c93490ff11d223ac553884322d50e9e37f807321b20efc1d389a9034a01cc93484830a9225ac4b888c513211bfe39b86fe8877080c166861b181e10ec71943a7874e26923eac8a10fa91f662ad837122d51f564448bab096e2f0239ec0c520b51c3e52c91728dff01cc99046e780e60b7c991458b8d3e3ec2232c87f23122052223c3e707ca113a091c08902450dc6042892a85e304c408f421980e62c4a0bfc5230a6e05fa039c0c300e60dc417893eb21b601cc1d8830f148a0864223872718a9111e52283d1036e0864066813305e20314232437180e60ec4223837088cb0a140e491ea888f4c3403942f78dce14ea039c07313b21cd433787310e2e111c06686f705ee2244449873c85ef01cc223912705ee2f8c86d8073088e0d8c893858b05ef111c1b182f721b61bfc387846513511cf692886250e791c3e03987350cde3aa486d885103460e7c0908c6522ee468c4b893d316a91bfe17b8a23088e0d8c17b90db13de26c44f046fd8b0e1f52223c073088e0ebc428461f8b0e16145df444785ee0dc2039c2f721b601cc06683631132111c546894b150e152452889bb15164f5484a892914dd111e22389a917c611965b58a23178e422c59e4447888e187c23289b1128d187e187861f16761ab64d88b688c3f15245c187f30fee438c8d1861f118e2784a348c65073e04844f1827b1b21187e4f78053169a15549e88b1c888f25c44d8896a80e70bdc039861f1132472c97187370ab2111c8aa8aa114661ab44d58d4e8d5b24fc4a48945133a41a44a1461f80e62a1c039894b05ee28d41df8a8d0c3e195e3a38a748c3f25944dd407385ee1c3c32b889923964b8c39b8559088e4554039915119b101ce55092170d5a01cc0378bb3178a2d845ed4073941228544ff80730c3e34fa356c61b2a8e473c4e48a028caf0bdc38790db11462cdc1df865712aa2b941df86570312152490482df0fee2b2c4e691a311062e940a0812902ce120456880c901ea2b048fd8069081a0e242aa9377248a0c946f246578cae288c8fa8bc68caf195c355c7471789195e2a48189098a0b3430d87d91706146c37f86fd0fe61fe490d90e3104221e443a8a0d268a1aac32b86ac91470efc2328aa711462d9c90e89ec914746943ec851b243627ba387c2f70e1e165c44c91cb25c61cdc2ac844722aa2a844ac8a1b134a45c44c2470f85ee0efc24189a9074e256430d893d1322050492d85872a9e26743b487f7130e1fc49c8855524a6)) (q (ReplayFast.packedGroup 6 0x31e09280732526065438d80d31271014e40b910502c900a600890d30ab6169493a94af292602fc0878111245a05e4a88825c804709147f7823e803f01cc0a78ef1212209a47b740198a9605041d28dbb02cd00460148011024a031a008c5b5002200a403981e10032008c31d801f28ea053c2e18673164500a606f8053005212041f2940b126a2194443807b0282212c09488ed2292048438a88f081bf00a420d88f480a706c44938029126a129c9a640298c7624d4014805311c6037c46e805b1109014e029822b2a4e224a115c0290363249c06fc48107ca154c19a949a80a700a424083e5281621b42a9949b066a13da014c48107ca502c43d83bf126a00a40d8807b00a6037c44941b18362216a029c3a7090224d44808053126106c631d893509020f9428586f10a260f6411588d9229204840d8955484570f94240850b0de2144c49a83d912024524090855501e6171c31d8023062a502c00883e700320e5412d85472412423424e8451088e026c11e8a6d045618bc1cf83571675151e49a851309020f943fb87f123464214090914912010f6649a909707b204a2289c48107ca4b0a285c48107ca502c43d848107ca142c09088951202425c038924c874f12041d38028894f2264240c5470902165c49a805b1225120624084a70c3e144c31d854711ea11c447545478902224a289c0c70c76527a063c011003e01cc0634481831e008c2408fe68837063c20d802889f345b409844a7894e248a27bc86b10e6016c42e42e185c2053a24bc2751da9092612492431ec209b47e944818022008c2e591eb26b10fbe71e83b79c9e0c7472e43b18c3e167a1c0c3bd18da38b2182cbe71cd2386480a8e2a84b71524126c3a123620c143d587b30f4a463c1c0859c829f053c4ea825b032a45cc58383ef2526048484987f52172093212dc25b12c60fbc1d883b7117e2bb44408b0721261fcc3fa90e321724bfc5748b1100f62a8c1b281210f9e314a238c39510690ede0a789d48763053c4ea88c1117e06641f7814f076e2c1c84987f521720ec40908aa314790ec61f7814f076e2c1c84987f52172471451d83b114710f261f584f909ee048437881a328fa493a1dbc54710fa220212dc25b029e230445f92c113a90eb61ca851284b7053c4ea83ad15fe1fd485c83ef04b62be41d894f3160d0ec6279888d07da4aa498f83291cc5096e51f814f13aa0eb43f990e3117e23043878b0704b6053c4ea9139117e230494981a315da42fc97f8333029a2ba212dc3ef075a1fd485c8121049b2a8c588414f849a1fdc8d1814f032a096c1f78a3f22ea1202126c24d075b0fbc8f48afe84b70eb40a783b70b2a096c58381950e36223c1c89157016d096e1f787e316210936588814f075a09344b1807b0e8228fa126c14f075a0ea48d983ef1182258caa48a8f15fe161c3f18769160e2be48da9056829f053c577824d12c622fc46083ad07de2c443f18b0720ae04948da91bb161d09360a78aef15da0fbc126954f15fd09361d683b1147e05041f7854b0fe61fdc87191a328d20e7c9178a8f06c60b941eb414f88e22bb40a7824d2a4e28fa126c395075a05541df83ef0776455c12681b91606277c06484af04b60f22126c3ad07de165c1dd824d0b31053e576847112c6053c51f8141229911c623883a315d911c61cf83ad092e28fa126c3ad162207b41f7854b22ae2c0c257824d0fea42e40aa81b901c603a445f88c101920ba49f48b072a360fbc2a584af049a1ffc3b08471279a03f457c806920a5180e07a80fb17f50eb61d68ae916222bbc1f786030fc62c1a301c3ef0c06258c0a787a3147d180e1f793d515f215549e893d301950eb61d68b1115d22bb43018b070dae26c451f46d7a86222fc4608a4523da04841cf89368c070fbc84987f30fee438c8d192ff108e277451f43ad8c0623041d68a3e8c072ba40ca83ef03462c4409089eb15fd16f60b28c548ac746844fd4547831e4ec40d1886110be04cc8af45098232315227dc3b50a8e4702272ccbb0719136e29f858510321672242c53f24dd0fbe1f78b0a890729548f581b6870b470c06e80b9005245e465c84db0ef10e062b2856307090d6e9bb8431223d035e06b905684f3422401e80c684b71eac3d98961231e50d203cc2bb00f20702124d24304ca09cc7cb419d9b4e0a145774131a5ee04c478e826d1d8104c613482751f2d01961a2833f07150016032834680071ca40a6855709d616f42df8705000653cc4f485910ae615d4098819d06b600141b3825b060209e412b948d004a1cec0ff824886030e4419c896684b706742df85bd03f60ed41c086030c460c048da933304b600921c0c40f076a07ec2758557029a27a42ba85730e0a4d4c30a400582620ed4002435b826205341b283a90a8d04c60a6838106ca120c09883af06b5120e1b292048703120c1c094f3081e16ec2de85b90b7e308c00187050b5e139424286c124c5139638286b524c5121634186d6890716ec00194f3081e0e042de85b90b7e308c38286bf24c50e061c08003050229221c0c4eb0aae0534a7989e917f215cc396435f8d321a5478b82f19e9a081c6a542498a5e0e0435f86d10c2900160a6854680071c142dd85b90e5205342ab84eb0006207400281fb06be0d7412489e9278214ec485841705e20e1c6e242f18b7e) (ReplayFast.packedGroup 6 0x53c2c894af0e6e472c9c1851f25aa06c44d28a1f176201c46798cd9277e3f7c5418edf045e0d8a3cfc05b16a106c60d8805b178906c600781b115151e6e172870e8f2347ac33347138e26053a3c7d31b029d1e269b7814e84b70e5412d477995164d644968775948a04d409791ea81c74d6407180e9001e1da61e78a448ecf478ca0586d724ed098e605876704ca098c622476798de09a461d4753a17602bc00f473d8e4e1d4a014c14f0ab616440d18a452526524c2bd873d029a05e4014803525991d4e00f91cd1dd51cf61de873d0ea32914636474d9e6e34a4816902f244640c239ecf83227a4fea38ac26d1ead1c3e03991088b371e0c3c744fb8b3639a46f582711c55004600884fa8e0700443ec40d78022035a36bc0110e1d1ae6008873c8ce700443ba41a9802206a2073c01101cd19be00893da8c4300443104667802232e20ddc0110375195e00890088c770044381463580222d6a316c0110ccd186e00892488bf7004496545cd80223e1206ac01101a9172e00893988b93004443445c780223d7a2e1c011241d034600880d084bb004412e45b580222d722cfc01117ad1636008883a8a8f00443f0451380223f6223cc01108f114360088a368a17004499844f780224bf2253c0112a35120600890c088b3004488c44478022415a217c01108b110a6008862c8837004495343e780224c521f2c01124f10f660089250879f00448b543af802242fa1b4c01121890be6008882c85b7004486341e9802242720ccc0110b9900960088024812747f403985910e6e472c28f92d5148e4b8c0a780bf022243bc7aa40319382280430e89ca804700c41b4809305f20b6c039802324b207bc063c011237100c603980bf21de52bc0078881033200c456b8add0b1a06640188073029e0d940638a99154a0c3c2864199802206640078881006252bc0f48921238a2a5454b81210de616148f08c4083d306640078881024a00c44978a9516762a4c018953715950666a578011075e00c400781e9033228ba1d7c03103d252bc3a641e98e02454c007888115b200c61758030825b09d469282071e69045608a8f1704d23e4a08ac27504da3af2027c04f0c3a186c5d6404fa0562f7a021d0231de20854693403184060494021804f117201cc0188365015e031c12f404f840601cc02780bf21dd013e0088043001e3f8c03f808b03d100c60218365024a080c039814f221230e400f950f0062446c08a890d009e2d5c524884f0402073c00a8c3b0e0e0c4c29d8ec302e60c6c6d1411586ca0494101807314923022027cf5d042e084c486826519b900c6039814f04064424092801f2a1e3d7474f820d0406010c0399109029e3a7c63b801f06ca056c7ae87fd04124ffc04a8171228a3abc8738da307b235bc765831b006217a402780a907c63b0c89986eb022a1be4279812c8087080c039804307ae049410180730756007c05792ef0b6216e431983ce87570f5c1ef872707560ebc23243d98d723b1a1e7c29b085d0946128814e8773106431a43b380e61cd4069411d921e04721d3c073029e0d8e73783579bf609a471243318cae2a22115c33104560d5c25284af17810d5e5b783318ff60cc425684b113150cc63fd8989060b13145db422b979a10a425d8bb8843345a48ae8218832f065c8f540c397ce3a12010c66f029d007600e88f2801f007447983310456056c1ab801d0392071400781c7002e0e54010814f01864f2c17983730136411c4544021872a072401083cd05760c12010c0210456152c3d9918f0b3a161c181422b845622440108331072a0d8c43b93b122fa2472115c3a7076607140e5822b10c604dc6c843b3874e00842e481c50b6e072c37c822b11be239c37991d71dc2392a1d3c933072a008441a861f0fd61bc48f1887687074f2c0a74363873e4a0c43b43578662008400e859713790cd63938e6e866308ac47442dd8bf62e0a157c2dd029d008600e81c900420abc198818f066a23a41dc8cb6866b23cc46781cb072a30f2198c8cf003a23cc0e5822b11d20ef48c042af803a24948e3889111e6014449942859156169211fc5c50b6e427a00fc2851b4e053a00ec01d0392071411f82bb07a60f3c00f423f80e6053c0e481c51b4e0bec0e281cb07a20e0a115c71b0f35007611581c900e6053c0e2801d05da369a00ec125001e0074644422b8392072c1c58073029e08fc11582af04da09a41aa8073029e07240e28da702620f5477642af80e6053c0e481c503960abc758826f039e0cd47a942af91ca07240e281c70b7e16dc18c8eb31d6e3a7419888c306c6225c47386330c363af2115c1c903960e2c4728073029e07140e3822b29820abc4eb80e1091e21240c692e3098a2382115c22b0392072c1c58073029e071400781c7002e0bac1728849112e073c7798ea30662230c753836510c6026c0378ce2845707240e5838b00e6053c0e28f631db208ac0e7833585ca225a11fc073029e07240e281cb073208fc19a83571db209ac7b2899507aa0e0e393887e86af0cd4039814f07320e0c7fe83d520690cd6039814f073207240e58f6907aa265211fc073029e0e640e481c50396369c11f8f631d6a0c847be872707b908fe0e481c504560e0c9fd82631de508ae0e281cb168d02f605e814e836300441d941679af2053a06fc0c3029d))) (q (q (ReplayFast.packedGroup 6 0x42da316c3c11f91127e1f6849e8a7b1a1446f451987b21cb21f8c39b05c5067617181ed11e622b431681d5003d05762bd8ee3029a469c0bc817b006a027c1a2904c813b1ccc04e40cb8b8e199a04eca4502424fc48b485a9285a149c24e90cd019202744ce80cb143201c43e240cba7e202749128ba8813b48940ae8849033a291401e91690a4e4334446809d130e032ca169225140648946438ba30b1245a429390cd019214f4522812100421cc437893c322b21f6c28c8f2082bb0274522803d244a4fc41fe8849033a0fc4065409d948a00f48b48527219a22340649225285a02742d4849d0a7a321c9f881210eae244c487898f1276265c429885507da05743b6870b272e4cdc3728800922748945da490f921e3f74505490fa29e1f6c4b08f29141e01c45b04757933a285c5d38bbf0eae2f22424c0730e72350c42441b5801e142a0cec19d0e664fc45c4419d8e66291401e91690a4e4334446818f22d2149c0da90cd09e6291401e80210b8e0a548b6819c9217302c485826504da31f2485cc6f04ce3252480c20919ed23d6184836e91e716ec2d782e91fed238e4718d1291e3019c01248ef8842109c682826919cd23b61cd8a0691d734941368d0091cf3b944738eb304ea3db2473c26904da3bb2464c8c9181632541358c4491b32c247188d6301ea334246bce311c6a11bc71740b3899e1a24059873326e9233e906836f048d119607b8d7e88c727ec232830d10fd04b6a048f3d119e04b423148cf825a33822c6c58d119e235c66f48cf84e209cc671458d9a2e33ac1378d3081670a2c47388d9099e0a8405981c90b1a233a46bc2751a21163632588630d8617840ca92c90b1a15f446b90e10e55239e399936a91cb09bc78548e384de339a470c26f1e11237e20981f58c4a07d246eccc1198a081465f48d984a20a2c344913d0db9233e344828b0dbb133c39986dc919b02ac02f8024918b00b41b248c188b20e4a45fcbef17da160a45ac525186922a61199120849b0e54126449f893e4192451c4890c9d1e7e0b681730c2505ae1b6836f02e2090a050c0a102d6430a191c3230f3d1de66148779042a3b12191c8a31e0a0c8c76d48a386562bd23cfcdbf1b560c846ed4779842e30a23a3c7470ef225e425e8be08ef312ec25c897a8e8f2de486f8b7a834f2f840d38b7a836f0a2c14481b68e2b152c8c146ad823e0092355cb351339146e344950887d31c6c6dc41e783ce0fa47dd82651f010fa6139871483cf40c47b882671f5507062e481b280f3079c03c86a103810ea606e83e8870b18540cc43658ba610842fc88ee828b29140aa90cd026604ec05590d100c2009209cc139134e01ec5f24139877e165c3558be4812705140398093004604e46ec871b2526048409a836516760ea43fd8db886cb2f945788bda82731de41b2813916750d960a283650d5a314a0a2cb910ef206943a3800f0ece051445e8385072a45341e3851b0f5e1fc45f291f317b50e162cb879f16cd051638d81450e8e16441c29293026a228c38941458e8e003c1c285910ef22cec0a283a5229a2da438d9293007a11ac451c39b18362742235d293025e1c6c0ca855b2622164405e87e504a20f3c8998e7b26fe4204397864908d6122c5cf85bb0dda0a045a48dbd056522861ec81e90e5d22669c687e48e8f1cec3a348979cf2031a3a3d42d1cde2f843a3889717ca452c0ca88a51516284c4d3929322e612ec0908f4f17b5225e1ca8b688e8f2dec3a38b8e8e7b4e344b340e9a6b2291407483ce84c3098439e402984c200a213cc26104f122561308ede835b0984775414f835a053a449ccbd029d1ae635c814e8ce719cc0a7489192de053a039c073029d223613091d2911309847aa488784c25202442c2611e55220e130918a85fb098417e462184c21882440cecd029d21f6828814e8caf195c0a745158a2a053a43dce4d029d21e68cc814e8337066c0a7487599fa053a439ccdb029d21b64cc814e90d73a6c0a7486984c23bf2432c261149105a6130816890c70984573462d8c5a053a430c2611671217e1308b1890bb098497c485b84c243c2428c26124fd212e13092f4909309849014847a14a053a422c26118e120ee13090fc906b0984977482d84c23f82371c6e3029d2096130940490430984777481d84c23fea069c26101a520661309164830309840c0481784c22d5a1aac26106a91fee13088cc8eef1ddc0a7450d8a1a053a3f2d389029d1f8613095168fbf098487c47d9a8a2053a3ead117029d1f3ea32814e8f9709849f947c784c24d923d3c26126c51e9613092d483bb09840ee47a384c243b2338d0b3029d07a60f4814e8cd319a40a7466d84c2421a141c283029d074e0e9814e83c309840f0427b84f6053a13fc27f029d0a06140814e84fb09f40a740c5818a053a13bc277029d095612a814e84b309640a7425384a6053a0edc26103b50bce179814e85c70b8c0a7425f84c2097a2b3c671029d07560ea814e8a3f429c0a744e98cda053a0ebc1d7029d02ee05d814e818303040a7425784ae053a0d4c1a9029d035606a88b0870b2f9428f84e9017e0e12274c07b1fe9057624f83ed0b1213a42a790b70f8e1f2c2b387df02ba453a28fc07b21a64fc4422851f263e29ac1f88a748a3f4fc453f891b083616a20d8c25d02f5024e5f0809300e6) (ReplayFast.packedGroup 6 0x39821f3c45300820f9c24094f8839b0b8c3658075039a1b4436a88f116460cc41438d4705d20bb41b941cd8da21b2c17782e305d21a44591828b050e0734051841907e21ee20e6ccbf199609d466a40758e660ba417782e3103e221c930809d23be16a436684cf28720734373851d00ea2bf228ed041124209d41348d0a80eb14747f98075127907362d486d30d9a0b8c17791df27e24c7c174881f110e4984143856310b614740e6891890b734dc13a8d50905f14942919262903f4c4436a942c8f4b0db43d247cd98da06b48f347a5806247923a1d13301b519ee23e867a8e7b37b413a905d1e8a361c69d88a720a91cde1c6872f18da0ef438c81ad1215083e1078e9c8e6b0fa463645fba09e412c81e8f41244634da2b1cf1b1e1e3ab467792231e3904b617682e906da04b2250c4172a01102e9d4828912cd0f7e1ef8f25040e34221efc215041233c2178c2f11e86081c69c42f1842a24020e6c275039a0a1c17883dd842a082467d41cd84ea09a40e68115042a342a098c13105c50f561ea8f0087b7083c6f043d59d4a083c672433185de0bb4174894c825b003c09641b7a91a2252096c1b70d9604b4171839b201506de09682e305d2076417188e705120f540db833115c50f567fe901104ea3b9a096c12d05de0f7404e83d50cd61b3436386cb0b2a0bbc17182ed05d220d41ed845307f611fca3e884b0a46103c76b872511750f5617782e305d220d41ef83d50e6252348c9886911cd0f5617782e305da0ba435f86d50da2114c1ea8a070942231414492b287bf077402087fb11cd0f76176833118da0ef4728433185de0b8c17483dd0d960cc21eec195071a464c43e88e6825b0bbc17182ed05d2207c9c283dd07be52341c686d50da2464c4738929050e2214096894c87bf1b2c8d082ef0e360654171800d07be0a24899896687bf06544e943dd98da0ef47fe83dd20221b2c80943dd84ea09b47738af31ed50f6e5038d2687ab028c5038cd087a346aca3c43bf90ce2ac218fc31f077e30041928c3e877f0c6c18c8bfe863f3214622831f18050ece39d8c3118661e921b1c05500490d5e2bd834b80ae0eba198d1a1032a4a4c43c887d0e790bae011948c85833ea413f426589d613bc9dd421989d6266a0e7c0bd004904e63ca874b0cb900c640a811910fd008e01182eb00610496229947d08fe104422340318062049401183d51cde00f48c392a506ae01ca027cce904d23422018c12500460f540399293227a4a941b14023a54a01cc5ca8219024a008c0d0803d254a01cc1e889350392192c89e80af10fa102c39a80f30e6e0f440b88069024201cc1df92b127521c9c3a185e1023248642fd8031039e04e45f0804f1d9d04e603981cf077e04e41608de4827304e41984031a42a2494132803103ee161c4178ac884cb3a441a58e66804701cc01183dd1cde5214132402387b6008c05c800f0432068401e812500e60f4449a864b227a4ea438d87cd0e8604641d9833b2562129c86a843b12590f6e10c803d00e61fec3df421984320f4e949913c87570cec604421980e64a943e14125a54a0eac03983db043204941e98817001e219439583d90bda0f4c2b143db87ae0b941ed421984320b941ef948507ad0f7e49a821984324d5c89e4219a54a0e9a092c72707be17a4039812505da4ac2092c125034615fc2bd8c190e4e0f6ca4285e900e6216c392866505d6274414a803f0432236c48e892e824b306439383db290a17a4039885b0e4a00f40d087c70a0604943248665220e373445585291932302c1348913021a0444a00845109523132489c88d123a236c626412580e61f1c01e8c190e4e0f6ca4287250bd24ac409289d11226326249bc757048924d617287bf00e50d3e1a787068ec71d8c7334933845624ba475d303079d23164758d1c8e1f352c697826d1a111a6634c88c48817426c20585c885cb01cc17281d90e1d247624e822b215e0b7a387c07307aa24ac17283d50e1e2472498c95517c22b1425e8952925f387473282691be123c66f88e8504ea3992296c52d0a5213c4478492d8a46149c033492b9bd2396413a8e4e9253400480d82751dd1249e47e9186924b47dc570490b92163dd2373cd75228609d437349239dee248c13682751d75248e7c682691e25248666e826d19d51b9e3738d74923b1c9c633491b845648aa489cc0b04d23012459c5e918cd1d8e70f82690f1a37ca285c50b14891ce639c88b30ec5045608a8ef891672d8c39c88b305da033403981d90e862222487c95100b624fa00dc64b0e3d003600d800d27ed0996487826f04ca4a946f1490f9c2609a49528de48493092417d490b921609b41348f0292173adc13a8f8091fb00d401e817691e7330c1348cbe84934a9412448df9cde3a6413a8dfa919b0a7c00f48ad816e4dcc00f40dd801e02e405f80dd0ccd220613192a5121521f60d1803d0ff5215632592b090a7161c9974849a43e0f2a41ac88724c10d9634c83648dff15dc37f43018e360c02400c20d11f91f6e2df88f28a370bbc28d47d98d6651223e2c0730fb11db600783d88eaf071c466471f906a01ca1c7c33f271d022e1da91b306d20e3c38f830b033101fe045807f075e031c0d1472d83961bac0cc470b875e160a372c20d22191a16039887c8a9f01cc4404407894a0fb42a780f5080e)) (q (ReplayFast.packedGroup 6 0xcda0bfc71b02cd00160e8800f017a04242ad85a7262200fc0bf83cf08620a0c988855b0b4e004c097800f0ece00dc01f8907133611540b692830212024c2c88239071a1cbc6368579000a2beca8042398b2209920e8c0bd0212004c2ad85a7262216440e881c5007e1d9c0bf816d079e08e421882b904cb4eec13282f6857307141e78013025e1d9c01b803f120e156c2d39311133610c422a84e1169200fc94181090ab6169c0498597222a0ae43748fab1f360c747de42c181da54020bfc1c50ab6068c9528af302fe21cc92742b9859608920e8c0bd0026156c2d39311001e03140e8836d02fe068c1e784310026068c0b68121001e1d9c94181090ab6169c04985910b2e08e415c8c731f563b2429d8319071e3e6a15cc2cf133a0ae44d4896900b618c4288896c857325144a093a1129108e694183e683a3003c94181090026156c2d380930b2e0d9c0e882cb044a2ad4163805b14490896167890f12ad07460a693110ab616446398fab1d920c9418c8db71f360f3c19f84310a7505fe06281a1264a0eba084c17f0502004c2ad85a7144e0d9c0bf92a5285a1c9c0068817062636940bf800d0026156c2d38a2706ce205c1899385254a50b43918591026a09e48c386d318160ef4084417f844a156c2d3817f144e02f49888013001e0db43b3814d03a20ae4397823929250ae6009931102fe156c2d38a27001e0db40e88789029a1d9c11280bd05720b040d190f3061a43720e8c55b03f20d241ab81d08583003c3b3855b0b4e05fc9888a2700260db40a68225017a0ae413f8d908573003c11cc135025e00dc1e7843100cd0896007855b0b4e05fc5138225002604bc3b3803700c20a549888893026a039c029827f09c231540d58f9e844b003c2ad81a3245a031402a83ae82ff004c1b3822d02fe4e14157829505161cd44854223993a32843498c9e80c34c449148061091a04d409791eb287105fe009822d04720d9c0bf82af245214a49ac8135285a164439b872113a105fe9ac8013001e1d9c11d822d044608e41b3855b0b4e4c44a8081d10e6e05fc8948c6283a302f406283e482ff004c0078767045a0d9c39b82ed239a06b4636861a8027156c2d39311001e1d9c1a586bf026a04bc44b82b90026009405e80ab144e4d64112872f0dd21c5c38c817f03a2138416090b483a302649bc842908aa266c39b417f8a6a05fc58f81d10e6d0b0600786bf06960ae4112872f0e320e3409781350026009405e80ab26b20a5c14984bf0f9908960078013069604bc09a802501564d6435f855b0b4e225c05e8a270162249ca1693110b221c8c952827904ba16d42948c0b217a089427090b505da0a5c386810998da31241348c8e8027156c2d3800f0d7e0d2c44b82b9026a4c44009814b06e24c0c21885cd144e138499e810905021cbc374857d0e2e2c1424d9185195d0ae6007834b0d7e156c44b8135230e003c35f82c10696156c2d38897144e02f44759311026a1734084933d285a1c842c881a10aee160c45182b905d2314a2bbc00f069604d435f82c1285a1c9c0d093110ab6169c44b8a27017a23ac27083cf0862173408493850a5615dc24d82970a2220a40298634858350b43908727001e0d2c2c88703017a02bc84482c111911afea1686bf0e421c9c1a5855b112e04d42c886f9017a1c0c43994db18a51be63fd888113a10b2e16582cd12f91b4e0ca94db12cd1afe1a586bf0da61ba61c680528da74a9463346bf869621fc952838d18a61c0c05e80af0f7d0d2e2ad85910346541498e817711fa0d2a335c1c50392007a31ed4db0e2232da250c79f09410f567f6858285e30bc41ea46358aee15e424d8393052e31b4646461b877a242a1abc55b0b2205c401a8357034510c600a8415086213821f3c5970f410bb600792930e3614441da82ec86631cbc395861b0e750cb68ba8aa285df039c468802485db164c097803d032a009419680af27010ba61da82e391324a4a0e6c1a3267e0eba098c25f05c1004617482e303b20042096c0e7116102b60c7863480eb00fc446401185c618f41f38010808751644be40118cd604b409880ad029a004436686c70c7a01d417782e305d2221c00682ed279251f42298043203e0734198839b1a551ad61da83e885db003c35a82ed0d7e36c464583cf026e2bac84446bfa1e60ce41f446b5a342325c3b2872a8cd719ac0984011825a04c435a88b30d7e02b400781a105d2053435a801118a51afe09880ad029a1ad401a82ef05c6003c40a85e901b6221c00683af002243ca35ac2e310a204c435a863d015a05c40968d9106720cec15c41318c7a04c2176c6e905da1db231ec2e3015e02b41f8863d0e5e0a241778511015e06b48e6872927ed18f605682e305de1fec39480af025a44f433581950d960b8c04585bb07e21eda176c0030df102b617180ad11be0bbc17182ed0ac744f41fdc19510f90bb617482e305de01d405686c70d9a158c7378825106a23cc176845307f611fc297840f07b2212a176c2ef05c60bb417488ec8ac724bc3b18e6f0bd620d44798453084e40740e643f18e3620b2056c2ef015a461c17183e78d962c8a056c03d0159073655e894f157102b60d180ad039a01a436886cb0daa1afc17782e305da0ba43488195031e068459181c905120a2c14381ad0c7a04b41f389730e7a) (q (ReplayFast.packedGroup 6 0x1a1c36f86230c0a181c31288b7192614043928279073a14ec06b80a10a26463408941d18e4a00f43e385e90d661b140e882d9015e3fe216cc6c50d6616ec2dc803d27ee068426987730a6214bc61c8615035a07ec14d8fe483a316fc2dc852b09e2098c0e880af28b90a16007819883c317040f090dd0af615d4323866903de2744020803f0342047433282d909ce4ddc14242d98b824374a588285a39a36920f7c64b0cd2047408887c30b8a07840c8859f032a19147ce878c83c30474334864b0b62078408881ef220e20ec61c41ef823a17140f08107021e044405c81a3007a19a432584f10a5a098c2cf81ef0f1907860d1803d0c8e192408e80230cd21914332800d18a2223444788db000a3f9a08ec6490c8e078414292a502390a160d08284823b04740f085c10b6243a4875411d8c8e19240f085911a5a17042dc85b121ba0474045831285830414086892c83c3192433486450c9619942d88309264e20ec0f0893281a303446ea41e18cd216c441d864b0f860b9c33283090b8a0b040c885cb03c10b063328669061216c441d85c505b2504c3259107058230e2184d2a50b8a199432286470c9216c4334864b061234b449780d581aa02fc16f40d58952035416f43098b22164c26e84a91076313a160c2e701be0d54086811103c322e4092413591ea00c2040cd831af901de7d4838c805b00fc9088203241644fc7d492a5038a1efc057802d1cce398c73480771cca02042378025026a22a496e83b7023238fa09ace6501e6044c66582a5053a04d434c8e0c80ef398c73380f3020e043c0298ccb053e04d4701402d807e07843df80af0fc24a947d483630b664844101920b227e071407982c11c5e38cc71a8309020e043c6ac8cc522f6012c016922300ee37f43aa829f0fde3a8471b43098102009418e83291c4e0c246c742c1807e07843df80af0fc24a947d483630b664844101920b227e07141398e7f1d1a0b040408025063a0ca47238d9d06130c2484042c184e603cc083810f1ace335409a880d05820a7c74a43639cda3a5c1398e3886c31d946d24357807a4fda1a5c3d90e5d064e3bc8192869312f425d8be0866f0aac7084323806a02ac1b1430d9efe44ea16bc2d710790bde119900485db0a9415181b885d30ba483d90790d2e3f3a174d07d1fa61a4c3508fd485cb149499442c7858e0012165c0bd094e0732163c073058e20ec00d802311bd0b1e01185b100e6006c9f8948d035a13e2160ce0b04e637f215ccbeb05ea3014607826f183509966558cad18f21a4c63f42618dea1bdc0cc423f8b62076a11cc2390d46162a11cd03f0d423eba0f5c31d1c71006e1728073126a006c1e984fb019b00fc05792930fc1006e172807300361f1c11c401b83d624d4172801b047e4a9462a401b815e006c1eb81a1007a072403984fb241621843f080cd043a464409984a7125a0a9421d863c803701cc00d871f0cda13ea0f5c93505ca01cc13081eb09f644f4a4287232201098649a82e500e622a403980af07ae1c7c2d8803503c108fe95281ea84731c9c27d42258e46160a0f5c02303d507fe08c8fe683d701cc2a082e5003e07ac1c383d683d70b9400f8073035a17045ea831083cf500c676869307ba37d20b6c97102da25aa0ecc6410dc9074629484ef070906ae89a8b788327348c6878ce082db152c126415d8c1a0aca09ac04d084a00b43a78076821313ac57540e98cde199a068c0d11b820c9476e40d186360c646d64061832611a444740539cc639ac6658e671c5620346af402989020d82009c011144d001600280df0ab6001405c85a7285a4c4426880130b22043c08380bf022200a41f284f702f2068402980610af21c8438d882d094243243a9904310c101862c88821115a160c2948843066e0db2029c72326e6160c29681f903de0db2014c23f0cd500160028825000a0424a1685910052068c09a805300c221f400f40618e461be2029c0130052068c0b6812f0ece00dc09a80050212156c40e866d0302218441081e1071a06b41b387170b5e1c1c582806126b231b41de81e6805306840c78195005231b4771819103261d9c00281090026156ca16836d061e4c94012803f04c20c8a014c0050212004c2ad85a706ce05a40ec81a100510016988855b0b4e03a40078135017a04bc0128431002650b4029872723c600dc002815d01a213840d5846b077906ae1a082c082bb03a40d0805305064c442ad85a7001e04d408480bd025e0094218942d0e4e478c9d1801302da00dc39180930b22165ca68845526e6160c27781e90cae17dc304836d065e06ac8e3815c835714ac45f8c751876320462c85dd03d5057616582250f4103a600280bd0ab616440d1815d018a064489c800f0049014e00281090ab6164433580c500a6068c0ae9139075d014e0098109018a19ac00280bd0ab6169c988812f079e10c402981ab08d603a41de41aba62219ac1e78431025e1d9c0d540538cd6004c2ad838d0e5e1e44445400580264a0c0e8823906ce053400780bd0ab6169c9888591000a14341ab922d026a04bc1e784310a7613bc0f481ff04fa0fa47204005a506074411c800500a6068c949819118be493a11cc17f18d9014e988855b0b4e003c00280c5017a0f3c2188013025e1d9c0bf805318aa06ae1b38037001e06ac7cf84e101ce) (ReplayFast.packedGroup 6 0x6c65945f9803631721b6c01b06d9178e00d8ab08bbb006c44d40138036004a2e9c01b1641173600d8b7c8b97006c55545c580362dda2e0c01b14c116f600d8b7a8b73006c5bc45b580362e122d8c01b16fd16b600d8b868b3b006c4f9459980362ab22c5c01b14c5160e00d8b808aef006c5c4456f80362d022adc01b13e9150600d8ab28a57006c512451b80362aba289c01b156d13f600d89f089f3006c4fc44ef803626fa270c01b1685137600d8b3e89b7006c46a437380360dca269c01b0e75134600d8a66899f006c53244bf8036294a25ac01b14d10ef600d83bc8953006c5c944a180362e2a24bc01b1721123600d8b8c870b006c5a240b38d12004436e801b099e123436186af26ea03841c280b321960014363802100ea063425b88a4891b1ccc008936a86df006c1b743dba80608541ed4429885212346fc83291b15123619383251b3d00b63df84fb005a2bca1b5c09500090c2e229800485ff3a4c74584211d01067604c8004833721ac12883b511221a14185819d0f0d01ee25a86c916e10016002836b175e0bfc2468bb2800b006c0cd836b175e0014501807b2a4e2d321b5c07b169a066c1b59237072a125c8be8ba8892f0dac0cd807b169a549c50191e30de21fac5da436b94de125c4c382ff176623fc008836a892f29bc47f84a10ffe1ed424b839f0a15125e24b819a89431284501854b235e2e72250d3b11752161429f859d0ffe1ed40cd9283073e125e03d90a3169901ee24b807b05fe2eca1abc3572525125e17f8bb300362e740028a03176a0294246ca6f078749d404e43ada71a1ba217fc3c3130e006c0cd848d175e001450183ad05fe2c941d282cf0796058c5da43ad83360eb447f8a6f0a16037c05e80c5173a0e7c4c38667097a0b3c06491ff01fd12362468a030786261c262819b059e0bfc59284970ade29ba24bd3b126b22ea430f80c90a7e22ba246c3c3130e066c16783ad05fe2c94846856f0ffe29bc3da83cb07421e3c5a643c381be0eb60cd8819091a261c0cd83ad14de0bfc59283a5058a0f0c3d587ad21c61f2484785650ada40a45ce448d891a0eb600d819b058a0bfc59283ad175e00145228a0302422ed40a18551244220640cd43ad833620640cd818f058a0bfc59288ff0a16068c1cf81211662280c9e383ad130d0bfe17f8b4d092e1d04246c48d14dd125e00d819b176a261c24b8a6f05fe2d340ca8691076a19c440c95250f5e468c25080051406554c54f44a18036010c2cc449785fe45bc5a642ff85fe46dc53743ad83364ec426d8ba885ff066c17f8baf0746062424683ad130d123624b819a85ff066c17f848d059e261c24bca131769123600d82ff000a280c5de819a85ff471c53742dd8a920e5416e407b80f6066e00d8b74815b04cc09d80ac80f72ed45d7848d00f6261c38d819b2a4a1ecc8c79209093a12bc17f8ba281cb4d649748a4501ca0f3a248c7c709f5123603d8bb5175e29bc4c381952526048418191e909761fdc8d18a9f140645cc7a78ba880f72ed4932801b00f629ba20dc0c5039d0f5e3169058878b1dd49ac43b38d861b141d943c18676448c10043b3a07a34dc21190448377063c0dd43a9875e1ab2120c8cd04810b6e0ca82da8357006c0d584bb23b90dae20d83a8835f02f407780c50ccd062e00d836a829f279475040438606006c0d2818b166e0e8c5b5807b00860e7c25d91e90fee1ffc3f891a30f6a54941d98b690e763464157814f201e06ba1d9c39f0d2200840088d19076638d471886cf0d7a38cc71b85f9102618fc1eb43b3874600841d28b1d073e0f041648e651cd206bc36786bd0b5a399c73589ef091a215a0c5c01b166e0e941cf871b078a2cf424887130766229415e82c50b0e2b945f281ed0a360bf45e98bb50316505c33a87f320be25847a843c5803601ec1e2449180361c6c59b83a5167a26a438988a5172e47a21d9c39b00360ecc0088e2a891b05048e843a7831e068c248803d0ccd0bae41f8329255101ce1f282488037006c1758072849309241d3907f1dfd0e9e2468fa684933ee42468fd2847f1e3437d407380e6006c434801b074e1e6c00d80730492006c4348072835b08fc0d6448d84e6125a235d03f1f1609a4788446988d23e241348f0c88d309d41368eb888772adc0d78a348863526c39d442f8b7a068a214ce6d1b2a0cac6f5441794aa071c3ab842e87e70fcc5548dd287e70fcc6d5831b1db50fce19287e686bf33b41af84fc80c7105c29d80630c290f9e7748325200100062fe877f0e8a000494a43e585f644f48d0802325250f7607c8800870b1ce44be809d0b2e0e121ebc81b0cf10f4e1e79506873b2ddc4ba8a6116da4bac4f84385935201444a54371854a007a1b1d12f15bd0c2611683088627174c1f94309802609fa172c29d003d0b66020888c84c70dd487941d18fbe09ea084c5e30e59035e87d899b05ca447a050c5eb03324ac420186c91dad008e2f4802301170784958407f9872098c13c4023804617a43e380a101ae1c9c01e87250cca068403f87090ff630e203fc4d319261dca011c0230f8e1c9c0e482fa8047008c3e3872705f5008e0508727007a1f1c2f4864b035a02bc310872d1912008c0d0808b221e044c03f836f1c5239bc1378de881af13bc13181c90c960662050c5e9021207442df87270f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b247348271010201d4172408181022bcc6b8416981e605a4079838900ea4f5c3df42c5858e288213cc0231f7234dc03980f500ea36120eccc510e46274208fc04d01be00bc088802d123e0972026c11f009a1b5426c802f03b2090a026c11f0daa013436484fb1bd6380c66583631ccd013608f804d09aa076600290fb03b1089600281d99996399c2128e62809b00fc08f86c91cd21af436a869115e6089420c81d9009a3cfc79d863f1b023a8440487ed0cf101360268fb11f6a173c3ee404d84f219040264279804603d47bb8f7b1aee2234162404d809a08fc33e9048847f099c11f41d99a2233d46978d030b9e099c0ec4225800a43ec26f822504f211ec31f8d810cee34446818feb0f52099c3c542c58c7e173c39f85a0823f004408f81ff005e090c87d82fd01bd08fe2e786e4823f00440ff80230dde0104055823f254a07142f986db21f6266c2aa84571e5a14dc20881910266047c2e186eb0d0508fe00880230dde090c01983710db5053e0a78cca83c7356c18e8d68829f331c18e8cd6824b0dcc43f410782e20dca051c5fd04121072029c6c909a500ce01782c50f1a008c7158deb00660e240a78ccb100a00ac364816904fa38640298e670baa4a543bd87810f061fb43f785a11c060aac735869b288a44c48554053805e0b1471580230066332c40286c902d209f470c80c5029e1e346f5928b1cc606f43bd93f528c639ac2cd8e02806700bc1628e2b1836008c01986c300a6357c07c86a71cc9014e361803503c64aea019c053005e00cc00280a307660b1c4654053805e00cc731878d1bd6399c2ea82c51c56058420c8053017a0fd40de87810fde511473581070e4e13d2083c6b1183a306c017810711461c8c17a41079cca4b9c4984053858a40dc05040339cce00d43c68deb058a38ac01190e7120a40dc20c84411c3239947eb88d301f2380c6af81c70ece4aea017c11d01be014c05081c9020e13ec171811d01be014c05084850392041c27d8deb1c5605840878fd71cca037408180691cc60ecc00290d3012a020c0198447005e1502083c0df017e4842050c23f0f85014e08e80df00a61f0c3c690b080a7047424280df017e014c908849080a7072406f80b9017e192c89e8c1b183a049436481072142240c05088a300a504960ff812521cd124627d80de890b037c3ef87c309f61b0c205c5e110a90d962ec846f0f7621020a7c78d0ed6518c486411d822239940828d5f021a332c06f8011029e1e5c6f5811d1cd242c414682871cd6380c31f8695114d053e06f810d199604146af804b0222399407981ff1cce077415e8427164637ac734828d042a00ac0a78e6a84bb037c0f792b0823b047442f41e3a28a1574a13803528be078c391825d27810b160098280857b17ac06f811d256105866f582131ccd00ce04a80830f1a39bc0868103021e01a406f80dd21a60b1415e8e651bd61f0c0e4844728fa398c0178a3113fa28842428ad4805f00cc2ef8d5f08321ac43618bf51cd6399ca22847d06ca202c4e28a2b159e2b342c4802f02c10ece7328e630842399a171d0e7120a020c223407b876601ea13ccd3320761094824422599ea3ce42128f3a83ff114c5b88004815b43a44cd407f80fe02b452283bd0cca0b1c1b78e508303007c4568224815b068401e938329a202f403f82c70b22003c8c4836f282602b43c8813307de02d6390866c815b0ef43248e5080ff0b1c2c8807f29a202b43f280bd252606549c6838d26e64dfa056d293007a1c6c056407fa52600f438d82c70b2201fc056d41313a101fe9498195058e02d2011c181015a0b1c0ca81a300fe09e401180b585c60e342b3827d016a07fc4b34279830202b403f8591004602f40ca81a329a209e444c838c84f309f49b9937f12cd060605680230d56008c05687e5015a06540d1938d00ff02b438d8713004702b40ca81a3007a01fc011840b1bbe4e32011c0ad032a01fc0d18023092101fe0568195034600f438d91a1071a09e436587fb030201fa13cc0ad2342134c056819503461c6c8d0862d04f213ac27882c71fcd1be621280048967424c3fa87c909651aae8d0851509a513962c38630896712cc41f83ed0de21392199c1a322720ccc1d7466da39a1dca2a8cfa90e5d097e431825f239a1cba1acc2af06e505b642b9254815b15444a586f9133a05b442c80ad0aa229144a5416d8d5624f4336835902da268a37cc6ab127a26a41ac87e313451aae2a8894b10b20f122a8c35912e2268c33694530aa224f44d483950fd645f435543598cda0b1c49e919b06b11546a93866c86b30b1c49e866d10b2252c2858a45073e26a40908551238e4ed44b58359139d1b7604480048da7103400246bf826e155c99281cc8d5f134c73746ad86ea314a2d1c559000911e62d1800484b30044623425784b2095c23c46998ab2113a342c10d003d0c2600890328037006c18443d180360f421cec01b073910c600d8430826b006c09a466f80361e92198c01b06610efe00d83be8cdb006c4be46698036233a0b5c01b02d5069e00d81a68ccb006c3a8465780361d1a0b4c01b02d10e0600d83808c93006c636443b803610ea323c01b0f41151600d85448c7b006c45e46358036297a318c01b114918b600d8bf88c43006c55f461b8036467a306c01b2459029600d80a48c0f) (ReplayFast.packedGroup 6 0x2bc1f88289220217ac143864b10be0a2c14681c9009e002c6688453000a01ec01180710102165c163917907361512040c00d039202bc12c85b30bd20fc42d7833080f7065405f852d252604642cf88b10ee614cc2978066801b013c00680910022043403d81e110be097415e85ed018501ee048810d001a013c491807b01620202061c00b08d6114c06140b1845e001487d80b08187334400284251a0e09a478440b183b2002a048c00d009e2094443809127ee0ebc05880c31d161c8c9154091801a013c01f892e801b044400980910d9a09e4006808b020a06842f485eb022a0b1ca4d8fe6822b00f42f584e709c648642068adb0279041604886cd011617a42f6842881c30c546d240918122482c591409181222c8a06ac01109a502467d480110ede10c4927811109a60b1c0068fe681033e2c835826d207d01ee3cb892280eb03842668396809f01d4027807b00220b7a03dc075000a013c01184b70986027418185bc809f01d424e801100f60d54027864b01720a341f88131050e0a2494991010232167c06a82c10b49013e040807b00ea001404885e10bd604340058105009e108c78582691f0d013e027800a820b23bc005409180f6004412e408185ce1f2c03dc075000a024404090fb108a043403d4081800a1a14005851d0846109c08a921308d101ee005807b0e1e0204211826d1f0d024604880b907e21cbc2f882e703b5034e1739192812301d4002810d020a02bc146800b07e21cbc93b81690022034a03ac49d0122008c008810d00ea07bc1154075893a0244011810d045e002c08290d30022069c03a90ae845f1e5c905845284574ac442f8dc6834f08ac1cd81a7095a128c2dc422b8736069c2e284b90b050246079849d00220244973822a81ef12f4318409181e6127404882d9093a08c4079822f081a004407b829501de0fa431e890a81230044048801285b3127411880f30022004c04882d8872f0d544328817081a42bc24a885d110615f42f585e90d320cc2048c355081a003404585e10bd6114c048832316024fda16cc4c5097a1274079822f081a003441280f705b20c8c14a800b2032195c1f48397169d03de464859301e6127424a86e70afa03dc4e880350a3908c6145828d215d08be206859300260e74117823101ae149c8b3439d802608bc118845286c71b54271828b051a481a1a5c4530df10cae264800486431894315802106950bf612a823a85db468c58692e502bd0b960598bd2813b027401180b3244a00142d387330aa62a8419082e515023d6c1768a7a85cb0cac19092250b4e154c3998aa1000a008c16380b306c60bf41728a1886c7008c5508005179628445e983ed00e254646678b591fbe0d5c43c432b864248942d385530e662a84002809d058e02cc19583630b3a16d433085b086c7008c97582fd0ab50cae0028023099e18d4176858a8643489404e82c701660c0c1ce42fd80460fb4176c589080e004471742e5a44a4bac00242e39bca32fc07a8d5284eb15740024271882a3742135ce3b1d161a94749423b83c2007a112ce851d0e1a5c718421b8b920bb20eccd0704da21c4831416982d2109c2108ce704ea35020b4c08104ea3c2c78c8ce9098e35ca040cd4b0846419a03dc427084235041368d0480eb0a3459140339f7e10947e1401b9c56332c10b8e66801705a403a800b00f61e5c0ff81110036004c10d8033010239a20b4c00b00f601d43cb81ff0222006c68e403380f617b4019411f8162228a040d0031ffe488c798407b801601ec149800b00f60a3404086bb2162178442e4081801601ec146867500ea0aec0ff849d02221b0414c8023052e020432a88650c8a21741f48355001a205c2f4868f09121abc8568597058e142c002811f00e2338c69a832102d1047e51085610a89020603a800b00f60a34734851d022a3c8c9118ef504d63dca03dc07b00160a1c08f407b801601d403d81ff0222047c66582890102144489e40818102002c03a81ff02220a243a68e690392142c0ec887d032a18f20ecc0750cb62132040c00b00ea07fc08880130406020402685fa80f7002c03d801304763474005807b023e0044009823b0516076413c892a83b3008c0ec840b1cd1076632a8465125105a618a8d1a823f047c0b4807503fe178401941699bd6047c00581110102022c2f48817001a05a47f483150d6a1e9a0b4c27900ea089403a8081001604446ca800d110e0d5413c803d004a223405888db0ab24e0c22a852903b1047e6f586011cd104761ba816481a70b9c31c408180ea002c36686c703fd01d6020807b0ff601d4858407b80160b9c08e40758bd600ce00580110115002e016800b0bd6022c873947d0aaa13ac00792a507ca1b0c01986c90e461c9c23f81230a5e42242e1402f88aa0012005c02d001601d412e85ed0bc239bc01781ff121a047c39187c304ba17842f6913d05363d6494980d3220101d6005802d00f6001426c8771010246740ff945f00e5002e005802319962014715400b804600b4138827900ea05a40168ec703c24ac42f48fb700164fdc01e832b1b69002e0168c6f001607647dc42798bc21b140454271a54a00b20b4c6c904f102060ff919d0fbd01d60b480f303fe01d45f88bf31a6e1b24734858d04ce00fc68180af07e2274203ac2bf01e607fc07a8e6f009a)) (q (ReplayFast.packedGroup 6 0x8a05dc0bb00450306060802281bb03740114257870e095a0cdc00d033502460488e6484bf0034355421b8392086a11fc6a1047d097603483da84b306441e94215842a1022127c26705ad08a6114836c84931d0c40a400184120002122c6ed069d08e6006889284630034339422f801a153a0d6c1ad04f508b600685148457003443c4221801a0e0a10cc00d10d507be00687e483d7003433841e9801a07a20f0c00d0f1d076e00680bc83b300341274021801a008204fc419013d073e20c8400839b10641fe41b7883218e2002c457000906a62278004834f1144002419f87f200120c6c4cb000905a621f800482bb11040024145899a001209fc439000904d621b8004826310d400241238866001208dc62f0009045e3138004822b188c002411187ee0012086c62900090416226800481c3111400240df887a001206dc4490009034e22180048107020c0024087810e0012047c08f0009031e2aa80048187104400240bf881e001205cc4f3079102c611e86a6813300340d440198032125a028c413204d0066545800d0126288404c8b3b003201445f24019874a05042a59477003202b630180728133026404ec00d0f11026654580930bae288204bc00d00e501361018e6f1c9e08cc10e82350099025612883928117001426b802280f71354002407381be008a032c3470315018600688a0808f011c030899b00e643ec0e2836f00f6022c03283010aea067c22c84811b85022e006825080f700341418061001a01cc1b7899b008e442c48390fb0aaa0714045809500f6048c1654095933643ec2aa85f30432071400686730d7227a203dc07b09a643ec2198061001a01cc1b7899b0be6442c0e286bd03ea0f64397850304c209ec329857f0345022e2b9857501131cbc040c503034501fe11c8e6880f700b44cd90fb008e01cc030890722160874116807b001a09eca9892250b220dbc2aa8219038a1ae406f80bd06b6051429d91110322057203dc00d04f60dbc0e2833f068a142c4f180638b2e18c44e18a5d014a2daa030c1c521f60184885862f0c4e00344cd85f30ce63afc05684d280c317cc4cd81c5001a0184339807b005a3d248854061805a01ec031910b048a266c28181c5008e43ec03081c50aaa073460c91ee80c3091430882610a6214e4390806110de07cc1a883a880c707142f9804700f600b403192a50e5e0f6430882452225018e4cd85f321f60864016800d050626d40e28555001a1cbc2b983d9081e44b488f811700fe134c35e8063083501fe4da81c5001a135c05e854700fd01ee02385f322260034157407790ae396a03ac147083501ce4cd90fb038a1b5a019ce2703d638aa016c02d0066266c87d8099027d00ce016803b001a4d0c0438033025e003c0e74033805a00ec9a1803302de003c1994033805a00ec9a18441012a291401182c7006618c425d90ce80670f9c6e5402d806600ec03984030bde00b403a86e918a901d6019803b00e6100c2f783fd086e110c007802d001a02f403a8089004a003439785730af20e342d98da502360c44582804f06a20abc28f4075806600ec03984030bde01d41c685b3005a49cc00a80e080e700b401d807500e6140c94e84ff00ee49cc1b9801501b64a4c8794077801a003c04482ca80e701d4019802d0e5e0e3403b90f700e64b7a03bc0330dd200b462a4075801a037a039c01506c1013e19f833c8067244421b844100762414016804f0e4e140c1a98727001a003c010837306de025c2868033223e37ec9428da0809f319c027809706e5013e007800d06de14340108033223e02f4240402d801a0a0c01640338b2215c42b985750b26246a016d0fb005a442c0448503133615540e281cc805b293487d85f32852266c10c81c528220034398872f0ae60f64056802d0c161b6c269402d8aaa071402b82ca801b01cc006802d1109003600687bf006600b42b14033809e003400f80af00661d4c3908075005a1fec020803d29620d5c12f4033809e0034124804f001a2224019807680eb013c019800d00ea0bec434824900ef1c6c39585e9011501d601984d2809f013c039c00d0f7d013e05783f1254a1542019c03300160e641cd83848067013c0198076809f00cc00684fa806700cc016809c8067002c1cd92a5005a003403986c30d92013c0c687fb008200ca027c02307a206ac229922728f900ce2298005001600cc058804f084634541378ce8809f23947e0403388a60014005804f00ea109c470803280eb238c005404f88421094668402d801a00b403a800b03c2013c95885eb0bc24a94006807b000a45ec05f826f018501ee03a800d010202e443183f125264a94110807a818732fc2128dee80eb02e4040886325260fc40f0804f256217ac2f092a5001a043c15c80b700ea00141d98091017e1084717826f1bdd02fe6f9826f1c6502c6788826f1f8502466f8826f1c610206952800d0f85013e952800d0f864a9400680730d621b243938723017e02e40e488632526013c00a812d00f702dc15c404fa526167c0638031026a2574880400d8102044400680af07e201ec39780d3009e23c2040c00d00f6013c57988f1001a02bc9fb803d00820fc403d872f036e020440787a306c652c48e6408187f6003203dc00d010202bc89e807b02220d5a040c10d110901ee006913d04b2) (q (ReplayFast.packedGroup 6 0x80c13d801a813f080c43080cd014100e60098033009e027c3de80a90072029c18e8e44814f083418e8dfe809f00cc0098203014e027c3de804f0153383c1068e90814f0cec0538dce809f080c0098033007e444c2d7804f014e027e04f821723e1029e2d985af0781027e704820b19a5013e01980130406041c1d58d9b065200e6701820d1ccd00ce00982031c5638cc6088c0f013e33fc6fe82091bca1ef401c8e390ba200cc890910b05ee44542d98e350152384c053864106ea092c3ca874b0cc6197446b861d065204fc06d8d8f009e4202054ce391c56094461b83291b1d00ce0098e33013e33fc6fe82091bca1ef401940a79c56018c4138379067238b204fc0130406027c19d836c813f027c6c78e2b0636389a04fc0130406027c7f181710316080c009809f1bca38ac19d93ec813f38ac430809f06760d047138e2d1122060a04fc79d0b5e442c88d8c09031645ec0b9802e802738a410191030f1a396472b820d0d4215ac700801301520aac154829f1aba0b541278e168027440c1018e570ad600e41068e0100b2305c60c8e590d42173c72782730136027c13a80130b5e16ec30786131cb605340a3863f2a061f540538e170272511a009c2031cae440c2b5820d1c02016401c809b013e09d4100814d02f619ac00940a9821e01e200dc0c105ae02a403183b52236071c00d80591812184401a88c1031605bc0ba8b0480f301e4173401b80363f8c01f8a43029e085c722831d1d21030616b80a900c60ed41148cf881530b5c1ba80a9068233e2054c2d7054e0af403180a91abe0df46ab40a9857a0b5c15480a10f8a018c4dc8151100e03d410b82110182008c0548e1f1bc609c470b40a986fa02a47278e671cd637aca2386091f5a179c3ce84ed0f2618dc87a883882a3018ca2b82eb02a2399a175c06304260bac70b837d1c9d0baea2b82a90142018c175837d183639ac113830d1cc90bae6f18c0b1c461e34113869b05cf1b6c00542bd85ae028403189b91c2a0a9c15e8d5a85af278c160c38b00c50af660a8c13057a331c02c945728c23914724830d1c86089c71e42bd81ea085c1088e3d1c8a379c138c6090bce1e74427818b0c6e0b02117c29d038e08bc02c8035035a44f4057802509f6096404d8072845f356c7138cc701ea06b489e84fb00e506c673a8ded042638b20c1c37700c505e61b782d482ef13ac063818d0da614ec042810d0c75018e0318384815b01ec23c4085835200b40024063815a2d94042815b11d2003403180dd031e0f0c285800b017a03141cf82cf0c6207041bf84bd01921d7a056c085001a2dac0568a5d0b2e0af48db8b1c815b152c2cb8141008620dc6dd83cb015a451a01dc03b0399049e02c809e810b27bc04282c716c902164f78085024d004e09783cf083602bc00987be810b02141754101805a502a042cb6b001e47642cb90930ffe1d8403482e7012e068c01a83af010e0214260810105922a74117883e824f27bc2cb82e7057a05e4461809703622c5c8498177078a1ffc54d87b50c92049a0bbc59705ce0af40bc8b1b001a230c04b9093078a1fcc3fa87f705ae438c85c87f103b60c3c8eb86f3065a048432c8183032205dc6c89345018a106c10e8b1509ee09c217dc321001505e617582fb02f204848eb8b5282f30bec175814d012e05dc0bc836704ea2a745a984c10ca10bee175814d16d6475c2b4812104ea05e2175c00f0ece2d7a173c4db0ece15bc26e82eb001a0bec09080c5017a13dc0bc82e709c10bee04b84dd23d21fd485c84db0ece15bc55184e085d7136c3b3856f03b60bac1e78171010a314a175c53f0b0a424c3fa90b90172136c0d18035075e137404383ed05d6398a179c1db0ed10b9e2b4827483d307a437b873085c31b4c24c82df8d12002a16cc6d3083d0b5e25f82bd14810b16061853a857b025c15e8b6b16ca1c048a98b5e857b0af45b2832f2762478c09b940b0de248f41628a5b0a924e7c418918f23d2295a162c32f074a011c1de83f2857b2d944f7814302522dac15e8b72858309d41368178845f1bc411742bd818e2d945b593d10fee47a45aa41b1801e04dc2ab86bf22e64cfc1b6858103610936008800a83671ec43ae810081e7063436981a881270bcc005400788ee11cc2ec83e3000d006636984988017125c0058be1012628842a58019167603cc1268b68803300640f082c50582003400c818f00162f8415e81b3055e2f4426984af04de3f22162c2c10032063c93881b30192024c51082bd00162f84137895f23f22ee456384af00de3342160c0190016134c1dd8019031e0af424b82bb001639bc1ca8b5103660d2413783d6836703bc93841af800a53d40d3400b858a0af400c800b031e29148b485a90242149c2d1849d036601c406480fd0eb6468c77d917e8017002c00c8a45031e0b040ad8fe702320fbc00c91c706dd002e00c8a450242063c1608497057a056c2ca800f282606d41cf800b035e02d2160c00f0032154c52282bd092e142c1cf8121001602f4099933f0f21002e161839b001601a442442bd81ba0062079c1e10031027e079809e857303cc872428981e623da04dc0f3013509be07984e281e303cc078411381e623e2009c0f30025008e0898022828b051401140838106008a136c36b004509a61708022821f043c01141038206) (ReplayFast.packedGroup 6 0xaec00f8df11cca1c9c04840a1806e009c0088220813f00dc6f88e65064e0c9474485031b3102461938e88806f003413f8036809f3a0c668834b1cf900de00682831c6200cc74280370466395201bc0271c3a190401b8e31001a00cc0e98e650046334415682ab1ce6381c1bc824b0f261d1472a85a1120e3a0a01bce31001a00cc0e9828300f2241c72a4027814238c4006801304fa3a1413d8df1013e009c233877d0f3200dc152804f0121027e0508e31001a09f4009803704a20a9414e82a10b8e3a1c0278e071ce617fc04f82d1065e192201bc0a1015e072460f8e651842008c006803504f637c41938319064a3a247218d991caa04641c78025006e140402b40a1801a09da048c00d0026094404f82d28053003413e8079006a02bc0e480330dba090414f82a3075e00940d1811902d622d40148535035102366f58e691cca4494731408384d61b84005403f8236002a019c00d00262b2c0098073007e023404882cf001600cc25b80828123178c2e590e91f4a146a046c01300e600fc04685dd0b963e9428d8767022646fc277408d80e600fc2608033059e002c041c219013d00fe019801300fe025c01f80bd018a020c335801f011a002c048825100c6027c07d80cb0142485425784bb1586121c51482d907460a846f640a180fe032c90a84af09762b0c514830905b20e8c08a82a1199a36bc738409f80c60e547324091802601fc2f18033012e00fc2e591e90ffe1d841df808d0016020c00f866b018a02f40488d6301fa0a94743829d1576381a048c0c90cce14ac06782d90b3102360198083003e004c01f80c5017a025c03f82cf009e09441df82a3043610ec7394083802600fc019809700fe195413e808300160b3c2f185cb077e214c2c38df11c3a1fd43e4884708ea117c230897e810700fc13e8033044100fe0198097002601fc04882c3077d00ce3c680331cb200cc009803f010601cc3ef81dd04e60eca041ce550d4612dc26084ab00162b140598ac2807f00cc01f81df1cad01fe2d185a4807f004c3c686170d4201e401f807f00e602840ee829f04e6398c7328e0308de0c4a03fc78d0c2e01e4019807f01420a7c13982a50586399470183dd1abd01fe13d8e16807f1e3430b80790066099c0418e01017a01cc01f82ab004601645e7809b0f0e04bc96e4033807e00cc908911304f616cc03f40838c8208fa03fd0dd03464374840830102c900ce01f8a430f1a00cc7348e97063a391a019c03f148601fc0198e89063a390a019c273017a01cc0e280fb01f2053c01981e280ff077c009878d007e071460e8c1b1cce01fc732910b24220ecc0ff8e6300e602f4066846f01f200cc1898d5480670c8c4af805504b1004e0098203013e028443a8033014e080c3c6404f844a2e6c71b86a31d2900ce009809f0066007c11b808c806700cc0098203036e00cc027808d0026002c166826d021e080c9fa83730151013e101808d006a004c2f08033013e02846088c0f1c5202c4718804f020a18cc30293c10106015c0b7809a810709b404181050b7e4f0401c818a809f004c2f0808d0066002c101809f009e130c1dc81031d5502a68b18e5a811b3314019800b059a080c04f80a100e500ce101804f002600cc0ef80a8806700cc009809f0406028436188748067013c019808c813f013c0098203013e0744054c8dd014f029c103820b1bc9029e02794191bf9027e0278013040600340538105013e02a4700409f8026029c082809f001a080c05d80a982ea044c03940a7813e013c6d48203014e02ec0548de5064a0dcc0b88d8e8153080c00980a9013e029c225800d040a37c4060800b0d861adc6fa8df70c7e1694a088def0bb211bc32f88110fda3fac23d847d1aa6040c16481aa81831a743518df727ea37d205dd2331bd102a604f804f0119029e04f804f1c0237846d4820306e605c41928d8c813f004c10181d0809f004c00d820303bd00ce11b80128037006c0198e28807300d40a68481013602ea019c01b1c56004c3048203109e00cc14e800d053638b40dc804f06760a7c43d83808067004c3048203003e178401983ab0676435c01186c50c6500ce00982d7068208a200dc013003600cc04f802328ae00e419d834105ad00e600986090036080c11d80390181027e009801b0406182415390d705ae08ec19d80398212319a019c0130036007c10186090d8a4472011c8d90045006e00682510036080c629401b8406004c14e8609003600cc19d8201002a44cc18b803904fa1cba01cc01309f60afc13c80228067004c14d8609038e00cc88083690bc213ec128403380360a6c101829d227a13ec03982e30712084401c8ccc8037080c05780130c12071c02c83ab006a009412c83728027080c009803300363f8c0b080a72836071c02c809f003e13ec01a829b015e06c401284f101520cec12885f9019902a600f84fb009d027e019801b014e506c7f180130406027c05080a90426301c60280cd806a01640e3807308360ebc04d81712a0e05d40b7833b138d02a600d820301423f8c01980a7283601640e381610026309c6128e1f044e3a0c05482d703620de420d806302324a4a054c3410552302474782a70bee190c34e8d650cf644ea053c20d040a37ca04fc00d04f9013e128803980c60ddc117401b813e00e402780330026)))) (q (q (ReplayFast.packedGroup 6 0xae023807300a6019c025804502d20574040801105260a5c04484d31e8e00ac8308d891a7a16ac7834089808e0a04040d47d003d019e081810b00bf1acc00f40538096006c039849d07d6014c15d82af0022017c064811700ce03fc3ac875d0f921fe41d88ac5145e2b4c5ec8589259d019e0398053002209bc02f80ed008a037c00782ca80bf003c0228123008e01cc029801104de126c2bf94e1055e057406f805f01123ecc040919523c6129c03381570316319a044c045024601cc029801104de022424d405f808a048c0398053002209bc24d805f011317ac2f792f280bf0114091807300a60044137849b0afa15fc147839101be3ecc16b82cb03f20c3a029c05f008e007c039804502ba014c9ec405f801e011402380df003e51f403982cb01da09bc364804700e6011406f801f28fa05a4025805f054e0b2c076826f0d2238947088e931bf6234c71d405f8156007c15889d700be129c8ca87271bb9012e023804501be0e7c051804b0112007c15a82b113ae02f4a3e805f094e0cd48ca408980220abc00d839f00e60fa40448117087502260258073002209bc0228123093615f42bf82810111012e051839f008e006c039804502ba012c00f87d90711028e1cf804700e6011406f80af01460bf400f85eb0d661f64a3e811f04de3b4c028812d8b260f64130888f024b06848ca40a3815e0e7c00d804b855e0a6400783e9087642a40dc8153083500ae7608d0d1f2a35ec793802b0096028a057c0af073e0494008800b008a05a41408e1f1c421a4c7114125808e011406f801f056a0ac44eb80bd28fa017c25391950e4e3b041928db282370f7c66e820f1d79045e077826e8037046c08b80470022006a08dc04502d2057402384d31d26407466c4117808a05a4023815d021f500c12e8d448143328c6258327192101160398047021e045c022810709d20282022c0450572043c0238109017a041c2d985b700821a24217857f03220bba08bc011021f0a24022c0450bd6041a022c045021317bc083c04107fd01160228041039901162a99195008a0ffc2d981070266011c1c682c7062a0abc0924107808e01040e683ff0bde3eb42a99195058e00b43748669024904163498e6a8207123c13740fb831a002a07cc6d5001503ce481806281e334846918d1f08420c2a075c07b0015039e02c809a8197032c16040d78962131459640d382fe018a066c00b069213141ca85b8819724541bc83771ecd030680983791edd02ee005834909620c12059c5a30aa6073a058ce3d1c9e0c6c6c94095817e045c017408f83d602541da938c810f023c04340ad8e6602b2053c18b0c920ef480640a184a2007a048c0b30015021e0438024811b0a8c00f408382960b1203ac1e100c501760638506809f0f0c53d805b05c900ce0a58074806302fc002402985d21b640054023806e005c25b84c109562edc261800b018a0054344812c802f031403f8033004600a400b805c804700cc018807f002600dc0058349098a24242dc8023059e08cc6f28487005a38ba014c00f0066046c01880c50026008c20d83af0466013c1108021034600a4046811927f1013e119841b014214242144023818a01fc018803300ba02f4011808302360c2c02785230da60b2c078947d2392120a027c30b009e11fc10e837100f1020e062807f006200cc02e80bd006e002c1a484c5096216e45db82cf0da6020c1858e3308fe1a7c71a4083875e004c11a8de5090e068c71784a729e9017601b801501861b74011805f009e046c00584c509620d240738bb6809f00141858243018e266a019c03100fe03140098037012200cc56284af1586013c00a805d01ce008a02ec07f158a12bc56184c5014e002a027c6d3018a013a019c037002601fc0488031018a12ec2528acf0da600cc027c3af009e0b2c0d792d10135013e13a8372806701fc0098037097612945678349012200cc062804f01060174053c05505b1020e00a86b7242a03ac4584031806201fc01b80830236002c1a484c523aa16e2048c89f09762272018c031010700cc714405d818600547198c11006e008c1858cc50eae017423f8dfd01ae38d410a8de48063031401880150dba24dc01140318062476c041899b018e0b2a041c0310506020c7d1800a810700c4185821f23b6106c27880c5050601e413d81d5017a013c04880f303520b2c32785370a5e02fc04191cd0e5a0ea439082f4812313c429085250a4e031c0488083a5ba0edc0414091a4fa22dc1ae82d705b60f641d383bc8063476c01b82470dba106c0488df31bca1a940058031014200a411040a181a60b2c8944091818a476c12386dd075e106c72781a30632020e08c8e3c809f00dc0488e3b001a00cc04b80fb01f233646b5803501423a4c1358083001609f4141886d0dbe38946fd804f11a60cda050ce3b01f6336411e8e5e813f12dc26085b88123027c05080110016024403940a1849a16a401b84c5097a2f0a04fc00d050102460e1828d0edd013e1ff82fe806f3a2c02780a7002600dc6f88e65064a36643108e54809f029c10180a1006e37c404f8e6519a2013c1038e070c12450404840a7804e387473280a7015f0e7c1bc80a987d2018a053c0a71c6239cc05482971d0d02a601b8df1013e39f4013892f037a1dec70e859b051e381a053c037004e) (ReplayFast.packedGroup 6 0x456089809b018606a2005c177001504463488288809f013c005408f8d2209ba031c08f00c50436086800a809b013400540ad815a002a087c25700c5042e2598062820f097c031410580c6066c005410386ea06b207ac7db0015039e0fa800a81c314f400540df8786002a06bc063045a002a06ac0630456002a010c0210015033603181d90015032e110800a81830c0403140bb92ce018a05bc0630432002a059c683001502be371806281570e3403140a786ea186a051c681001502860f78062813b0274031408d82ce018a045d29300c502260f5806280f71c6c03140798e66002a033c6d100150196367800a80bf1af400540598d0e002a029c62500150116315800a8083065403140398d22134a019c3b500c500c61ba83bc803309d413681a680230004020802b002243a40e64011805601fc000c0450062004400582af04d200ac0238001097a131400c85eb0bca2b14016835e803300ac0228011001609a400084c30082006405d84030da6031c04240198066011400c829502ce0004008826900720354022403980c603347374033808a004400582690002130c098802b0afa124c05d4001808a0044269804500320a2c14a803100220abc0158047194e32a478a90451e9641cc82c80cb1f22420c3c9800120de407c969832720e9006600c802b006d00660228011001609a401584c3097a12c400c8bba806300c402282910056004400582690066130c00c82c7017500c6018805300c60114148802b0022002c1348033098600641478041055e00e402c80bb001618cc26184b1097a07e40e380e70b4600ac002853705f217148d48a0480b3014c0318045052200ac008800b04d200cc2618019096212f42f585e50abe0e542e2403981ce002c261802b223602ec01c85a30bca001201cc02b0176002c26180b30c660012018c05300c60114148802b0022002c134803309860064143828f038e010415782bb03fa07ec01c80e70062168c269818b00cd00e601c814905f100e600584c509620b1c2c18a7926c2035a019c045050e0a3c0e380410022002c157826900560a0402f936700b2049c13a80e1026a019403187cf071611641c885790066302401c913680674d9c0e380330c25017e0228281050e0a3c008800b055e00ac029806300ca179430483b900560114008800b051e0a1c140805300c601941488041055e017c31940658abe143c1bc8f8d1f161a4c7c7405f838e07f40fd80310a4e09d417c80a680a70114143828f07d1012e08a800a80631824018404580560114083801700e501162f585e500f100ae0228169003601ec005805300be0f84157805f003600ac029804500f6002c0b4806500c6012c1ca851280cb014c94985030719017e00d802b017a014c022832b00f616440b4812302ba037c023808900ca017c1578299051a50bc16b8041039614b4045808100c6065494983d50c9a1c7458286b92101022e70d8e771cea38149b48d6081030dd421d405f808e014c0328089003600ac022808b02d20574335801f0486142c12882a500bd019614b808c8057014c022816902ba011c015806500c602243fe82970101022614988cc81031ff448c82f1051a0de408d406580560114029816902ba011c128801f0526043a015c045003601ec005805302d2057402381e70406006c029802b008a01ec005859102d2048c0ae80df008e020413280650325020600d8053008a01ec0058169051e0a1c04085790af6088c605839100c60de460d408180360a3c101802b008a164409180df010201947284081808e0104101801b010200ac022832b0b22048c06f8065051e105c0e38591011207e405083af0596106c05a8462814311640f5408984721922040c04501be45a400d40678182402a029c04500360cac2c880df008e51f413e8281017a4fc402987270249014e27581808097399c0828e6880570b1c00d40299cf60c7a012c0332791006e015827d0096011c0298041008a05a40158025054a057414e8243054209440e4801b00e6120c014849d09a610ec0c6921507621fcc51a8d9715a10096022815d008e014c0b48067269600ac12981c900820094278802b008e014c022815d02d2019c121829b235a4d2c906804b04a2094c0e4812301be100c1d781bb0bde192405085b30e0e14ec01981590345019e0158047009601141288041080617bca3d82530392048c0ae80df00ce0a6c2968081011215cc397408986860d3443f40818cce0ef2033c04502ba00ac029801b00e609440208253039206ec02fc43b1c5a333407a8d6080a709dc015404b805609dc022816901be0574039802b04aa094c088804b04fa00a42698045033e0444015807302d2048c0ae80df008e063412a8253009602dc0088255039209f402f8053053a090c03384eb0c2a14c43828b4b05ea0db4124405380be09f405b84eb04aa0724040819900a6185429889830e15014e0e48052810307242dd806784c21cba02fc01104fa00a412a81c90102017c14d80668103004412a81c9053a019e12180670b760f62033c1990c2a1c14390866e80bf004412a81c9056e1c5c0cc805383fa0b2a025c1c9051a0a94451804b0d7a4f62025c26f0d1a04b2015c053008e01cc025826f0d1a1a2c2448593008a037c01584eb0222003c1ec826105ea4652025c01100bd)) (q (ReplayFast.packedGroup 6 0x196409091d100b9002e00b800100221bc48ad8011004600ec04b800f003e002c24e809f0356031c36980a30dea004c042400b80461734007801f0016008c254400b802e161c04b800125461fdc3f887f50f92165400886f10046555409086fd0cb2181c0948155018e002c28390170b59007e0118576803704cc07440178076008c2464013821a012c0cc40118036008439787170e62008c01d8097049a19ac009806100220434032809f002d0046126801b00421cc4011803b012e004416f805f0356005c012830b008e009c00f402580360084398801100be008c01d809705be06ac00b80250002056c01680350136045400a80c7027a0dcc6e58fdb0636400200bc00102b600c404b401180420934335872f0e2e004c030800d002217d400d800102b60034010824d0cd61cbc38b801300c20dcc0eb80ab012e005c0378cc9009a026a00bc0230a25004e00d80230002025c009806f0a25004e010924f25e6006c12680590e6201141738013001a004401280ab0002056c04b804901b600d48c8801701363694026c10328b5005e01d80230242005a024c0bf005e20bc0c58cc880271274010824d0cd600ec00680230002025c03882b9017a014406480ef01da068c08d84a700250116011800102b600ec04b804b00ca027c018c0710226334200dc0210e5e1c6438b800d0076025c049866b05f6006c01882850166038417380e7057202fa018c00d03aa17d4016920c8037003401080930cd6009439787170002056c00d806103aa0dbc43f401b801a008401280ab003600c407a827b18a9006e006805900220084049866b05f607c46eb919105ce080c979803b0002056c04b8045009203bc15c836f00350126090800d00b2004401d8023012e014415c809500d2005e00b848c808b01640f88021001a024c33580c5004a36940cb827b05650096010924f0e5e1c5c055811d0345008e0108023004a0eb40d180412072493a012c00102b6008c1b78e4f1e6602c471e8395076e010447d80ba8047003c01d810500462ca401083951cd2008c0c884f1000200340ad8133023238fc7278e6f183a0c1c1b98025040631546f58503016a176c73182df03da0f8c0de8e6b1c061e0431f81be804700040ad802306e61ab4045800d001e106c35c80bd018a035401d810700f60104022800102b6008c1b980210a0604f4a098e591832394c67c85010dee223c08786ff0196385c054824501f2019c3208057006e0d940784045804600ec0228787020d0116000815b00460dcc3564025801a01341ca827b00820302011c021001a024c101832f001e025c01d841b009207cc04e83951cd239bc701802300be07940128e6b0f0a200c7334025801a003c049841b0042025c01d804500a6146403280228037396403b8e56802f000430f81f68027025c98383b08003004c27c800101c6005c00080751446006c12d89e08037005c04b8a0d23d21ffc3da87f50f921fcc4b08a23000201d400684bb0b0e063c8ab92711422032422e89db0cfe3ca41ca84770a2e047c0b6401780762874009c0e30003005c009805b00020e54044807c800300040098079004a006a03ec03b00f9006e04b863123d21ffc3da811f09760084734800d0076402c78f9001073e019402f80f900362e648038fff10ae0fb45404025801a003c080802480f3003c3b3800100f22a0203ec07d020d01e60008097002614fc84994730fee0b243f88a8d0de64e7c528836714690006007803b001a01e4a0591e3026e155c7bc86f501660002044d40b008e02da03cc0130c3e01e4238807d816e49f40504079807611c4083405b8076433a009c03b0236004c25a404f8082022201fc39f0119004e009803f281604248f1403f8026173402d810b0aed004e04b85cd23d21ffc3b084bb001a09d4009804f01f61b4c17081a7019201a407e40138b9a00341268275012e47a43f98961097616b40098037019e01f4289802b080a067401f802e80b7173404b91e90fe625840c490e3105612ec2d684a9003a1d9c01b85770ad203ea00bc4f90076005c4db404f80760b7c0004017812e0934006804f093a130400b404f806e013c07d89bb0076025c02191971421013e04b803b006e0934009804f057250543ff87b505be26ec4e6803b008600340f690a3006602ba027c24d001a013c0188178809f010403d80d700c6022a01dc59701be0b1c4e180970076013c97580ac8077037c53b80ad019a037c0278097094a01c403c92c91a922a0401d849e809f037c048859700b6013c538405b81222f4c048859700b62eea066c2c701be02442cb80eb024a033435489b2819b03ac06f809114f60334a938122824b03ac0488bba81d7037c0928a77024a0b1c06f89bb024e03ac04b807102461274096855305da1ebc3e995251e52264c01580c90cea141c09d8133025e0e54066412f879a0f1c15d839f0eed04b609280eb01be025c84c8a80824f03ac04b8071024a037c5468a5102864afc21586f107d60fb4a4d8a80824b03ac2cb80970c62016c97582c71445048e07582c701be024404b81230b82171497584fc82470244091859701be162c02d85b48247037c04b80eb024610b425a412381d60b1c06f85970fae1d8409281230a89049606f84b48247025c0389308823f2bdc04b411b89a2045e2dc805b0941) (q (ReplayFast.packedGroup 5 0x342c980c304ea001404180f30452122c4c14037801e004c16382f3150d008e007802326b229140ed8055079d008e1638a870027004c04e809709ca008c3ff8761007200dc5464013812e139401187ff0ec200e40068013149e139401187ff0f6a008401b803f003900e6010800f0099000e1638002802f010402180170ffe1ed404b802100720072021cb3700830b1c2cb81a5138500f6010803b803238aa009c04b0025001e00386308073010c0094037808a004a01ac12b0c6100c601a8012805f0294318402da402004a013c4770c6100962c4863080430084009401f879a004a00ec3cb0025006e04b802f0c6100661ca8012802f00ec31840138026010400b800d00f6022c03180aa802f18c400686550952006400f854927c61fd43e48587002601642c9828308ee116c0798c1b180a30c439383271859004e00c8597002218c42548019003e15249f187f50026161c00680170312163c27c8715006e39bc617837b06f200ac3f48e251d0211b413e8e988033004c0d28646802f005c00787670aed005e31884a900260b1c00c8117003e161c6e487f52172152402c80170062003c2e986310952004c16381db04ea045c00f85871b921fd485c8051065a3d3c0c88121010e183200cc63100260b1c08b84a9003a1d9c2bb92a900320484a4940198c62009c37880110e55005e369814501720062009c4a9002612d431880dd002e0164246801d0022161c6e480e50fee13e400d802509d6031c76b93d10ba6055406c81e901310096318848d01ba016400e80e509f2005c95c8576803718c43e08071007200b42bb40138c6201642cb82c70c8e12a400e84f901ba2914090803d00ae004c03880250aee076c00d40598c620164163800d00b629148e3803d017a12a400e84f90c0e1e4409994cd0aed016e02c85970c8d016604b8631009200be00b8036800b0014015802e807f01ec01f4057865601fa029c275035d014613a819d135901360c7800b03b6068c01e80ff01920702025c63100761ffc3da8021079600341cf83a101a5000e00791e300061bdc0088230800304440004049811e0002022c2dd000100ee429800080731534000403598560002018c8c7000100b63a48000804f53a40004025a2c20002011d37d000100861678000803f12e40004017897a0002009c6190001004601c8000801703dc000c00b004612d400b8097000200848f487f321c612ec01b801300221bc4011801f0e2a3e642bb80a7107e03ea00fc0170042004c00886f101160484411801e8043008c2e64013804612a400880970002005c25d8037001a00ac8f487f723461fc42c386f12aaa) (ReplayFast.packedGroup 4 0x8a45036a0e7c06e8021001e01343ae87b1003900060068073000a2a340008021000600441cf801d000a058c0198a50800b0014000800300220e7c010800b028200bc00e802d00121eac3d681b30aca15b40c281870caa365c3e490b900e201ac03680ab00ae1bc448b8035000d002600081410042002c00e802d0f5a15942b687c9004d000e01e800300110046010804f0076013c009800d0002013c0088121055e0204037815f23461ebc00c803080270064730401181160084008803a8007000c00683588023000c00683590116002600c8e4e800b000c002836f0022397a002c09d00220064737400382b6000600b8003000226ea001c00d018a076c000800310ee199a001c075148a06d48db80dd0042000414a836f00323e82000c017001a01cc0068013058e002c010800f004600dc00480150006000413a80c3000a185c00d802b0092502c0728a7d00322a143e888330f6a007a00dc275035e069c8f18137008e098c06840038006000616380010035000e01b80150012008c00582750186009402981a723c604dc001804722660342012c00d006e030c0118275000a185c0078013058e00ac024940b01ca29f40148121150a00942a1850480530b1c024809d001a030c13a80050012052c0be89070052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32919 : (runProg 6 (evenMask 217) (s32919,get4 s32919 0) p32919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R (R Z7735 u28 28) u94 94),(R u1 Z3 1)⟩,⟨Z986,(R Z5026 u124 124),Z986,Z986⟩,⟨Z1781,Z6190,Z1781,Z1781⟩,⟨(R u49 Z2590 49),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z173,Z4206,Z173,Z173⟩,⟨(R u70 Z1137 70),(R (R Z5302 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2015,Z6486,Z2015,Z2015⟩,⟨Z2816,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4620 u63 63) u127 127),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1253,Z5489,Z1253,Z1253⟩,⟨Z2197,(R Z6808 u28 28),Z2197,Z2197⟩,⟨(R u43 Z3009 43),Z7463,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z617 u80 80),Z4871,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1473,Z5769,Z1473,Z1473⟩,⟨(R u109 Z2327 109),(R Z7139 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,Z7608,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7759 u28 28),(R u65 Z31 65)⟩,⟨Z1019,(R (R Z5053 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1849,(R (R Z6272 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2651,(R (R Z7328 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z191,Z4296,Z191,Z191⟩,⟨(R u87 Z1188 87),Z5368,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,Z6618,Z2051,Z2051⟩,⟨Z2853,(R Z7401 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R u26 Z1316 26),(R (R Z5671 u63 63) u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2227 107),(R Z6842 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3185 126),Z7489,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4895 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1573,Z5798,Z1573,Z1573⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7187 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3574,(R (R Z7643 u28 28) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3984,(R Z7783 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z1876,Z6308,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4368 u63 63) u127 127),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1214,(R (R Z5389 u63 63) u127 127),Z1214,Z1214⟩,⟨Z2067,(R (R Z6765 u16 16) u80 80),Z2067,Z2067⟩,⟨Z2876,(R Z7422 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z519 43),Z4772,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,Z5711,Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z6865,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,(R (R Z7538 u64 64) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4943,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1627,(R Z5828 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z7242,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3654,Z7668,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R Z7814 u64 64),(R u65 Z127 65)⟩,⟨Z1095,(R Z5269 u102 102),Z1095,Z1095⟩,⟨(R u45 Z1899 45),(R Z6400 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2758 u62 62),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u87 Z336 87),Z4534,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),(R Z5412 u124 124),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R Z2098 u102 102),(R Z6783 u28 28),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2892,Z7442,Z2892,Z2892⟩⟩,⟨⟨(R Z587 u16 16),Z4809,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1412,Z5743,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z7060 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3399,(R Z7577 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5001 u63 63) u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1678,(R (R Z5865 u63 63) u127 127),Z1678,Z1678⟩,⟨(R u113 Z2549 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3712,(R (R Z7696 u28 28) u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R (R Z7739 u28 28) u94 94),(R u65 Z19 65)⟩,⟨Z993,(R Z5032 u102 102),Z993,Z993⟩,⟨(R u43 Z1801 43),(R (R Z6240 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2605 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,(R Z4224 u102 102),Z177,Z177⟩,⟨(R u87 Z1176 87),(R Z5307 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2025,Z6528,Z2025,Z2025⟩,⟨(R u87 Z2823 87),(R (R Z7386 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z386,(R Z4630 u102 102),Z386,Z386⟩,⟨Z1292,Z5499,Z1292,Z1292⟩,⟨(R Z2204 u110 110),Z6813,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3073 u64 64),Z7468,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4876 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R (R Z5778 u63 63) u127 127),Z1510,Z1510⟩,⟨(R u45 Z2334 45),(R Z7151 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R (R Z7765 u28 28) u64 64),(R u1 Z37 1)⟩,⟨Z1024,(R Z5200 u102 102),Z1024,Z1024⟩,⟨Z1858,(R (R Z6280 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2666,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4310 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),Z5373,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,(R Z6672 u64 64),Z2055,Z2055⟩,⟨(R Z2864 u64 64),Z7406,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4712 u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1326 26),(R Z5683 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2232 107),(R Z6848 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7502 u28 28),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4902 u63 63) u124 124) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1599,(R (R Z5806 u63 63) u127 127),Z1599,Z1599⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7193 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3613,(R Z7650 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z4006,(R Z7788 u94 94),Z88⟩,⟨(R Z1063 u23 23),Z5252,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1881,Z6318,Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨Z1218,(R (R Z5394 u102 102) u124 124),Z1218,Z1218⟩,⟨Z2080,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2080,Z2080⟩,⟨Z2880,Z7426,Z2880,Z2880⟩⟩,⟨⟨(R u107 Z545 107),(R Z4781 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1395,Z5719,Z1395,Z1395⟩,⟨(R u43 Z2248 43),(R Z6873 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3327,Z7552,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4948,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5840 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7248 u28 28) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R Z7677 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4087,(R Z7826 u64 64),Z141⟩,⟨Z1100,(R (R Z5276 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u109 Z1936 109),Z6434,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2769 126),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4550 u63 63) u127 127),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1234 87),(R (R Z5453 u63 63) u127 127),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6788,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7447 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4841 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1456,(R (R Z5749 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2306 45),(R (R Z7066 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R (R Z7588 u28 28) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z959 u23 23),Z5007,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3721,(R Z7703 u94 94),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R Z7744 u28 28),(R u65 Z23 65)⟩,⟨Z1001,(R (R Z5041 u63 63) u127 127),Z1001,Z1001⟩,⟨(R u107 Z1819 107),(R (R Z6248 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,(R (R Z4250 u63 63) u127 127),Z183,Z183⟩,⟨(R u87 Z1180 87),Z5352,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,(R Z6572 u94 94),Z2038,Z2038⟩,⟨Z2840,(R (R Z7390 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z395 70),(R (R (R Z4646 u63 63) u102 102) u127 127),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1302 u90 90),(R (R (R Z5507 u63 63) u124 124) u127 127),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2213 43),(R Z6820 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7474,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1516 u94 94),(R (R Z5785 u63 63) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3519,(R Z7622 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7772 u94 94),(R u1 Z44 1)⟩,⟨Z1028,Z5204,Z1028,Z1028⟩,⟨Z1863,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1863,Z1863⟩,⟨(R Z2675 u124 124),(R (R Z7337 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4334,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1196 87),Z5377,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2059,(R Z6688 u64 64),Z2059,Z2059⟩,⟨Z2868,Z7412,Z2868,Z2868⟩⟩,⟨⟨Z489,(R (R Z4720 u63 63) u127 127),Z489,Z489⟩,⟨Z1371,Z5693,Z1371,Z1371⟩,⟨(R u107 Z2236 107),(R Z6852 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7522 u28 28) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z767,(R Z4929 u102 102),Z767,Z767⟩,⟨Z1604,(R Z5811 u124 124),Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R Z7201 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,(R Z7655 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R (R Z7796 u64 64) u94 94),(R u1 Z102 1)⟩,⟨(R u87 Z1070 87),(R (R Z5257 u63 63) u127 127),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1885,Z6332,Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z328,(R (R Z4511 u63 63) u127 127),Z328,Z328⟩,⟨(R Z1222 u23 23),(R (R Z5402 u63 63) u127 127),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2084,(R (R Z6773 u16 16) u80 80),Z2084,Z2084⟩,⟨Z2884,Z7430,Z2884,Z2884⟩⟩,⟨⟨(R u107 Z554 107),(R Z4791 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,(R Z5728 u102 102),Z1401,Z1401⟩,⟨(R u43 Z2252 43),(R Z6880 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3352,(R Z7560 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z906,Z4960,Z906,Z906⟩,⟨Z1658,(R (R Z5849 u63 63) u127 127),Z1658,Z1658⟩,⟨(R u49 Z2524 49),(R (R Z7256 u28 28) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,Z7682,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z159,Z4108,Z7837,Z159⟩,⟨Z1108,(R Z5285 u102 102),Z1108,Z1108⟩,⟨Z1964,(R Z6460 u94 94),Z1964,Z1964⟩,⟨(R u126 Z2778 126),(R (R Z7370 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z348,(R Z4560 u102 102),Z348,Z348⟩,⟨Z1238,(R Z5473 u102 102),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R (R Z7452 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z605,(R (R Z4858 u63 63) u127 127),Z605,Z605⟩,⟨(R (R Z1463 u90 90) u124 124),Z5756,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7073 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3460,(R Z7597 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u87 Z969 87),(R Z5013 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1749,(R Z5994 u94 94),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R Z7711 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R Z7754 u28 28),(R u65 Z27 65)⟩,⟨(R Z1014 u28 28),(R (R Z5046 u63 63) u127 127),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1837,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1837,Z1837⟩,⟨Z2645,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z187,Z4272,Z187,Z187⟩,⟨(R u87 Z1184 87),(R Z5360 u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,(R (R Z6598 u64 64) u94 94),Z2047,Z2047⟩,⟨Z2846,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4672 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1312 26),Z5659,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2223 43),(R Z6828 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7480,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4888 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1524 26),(R Z5791 u102 102),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2456 u64 64),(R (R Z7182 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3546,(R Z7634 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7777 u94 94),(R u65 Z64 65)⟩,⟨Z1032,Z5213,Z1032,Z1032⟩,⟨Z1870,Z6300,Z1870,Z1870⟩,⟨(R Z2679 u124 124),(R (R Z7341 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4352,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1200 87),(R Z5382 u102 102),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2063,(R Z6739 u94 94),Z2063,Z2063⟩,⟨Z2872,Z7416,Z2872,Z2872⟩⟩,⟨⟨Z500,Z4746,Z500,Z500⟩,⟨Z1387,(R (R Z5701 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u107 Z2240 107),Z6858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3310,(R Z7532 u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z775 u80 80),(R Z4934 u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1612 87),(R Z5819 u102 102),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2511 113),Z7232,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R (R Z7659 u64 64) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4046 u63 63) u127 127),(R Z7807 u64 64),(R u65 Z117 65)⟩,⟨Z1077,Z5263,Z1077,Z1077⟩,⟨Z1889,Z6354,Z1889,Z1889⟩,⟨Z2746,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u87 Z332 87),Z4520,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1226 u23 23),(R (R Z5407 u63 63) u127 127),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2094,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2094,Z2094⟩,⟨Z2888,(R Z7435 u94 94),Z2888,Z2888⟩⟩,⟨⟨Z559,(R (R Z4798 u63 63) u127 127),Z559,Z559⟩,⟨Z1408,(R (R Z5737 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3393,Z7571,Z3393,Z3393⟩⟩,⟨⟨(R Z930 u90 90),Z4993,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1673 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2528 49),(R (R Z7264 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,(R Z7689 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4119 u63 63) u127 127),(R Z7845 u64 64),Z165⟩,⟨Z1125,Z5293,Z1125,Z1125⟩,⟨(R Z1969 u6 6),Z6474,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2809 u23 23) u63 63),(R (R Z7374 u16 16) u80 80),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩⟩,⟨⟨Z363,Z4596,Z363,Z363⟩,⟨Z1244,(R (R Z5480 u63 63) u127 127),Z1244,Z1244⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7456 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4863,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,(R Z5763 u102 102),Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z7103,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R Z7601 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5020 u63 63) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1772,(R (R Z6106 u16 16) u80 80),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3761,(R Z7729 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R (R Z7736 u28 28) u94 94),(R u1 Z4 1)⟩,⟨Z989,(R (R Z5028 u63 63) u127 127),Z989,Z989⟩,⟨(R Z1782 u102 102),(R Z6198 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z174,Z4208,Z174,Z174⟩,⟨(R u70 Z1140 70),Z5303,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2017,(R Z6492 u64 64),Z2017,Z2017⟩,⟨(R u87 Z2817 87),(R (R Z7383 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4624 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1254,(R (R Z5493 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2201,(R Z6809 u94 94),Z2201,Z2201⟩,⟨(R u107 Z3041 107),Z7464,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,Z4872,Z618,Z618⟩,⟨Z1477,Z5770,Z1477,Z1477⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7141 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3498,(R Z7611 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R Z7762 u28 28) u64 64),(R u65 Z32 65)⟩,⟨Z1020,(R (R (R Z5055 u63 63) u124 124) u127 127),Z1020,Z1020⟩,⟨Z1850,(R (R Z6273 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2660,(R (R Z7329 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z192,Z4298,Z192,Z192⟩,⟨(R u87 Z1189 87),Z5369,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,Z6624,Z2052,Z2052⟩,⟨Z2856,(R Z7402 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u26 Z462 26),(R Z4700 u124 124),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1317 26),Z5676,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2228 107),(R Z6843 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3186 126),(R Z7492 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z4897 u63 63) u127 127),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1575,(R (R Z5801 u63 63) u127 127),Z1575,Z1575⟩,⟨(R Z2482 u110 110),Z7190,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3578,(R Z7646 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1038,Z5249,Z1038,Z1038⟩,⟨Z1878,(R Z6312 u28 28),Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4470,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1215,(R Z5390 u102 102),Z1215,Z1215⟩,⟨Z2068,(R (R Z6766 u16 16) u80 80),Z2068,Z2068⟩,⟨Z2877,Z7423,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z522 43),Z4775,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1392,(R Z5714 u124 124),Z1392,Z1392⟩,⟨(R u43 Z2245 43),(R Z6868 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3320,Z7541,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4944 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R Z5831 u63 63) u102 102) u127 127),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2516 113),Z7244,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3656,Z7673,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,Z7819,(R u65 Z128 65)⟩,⟨Z1096,Z5270,Z1096,Z1096⟩,⟨(R u45 Z1905 45),Z6404,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2759 u62 62),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u87 Z340 87),Z4536,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1231 87),(R (R Z5414 u63 63) u127 127),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R Z2099 u102 102),(R Z6784 u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2893,(R Z7443 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4812 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1444,(R Z5744 u124 124),Z1444,Z1444⟩,⟨(R u45 Z2300 45),(R (R Z7062 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3412,(R Z7579 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z936,Z5003,Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5867 u63 63) u124 124) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3715,(R Z7697 u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R (R Z7740 u28 28) u64 64) u94 94),(R u65 Z20 65)⟩,⟨Z995,(R (R Z5033 u102 102) u124 124),Z995,Z995⟩,⟨(R u43 Z1802 43),(R (R Z6242 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2612 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,Z4236,Z178,Z178⟩,⟨(R u87 Z1177 87),(R (R Z5309 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2026,(R Z6532 u64 64),Z2026,Z2026⟩,⟨(R u87 Z2829 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z389,(R Z4632 u102 102),Z389,Z389⟩,⟨Z1293,(R (R Z5502 u63 63) u127 127),Z1293,Z1293⟩,⟨(R Z2206 u110 110),Z6814,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7469,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4878 u102 102),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1513 u94 94),(R Z5780 u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R (R Z7767 u28 28) u64 64),(R u1 Z38 1)⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z1859,(R (R Z6284 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2667,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4312 u63 63) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1193 87),(R Z5374 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2056,Z6674,Z2056,Z2056⟩,⟨(R Z2865 u64 64),Z7408,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4717 u63 63) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),(R (R (R Z5686 u63 63) u102 102) u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2233 107),(R Z6849 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7503 u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4921,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1600 87),Z5807,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2495 49),Z7194,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R Z7652 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4012,(R (R Z7790 u64 64) u94 94),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),Z5253,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1882,Z6320,Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z302,Z4496,Z302,Z302⟩,⟨Z1219,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1219,Z1219⟩,⟨Z2081,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2081,Z2081⟩,⟨Z2881,Z7427,Z2881,Z2881⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4783 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,(R Z5722 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z6874,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3328,(R Z7556 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4949 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5842 u63 63) u127 127),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2520 113),(R Z7251 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3674,Z7678,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z146,(R Z4092 u102 102),Z7833,Z146⟩,⟨Z1102,Z5281,Z1102,Z1102⟩,⟨(R Z1939 u102 102),(R Z6448 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2771 126),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z344,(R (R Z4552 u63 63) u127 127),Z344,Z344⟩,⟨(R u87 Z1235 87),Z5459,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7448 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R (R Z4848 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1460 u90 90),(R (R (R Z5751 u63 63) u124 124) u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u45 Z2308 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3436,(R Z7589 u28 28),Z3436,Z3436⟩⟩,⟨⟨Z960,Z5008,Z960,Z960⟩,⟨Z1731,Z5976,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3722,(R (R Z7704 u64 64) u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R (R Z7747 u28 28) u64 64),(R u65 Z24 65)⟩,⟨Z1002,Z5042,Z1002,Z1002⟩,⟨(R u107 Z1827 107),(R (R Z6250 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,(R (R Z4252 u63 63) u127 127),Z184,Z184⟩,⟨(R u87 Z1181 87),Z5354,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,(R Z6580 u94 94),Z2043,Z2043⟩,⟨Z2841,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4648 u63 63) u102 102) u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1304 u90 90),Z5654,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),Z6822,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7475,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4884,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1517 u94 94),(R (R (R Z5787 u63 63) u124 124) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3521,Z7623,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7774 u94 94),(R u1 Z45 1)⟩,⟨Z1029,(R Z5205 u124 124),Z1029,Z1029⟩,⟨Z1864,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1864,Z1864⟩,⟨(R Z2676 u124 124),(R (R Z7338 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1197 87),Z5378,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2060,Z6690,Z2060,Z2060⟩,⟨Z2869,(R Z7413 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R Z4726 u63 63) u124 124) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1383 u28 28),(R (R Z5697 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2237 107),(R Z6853 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3304 126),(R Z7526 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4930,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1606 87),(R (R Z5813 u63 63) u127 127),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),(R Z7226 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,(R Z7656 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4037 u124 124),Z7803,(R u1 Z104 1)⟩,⟨(R u87 Z1071 87),Z5258,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,Z6334,Z1886,Z1886⟩,⟨Z2731,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4512 u63 63) u127 127),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1223 u23 23),Z5403,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2085,(R (R Z6774 u16 16) u80 80),Z2085,Z2085⟩,⟨Z2885,Z7432,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z556 107),Z4794,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,(R (R Z5729 u102 102) u124 124),Z1403,Z1403⟩,⟨(R u107 Z2269 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨Z921,Z4961,Z921,Z921⟩,⟨Z1660,(R (R (R Z5851 u63 63) u124 124) u127 127),Z1660,Z1660⟩,⟨(R u49 Z2525 49),(R Z7257 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3683,(R Z7684 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z160,(R Z4112 u124 124),(R Z7841 u64 64),Z160⟩,⟨Z1110,(R Z5287 u102 102),Z1110,Z1110⟩,⟨(R Z1965 u6 6),Z6462,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2783 u102 102),(R (R Z7371 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z353,(R (R Z4586 u63 63) u127 127),Z353,Z353⟩,⟨Z1240,Z5474,Z1240,Z1240⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,⟨(R u26 Z2962 26),(R Z7453 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z607,Z4859,Z607,Z607⟩,⟨(R (R Z1465 u90 90) u124 124),Z5757,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2320 109),Z7077,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R Z7598 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z970,Z5014,Z970,Z970⟩,⟨Z1754,(R Z5996 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3758,(R Z7717 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R Z7755 u28 28),(R u65 Z28 65)⟩,⟨Z1016,(R Z5048 u124 124),Z1016,Z1016⟩,⟨Z1840,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1840,Z1840⟩,⟨Z2646,(R (R Z7324 u16 16) u80 80),Z2646,Z2646⟩⟩,⟨⟨Z188,Z4274,Z188,Z188⟩,⟨(R u87 Z1185 87),(R (R Z5362 u63 63) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R (R Z6600 u64 64) u94 94),Z2048,Z2048⟩,⟨Z2847,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1313 26),(R Z5660 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2224 43),(R Z6830 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7482 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4890,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1530 26),(R Z5792 u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R Z2457 u16 16),(R (R Z7183 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3547,Z7635,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7779 u94 94),(R u65 Z65 65)⟩,⟨Z1033,(R Z5214 u102 102),Z1033,Z1033⟩,⟨Z1873,Z6302,Z1873,Z1873⟩,⟨(R Z2680 u124 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u70 Z276 70),Z4354,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1201,Z5384,Z1201,Z1201⟩,⟨Z2064,(R Z6755 u94 94),Z2064,Z2064⟩,⟨Z2873,Z7417,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z503 78),(R Z4748 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1388,(R (R Z5704 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2241 107),Z6859,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7534 u94 94),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R (R Z4936 u63 63) u127 127),Z776,Z776⟩,⟨(R u87 Z1615 87),(R (R (R Z5822 u63 63) u102 102) u127 127),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2512 113),(R Z7238 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,Z7663,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4048 u63 63) u127 127),Z7810,(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),(R Z5265 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1890,Z6356,Z1890,Z1890⟩,⟨Z2750,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z333,(R Z4522 u102 102),Z333,Z333⟩,⟨Z1227,Z5408,Z1227,Z1227⟩,⟨Z2095,Z6779,Z2095,Z2095⟩,⟨Z2889,Z7436,Z2889,Z2889⟩⟩,⟨⟨Z565,Z4804,Z565,Z565⟩,⟨Z1409,Z5738,Z1409,Z1409⟩,⟨(R u107 Z2275 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3394,Z7572,Z3394,Z3394⟩⟩,⟨⟨(R Z931 u90 90),(R Z4994 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R Z5859 u63 63) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z7270,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3707,(R Z7691 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4120 u63 63) u127 127),(R Z7847 u64 64),Z166⟩,⟨(R u70 Z1127 70),(R (R Z5297 u63 63) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1996,Z6476,Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z372,Z4604,Z372,Z372⟩,⟨Z1245,(R Z5483 u102 102),Z1245,Z1245⟩,⟨Z2178,Z6802,Z2178,Z2178⟩,⟨Z2999,(R Z7457 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),Z4864,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1470,(R Z5764 u102 102),Z1470,Z1470⟩,⟨(R u109 Z2324 109),(R Z7106 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7602 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u87 Z980 87),(R Z5021 u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1778 u102 102),(R (R Z6108 u16 16) u80 80),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2578 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3762,(R Z7732 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R (R Z7737 u28 28) u94 94),(R u1 Z8 1)⟩,⟨Z990,(R Z5029 u102 102),Z990,Z990⟩,⟨Z1784,(R (R Z6234 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2603 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z175,Z4212,Z175,Z175⟩,⟨(R Z1143 u94 94),(R Z5304 u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2018,(R Z6498 u94 94),Z2018,Z2018⟩,⟨Z2819,(R (R Z7384 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u70 Z382 70),(R Z4626 u102 102),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u26 Z1255 26),Z5495,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2202 u110 110),Z6811,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3045 107),Z7466,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4873 u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1489,(R Z5771 u124 124),Z1489,Z1489⟩,⟨(R u45 Z2330 45),(R (R Z7144 u64 64) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3500,Z7612,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7763 u28 28),(R u65 Z34 65)⟩,⟨Z1021,Z5198,Z1021,Z1021⟩,⟨Z1853,(R (R Z6274 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2661,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z193,Z4300,Z193,Z193⟩,⟨(R u87 Z1190 87),(R Z5370 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2053,(R Z6652 u64 64),Z2053,Z2053⟩,⟨Z2859,Z7403,Z2859,Z2859⟩⟩,⟨⟨Z463,(R (R Z4706 u63 63) u127 127),Z463,Z463⟩,⟨(R u26 Z1324 26),(R (R Z5679 u63 63) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2229 107),(R Z6844 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3189 126),Z7496,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,(R Z4898 u124 124),Z724,Z724⟩,⟨Z1578,Z5803,Z1578,Z1578⟩,⟨(R (R Z2483 u80 80) u110 110),Z7191,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3589,(R Z7647 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R (R Z7786 u64 64) u94 94),(R u65 Z70 65)⟩,⟨Z1040,(R Z5250 u102 102),Z1040,Z1040⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4474,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1216,(R Z5392 u102 102),Z1216,Z1216⟩,⟨Z2069,(R (R Z6767 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2878,(R Z7424 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z531 43),(R Z4776 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1393,(R (R Z5716 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u43 Z2246 43),Z6869,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,Z7542,Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4945,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z5834 u63 63) u102 102) u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z7246,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3660,Z7674,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4084,(R Z7822 u64 64),(R u65 Z130 65)⟩,⟨Z1097,Z5271,Z1097,Z1097⟩,⟨(R u109 Z1930 109),(R Z6416 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2762 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z341,Z4538,Z341,Z341⟩,⟨(R u87 Z1232 87),(R (R (R Z5416 u63 63) u124 124) u127 127),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2100,Z6785,Z2100,Z2100⟩,⟨(R u49 Z2895 49),(R (R Z7444 u28 28) u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z589 u28 28),Z4838,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1445,(R (R Z5746 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u45 Z2301 45),(R (R Z7063 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3432,Z7584,Z3432,Z3432⟩⟩,⟨⟨(R Z957 u23 23),(R Z5004 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5870 u63 63) u124 124) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3716,(R Z7699 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨Z996,(R (R (R Z5035 u63 63) u102 102) u127 127),Z996,Z996⟩,⟨(R u107 Z1815 107),(R (R Z6244 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z179,Z4240,Z179,Z179⟩,⟨(R u87 Z1178 87),(R (R (R Z5311 u63 63) u124 124) u127 127),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2029,(R Z6538 u28 28),Z2029,Z2029⟩,⟨(R u87 Z2832 87),(R (R Z7388 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4636 u102 102),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1296,(R Z5503 u124 124),Z1296,Z1296⟩,⟨(R u43 Z2211 43),(R Z6817 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7470,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4879 u102 102),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1514 u94 94),(R (R Z5782 u63 63) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7174 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3512,Z7619,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7769 u94 94),(R u1 Z39 1)⟩,⟨Z1026,Z5202,Z1026,Z1026⟩,⟨Z1861,(R (R Z6286 u16 16) u80 80),Z1861,Z1861⟩,⟨Z2670,(R (R Z7335 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4322,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1194 87),Z5375,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2057,Z6678,Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7410 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4718 u63 63) u127 127),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R u26 Z1331 26) u28 28),Z5688,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u107 Z2234 107),(R Z6850 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7507,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4927,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,(R Z5808 u124 124),Z1601,Z1601⟩,⟨(R u49 Z2505 49),Z7196,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z7653 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4020 u102 102),(R Z7791 u94 94),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),Z5254,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1883,Z6326,Z1883,Z1883⟩,⟨(R u113 Z2718 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z305,(R (R Z4509 u63 63) u127 127),Z305,Z305⟩,⟨Z1220,Z5397,Z1220,Z1220⟩,⟨Z2082,(R (R Z6771 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2882,Z7428,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z548 107),Z4789,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,(R (R Z5724 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z6875,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3339,Z7557,Z3339,Z3339⟩⟩,⟨⟨Z883,(R (R Z4951 u63 63) u127 127),Z883,Z883⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5843,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7253 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,Z7679,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z152,Z4104,Z7834,Z152⟩,⟨Z1104,(R Z5282 u124 124),Z1104,Z1104⟩,⟨Z1949,(R Z6456 u28 28),Z1949,Z1949⟩,⟨Z2773,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z345 87),Z4556,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1236 87),(R (R Z5463 u63 63) u127 127),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6790,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7449 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,(R Z4851 u102 102),Z594,Z594⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5753 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2310 45),Z7069,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3437,(R Z7593 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z967 87),(R Z5009 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1742,Z5982,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R Z7749 u28 28),(R u65 Z25 65)⟩,⟨Z1005,Z5043,Z1005,Z1005⟩,⟨(R u107 Z1828 107),(R (R Z6252 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R (R Z7321 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z185,Z4268,Z185,Z185⟩,⟨(R u87 Z1182 87),Z5357,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,(R Z6586 u94 94),Z2044,Z2044⟩,⟨Z2843,(R (R Z7392 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨(R Z1305 u90 90),Z5656,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2216 43),Z6824,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3105,(R Z7478 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4885,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1520 26),(R Z5789 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3525,(R Z7626 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R (R Z7775 u64 64) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1030,(R (R Z5207 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1866,Z6296,Z1866,Z1866⟩,⟨Z2677,(R (R Z7339 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z233 65),(R Z4338 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1198 87),(R Z5379 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2061,(R Z6708 u64 64),Z2061,Z2061⟩,⟨Z2870,(R Z7414 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R Z4728 u63 63) u124 124) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1384 u28 28),Z5698,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2238 107),(R Z6854 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3305 126),(R Z7527 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z773 u80 80),Z4931,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1609 87),(R (R (R Z5815 u63 63) u124 124) u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2509 113),(R Z7229 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7657 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4039 u124 124),Z7804,(R u65 Z115 65)⟩,⟨(R u87 Z1072 87),Z5259,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,Z6344,Z1887,Z1887⟩,⟨Z2734,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z330,Z4514,Z330,Z330⟩,⟨(R Z1224 u23 23),Z5404,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2092,(R (R Z6775 u16 16) u80 80),Z2092,Z2092⟩,⟨Z2886,(R Z7433 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z557 107),Z4795,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3359,(R Z7569 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z922,(R (R Z4965 u63 63) u127 127),Z922,Z922⟩,⟨Z1669,Z5853,Z1669,Z1669⟩,⟨(R u49 Z2526 49),(R Z7259 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3684,(R Z7686 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4117 u63 63) u127 127),(R Z7842 u64 64),Z161⟩,⟨Z1113,(R Z5288 u102 102),Z1113,Z1113⟩,⟨(R Z1966 u6 6),Z6466,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2787,(R (R Z7372 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z359,(R (R Z4588 u63 63) u127 127),Z359,Z359⟩,⟨Z1241,Z5476,Z1241,Z1241⟩,⟨Z2175,(R Z6797 u94 94),Z2175,Z2175⟩,⟨(R u126 Z2978 126),(R Z7454 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z611,(R Z4860 u102 102),Z611,Z611⟩,⟨Z1466,(R (R Z5760 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z7078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R Z7599 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z971,Z5015,Z971,Z971⟩,⟨Z1755,Z6012,Z1755,Z1755⟩,⟨Z2574,(R (R Z7303 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3759,(R Z7722 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R Z7757 u28 28),(R u65 Z29 65)⟩,⟨Z1017,(R (R Z5050 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1841,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1841,Z1841⟩,⟨Z2647,(R (R Z7326 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z189,(R Z4282 u102 102),Z189,Z189⟩,⟨(R u87 Z1186 87),(R Z5365 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,Z6610,Z2049,Z2049⟩,⟨Z2850,Z7398,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4690 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1314 26),(R (R Z5662 u63 63) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2225 43),(R (R Z6839 u28 28) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3150 109),(R Z7485 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4893 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R (R Z5795 u63 63) u102 102) u127 127),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7184 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3564,Z7639,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3970 u63 63) u127 127),(R (R Z7781 u64 64) u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,(R Z5219 u124 124),Z1035,Z1035⟩,⟨Z1874,Z6304,Z1874,Z1874⟩,⟨Z2681,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4356,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1212,Z5385,Z1212,Z1212⟩,⟨Z2065,(R Z6763 u64 64),Z2065,Z2065⟩,⟨Z2874,Z7418,Z2874,Z2874⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4750 u63 63) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1389,(R (R (R Z5706 u63 63) u124 124) u127 127),Z1389,Z1389⟩,⟨Z2242,(R Z6862 u64 64),Z2242,Z2242⟩,⟨Z3317,(R Z7535 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4941,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1621 u127 127),(R Z5824 u102 102),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2513 113),(R Z7239 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,Z7665,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,Z7812,(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),(R (R Z5267 u63 63) u127 127),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1892 45),(R Z6364 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2756 u62 62),(R (R (R Z7360 u16 16) u28 28) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4524 u102 102),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1228 87),(R Z5409 u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z2096 u102 102),Z6780,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2890,Z7438,Z2890,Z2890⟩⟩,⟨⟨Z567,Z4806,Z567,Z567⟩,⟨Z1410,Z5739,Z1410,Z1410⟩,⟨(R u107 Z2277 107),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3395,Z7573,Z3395,Z3395⟩⟩,⟨⟨Z932,Z4997,Z932,Z932⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z5861 u63 63) u124 124) u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2530 49),(R Z7271 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3708,(R Z7693 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z167,Z4194,(R Z7850 u64 64),Z167⟩,⟨(R u70 Z1131 70),Z5298,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨(R (R Z2811 u23 23) u63 63),(R (R Z7377 u16 16) u80 80),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4608,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1246,(R Z5484 u102 102),Z1246,Z1246⟩,⟨Z2179,Z6803,Z2179,Z2179⟩,⟨(R u43 Z3002 43),(R Z7459 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z615,(R (R Z4867 u63 63) u127 127),Z615,Z615⟩,⟨Z1471,(R (R (R Z5767 u63 63) u102 102) u127 127),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z7109 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7603 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u87 Z981 87),Z5024,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1779 u102 102),(R Z6168 u64 64),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3763,(R (R Z7733 u28 28) u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R (R Z7738 u28 28) u94 94),(R u1 Z18 1)⟩,⟨Z992,(R Z5031 u102 102),Z992,Z992⟩,⟨(R u43 Z1789 43),(R (R Z6236 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z176,Z4216,Z176,Z176⟩,⟨(R u87 Z1175 87),(R (R Z5306 u63 63) u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,(R Z6500 u94 94),Z2020,Z2020⟩,⟨(R u87 Z2820 87),(R (R Z7385 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4628 u102 102),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1261 26),(R (R Z5498 u63 63) u127 127),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2203 u110 110),Z6812,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7467 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4875 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1503,(R (R Z5773 u63 63) u127 127),Z1503,Z1503⟩,⟨(R u45 Z2331 45),Z7148,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3501,Z7613,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z7764 u28 28),Z35⟩,⟨Z1023,Z5199,Z1023,Z1023⟩,⟨Z1856,(R (R Z6276 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2664,(R (R Z7332 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z194,(R Z4304 u124 124),Z194,Z194⟩,⟨(R u87 Z1191 87),(R (R Z5372 u63 63) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2054,(R Z6670 u64 64),Z2054,Z2054⟩,⟨(R Z2861 u64 64),Z7405,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4708 u63 63) u127 127),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1325 26),(R Z5682 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2230 107),(R (R Z6847 u28 28) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3195 126),(R Z7500 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4900 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1584,(R Z5804 u124 124),Z1584,Z1584⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7192 u28 28),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3599,(R Z7648 u28 28),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R Z7787 u94 94),(R u65 Z71 65)⟩,⟨Z1041,Z5251,Z1041,Z1041⟩,⟨Z1880,(R Z6316 u94 94),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4478,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1217,(R Z5393 u102 102),Z1217,Z1217⟩,⟨Z2072,(R (R Z6768 u16 16) u80 80),Z2072,Z2072⟩,⟨Z2879,(R Z7425 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z542 107),Z4779,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1394,(R Z5717 u102 102),Z1394,Z1394⟩,⟨(R u43 Z2247 43),Z6870,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3325,(R Z7545 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4947,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R (R Z5836 u63 63) u102 102) u124 124) u127 127),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7247 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,Z7675,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z139,Z4085,Z7823,Z139⟩,⟨Z1099,Z5272,Z1099,Z1099⟩,⟨(R u109 Z1931 109),Z6428,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z342 87),(R Z4542 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1233 87),Z5449,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R Z2101 u102 102),Z6786,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2921 113),(R Z7445 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4840,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1447,(R Z5747 u124 124),Z1447,Z1447⟩,⟨(R u45 Z2303 45),(R (R Z7064 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,(R Z7587 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z958 u23 23),Z5006,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5968 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3718,(R Z7701 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R Z7743 u28 28),(R u65 Z22 65)⟩,⟨Z999,(R Z5039 u124 124),Z999,Z999⟩,⟨(R u107 Z1818 107),(R (R Z6246 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,(R Z4244 u124 124),Z182,Z182⟩,⟨(R u87 Z1179 87),(R (R Z5326 u63 63) u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2032,(R Z6570 u94 94),Z2032,Z2032⟩,⟨(R Z2834 u127 127),(R (R Z7389 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4640 u102 102) u124 124),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1301 u90 90),(R (R Z5505 u63 63) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2212 43),(R Z6819 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3076 u28 28),(R Z7473 u64 64),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4880 u102 102) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1515 u94 94),(R Z5783 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7176 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3517,Z7620,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7771 u94 94),(R u1 Z43 1)⟩,⟨Z1027,Z5203,Z1027,Z1027⟩,⟨Z1862,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1862,Z1862⟩,⟨Z2673,(R (R Z7336 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4326,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1195 87),Z5376,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2058,(R Z6685 u64 64),Z2058,Z2058⟩,⟨Z2867,Z7411,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4719 u63 63) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1360,(R (R Z5692 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2235 107),(R Z6851 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7511 u64 64),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨(R u87 Z1603 87),(R (R Z5810 u63 63) u127 127),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2506 113),Z7200,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R Z7654 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,(R (R Z7793 u64 64) u94 94),(R u1 Z100 1)⟩,⟨Z1067,(R Z5255 u124 124),Z1067,Z1067⟩,⟨Z1884,Z6328,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z309,(R (R Z4510 u63 63) u127 127),Z309,Z309⟩,⟨Z1221,Z5398,Z1221,Z1221⟩,⟨Z2083,(R (R Z6772 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2883,Z7429,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z551 107),Z4790,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,(R Z5727 u102 102),Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R Z6877 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,Z7558,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z894 26),Z4955,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1656,(R (R Z5846 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u49 Z2523 49),(R Z7255 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,(R Z7681 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z158,Z4106,(R Z7836 u64 64),Z158⟩,⟨Z1106,(R (R Z5284 u63 63) u127 127),Z1106,Z1106⟩,⟨Z1955,(R Z6458 u94 94),Z1955,Z1955⟩,⟨(R u126 Z2775 126),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4558 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1237 87),(R (R Z5472 u63 63) u127 127),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7451 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z599,Z4853,Z599,Z599⟩,⟨(R (R Z1462 u90 90) u124 124),Z5754,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),Z7070,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R (R Z7596 u28 28) u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z5011 u63 63) u127 127),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1748,Z5984,Z1748,Z1748⟩,⟨(R u113 Z2556 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,Z7710,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R (R Z7753 u28 28) u64 64),(R u65 Z26 65)⟩,⟨Z1008,(R Z5044 u124 124),Z1008,Z1008⟩,⟨(R u107 Z1830 107),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z186,Z4270,Z186,Z186⟩,⟨(R u87 Z1183 87),Z5358,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,(R Z6596 u94 94),Z2046,Z2046⟩,⟨Z2844,(R (R Z7393 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),(R Z4661 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1306,Z5657,Z1306,Z1306⟩,⟨(R u43 Z2222 43),Z6825,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7479,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4886 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,(R Z5790 u102 102),Z1521,Z1521⟩,⟨Z2435,(R (R Z7180 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3545,(R Z7629 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R Z7776 u94 94),(R u65 Z63 65)⟩,⟨Z1031,Z5210,Z1031,Z1031⟩,⟨Z1867,Z6298,Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R (R Z7340 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4350,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1199 87),(R (R Z5381 u63 63) u127 127),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2062,(R (R Z6732 u16 16) u80 80),Z2062,Z2062⟩,⟨Z2871,Z7415,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z498 78),Z4742,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1385 u28 28),(R Z5699 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2239 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3306 126),(R Z7531 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z774 u80 80),Z4932,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1610,(R Z5818 u102 102),Z1610,Z1610⟩,⟨(R u113 Z2510 113),Z7230,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R Z7658 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4040 u124 124),Z7805,(R u65 Z116 65)⟩,⟨Z1076,(R Z5260 u102 102),Z1076,Z1076⟩,⟨Z1888,(R Z6348 u64 64),Z1888,Z1888⟩,⟨Z2737,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z331,Z4518,Z331,Z331⟩,⟨(R Z1225 u23 23),(R Z5405 u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2093,(R (R Z6777 u16 16) u80 80),Z2093,Z2093⟩,⟨Z2887,(R Z7434 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z558 107),(R Z4796 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,Z5732,Z1407,Z1407⟩,⟨(R u107 Z2272 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3392,Z7570,Z3392,Z3392⟩⟩,⟨⟨Z928,Z4991,Z928,Z928⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5854 u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2527 49),(R Z7263 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3688,(R (R Z7688 u28 28) u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4118 u63 63) u127 127),Z7843,Z164⟩,⟨(R u70 Z1124 70),(R (R (R Z5291 u63 63) u102 102) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1967 u6 6),Z6468,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2808 u63 63),(R (R Z7373 u16 16) u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z360,(R Z4592 u102 102),Z360,Z360⟩,⟨Z1242,(R Z5478 u124 124),Z1242,Z1242⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R Z7455 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4861,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1467,(R Z5761 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2322 109),(R Z7098 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R Z7600 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z972,(R Z5018 u124 124),Z972,Z972⟩,⟨Z1771,(R Z6028 u64 64),Z1771,Z1771⟩,⟨Z2575,(R (R Z7304 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3760,(R Z7726 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R (R Z7758 u28 28) u64 64),(R u65 Z30 65)⟩,⟨Z1018,(R Z5051 u124 124),Z1018,Z1018⟩,⟨Z1847,(R (R Z6270 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2648,(R (R Z7327 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z190,Z4294,Z190,Z190⟩,⟨(R u87 Z1187 87),Z5367,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,Z6614,Z2050,Z2050⟩,⟨Z2852,Z7399,Z2852,Z2852⟩⟩,⟨⟨Z455,(R (R Z4692 u63 63) u127 127),Z455,Z455⟩,⟨(R u26 Z1315 26),(R Z5664 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2226 107),(R Z6841 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3151 109),(R Z7488 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4894,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,Z5797,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7186 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3572,(R Z7642 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3976,(R Z7782 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1036,(R (R Z5221 u63 63) u127 127),Z1036,Z1036⟩,⟨Z1875,Z6306,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z4366 u63 63) u127 127),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1213,Z5386,Z1213,Z1213⟩,⟨Z2066,(R (R Z6764 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2875,Z7419,Z2875,Z2875⟩⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨Z1390,(R Z5709 u102 102),Z1390,Z1390⟩,⟨(R u43 Z2243 43),Z6864,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z7536 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4942,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z7240,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3653,Z7667,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4062,Z7813,(R u65 Z126 65)⟩,⟨Z1093,Z5268,Z1093,Z1093⟩,⟨(R u45 Z1898 45),Z6384,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2757,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z335,Z4530,Z335,Z335⟩,⟨(R u87 Z1229 87),(R (R Z5411 u63 63) u127 127),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2097 u102 102),Z6781,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2891,Z7440,Z2891,Z2891⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4808,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1411,(R (R Z5742 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3397,Z7574,Z3397,Z3397⟩⟩,⟨⟨(R Z933 u90 90),Z4998,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5863 u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R Z7286 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,(R Z7695 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z172,Z4196,Z172,Z172⟩,⟨(R u70 Z1133 70),Z5299,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2008,Z6482,Z2008,Z2008⟩,⟨(R (R Z2813 u23 23) u63 63),(R (R Z7379 u16 16) u80 80),(R (R Z2813 u23 23) u63 63),(R (R Z2813 u23 23) u63 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4618 u63 63) u127 127),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1247,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1247,Z1247⟩,⟨Z2195,Z6806,Z2195,Z2195⟩,⟨(R u43 Z3007 43),(R (R Z7460 u64 64) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4868 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1472,Z5768,Z1472,Z1472⟩,⟨(R u109 Z2326 109),(R (R Z7128 u28 28) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,(R (R Z7604 u64 64) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z982,Z5025,Z982,Z982⟩,⟨(R Z1780 u102 102),Z6174,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2588 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3764,(R (R Z7734 u28 28) u94 94),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32919 ok32919)
