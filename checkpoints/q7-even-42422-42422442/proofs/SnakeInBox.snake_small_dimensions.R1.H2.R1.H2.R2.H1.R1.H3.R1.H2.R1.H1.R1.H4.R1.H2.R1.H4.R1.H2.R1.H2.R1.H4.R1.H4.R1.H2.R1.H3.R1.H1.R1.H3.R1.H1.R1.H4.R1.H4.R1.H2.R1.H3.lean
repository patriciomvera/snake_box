import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s40286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023657) (lf 1004407180440879124) (lf 57349)) (node (lf 7969822190145161560200) (lf 878296495001272336) (lf 828755800662409258) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 8264916043329066860560) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 8265069173412979130398) (lf 14564270233) (lf 14564270233))) (node (node (lf 79790579942186610048679940) (lf 2072801) (lf 1062972119552196658) (lf 79790579942186610048679940)) (node (lf 125906229436549) (lf 138551552344092) (lf 8707800041680603316260) (lf 125906229436549)) (node (lf 57730333745221) (lf 7600770210677578252312) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 9371783753541599313964) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3309861) (lf 7674701293364533772296) (lf 1171471)) (node (lf 1417357) (lf 1135014320561684532) (lf 1417357) (lf 1417357)) (node (lf 1695823) (lf 9298167903037351002136) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 7822338323837052616762) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801122323) (lf 3391835) (lf 1098966279539032078) (lf 46732801122323)) (node (lf 16443187381) (lf 1135030262339436640) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 1135019264605519900) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 9298239993616737894484) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1204363) (lf 8389615731) (lf 122608701145156) (lf 1204363)) (node (lf 156132597514260) (lf 107212584484888) (lf 882806692772347960) (lf 156132597514260)) (node (lf 21475344440) (lf 9297996761853464100880) (lf 21475344440) (lf 21475344440)) (node (lf 2056415) (lf 7379472340983537303592) (lf 2056415) (lf 2056415))) (node (node (lf 110512261177481) (lf 3178761) (lf 1099000917376532542) (lf 110512261177481)) (node (lf 57727112241161) (lf 1008913529518686238) (lf 7674701309857208188966) (lf 57727112241161)) (node (lf 128107668971721) (lf 6862963498122637312024) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 9371873825534146887724) (lf 7852564517) (lf 7852564517))) (node (node (lf 113810124972175) (lf 3227955) (lf 738678309214519308) (lf 113810124972175)) (node (lf 16040583311) (lf 1135014320964337722) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 1144001175226662940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 9298239979323086733370) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108257235077) (lf 3178857) (lf 855771900063236116) (lf 117108257235077)) (node (lf 3422871575) (lf 6641512492847125954576) (lf 3422871575) (lf 3422871575)) (node (lf 134705007206549) (lf 1144052852273938460) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177961) (lf 1004396184519131144) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 9463472261) (lf 16846250171) (lf 1004403882979688484) (lf 9463472261)) (node (lf 88521357598865) (lf 1080953530968047640) (lf 1044949473497514064) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 8855364976076177129488) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 8855274917277769089064) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3408145) (lf 7674476113383164837896) (lf 10403029131)) (node (lf 101716168319113) (lf 1134999476013858856) (lf 8707691962986127622194) (lf 101716168319113)) (node (lf 13758980235) (lf 9371756720948718764056) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 7527172400960118521908) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250851340) (lf 3522881) (lf 8560027917512914272268) (lf 1225023080250851340)) (node (lf 7718002739) (lf 954875282128011340) (lf 7718002739) (lf 7718002739)) (node (lf 62128917192781) (lf 954857684640038940) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 9371900862525073948744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 188423) (lf 3506545) (lf 8707664924895688933396) (lf 188423)) (node (lf 12416622745) (lf 1008885487810871312) (lf 12416622745) (lf 12416622745)) (node (lf 974871) (lf 7600833264370896437278) (lf 974871) (lf 974871)) (node (lf 64329148440629) (lf 950352989259120652) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 10134560903) (lf 2089087) (lf 1004407181917274154) (lf 10134560903)) (node (lf 1400995) (lf 107214866432028) (lf 9002776810074652622884) (lf 1400995)) (node (lf 1630279) (lf 810731499300290584) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 9298167911833444024360) (lf 843877) (lf 843877))) (node (node (lf 42333143932933) (lf 3375389) (lf 1062937482117349384) (lf 42333143932933)) (node (lf 1417261) (lf 1008913530458210348) (lf 9002947957855609290808) (lf 1417261)) (node (lf 112713566560397) (lf 7600977376260437671960) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040712) (lf 8265096207105371308084) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14026940553) (lf 3490125) (lf 8781478918390379118604) (lf 14026940553)) (node (lf 31339638464533) (lf 1008922871206674499) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 954865381221548060) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438324303) (lf 9371954907919625748556) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 88520954929301) (lf 3506557) (lf 882795697656070180) (lf 88520954929301)) (node (lf 12550758555) (lf 6346436645261274316816) (lf 12550758555) (lf 12550758555)) (node (lf 9076798002143725928598) (lf 8264979101420431556638) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664330421) (lf 1098994316951322636) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 155655) (lf 2007257) (lf 116009483894820) (lf 155655)) (node (lf 1946378251) (lf 878304191582781456) (lf 1044928582776586282) (lf 1946378251)) (node (lf 8523341855) (lf 6862999522521609830416) (lf 8523341855) (lf 8523341855)) (node (lf 1007699) (lf 8265096195010743402526) (lf 1007699) (lf 1007699))) (node (node (lf 79791760605869320014209030) (lf 3162371) (lf 1004407182856798264) (lf 79791760605869320014209030)) (node (lf 8412526037914533249156) (lf 774708756708950046) (lf 9003056033251550101540) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 9297870665461944008728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 8855337969871575646252) (lf 1990851) (lf 1990851))) (node (node (lf 43431850270727) (lf 3227943) (lf 8781587002582412951560) (lf 43431850270727)) (node (lf 15906218149) (lf 1144021519816441908) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 9372080980121890029592) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 7822347331036307374138) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3375457) (lf 6789167509130851991566) (lf 46732801155093)) (node (lf 16443154597) (lf 1144037459110920259) (lf 16443154597) (lf 16443154597)) (node (lf 1728707) (lf 1080977167783411740) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 9372026976508780085344) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 7158066364012550996100) (lf 8523833451) (lf 127557510103144) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 810731500307120152) (lf 1071957877122252856) (lf 10551960965571011592206)) (node (lf 1597507) (lf 8265042144118633463824) (lf 1597507) (lf 1597507)) (node (lf 1728667) (lf 8264916056523206393896) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3326217) (lf 1098994320709419076) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 1135014319085289502) (lf 9002812842170206535722) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 7822194189957278826520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 9371900847131911159852) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706443) (lf 3522869) (lf 828750301762093068) (lf 13892706443)) (node (lf 1974445) (lf 1144021520219095098) (lf 1974445) (lf 1974445)) (node (lf 53331750412365) (lf 918826688060915740) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722662989) (lf 7822338331533634011208) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 954846693886673028) (lf 3178861) (lf 1062937482922655764) (lf 954846693886673028)) (node (lf 1515577) (lf 7822104113566684741648) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 7379454321087469649950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974505) (lf 1004407179635572744) (lf 1974505) (lf 1974505)))) (node (node (node (lf 10000375941) (lf 208915598884980) (lf 1044957720103157796) (lf 10000375941)) (node (lf 88521290481808) (lf 1143997876691820568) (lf 1099005863165591656) (lf 88521290481808)) (node (lf 125907840344261) (lf 8855391997673941401616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 9298059825442386935848) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3522833) (lf 720657313366704136) (lf 13624270987)) (node (lf 15637749897) (lf 1144006672785104936) (lf 9002893911361545863218) (lf 15637749897)) (node (lf 1679437) (lf 7822257240352062128152) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 9298059832039456702516) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956877) (lf 3227973) (lf 6789167508031340363788) (lf 9731956877)) (node (lf 837768498751226002) (lf 1008918479804039244) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750363153) (lf 1144008871808172060) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 9372026963314640552008) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 3277173) (lf 7674674278363839266836) (lf 10671546515)) (node (lf 34638576115755) (lf 6198817656675055681552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 9297933719155262193694) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798452) (lf 950360685840629772) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11208417415) (lf 14093884494345342271550) (lf 1044951123436044330) (lf 11208417415)) (node (lf 24741763391493) (lf 112163272884252) (lf 8560090981101837107236) (lf 24741763391493)) (node (lf 5302181895) (lf 927825091356753944) (lf 5302181895) (lf 5302181895)) (node (lf 876647) (lf 9372080988917983051816) (lf 876647) (lf 876647))) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 6567779555349635563528) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 1144008874291871788) (lf 8560226103384309628990) (lf 59926403915789)) (node (lf 114912724033677) (lf 9298077831044803428376) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960348811304) (lf 8855446060660679245876) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3422724115) (lf 3457359) (lf 8781587004781436207116) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 1080980466318344259) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 114912724066449) (lf 1144016568389681180) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194347) (lf 8265096221399022469198) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954912905) (lf 3408255) (lf 1071946882005975076) (lf 88520954912905)) (node (lf 12550840493) (lf 7600815242275805528080) (lf 12550840493) (lf 12550840493)) (node (lf 5973385241) (lf 7600959365160463040542) (lf 5973385241) (lf 5973385241)) (node (lf 974963) (lf 1004392886386851854) (lf 974963) (lf 974963))))) (node (node (node (node (lf 1138821) (lf 16443449529) (lf 116009886548010) (lf 1138821)) (node (lf 3959676955) (lf 1080971122617221136) (lf 828760198708920370) (lf 3959676955)) (node (lf 8523341855) (lf 8264952072126085890064) (lf 8523341855) (lf 8523341855)) (node (lf 12765696389844098957338) (lf 8855446048566051340318) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 92919001325703) (lf 3252619) (lf 1044936275599810616) (lf 92919001325703)) (node (lf 10847144904496058220550) (lf 878300893987373086) (lf 6789167522324991524902) (lf 10847144904496058220550)) (node (lf 128106595147973) (lf 6862945483724127797272) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 7822338316140471222316) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961593089371192508422) (lf 3162411) (lf 8707502790911056789516) (lf 9961593089371192508422)) (node (lf 1400975) (lf 954865386523361338) (lf 1400975) (lf 1400975)) (node (lf 114912858300615) (lf 837756396002066460) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 9371873833230728282170) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 8560117990604973473806) (lf 83417800140907063963435012)) (node (lf 4228325427) (lf 1144046257687216240) (lf 4228325427) (lf 4228325427)) (node (lf 64327403610133) (lf 1080980466318344220) (lf 64327403610133) (lf 64327403610133)) (node (lf 1657386792527921232) (lf 1004379691844468744) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 2483101701) (lf 17114833147) (lf 130856044986478) (lf 2483101701)) (node (lf 88521357615247) (lf 900827138058944536) (lf 1044939577892864062) (lf 88521357615247)) (node (lf 1614019) (lf 7600977371862391160848) (lf 1614019) (lf 1614019)) (node (lf 9224371956932425629850) (lf 7527082322370501181480) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1138699) (lf 3293453) (lf 1062977070374420584) (lf 1138699)) (node (lf 12416524455) (lf 837761900606865448) (lf 8560118005998136262698) (lf 12416524455)) (node (lf 8560262142083443753096) (lf 9371720692151699734552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676901) (lf 9298239971626505338924) (lf 15906676901) (lf 15906676901))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 1044923083876270092) (lf 7600770206283894702214)) (node (lf 11611218065) (lf 1008916280780783688) (lf 11611218065) (lf 11611218065)) (node (lf 62127843434569) (lf 1080956277062172700) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 9371864833728054919240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087250813060) (lf 3342701) (lf 6567779561946705330196) (lf 954862087250813060)) (node (lf 466985) (lf 9371630615761105649680) (lf 466985) (lf 466985)) (node (lf 729159) (lf 8264898036627138740254) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 1062972116733624328) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13221666949) (lf 16980599029) (lf 1099000915631702052) (lf 13221666949)) (node (lf 1008894837821472912) (lf 89620801110044) (lf 6567788577942053109796) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 9298167898639304491024) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 9371864816135868874792) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3277077) (lf 738678308946083848) (lf 1155085)) (node (lf 10994736873683535806474) (lf 900814494413422636) (lf 7674701319752812838968) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 9371783742546483036184) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 8265060178308352278580) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940559) (lf 3408201) (lf 6789203536828359393292) (lf 14026940559)) (node (lf 1089973376418857106) (lf 1144026468625399884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 101553901283135817486237712) (lf 927840484519739420) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368015970476) (lf 8855365009061525962828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31337759301653) (lf 3449251) (lf 8707745989688981749780) (lf 31337759301653)) (node (lf 94905178124557991190806554) (lf 7379409277394614468624) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023635) (lf 7600869293167915466782) (lf 2023635) (lf 2023635)) (node (lf 16980549875) (lf 950367282910494732) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13745036271623) (lf 9408965512754617893054) (lf 1071979318270083114) (lf 13745036271623)) (node (lf 88253503491431971867082756) (lf 116561319460892) (lf 7010591500505180471332) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 1134990677302804504) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 9297969755648862617644) (lf 1892581) (lf 1892581))) (node (node (lf 112711552868493) (lf 3440927) (lf 7674593206973476683784) (lf 112711552868493)) (node (lf 1417387) (lf 927848737702264884) (lf 1417387) (lf 1417387)) (node (lf 130305886822541) (lf 8855364980474223640600) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 9372026952319524274228) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3424597) (lf 747685508603494414) (lf 12013707411)) (node (lf 134702591025331) (lf 1144030862041055267) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085524113) (lf 1008916274136809500) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 8855446074954330406990) (lf 16175194319) (lf 16175194319))) (node (node (lf 119309428007061) (lf 3539327) (lf 828753601639153702) (lf 119309428007061)) (node (lf 12483723436) (lf 9297915697060171284496) (lf 12483723436) (lf 12483723436)) (node (lf 15101272277) (lf 9298059819944828796958) (lf 15101272277) (lf 15101272277)) (node (lf 2023667) (lf 1004403881503293454) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1138823) (lf 15638143161) (lf 116010826072120) (lf 1138823)) (node (lf 12550627475) (lf 1144003925214478352) (lf 1062947379332612146) (lf 12550627475)) (node (lf 17114325151) (lf 7527109330774125920272) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 9372026940224896368670) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325701) (lf 3326211) (lf 1098994319904112696) (lf 92919001325701)) (node (lf 22542605918217) (lf 927848736225869854) (lf 7674674288259443916838) (lf 22542605918217)) (node (lf 114912455598217) (lf 8855193843688383250456) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 9371864818334892130348) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365063) (lf 3309867) (lf 6567707499954620760076) (lf 87420906365063)) (node (lf 1958055) (lf 1080966176089964602) (lf 1958055) (lf 1958055)) (node (lf 131405532717199) (lf 954849988058529820) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 9371900854828492554298) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 3195235) (lf 747685509006147604) (lf 99516071190675)) (node (lf 4228325415) (lf 1144052856904466556) (lf 4228325415) (lf 4228325415)) (node (lf 12544308436063486623764) (lf 1135030259721961500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175194321) (lf 87970057805832) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630618117) (lf 17114816755) (lf 1004396186398179364) (lf 4630618117)) (node (lf 8191210140627843104918) (lf 1008895936929988632) (lf 1044942876427747396) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9298077826646756917264) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9297969753449839362088) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812062219) (lf 3244303) (lf 720652915320127496) (lf 1812062219)) (node (lf 128104447402121) (lf 1008898686447255592) (lf 9003074050948594499626) (lf 128104447402121)) (node (lf 5302214667) (lf 7822230218754297856024) (lf 5302214667) (lf 5302214667)) (node (lf 9003074085041038983332) (lf 8264979113515059462196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361898505) (lf 3408193) (lf 6125057699778824273932) (lf 44531361898505)) (node (lf 131952939434128) (lf 1144024267454660680) (lf 131952939434128) (lf 131952939434128)) (node (lf 62127843434513) (lf 837764092583575580) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057873101) (lf 9371873840927309676616) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677910023) (lf 3375473) (lf 9002749779680795328532) (lf 1677910023)) (node (lf 3825639449) (lf 837748699420655632) (lf 3825639449) (lf 3825639449)) (node (lf 679959) (lf 6641602572536254922782) (lf 679959) (lf 679959)) (node (lf 9224480056519836713138) (lf 1004384090159480844) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 2072797) (lf 950357389318963242) (lf 1006706695)) (node (lf 352291) (lf 107213926793244) (lf 6567806592340562624548) (lf 352291)) (node (lf 7822338331541218279556) (lf 9372080975723843518480) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818512) (lf 8855392010868080934952) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 15944059559941) (lf 3408153) (lf 828750301493657608) (lf 15944059559941)) (node (lf 129205167038635) (lf 954857689941966892) (lf 7674728341350577111096) (lf 129205167038635)) (node (lf 12248998395249496195084) (lf 8265042148516679974936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1908841) (lf 7822347327737772490804) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817677) (lf 3342667) (lf 7231952416195958210572) (lf 114909770817677)) (node (lf 64325255864371) (lf 1135020368882270286) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858316945) (lf 1135006070465789980) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574827) (lf 9298113888429124780108) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330573028832560988180) (lf 3391869) (lf 765702107344224292) (lf 10330573028832560988180)) (node (lf 16845889723) (lf 8264852992934283558928) (lf 16845889723) (lf 16845889723)) (node (lf 1826967) (lf 9297969747952281223198) (lf 1826967) (lf 1826967)) (node (lf 16980549813) (lf 1044957718492545036) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 22541666230281) (lf 2089201) (lf 1004403883919212594) (lf 22541666230281)) (node (lf 88255274414894044026257412) (lf 131954482479132) (lf 8781478931584518651940) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 6641539518842936737816) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 7822257251347178405932) (lf 1876131) (lf 1876131))) (node (node (lf 7527046280383705464964) (lf 3178789) (lf 8707664918298619166728) (lf 7527046280383705464964)) (node (lf 11611234445) (lf 1008913530995081268) (lf 11611234445) (lf 11611234445)) (node (lf 8707800064226900869260) (lf 8855392002071987912728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 8265042167208377647162) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3408215) (lf 882793497424855054) (lf 1220629)) (node (lf 134702322573477) (lf 1080987066810892384) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855378520966094717072) (lf 927853678659469340) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 9372081009808703979598) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969714099905612644488) (lf 79169333723152) (lf 1062940782262845478) (lf 7969714099905612644488)) (node (lf 138550948823212) (lf 7379472327789397770256) (lf 138550948823212) (lf 138550948823212)) (node (lf 15101272265) (lf 8855355976573503766558) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 950349691261059092) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 2023609) (lf 950367283447365652) (lf 155653)) (node (lf 1269787) (lf 810737552788455440) (lf 855777398426681386) (lf 1269787)) (node (lf 8523341883) (lf 8855211853688846254096) (lf 8523341883) (lf 8523341883)) (node (lf 1777817) (lf 8855364983772758523934) (lf 1777817) (lf 1777817))) (node (node (lf 79791760533807327459983364) (lf 16980517089) (lf 1098994319501459506) (lf 79791760533807327459983364)) (node (lf 6641602578041397330052) (lf 139648916504604) (lf 8781587017975575740452) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 7822131139562495524888) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 7527172396562072010796) (lf 1990891) (lf 1990891))) (node (node (lf 17043571204107) (lf 3326245) (lf 7674728314962298044424) (lf 17043571204107)) (node (lf 1941677) (lf 1144013269854748707) (lf 1941677) (lf 1941677)) (node (lf 61028331806735) (lf 9371954879332323426328) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742795) (lf 8265060181606887161914) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944596496389) (lf 3490139) (lf 6567779558648170446862) (lf 15944596496389)) (node (lf 101716973625493) (lf 1135030259721961539) (lf 101716973625493) (lf 101716973625493)) (node (lf 696403) (lf 1144026463994478620) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 9372026969911710318676) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1597579) (lf 8389615723) (lf 114359947386960) (lf 1597579)) (node (lf 156132597514252) (lf 878288798956634136) (lf 936849888300892216) (lf 156132597514252)) (node (lf 2621502) (lf 9371783738148436525072) (lf 2621502) (lf 2621502)) (node (lf 1826971) (lf 7527046293573482151976) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3211529) (lf 950373883738456132) (lf 110512261243017)) (node (lf 31338833158153) (lf 1080953531370700830) (lf 8781505954281794551846) (lf 31338833158153)) (node (lf 128107132035209) (lf 7379472332187444281368) (lf 128107132035209) (lf 128107132035209)) (node (lf 6778560549) (lf 8265096202707324796972) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892722831) (lf 3277107) (lf 747685508469276684) (lf 13892722831)) (node (lf 1071961176328683662) (lf 1144016568389681187) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 774711497837576220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712109) (lf 9372026955618059157562) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117110136316053) (lf 3211625) (lf 882793497827508244) (lf 117110136316053)) (node (lf 11437512784544570687510) (lf 6862873421732043227152) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 134704470204565) (lf 6346436652957855711262) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177937) (lf 950357387037261832) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 10000343173) (lf 9372081034555501134010) (lf 1004407181514620964) (lf 10000343173)) (node (lf 123705863954585) (lf 1080947480969371672) (lf 1062963872007028816) (lf 123705863954585)) (node (lf 97926681115941660810297348) (lf 9298086833846011674640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 9297996775047603634216) (lf 778319) (lf 778319))) (node (node (lf 11476770955) (lf 3440913) (lf 8707493781512778776584) (lf 11476770955)) (node (lf 128104447385737) (lf 1134999473396146216) (lf 9002839868166017318962) (lf 128104447385737)) (node (lf 15772278987) (lf 7379535382582227583000) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 7600959377255090946100) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851336) (lf 3547567) (lf 9002749775282748817420) (lf 1225023080250851336)) (node (lf 92487031319405306755432466) (lf 954875284275494988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395921) (lf 1008900880973791260) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091597) (lf 8855446071655795523656) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268893331) (lf 3539313) (lf 9002812830075578630164) (lf 10268893331)) (node (lf 12416524441) (lf 1080943082922541072) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038938879508502) (lf 7822194193255813709854) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 1004396184787566604) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11208302727) (lf 14093884496544902529118) (lf 950367284923760682) (lf 11208302727)) (node (lf 1466531) (lf 109964249595932) (lf 6789203550022498926628) (lf 1466531)) (node (lf 5302198343) (lf 837753097467166744) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 9371954888128416448552) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3391773) (lf 1071944681372106760) (lf 42334217805837)) (node (lf 24741897609229) (lf 1080971124496269356) (lf 8707908139066776682552) (lf 24741897609229)) (node (lf 130305886871693) (lf 7822338305145354944536) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040680) (lf 8855392017465150701620) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14027071633) (lf 3359055) (lf 9002839847275296391180) (lf 14027071633)) (node (lf 64325255864357) (lf 1008922877850550356) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178595473) (lf 1008908577555300380) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438291535) (lf 9298239989218691383372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84122774184073) (lf 3539325) (lf 936838893184614436) (lf 84122774184073)) (node (lf 16845856939) (lf 6641584550441164013584) (lf 16845856939) (lf 16845856939)) (node (lf 1777753) (lf 8855274911780210950174) (lf 1777753) (lf 1777753)) (node (lf 9298262528114529304756) (lf 1099000914021089292) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 548883) (lf 2007225) (lf 122606553661476) (lf 548883)) (node (lf 3959660571) (lf 918841536031588368) (lf 1062942981286101034) (lf 3959660571)) (node (lf 4228341791) (lf 7379508356586416799760) (lf 4228341791) (lf 4228341791)) (node (lf 1007691) (lf 8855392005370522796062) (lf 1007691) (lf 1007691))) (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 950367285863284792) (lf 79791760605869320014209028)) (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 8781713118765142343716) (lf 8412526040113556504708)) (node (lf 99135754491495030974873608) (lf 9371657641756916432920) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1597603) (lf 9298059827641410191404) (lf 1597603) (lf 1597603))) (node (node (lf 43432789811215) (lf 3309863) (lf 9002947931467330224136) (lf 43432789811215)) (node (lf 130303739076749) (lf 900827140340645946) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 756691601501437980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 8265069188806141919290) (lf 7181262891) (lf 7181262891))) (node (node (lf 29139004465157) (lf 3408225) (lf 9002812826777043746830) (lf 29139004465157)) (node (lf 16443154581) (lf 1144037463741677664) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 1135020364117164060) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 9372081019704308629600) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 1089541) (lf 8523833403) (lf 127558315409512) (lf 1089541)) (node (lf 10551960982613777399830) (lf 878300893584719896) (lf 1098979474886524984) (lf 10551960982613777399830)) (node (lf 565315) (lf 8855337954478412857360) (lf 565315) (lf 565315)) (node (lf 2056395) (lf 8855211866882985787432) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3178765) (lf 1099000917779185732) (lf 7379454317793297612932)) (node (lf 10920724715757726105608) (lf 1144001175226703902) (lf 7010591503803715354666) (lf 10920724715757726105608)) (node (lf 8560226109437932765320) (lf 8264916047727113371672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 8855446056262632734764) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480967) (lf 3359031) (lf 855771899526365196) (lf 10671480967)) (node (lf 1384593) (lf 918844288233209928) (lf 1384593) (lf 1384593)) (node (lf 62127843434573) (lf 927833887449874460) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 8265060189303468556360) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 954862087250813074) (lf 3195245) (lf 1071944682177413140) (lf 954862087250813074)) (node (lf 466997) (lf 8264825971336519286800) (lf 466997) (lf 466997)) (node (lf 9002984002601856041108) (lf 7527028273677414498334) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145169) (lf 950373879711924232) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 11074117765) (lf 208915598884972) (lf 1062972118612672548) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1144003925751349272) (lf 1071986464424575084) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 9298113855443775946768) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 7822338313941447966760) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3358995) (lf 7674512142180183867400) (lf 11476885643)) (node (lf 8560118005452542083208) (lf 1144021519011135528) (lf 9002947954557074407474) (lf 8560118005452542083208)) (node (lf 44535388921869) (lf 8264979098121896673304) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 9371846808334429126708) (lf 16577798375) (lf 16577798375))) (node (node (lf 88520417992841) (lf 3260741) (lf 7674611223571009454092) (lf 88520417992841)) (node (lf 1089973376486105250) (lf 1080976073842098252) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 62127843385361) (lf 837768490630152220) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 9372081006510169096264) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546503) (lf 3309941) (lf 8707691946493453205524) (lf 10671546503)) (node (lf 32439015923739) (lf 6346391609265000529936) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023641) (lf 9371720695450234617886) (lf 2023641) (lf 2023641)) (node (lf 13724904574675183108148) (lf 1004403881369075724) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 1062965521945559082) (lf 13356032135)) (node (lf 55528357437477) (lf 113260637044764) (lf 8707664933691781955620) (lf 55528357437477)) (node (lf 6912794631) (lf 954846689523630104) (lf 6912794631) (lf 6912794631)) (node (lf 942183) (lf 7600869300864496861228) (lf 942183) (lf 942183))) (node (node (lf 112709673787531) (lf 3522845) (lf 6789140484234552836104) (lf 112709673787531)) (node (lf 1351139264859291660) (lf 1144021519279570988) (lf 8781587032269226901566) (lf 1351139264859291660)) (node (lf 121510062301325) (lf 9371864807339775852568) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960214593576) (lf 9298167918430513791028) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 82814444134824463330082835) (lf 3490127) (lf 9003074034455920082956) (lf 82814444134824463330082835)) (node (lf 12416622771) (lf 1080980471888609364) (lf 12416622771) (lf 12416622771)) (node (lf 123709085556881) (lf 918844280247222300) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058063) (lf 8855392031758801862734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 101715631349909) (lf 3441023) (lf 1098968479770247204) (lf 101715631349909)) (node (lf 16980074677) (lf 7822176171160722800656) (lf 16980074677) (lf 16980074677)) (node (lf 6510288969) (lf 7822320294045380313118) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 1004393985898496014) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1204357) (lf 1908953) (lf 122606956314666) (lf 1204357)) (node (lf 10671579283) (lf 1134996725959720976) (lf 882803394237464626) (lf 10671579283)) (node (lf 12819325087) (lf 8855247882485865283600) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 9298167906335885885470) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370119) (lf 3285391) (lf 1044957721445335096) (lf 110511187370119)) (node (lf 1035920284480454790) (lf 878304192522305566) (lf 6789203551122010554406) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 7527028270378879615000) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 8265060173910305767468) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3195179) (lf 8781289767206029213708) (lf 87420906365067)) (node (lf 1958059) (lf 954870335869190202) (lf 1958059) (lf 1958059)) (node (lf 131405666967755) (lf 900806791724777500) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 8265096210403906191418) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 8707800029585975410702) (lf 83418980840614172431630340)) (node (lf 3825623079) (lf 1144046255204073539) (lf 3825623079) (lf 3825623079)) (node (lf 64327135043605) (lf 1135023662652096540) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 1004380791356112904) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4630585349) (lf 16980599027) (lf 130856850292846) (lf 4630585349)) (node (lf 105014166282395) (lf 918841536568459288) (lf 1071961175657136190) (lf 105014166282395)) (node (lf 1630403) (lf 7822338300747308433424) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 7822230227550390878248) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3326221) (lf 1071986468652433516) (lf 1006739467)) (node (lf 11342766217) (lf 878304193193394216) (lf 8707691958588081111082) (lf 11342766217)) (node (lf 1663051) (lf 7379508360984463310872) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 9372026947921477763116) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 3522875) (lf 1062937482385784844) (lf 1187857)) (node (lf 16174653609) (lf 1080973874818842696) (lf 16174653609) (lf 16174653609)) (node (lf 44535523123217) (lf 1134999473395925020) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630988) (lf 7822347338732888768584) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 3162479) (lf 6789140490831622602772) (lf 1237015)) (node (lf 466969) (lf 711647907975233552) (lf 466969) (lf 466969)) (node (lf 974937) (lf 8855193846986918133790) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 1071972718918615048) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221798021) (lf 16980599021) (lf 950352991003951142) (lf 13221798021)) (node (lf 123156108083344) (lf 107212987154460) (lf 6789149506826970382372) (lf 123156108083344)) (node (lf 117111747289221) (lf 9371954874934276915216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 9298086847040151207976) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559947) (lf 3293461) (lf 747685508200841224) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 900827139401121836) (lf 8707718987882426777656) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 7527172385566955733016) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 8855355988668131672116) (lf 16577781927) (lf 16577781927))) (node (node (lf 88520417976457) (lf 3424585) (lf 8707664920497642422284) (lf 88520417976457)) (node (lf 1482805) (lf 954876381639639118) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 954862082686615580) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298226494919463764140) (lf 9371873843126332932172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759285257) (lf 3187075) (lf 9002947938064399990804) (lf 31337759285257)) (node (lf 12819325107) (lf 7526983229984559317008) (lf 12819325107) (lf 12819325107)) (node (lf 1728663) (lf 7822230222052832739358) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 1004410478438940684) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 22541129293831) (lf 2089213) (lf 1098994318964588586) (lf 22541129293831)) (node (lf 88255274414894044227608610) (lf 123156241842204) (lf 7231952429390097743908) (lf 88255274414894044227608610)) (node (lf 15503843527) (lf 1143997876691763224) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 9371756731943835041836) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3473695) (lf 6789167505832317108232) (lf 112711552835717)) (node (lf 11611234445) (lf 954862087988478004) (lf 11611234445) (lf 11611234445)) (node (lf 130306960629901) (lf 9298086838244058185752) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241449) (lf 9372080995515052818484) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013723795) (lf 3490133) (lf 765699907113009166) (lf 12013723795)) (node (lf 12148170917) (lf 1144030864524427348) (lf 12148170917) (lf 12148170917)) (node (lf 132505178546321) (lf 1080973869248479260) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 9298167932724164952142) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715631349897) (lf 138551552344099) (lf 882796797167697958) (lf 101715631349897)) (node (lf 138550948823212) (lf 9371702673355143708688) (lf 138550948823212) (lf 138550948823212)) (node (lf 14564368585) (lf 9371846796239801221150) (lf 14564368585) (lf 14564368585)) (node (lf 2089207) (lf 1004407180038225934) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1204359) (lf 1108019664322756792) (lf 122607895838776) (lf 1204359)) (node (lf 12550627467) (lf 1143993478645571600) (lf 1071954578587369522) (lf 12550627467)) (node (lf 139650796044446) (lf 7822257235954015617040) (lf 139650796044446) (lf 139650796044446)) (node (lf 1810587) (lf 9372080983420424912926) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3350935) (lf 1099000916973879352) (lf 110511187370117)) (node (lf 57727112241189) (lf 954852741804097566) (lf 8560118003799113007142) (lf 57727112241189)) (node (lf 128107668906181) (lf 9297915701458217795608) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 7822347323339725979692) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731956871) (lf 3326251) (lf 6789068428839538032652) (lf 9731956871)) (node (lf 1564815) (lf 1080971125435793466) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125297862) (lf 1008893184392282140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 8855446063959214129210) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 3228003) (lf 765699907515662356) (lf 117108257235091)) (node (lf 4228325399) (lf 684626310076760080) (lf 4228325399) (lf 4228325399)) (node (lf 134704738771141) (lf 1144037459110920220) (lf 134704738771141) (lf 134704738771141)) (node (lf 1974511) (lf 122606285029384) (lf 1974511) (lf 1974511)))) (node (node (node (lf 2483200005) (lf 17114816747) (lf 950357388916310052) (lf 2483200005)) (node (lf 8191210140627843104910) (lf 1008889885857701912) (lf 1062957274937262148) (lf 8191210140627843104910)) (node (lf 55530505183301) (lf 9371864802941729341456) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980353237) (lf 9371756729744811786280) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885804043) (lf 3293455) (lf 6051162634893771505672) (lf 2885804043)) (node (lf 12416524453) (lf 1008898681950724136) (lf 7010591508201761865778) (lf 12416524453)) (node (lf 99740291179273090748661770) (lf 8264952076524132401176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 8855274923874838855732) (lf 1892455) (lf 1892455))) (node (node (lf 44531361882121) (lf 3440961) (lf 6567779557548658819084) (lf 44531361882121)) (node (lf 1466419) (lf 1144024264971190339) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 900814488306286620) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 8265096218100487585864) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 204823) (lf 3408241) (lf 6789167512429386874900) (lf 204823)) (node (lf 3825541145) (lf 918813493921284112) (lf 3825541145) (lf 3825541145)) (node (lf 778263) (lf 6862963501421172195358) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 116009215295500) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 16980549869) (lf 950360687853895722) (lf 2617319431)) (node (lf 417827) (lf 98966985670684) (lf 6789167521225479897124) (lf 417827)) (node (lf 8412634141899923931268) (lf 711652306021744664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 9298113868637915480104) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957921293) (lf 3424537) (lf 882793497022201864) (lf 24740957921293)) (node (lf 12550758539) (lf 954870334929666092) (lf 8707746009480191049784) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 8855337958876459368472) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454243881) (lf 8265069185507607035956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14026940557) (lf 3375437) (lf 7674674273965792755724) (lf 14026940557)) (node (lf 29140480991253) (lf 1144027568137027662) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 1144013269854748700) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574823) (lf 9371900864724097204300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84628054252196339615170568) (lf 3416479) (lf 801730904363253796) (lf 84628054252196339615170568)) (node (lf 12550824107) (lf 8855148803294062952464) (lf 12550824107) (lf 12550824107)) (node (lf 2023623) (lf 9371756724247253647390) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 1062965519932293132) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 40133852274697) (lf 2089185) (lf 950367285460631602) (lf 40133852274697)) (node (lf 99517413531813) (lf 138546786885660) (lf 9002839860469435924516) (lf 99517413531813)) (node (lf 57729259987013) (lf 6862900447727854010392) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 8264979109117012951084) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401546) (lf 3195173) (lf 9002812823478508863496) (lf 918828891648401546)) (node (lf 1417381) (lf 1135006070465789987) (lf 1417381) (lf 1417381)) (node (lf 8707854109071898132620) (lf 9298113859841822457880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638012073) (lf 8855337977568157040698) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944596496403) (lf 3424599) (lf 936836692953399310) (lf 15944596496403)) (node (lf 134702322573461) (lf 1080987063388209219) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855446076609906966672) (lf 954875276826345500) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 8855446078252865290324) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 107212047613968) (lf 1071947981517602854) (lf 7969822190145161576596)) (node (lf 16912908460) (lf 7527046280379342618640) (lf 16912908460) (lf 16912908460)) (node (lf 1843417) (lf 9298077834343338311710) (lf 1843417) (lf 1843417)) (node (lf 2023669) (lf 950350790772703252) (lf 2023669) (lf 2023669)))))) (node (node (node (node (node (lf 548869) (lf 16577798329) (lf 1062965520469164052) (lf 548869)) (node (lf 2080612379) (lf 878300893047848976) (lf 882798996190953514) (lf 2080612379)) (node (lf 516127) (lf 9297933711458680799248) (lf 516127) (lf 516127)) (node (lf 1007711) (lf 9298086841542593069086) (lf 1007711) (lf 1007711))) (node (node (lf 79791760605864921497911300) (lf 1974497) (lf 1099000916571226162) (lf 79791760605864921497911300)) (node (lf 8412526040113757855906) (lf 139651063988252) (lf 9002947946860493013028) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 8264852997332330070040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 7600959372857044434988) (lf 1925315) (lf 1925315))) (node (node (lf 43431850270731) (lf 3162407) (lf 8560226073697495678984) (lf 43431850270731)) (node (lf 15906218125) (lf 1144013272338382900) (lf 15906218125) (lf 15906218125)) (node (lf 61028197523471) (lf 9298239960631389061144) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 9298077849736501100602) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3539291) (lf 6789140487533087719438) (lf 29139004497941)) (node (lf 134702591025301) (lf 1135030264486920288) (lf 134702591025301) (lf 134702591025301)) (node (lf 679955) (lf 954876376337989660) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 9372081013107238862932) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1335443) (lf 8389615675) (lf 116012436684880) (lf 1335443)) (node (lf 156132597465100) (lf 878296495538143256) (lf 1044936279357980728) (lf 156132597465100)) (node (lf 21475344440) (lf 7527172381168909221904) (lf 21475344440) (lf 21475344440)) (node (lf 1728715) (lf 7600833269868454576168) (lf 1728715) (lf 1728715))) (node (node (lf 6198790635083801870468) (lf 3227913) (lf 1062965523690389572) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 1080971123556745246) (lf 6789203553321033809962) (lf 57728185999397)) (node (lf 128107668906121) (lf 7527046284777389129752) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906709733) (lf 8855392013067104190508) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480971) (lf 3375413) (lf 765699906978791436) (lf 10671480971)) (node (lf 1417385) (lf 1144016570873266234) (lf 1417385) (lf 1417385)) (node (lf 1712209) (lf 810740295393411100) (lf 1712209) (lf 1712209)) (node (lf 68726792478765) (lf 9372080998813587701818) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283269) (lf 3309929) (lf 936836693356052500) (lf 117110136283269)) (node (lf 11437512781245633052694) (lf 7526956208386795044880) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 9003002018649834406084) (lf 6641584558137745408030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974509) (lf 950360685572194312) (lf 1974509) (lf 1974509)))) (node (node (node (lf 11074084997) (lf 2072701) (lf 950373881590972452) (lf 11074084997)) (node (lf 123705863954577) (lf 1080971123154092056) (lf 1098992669026058320) (lf 123705863954577)) (node (lf 97926681115943859833552900) (lf 9371873810140984098832) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 9371783751342576058408) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3457297) (lf 720654014831771656) (lf 13624254603)) (node (lf 12416524425) (lf 1135014319756378152) (lf 7674701316454277955634) (lf 12416524425)) (node (lf 13893197963) (lf 7527109335172172431384) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 7822320306140008218676) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250834952) (lf 3178821) (lf 6789149493632830849036) (lf 1225023080250834952)) (node (lf 102816485367955) (lf 1008918473160097827) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843418129) (lf 1080958476085461020) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 9298167929425630068808) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671562903) (lf 3178869) (lf 7010591491709087449108) (lf 10671562903)) (node (lf 101716906541208) (lf 1134986279256293392) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777875) (lf 8264916051025648255006) (lf 1777875) (lf 1777875)) (node (lf 68727329300533) (lf 950357387305697292) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13355786375) (lf 14093884496544902398014) (lf 950373881993625642) (lf 13355786375)) (node (lf 1351717) (lf 112155286593564) (lf 7231925407792333471780) (lf 1351717)) (node (lf 6912811079) (lf 900803493189877784) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 9298239969427482083368) (lf 942181) (lf 942181))) (node (node (lf 81000833945388945089052676) (lf 3440925) (lf 1098966279136378888) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 1135001675037114412) (lf 9003056044246666379320) (lf 59926403964965)) (node (lf 121510062301381) (lf 8265060162915189489688) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 9298113875234985246772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674566190327676371080) (lf 3408207) (lf 7674701295563557027852) (lf 7674566190327676371080)) (node (lf 64325255864341) (lf 1080980466318344227) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 1080966172666970140) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503521126143666995278) (lf 9372026965513663807564) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094462613) (lf 3359103) (lf 1044925284241702948) (lf 101715094462613)) (node (lf 105015911276715) (lf 6862945479326081286160) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 9297996769550045495326) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 87970460360718) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580633) (lf 116009618112550) (lf 77978150488493595035746308)) (node (lf 2080595987) (lf 1008895936393117712) (lf 1071950180540858410) (lf 2080595987)) (node (lf 8523341883) (lf 7600869285471334072336) (lf 8523341883) (lf 8523341883)) (node (lf 614427) (lf 9298113863140357341214) (lf 614427) (lf 614427))) (node (node (lf 84122371432583) (lf 3195139) (lf 1004417078461595704) (lf 84122371432583)) (node (lf 1368103) (lf 810734797835231262) (lf 9003074047650059616292) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 6346436649659320827928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 9371846803936382615596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794823) (lf 3326247) (lf 9003074032256896827400) (lf 43432789794823)) (node (lf 1400999) (lf 918841538850160698) (lf 1400999) (lf 1400999)) (node (lf 100949364644900102929432590) (lf 774706000279355420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 8855364999165921312826) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3440993) (lf 7010591488410552565774) (lf 46731190509573)) (node (lf 134702322458773) (lf 1135039060579942512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 1144027563506122780) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171728) (lf 9372081028500401651824) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 872488965) (lf 8255332411) (lf 129756533358700) (lf 872488965)) (node (lf 10551960982613777399822) (lf 837759151089598488) (lf 882809991307231294) (lf 10551960982613777399822)) (node (lf 581699) (lf 9298059812248247402512) (lf 581699) (lf 581699)) (node (lf 1663131) (lf 9297933724652820332584) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3195149) (lf 1062965524495695952) (lf 7379454317793767399558)) (node (lf 11342766245) (lf 1144001175226966046) (lf 7231952432688632627242) (lf 11342766245)) (node (lf 8560262138234951729288) (lf 8855211858086892765208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443613413) (lf 9298167914032467279916) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706439) (lf 3359035) (lf 882793497290637324) (lf 13892706439)) (node (lf 1974441) (lf 927851487487967304) (lf 1974441) (lf 1974441)) (node (lf 44535523155985) (lf 954855485616750620) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930605) (lf 8855355999663247949896) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230218758660702340) (lf 3244397) (lf 1098966279941685268) (lf 7822230218758660702340)) (node (lf 3825639465) (lf 8855121781696298680336) (lf 3825639465) (lf 3825639465)) (node (lf 9003002017000365523092) (lf 7600815249972386922526) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974481) (lf 1004417075240370184) (lf 1974481) (lf 1974481)))) (node (node (node (lf 13221601413) (lf 208915598835820) (lf 1071972720797663268) (lf 13221601413)) (node (lf 123156108132504) (lf 1143997876692082712) (lf 1099008062188847212) (lf 123156108132504)) (node (lf 125908377215173) (lf 9371900831738748370960) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089183) (lf 8265060171711282511912) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3195157) (lf 8559955857719852957704) (lf 13624500363)) (node (lf 10994520700901422022666) (lf 837764099630121004) (lf 9003074055346641010738) (lf 10994520700901422022666)) (node (lf 59928551710733) (lf 8855274908481676066840) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257863) (lf 7600977391653600460852) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956873) (lf 3293509) (lf 8560054939110678544396) (lf 9731956873)) (node (lf 1089970077883973778) (lf 1135019269370642508) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192721) (lf 900818886352863260) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 7822347340931912024140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 711652314142883974) (lf 3342709) (lf 8781478922788425629716) (lf 711652314142883974)) (node (lf 11585104751532957909018) (lf 6641539514444890226704) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777815) (lf 7379508364282998194206) (lf 1777815) (lf 1777815)) (node (lf 112434676543674628493180980) (lf 950363984375562252) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 7305658333200028598407) (lf 17114816759) (lf 1062972119015325738) (lf 7305658333200028598407)) (node (lf 55528894308389) (lf 113262784528412) (lf 8781451909986754379812) (lf 55528894308389)) (node (lf 13893181639) (lf 1008889885857382424) (lf 13893181639) (lf 13893181639)) (node (lf 942147) (lf 7822230229749414133804) (lf 942147) (lf 942147))) (node (node (lf 112711552835723) (lf 3359007) (lf 7674584199774221926408) (lf 112711552835723)) (node (lf 1351139264859242508) (lf 878304193998700596) (lf 9002947961154144174142) (lf 1351139264859242508)) (node (lf 130306960629957) (lf 7822347312344609701912) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257865) (lf 9371954894725486215220) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3244369) (lf 720657313769357326) (lf 10134659219)) (node (lf 101716973740197) (lf 1135023665269669972) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 927851479636181020) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 9298113889528636407886) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094446217) (lf 3473791) (lf 765703206855852070) (lf 101715094446217)) (node (lf 16980074669) (lf 8264898028930557345808) (lf 16980074669) (lf 16980074669)) (node (lf 6510288921) (lf 8265042151815214858270) (lf 6510288921) (lf 6510288921)) (node (lf 1040503) (lf 950352989393338382) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1335429) (lf 1908921) (lf 116010423418930) (lf 1335429)) (node (lf 10671579275) (lf 1135014318145765392) (lf 936846589766008882) (lf 10671579275)) (node (lf 17114325179) (lf 9297969740255699828752) (lf 17114325179) (lf 17114325179)) (node (lf 1810643) (lf 9371954882630858309662) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432581) (lf 3293443) (lf 1062965522885083192) (lf 84122371432581)) (node (lf 1384489) (lf 900827138461597726) (lf 9002812839971183280166) (lf 1384489)) (node (lf 128106595147913) (lf 7822176175558769311768) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 8855355984270085161004) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731956875) (lf 3244331) (lf 720657313635139596) (lf 9731956875)) (node (lf 1564839) (lf 1008908582051905594) (lf 1564839) (lf 1564839)) (node (lf 131405666967695) (lf 918821190502694940) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 8855392020763685584954) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3539297) (lf 8781587005880947834894) (lf 83418980840616371454885892)) (node (lf 3825623063) (lf 1144046259834699888) (lf 3825623063) (lf 3825623063)) (node (lf 12544308436063486623812) (lf 1144030862041055260) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16175194345) (lf 87970057707528) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 1409392645) (lf 16980599019) (lf 134155385176180) (lf 1409392645)) (node (lf 88521357582479) (lf 927848735823216664) (lf 1098982773421408318) (lf 88521357582479)) (node (lf 1663171) (lf 8265060158517142978576) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 8264952085320225423400) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3162383) (lf 1099008065611399276) (lf 2885787659)) (node (lf 15637749927) (lf 918841537642201128) (lf 9002839863767970807850) (lf 15637749927)) (node (lf 5302231115) (lf 7527082313574408159256) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 9372080991117006307372) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3350935) (lf 1071944681640542220) (lf 9346855575561)) (node (lf 16174653585) (lf 1135017070347386952) (lf 16174653585) (lf 16174653585)) (node (lf 62128917192783) (lf 1144006672784883740) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 8265069196502723313736) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677910035) (lf 3285391) (lf 7674584206371291693076) (lf 1677910035)) (node (lf 3825541145) (lf 774698303697944592) (lf 3825541145) (lf 3825541145)) (node (lf 729111) (lf 9297915704756752678942) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 1004380791624548364) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7231862348606289805445) (lf 2072821) (lf 1004396186532397094) (lf 7231862348606289805445)) (node (lf 303139) (lf 107213658325020) (lf 8707610890496253411364) (lf 303139)) (node (lf 125907840311429) (lf 9298239956233342550032) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457315920) (lf 9371873823335123632168) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42332338626571) (lf 3326229) (lf 765699906710355976) (lf 42332338626571)) (node (lf 10994736881380117200906) (lf 918841537910636588) (lf 8781505964177399201848) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 7600959361861928157208) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 9298077846437966217268) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940489) (lf 3539273) (lf 9002812825677532119052) (lf 9731940489)) (node (lf 31339638579237) (lf 954876383787122766) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 1008905279020367900) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007367613317292) (lf 8265096220299510841420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10330428896601853558792) (lf 3219847) (lf 9003074038853966594068) (lf 10330428896601853558792)) (node (lf 12819325099) (lf 7600770206279531741200) (lf 12819325099) (lf 12819325099)) (node (lf 1827015) (lf 8264952079822667284510) (lf 1827015) (lf 1827015)) (node (lf 16443662517) (lf 950373879980359692) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 22541666164743) (lf 17114833137) (lf 1099000916034355242) (lf 22541666164743)) (node (lf 88255274378863047984037892) (lf 123158389325852) (lf 7674674287159932289060) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 6198817661073102192664) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 7379535393577343860780) (lf 1990885) (lf 1990885))) (node (node (lf 774698310208405636) (lf 3490079) (lf 7674611221371986198536) (lf 774698310208405636)) (node (lf 11611234469) (lf 954870335466537012) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 9371873814539030609944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145161) (lf 7600959380553625829434) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013756563) (lf 3539285) (lf 801728704132038670) (lf 12013756563)) (node (lf 12148170901) (lf 1144030862041055299) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609906966728) (lf 1135017065582231580) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718443) (lf 9371954909019137376334) (lf 17114718443) (lf 17114718443))) (node (node (lf 119309428007049) (lf 878285499884830736) (lf 936839992696242214) (lf 119309428007049)) (node (lf 16912957620) (lf 6641602564839673528336) (lf 16912957620) (lf 16912957620)) (node (lf 1777877) (lf 7822338308443889827870) (lf 1777877) (lf 1777877)) (node (lf 2023655) (lf 116009215361044) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1335431) (lf 2056315) (lf 122608298491966) (lf 1335431)) (node (lf 837756402512576650) (lf 1144021517400522768) (lf 1098976176351641650) (lf 837756402512576650)) (node (lf 21475344440) (lf 8264979093723850162192) (lf 21475344440) (lf 21475344440)) (node (lf 1827027) (lf 6641602578033813061672) (lf 1827027) (lf 1827027))) (node (node (lf 92919001391241) (lf 3514795) (lf 936853181668393022) (lf 92919001391241)) (node (lf 31338833174537) (lf 954870333990141982) (lf 8707691956389057855526) (lf 31338833174537)) (node (lf 119310502109321) (lf 9371702677753190219800) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 8265069181109560524844) (lf 7315693605) (lf 7315693605))) (node (node (lf 113809185431687) (lf 3457325) (lf 8707529812508821061644) (lf 113809185431687)) (node (lf 1958079) (lf 1135009369000722467) (lf 1958079) (lf 1958079)) (node (lf 8191291231262545068174) (lf 1080950779503951900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 9298167921729048674362) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 3309923) (lf 801728704534691860) (lf 117110136283283)) (node (lf 7986470969) (lf 5829855753602429288464) (lf 7986470969) (lf 7986470969)) (node (lf 119311307415701) (lf 1135039055815114780) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194321) (lf 1004392885984198664) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 4630683653) (lf 17114816699) (lf 1004400584444756004) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 1008913529116033048) (lf 1071964474192019524) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 7822347307946563190800) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353229) (lf 7822257249148155150376) (lf 16980353229) (lf 16980353229))) (node (node (lf 5033287691) (lf 3326223) (lf 6272523563778688778248) (lf 5033287691)) (node (lf 11342749833) (lf 1080971124227833896) (lf 7231952437086679138354) (lf 11342749833)) (node (lf 13893214411) (lf 8855247886883911794712) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 9297996781644673400884) (lf 7449944167) (lf 7449944167))) (node (node (lf 1224988445433233416) (lf 3473729) (lf 6789140486433576091660) (lf 1224988445433233416)) (node (lf 3959857203) (lf 1144024269602144328) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 918828887084204060) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639725) (lf 8855392028460266979400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080563219) (lf 3457393) (lf 6789203541226405904404) (lf 2080563219)) (node (lf 101716973658265) (lf 927820693310242832) (lf 101716973658265) (lf 101716973658265)) (node (lf 974919) (lf 7379472335485979164702) (lf 974919) (lf 974919)) (node (lf 68727329415253) (lf 122606285062156) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617368583) (lf 16980549853) (lf 1004403883382341674) (lf 2617368583)) (node (lf 1351843) (lf 107214463729692) (lf 7674611236765148987428) (lf 1351843)) (node (lf 8412670170696942895236) (lf 756688302966538264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101206689) (lf 9371900844932887904296) (lf 15101206689) (lf 15101206689))) (node (node (lf 42333143965709) (lf 3490073) (lf 936836692550746120) (lf 42333143965709)) (node (lf 15772115115) (lf 1008900885470511148) (lf 9002893914660080746552) (lf 15772115115)) (node (lf 114912724082829) (lf 9298059816646293913624) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454227529) (lf 9298086853637220974644) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715081) (lf 3391821) (lf 8560117989505461846028) (lf 10805715081)) (node (lf 64324987412517) (lf 1008922871206674467) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595529) (lf 900822184887795740) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897103) (lf 8855446073854818779212) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330573028832560988168) (lf 3441021) (lf 828752502127525924) (lf 10330573028832560988168)) (node (lf 12550824091) (lf 9297870661063897497616) (lf 12550824091) (lf 12550824091)) (node (lf 1630359) (lf 7527109338470707314718) (lf 1630359) (lf 1630359)) (node (lf 16443547829) (lf 1062972117002059788) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 40134926016521) (lf 17114734817) (lf 1044951123972915250) (lf 40134926016521)) (node (lf 99517413499013) (lf 138549404860444) (lf 7674701308757696561188) (lf 99517413499013)) (node (lf 57729796874309) (lf 7379409281792660979736) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 8855274919476792344620) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 3227941) (lf 7674674271766769500168) (lf 918828891447050372)) (node (lf 11611185293) (lf 1135006073083625524) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 9371900836136794882072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 9298059835337991585850) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 29139004465171) (lf 3490135) (lf 1044923084010487822) (lf 29139004465171)) (node (lf 12416622757) (lf 1080987068958376032) (lf 12416622757) (lf 12416622757)) (node (lf 8855446076609906933904) (lf 1008918473160097820) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 9298167936022699835476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7969822186296669536392) (lf 734173610343907344) (lf 1098969579281874982) (lf 7969822186296669536392)) (node (lf 1564735) (lf 7600833256674315042832) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 9371864810638310735902) (lf 15101272217) (lf 15101272217)) (node (lf 16577896681) (lf 950352989795991572) (lf 16577896681) (lf 16577896681)))))) (node (node (node (node (node (lf 90119) (lf 2007273) (lf 1062972117538930708) (lf 90119)) (node (lf 1946378259) (lf 837759150552727568) (lf 936842191719497770) (lf 1946378259)) (node (lf 1040447) (lf 9371720687753653223440) (lf 1040447) (lf 1040447)) (node (lf 680011) (lf 9371873817837565493278) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 139654890127584) (lf 950363987328352312) (lf 79791760605869319544422404)) (node (lf 8412490009117514285188) (lf 878294296917508126) (lf 8707908128071660404772) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 8855148807692109463576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 7822320301741961707564) (lf 1925283) (lf 1925283))) (node (node (lf 17043571204103) (lf 3211559) (lf 8707800026287440527368) (lf 17043571204103)) (node (lf 11611185293) (lf 1144013269854871604) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 9372026936926361485336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960523) (lf 9371864826031473524794) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190542357) (lf 3318163) (lf 9002749776382260445198) (lf 46731190542357)) (node (lf 12148056213) (lf 1144037461594194016) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 1008919572671741980) (lf 1745107) (lf 1745107)) (node (lf 62129722695761) (lf 9298240000213807661152) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597587) (lf 8523833459) (lf 122609506451536) (lf 1597587)) (node (lf 1302559) (lf 810731499300347928) (lf 1062950677867495480) (lf 1302559)) (node (lf 2621496) (lf 7822320286348798918672) (lf 2621496) (lf 2621496)) (node (lf 2056403) (lf 7822194198753371848744) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3293449) (lf 1062972120760156228) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 1134996726899245086) (lf 8707664936990316838954) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 7600833261072361553944) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 9298113870836938735660) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955787) (lf 3424565) (lf 801728703997820940) (lf 113810124955787)) (node (lf 1417361) (lf 1144016568389754938) (lf 1417361) (lf 1417361)) (node (lf 44535523156041) (lf 837761893560287260) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930661) (lf 7600977402648716738632) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 810731505810817156) (lf 3342697) (lf 1044923084413141012) (lf 810731505810817156)) (node (lf 11437512784544570589206) (lf 7600743184681767469072) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8117540287063797563540) (lf 6862945487022662680606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177937) (lf 1004403881100640264) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 13221568645) (lf 68727732084845) (lf 1004417077119418404) (lf 13221568645)) (node (lf 123705863905425) (lf 1135014318682636312) (lf 1062977066146562152) (lf 123705863905425)) (node (lf 117111747322053) (lf 8265096187314162008080) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 7822320299542938452008) (lf 778271) (lf 778271))) (node (node (lf 10403045515) (lf 3490065) (lf 7674485120582419595272) (lf 10403045515)) (node (lf 15637881001) (lf 1144006672784883747) (lf 8707746006181656166450) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 7600896311467144855576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 8265042163909842763828) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 3195205) (lf 6567806579146423091212) (lf 79724190736521)) (node (lf 133603213615283) (lf 1008918473160097859) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192777) (lf 1135001672419213340) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 9371954905720602493000) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893319) (lf 3195253) (lf 7231952420594004721684) (lf 10268893319)) (node (lf 1531963) (lf 1143993478645252112) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 8855211861385427648542) (lf 1827033) (lf 1827033)) (node (lf 68727329169461) (lf 1004400582834143244) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355835527) (lf 14093884496544365527102) (lf 1004417077522071594) (lf 13355835527)) (node (lf 29140078370853) (lf 112155286855708) (lf 7674647265562168016932) (lf 29140078370853)) (node (lf 6912860231) (lf 918817891967795224) (lf 6912860231) (lf 6912860231)) (node (lf 827459) (lf 9372026945722454507560) (lf 827459) (lf 827459))) (node (node (lf 81000834017446539126980612) (lf 3473693) (lf 6272631650169745866760) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1135014320024813612) (lf 9003074058645175894072) (lf 59926403964941)) (node (lf 130306155323589) (lf 8855355973274968883224) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 9371900851529957670964) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 3440975) (lf 8707800028486463782924) (lf 1204243)) (node (lf 64324987297813) (lf 1080980469741125716) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1135009369000722460) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 9372081008709192351820) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715094462601) (lf 3383707) (lf 1062939682751217700) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 7527028265980833103888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 9371783745845017919518) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 122606285078542) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1106053) (lf 16443580601) (lf 122606687879206) (lf 1106053)) (node (lf 2080595979) (lf 1008913528579162128) (lf 1098971778305130538) (lf 2080595979)) (node (lf 69823216705567) (lf 7822230214356251344912) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 9371900839435329765406) (lf 1007643) (lf 1007643))) (node (node (lf 110510650499207) (lf 3227907) (lf 1044951124375568440) (lf 110510650499207)) (node (lf 6912548903) (lf 810737553727979550) (lf 9003083054849314373668) (lf 6912548903)) (node (lf 99135754527527676485861384) (lf 6641584554839210524696) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 7600977387255553949740) (lf 1876069) (lf 1876069))) (node (node (lf 9961376916589078724614) (lf 3424553) (lf 6789041407241773760524) (lf 9961376916589078724614)) (node (lf 1564843) (lf 927848738104918074) (lf 1564843) (lf 1564843)) (node (lf 100949364644899552838074382) (lf 810734797835190300) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 9298086856935755857978) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3473761) (lf 7674674275065304383502) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1144046255204073507) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 1008922871206674460) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 116009886015530) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 1409359877) (lf 8255266875) (lf 129757338665068) (lf 1409359877)) (node (lf 10551960982613777367054) (lf 878304192119652376) (lf 936853186835775550) (lf 10551960982613777367054)) (node (lf 614467) (lf 9371846788543219826704) (lf 614467) (lf 614467)) (node (lf 2056347) (lf 9371720700947792756776) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793767399556) (lf 3244301) (lf 1062972121565462608) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 1144021518340046878) (lf 7674674290458467172394) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 9297933715856727310360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676933) (lf 9371954890327439704108) (lf 15906676933) (lf 15906676933))) (node (node (lf 13892837519) (lf 3391803) (lf 936836692819181580) (lf 13892837519)) (node (lf 1974417) (lf 954873085252239432) (lf 1974417) (lf 1974417)) (node (lf 53331750412361) (lf 1008898681950502940) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722466349) (lf 9298077857433082495048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954862087049461892) (lf 3309933) (lf 6272631656766815633428) (lf 954862087049461892)) (node (lf 3825639449) (lf 9297843639466133225488) (lf 3825639449) (lf 3825639449)) (node (lf 729171) (lf 7822176178857304195102) (lf 729171) (lf 729171)) (node (lf 1990771) (lf 1044957718224109576) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11074183301) (lf 2072827) (lf 1098994318561935396) (lf 11074183301)) (node (lf 123156108132496) (lf 1144021517937393688) (lf 6272640672762163413028) (lf 123156108132496)) (node (lf 117111478853765) (lf 8855446040869469945872) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 9298077839840896450600) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3227925) (lf 8707529810309797806088) (lf 7453250302387237781643)) (node (lf 10994736881380184383522) (lf 878304193461829676) (lf 9003083062545895768114) (lf 10994736881380184383522)) (node (lf 59928820162629) (lf 9297996766251510611992) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 7822338320538517733428) (lf 15638257831) (lf 15638257831))) (node (node (lf 10805715087) (lf 3342661) (lf 9002776796880513089548) (lf 10805715087)) (node (lf 8929061900174174208146) (lf 1144026466477916236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 101553901350691461298487368) (lf 918833285130780700) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368016167084) (lf 8265069198701746569292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3252619) (lf 9002839851673342902292) (lf 1253401)) (node (lf 11585104751532957843482) (lf 6862900443329807499280) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728711) (lf 7527082316872943042590) (lf 1728711) (lf 1728711)) (node (lf 13724936101521842143284) (lf 1004407179904008204) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1122313) (lf 17114718399) (lf 1071972721200316458) (lf 1122313)) (node (lf 55528088969221) (lf 116559171977244) (lf 9002812838871671652388) (lf 55528088969221)) (node (lf 15503794375) (lf 1080947480969052184) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 8264952087519248678956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112709673787525) (lf 3408159) (lf 8707601867903835865096) (lf 112709673787525)) (node (lf 11611234469) (lf 918833290969448500) (lf 9003074065242245660740) (lf 11611234469)) (node (lf 121509793800333) (lf 8265069170114444247064) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 9298239976024551850036) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403094675) (lf 3391829) (lf 738678309348737038) (lf 10403094675)) (node (lf 101716973740181) (lf 1135023667417153620) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 954873077803057180) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 9371900865823608832078) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307280490633) (lf 3506559) (lf 801732003874881574) (lf 119307280490633)) (node (lf 16980025517) (lf 8855193839290336739344) (lf 16980025517) (lf 16980025517)) (node (lf 5973286937) (lf 8855337962174994251806) (lf 5973286937) (lf 5973286937)) (node (lf 974951) (lf 1004396184921784334) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1597573) (lf 1777849) (lf 122607493185586) (lf 1597573)) (node (lf 12550660251) (lf 1143993478645309456) (lf 1044932980823097394) (lf 12550660251)) (node (lf 140200551866527) (lf 9371756716550672252944) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 9298239963929923944478) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3318163) (lf 1062972119954849848) (lf 110510650499205)) (node (lf 31338833174565) (lf 918841536971112478) (lf 7010591501604692099110) (lf 31338833174565)) (node (lf 128107132035269) (lf 8264898033328603856920) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 9298077842039919706156) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431691) (lf 3260715) (lf 6051198665889813790732) (lf 113809185431691)) (node (lf 1368207) (lf 1008913531397734458) (lf 1368207) (lf 1368207)) (node (lf 131405532717255) (lf 927828389891653660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 9298113878533520130106) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237060) (lf 3162467) (lf 738678309751390228) (lf 83418980840616371656237060)) (node (lf 7986421811) (lf 1144052854756982908) (lf 7986421811) (lf 7986421811)) (node (lf 12544182333624451366932) (lf 1080987063388209180) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194345) (lf 116009215262728) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 2483134469) (lf 16980598971) (lf 950352990869733412) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 954870333587488792) (lf 936856485370658884) (lf 8191075032088930599054)) (node (lf 1613893) (lf 8855355968876922372112) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 8855247895680004816936) (lf 16980386013) (lf 16980386013))) (node (node (lf 5033271307) (lf 3211535) (lf 1099008066416705644) (lf 5033271307)) (node (lf 101716168335497) (lf 954870334661230632) (lf 8707800044979138199594) (lf 101716168335497)) (node (lf 7181295691) (lf 7600869289869380583448) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 7822257255745224917044) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898509) (lf 3375425) (lf 1098966279404814348) (lf 44531361898509)) (node (lf 16174620817) (lf 1144024264971190307) (lf 16174620817) (lf 16174620817)) (node (lf 53331750412305) (lf 810742494416699420) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824868412175078228012) (lf 8855365006862502707272) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080579607) (lf 3342703) (lf 8707601874500905631764) (lf 2080579607)) (node (lf 3825639465) (lf 810727101253779472) (lf 3825639465) (lf 3825639465)) (node (lf 680007) (lf 9371702681051725103134) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 950340894631034892) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1105927) (lf 2072813) (lf 1004407181648838694) (lf 1105927)) (node (lf 319523) (lf 94568939094044) (lf 9002758795676143108132) (lf 319523)) (node (lf 8412670172896167502018) (lf 9372026932528314974224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 193520556818520) (lf 8265096200508301541416) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 42333143932939) (lf 3375385) (lf 801728703729385480) (lf 42333143932939)) (node (lf 12550774955) (lf 927848737165393964) (lf 9002866893062316474424) (lf 12550774955)) (node (lf 12249124497688531386436) (lf 7822320290746845429784) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076870068535266164902) (lf 9371864822732938641460) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 3244363) (lf 7010591487311040937996) (lf 10805715085)) (node (lf 31339638579221) (lf 1008919579315667022) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 1080962874132037660) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 8855392030659290234956) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 3375485) (lf 747687708834709540) (lf 10330573011789929414664)) (node (lf 12819325083) (lf 7822131135164449013776) (lf 12819325083) (lf 12819325083)) (node (lf 2023647) (lf 8855247890182446678046) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 1004417075508805644) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13745036271621) (lf 17114833121) (lf 950360688390766642) (lf 13745036271621)) (node (lf 88255274414891845003001860) (lf 131952334995484) (lf 8707691955289546227748) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 6346391613663047041048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 7527109346167288709164) (lf 1876163) (lf 1876163))) (node (node (lf 918813498284261508) (lf 3522847) (lf 7674647250169005228040) (lf 918813498284261508)) (node (lf 95119232770189) (lf 1008905279020490804) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8265096191712208519192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145129) (lf 7822320309438543102010) (lf 16175145129) (lf 16175145129))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 828750301896310798) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 1144030866671910996) (lf 16443154611) (lf 16443154611)) (node (lf 8265082710607389065360) (lf 1144024264971190300) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773452495) (lf 9298239990318203011150) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6789122479188201341064) (lf 79167186239504) (lf 1044926383753330726) (lf 6789122479188201341064)) (node (lf 16912957612) (lf 6862963493724590800912) (lf 16912957612) (lf 16912957612)) (node (lf 14564368537) (lf 8265060166213724373022) (lf 14564368537) (lf 14564368537)) (node (lf 17114783987) (lf 122606285127700) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1597575) (lf 8523849851) (lf 116011631378500) (lf 1597575)) (node (lf 1279038238836817932) (lf 89620398440472) (lf 855785095008075832) (lf 1279038238836817932)) (node (lf 21475344440) (lf 8855274904083629555728) (lf 21475344440) (lf 21475344440)) (node (lf 1827019) (lf 6862963506918730334248) (lf 1827019) (lf 1827019))) (node (node (lf 110511187435657) (lf 3547567) (lf 1062972120357503038) (lf 110511187435657)) (node (lf 57728185999399) (lf 1008895937332641822) (lf 9002839861568947552294) (lf 57728185999399)) (node (lf 128106595131529) (lf 6641602569237720039448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 9298086849239174463532) (lf 7852564549) (lf 7852564549))) (node (node (lf 10671497359) (lf 3162419) (lf 9002677717688710758412) (lf 10671497359)) (node (lf 1958031) (lf 1135009369000796218) (lf 1958031) (lf 1958031)) (node (lf 8781650092566125297806) (lf 1134993975837704220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 9371954898024021098554) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 3342691) (lf 828750302298963988) (lf 99516071190661)) (node (lf 4228276263) (lf 6346364587667236257808) (lf 4228276263) (lf 4228276263)) (node (lf 121510330671253) (lf 1144046255204073500) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177961) (lf 950352988990685192) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 4630814725) (lf 16846315707) (lf 950360687451242532) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 1080947480969109528) (lf 1098986071956291652) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 8265069165716397735952) (lf 46734412128261) (lf 46734412128261)) (node (lf 1135030266232471756) (lf 8264979106917989695528) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9597722763) (lf 3375377) (lf 6789032397843495747592) (lf 9597722763)) (node (lf 15637749925) (lf 1134999473395925027) (lf 8560118010396182773810) (lf 15637749925)) (node (lf 15772262603) (lf 9297969744653746339864) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 9371783757939645825076) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 3506497) (lf 7674584201973245181964) (lf 10035389073414974177288)) (node (lf 3959840787) (lf 927853686511222860) (lf 3959840787) (lf 3959840787)) (node (lf 44535388905489) (lf 927836086473162780) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 9298113886230101524552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 253975) (lf 3482023) (lf 7674647256766074994708) (lf 253975)) (node (lf 12416622761) (lf 954842291477118992) (lf 12416622761) (lf 12416622761)) (node (lf 581655) (lf 7527046288075924013086) (lf 581655) (lf 581655)) (node (lf 68727329415221) (lf 1004392886252634124) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 9597689991) (lf 16980484317) (lf 950363986388828202) (lf 9597689991)) (node (lf 1368227) (lf 102265520603164) (lf 8560054952304818077732) (lf 1368227)) (node (lf 8412670172895966150788) (lf 774702701744455704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 8855446054063609479208) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217707533) (lf 3522841) (lf 1044923083607834632) (lf 42334217707533)) (node (lf 8633913990596238000266) (lf 1008900880973979692) (lf 8707800052675719594040) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 9371846792941266337816) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 9371873829932193398836) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114909770817673) (lf 3457357) (lf 8707691942095406694412) (lf 114909770817673)) (node (lf 64324987412501) (lf 1008922875703066708) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858284177) (lf 918836583665713180) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826572574799) (lf 9298167931624653324364) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10330573028832560971784) (lf 3473789) (lf 855774099891798052) (lf 10330573028832560971784)) (node (lf 16845856947) (lf 9371657637358869921808) (lf 16845856947) (lf 16845856947)) (node (lf 2023575) (lf 7822257243650597011486) (lf 2023575) (lf 2023575)) (node (lf 16443416757) (lf 1071979316256817164) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 40134926082057) (lf 2072817) (lf 1062965522482430002) (lf 40134926082057)) (node (lf 125906229502117) (lf 138546787147804) (lf 9002866882067200196644) (lf 125906229502117)) (node (lf 44535120437257) (lf 7526983234382605828120) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 9297996777246626889772) (lf 1892547) (lf 1892547))) (node (node (lf 918828891648401540) (lf 3260709) (lf 8707691939896383438856) (lf 918828891648401540)) (node (lf 15906218149) (lf 1135006070465912884) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 8855446045267516456984) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 9371846811632964010042) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 3359067) (lf 1071944681774759950) (lf 46731190509587)) (node (lf 12416622741) (lf 1135030259721961507) (lf 12416622741) (lf 12416622741)) (node (lf 8855446076609772716176) (lf 1080976068271767580) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 9371954912317672259668) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576584) (lf 878288798419763216) (lf 801734202898137130) (lf 7969822190145161576584)) (node (lf 516155) (lf 7822194185559232315408) (lf 516155) (lf 516155)) (node (lf 1777865) (lf 7822347315643144585246) (lf 1777865) (lf 1777865)) (node (lf 16577896633) (lf 950360686377500692) (lf 16577896633) (lf 16577896633)))))))
set_option maxRecDepth 524288 in
private def p40286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26bc876825504f223e44e98911059e0b3438480bb22120c7c863445f84c626bc876825506d64f041a583490cea1a243d787b3002605c488590cb0d4200ec1b3827911fa23fc4e789b5135a27241f883f505e20c0c42290f5220e1f34382858f0b261cdc22f910291170ac414941e58e0a02d444581e4a78f05c49e2c049034d4f0e2708630a7830dac17083f0a77f1c1439b445f8992117a9ddc2f305bd4ede2388028a75710ac2c98442a747098c97a5389935e43b4350910b135e43b434b87fd901e44123dac6ad135e43b4015803f007600dc88190cb218210c42d193a28e7b442436287092755001e4888905059e0b343348007052107960f290f111f226bc87680370606441c34e92f3052e0a6c87e881522091cee2f985e083cb251447c89af21da00dc8808fab1f5a097c0f291050d9e4edc87b873b06a61ff497982952776440c9c491070e7a442c1b1836721fa432c14992f500d201ac3da88199032178239ed103052a1ecc3d086a508561bf440684790952110c219858f0e7a1f8a9c4c42b135e43b447c803725e60a544d489450e0a4e2426a93830efe110488584790d4e1bf29ddc353135e43b49dd910b101e43f41b090cb02e24ef602885a3035d4eee35483530d9e097c4d790ed1f563eb41b390cb05264bd419480690f6a124437e47fd86a626bc876868f0d3a1a8435191072216440c3d984310e7a1f8c40785a321fa0d84865473b8d9e097c4d790ed04aa3eac7d6827904e21a3c34e86a10d460a54883910b22061ecc218868d0e761bf43fe849100d20a4a9dbc1e5220a23e44d790ed006e09549db82790d42442c1c893b9901e43f29dbc1e5220a26bc876835506ba43f49d9c80f221507964d488f9135e43b401b82550d2e4bcc13c8295054a43f4181910703ca1e0418c910883cb1c141a9825f135e43b47d58fad0e6a4e242649103276643dc1e286030ffe442c1b390cb25ea0794401867d0bc24ed603582928fff097c3d987ff069a006c0b982930daa17829d9c9af21da0d6c1ae90cb22164ec60288716939b1ecc97a489b913627329d7c21b043200a29d6c0b50e0a0b429d5c259120a2444148800705a122b64ea88aca7532454448934e911b1c2488448899112003242fc88d0019214e42f885301814e9e4e389d513454e9621893a389e2117a9d0c42b0d3e164c222539f873e43c2276c25d009e0e1c14544df89da137c318491f93a6247a9cec1dd113f227c46f539b8f9a06549ccc89713954e5e218845ea72b1b2437e539392964e464da89c8a71f1ec4449c94b112627243e5538d8b1e1f2a9c5c25d00960c1c14153898e0a096405a84d50e6a26a4445c88b12220b424d8c89b13614e1e4e98904a70b097402986b705114e0e34c842b0072135422287c70e6d4e064039104a6ff26a439a4891912224229bec66f1136267a9bdc1eb21b94de61ed90f4a6ef1c141674711873243c2387c70f0e2218c29b1c25d0f661ad4145801306994d86483935393aa244a4d7d353135e4d4c156936105f64d7c881825d050a4d8c141536185f64d8487e839106e643da9bac30d21e94dce1cc91008f2702d416a86ff0e121c1488491070f26216c3a753698e261e943a749239126248a9a9d0f105f64d8487e936921ee0e649a99100a6e34dac455535384ba0dcc9a9536f8862014c35b845aa6db10c402986b708b9234e2fa85aa912f225c469536b93a624429b4c2fb26c20e4c87e49af862a440227fc15721b913e627f861709f103a639b80e9135e22c64c388b0a6cf22bc4a4c9cf12914d963d9834ea6c30aec12e935f22064d849b1837d05094d8e02790cb0096430401580130856097433a868f0d561ac435a8281220a441c88584d50b2611144a28949111622444888997135a4d8c87a82590e0a02d417382d30e6e0f1c42283f8a6c70c4c186910921e21c0435e82570cde1ec41a690f6a6c30aec12e837d05054d7e12e80530d6e0a1a9aec9cf11f94d6e34e803b04f14d6638d80cd05bd4d5e448899b0cdd4d5648889d313514d4e1e983490696004c33a828aa6a318cc2f8865e8ea31d443398754a69f096402e8290a69b279c476534b8b8623c44e8897aa6931834283534780b61b0c14853458c9217e42b8865ea68719242aa84bd0a394d06325931e8937030c17980f48923126c24885e09f9b3f347e785e0a67f1c543be533d908220fc346533ba62208fc258c215005112ae25885c909551c5e21885a30d66117a38ac7170e2a18c299cc60103f94cde30081fea66b262c375c9db12dd1ba637586610dd14cce10f86552663238c997c9db13154cb625a84d8a65713142915329857647824b5c2bb2241227644e896aa64f104c20c8efea64b106478c45bb8b8216ec43253238c9611b425e85530a394c86324855b263f11b4290531d88da19242ad851ca63712f427a531990ca4c5e47a899313dd4c5610583cc84031c6c31841f7840217340fb40cb87c2032c16f53138d7a1c243b253118392084c11f530f8a8a03740a047478c8e0814981473d8e7a1d1c346530d842e08e2985c3ab07fe0cf41d153098bb6172c983c0a309594c1619e8368a607101497f53018c82179432b52ff837e08aa97ec54309b14bee320854d25f317b432940c18182031431852f78d0e19cc027828aa5eb05c41a652f384aa09d2978c04901ed) (ReplayFast.packedGroup 6 0x43c418b90c701760b5448a89cf11fa09ac152880b21f909ae4d790ed04aa09dc134c35307f507c60a480f483cb1e8435687b5000a440407f90f7135e43b412a830310b61d3c38990f50792079486082e30f2624544e788fd04f20d549dc41e586061e84356885b0e9e1a1c33d875109e2001c87882b5101a1bf49da84a8800f001488080ff073e43da002c9af21da0954003830f21ea001417082e505c609ac88390c1062a0c6c18e90f1218e442414b829b01761c2436290fd220a1e840f882d5122a273c4cd880f01fe43dc4d790ed04aa442c0f287b10cdd07c64d790ed061e43d400282e5220e001c18a90f1053644143d0831d22121b14384831b218e02ec02e82e3218209ac13482e101fe43dc12a83c703e2442c3d881e50cde267c49a8899067e00320f2c6a51f563eb4215910309e201343aa885301f9001600289cf122a138a002c00701fe43dc4d790ed11fa266c0f28315063a43c4884829705361c2436290fd220a4ecc12a835d0f62001413c41e59242223c00380ff21ee26bc87682550cca1a74350826d220e442c0f290cb02d20d0c1e381f190b6001c4d790ed062a0c0c87883f3052e0e0487e41e5935e43b4350910b0d3a441c3519103000e09bc333825500a2168c38b84f1218202d418a831b21e2431c14b805d21fa00341c28167035d001e16680ff21ee26bc876830f21ea07c488382e503ca0d741aa910b21fa0cf44d790ed05ca1a7412a9377000e24544e989cf11f2242413a800105221b0c3fe41f1861e43d44d790ed04aa07c41e3831b063a431c88480bb0e121b149d482d483e303fc87b89af21da07c40f2835306ba442c42d83f483cb0c3c87a89af21da079433188f9218e274c190873c83e30c3c87a80ff21ee26bc876825505c20c6c18e90c722121c24362934f120a241c4e989d511f226640f882cf22161a843d88277000b001433742cf90b60fda0f8c0ff21ee26bc876835306ba0fcc42d910a83cb26bc876825504e209cc015803f007600dc34e86a12206432c8609107221613c438b40ff81fe07941e992f483cb26bc87682cf218200dc0f880ff04aa07941e383e5139243d43ff827083cb07949e089af21da0b3c8608255219613fc88382e926b623e44e9891106e113fe0f29378859f07c407f81e5135e43b416792f5061e43d427f82e5220e0fc41bb93cd06ea442c48090cb130e00ec4a690dd02ae03ec26484f12742440a27fc0ff059e0c3c87a92f503e226bc8768315063643c433190c689c70c7444689af21da095418d937a859f0f4c07f41f181fe07c487e89af21da0a5c166c31521e103fe9ba82cd139243040f289af21da3eac7d683db07be0f7487a82e5220e138c27f80fb81f6004407f42cd83ca0b3c4e68375135e43b40f29101059e4eb488586a1139a0d4c9ba83c703e243f412a90cb00760f6c13c90f511f2274c48882cd080a0ecc6d18c8d038a180c0fe42cd83e243f44d790ed04aa0a5c8788317218e02ec16653ad86ee27360f890fd04c626bc87689cd0e230ec470e42cfa20207c487e8711052a4eb487a9375078e07c487e8263135e43b412a82b5220a1a5c18c91090e120b3c48a89cf11fa09cc1a989cd86c20d8c86589cd22154eb61ed937486e326bc876825506e24eb487a53cd935e43b412a837706ea442c86586a1007609da9bac1e526ea441c9bcc85707ed4dd69bc89af21da4bd40f281f121fa095414b90f1062e431c9ba830d21ea1c1405d82d1122a273c47e935b21964f061ba83f0a6eb26bc87682e526e94de69bc89af21da1a7497a910103e243f412a827311f2274c488837121ea1c141cc90f1062e4dee4d690c686e307c41b890fca6f326bc87681f121fa0b941b890f4a5eb07c487e89af21da0d841b190cb2216098c97a53738e1226b20f2d37321e20bc487a831503c94dce17890f505c207c487e89af21da0a5c0f2831b218e198c1a9836106c6432c88587b32745198e02e82550cc60a44330866904e64f244d6466384aa241448389d313aa23e448982730cc626b20f2c2e1135e43b412a83030602441c0f290c0a5eb05c41bd9364935b02ec16844f38c6616a222fc5ff0df6206a1b8c30d061e4dcc878436f8856135422241f188be26bc87693c1220e07c4172937883e34f0488389af21da13cc1b8910b0d42117c1e3825503e2430401b836b07b643d438280b505a626b448a8367139e432c47e8275052a4dec1e241f1860213cc22f8263135e43b47d58fad03e200ac01f803b2206432c1b792f50f6e0dbc1ee83fb035e18ec9e5c63101824f3a0f8c4f306e2442c13189af21da3eac7d693cb279a0d4c1b3834d21961edc02481af034e0fec0f8863b0c6203042d293cf89c203f29e6c9af21da13cc1b8910b0d42117c12a827926f223e44e989112782441c4d790ed08be0f1c12a9376a7970f7422f53c9a6d623e21b8c26306e21ecc1a653c186d60c0c42b83faa713261c4a649c9935e43b4171937890234e1c47c47ff91f2274c48889af21da095418e888d059d13ce22f89af21da3eac7d68021002605d43ff82e107b60f7c87a82e305ca430488380fd09c7138c27986308fff26bc8768171219600ec22f8345078e09547d58fad27120f6c87a89ad06ce442c4e4910726ee24544e788fd04ea0a544078811220a1ffc14d90f093930c0c42d83fa935b)) (q (ReplayFast.packedGroup 6 0x3232a14c64f285150b61d493491c5e50ae20393f6a84f193ca13941d1c3d50a6209930ca7ef19149fb5427a69238bc201882b0c8a0f0470e833d0fda4c5449789db13d22192a12c64f283b104c27853b5a76a23b2a0bc83b10721a32a08c049034e4ff601080fca7db162c41c87b8a69319ec439887910f638b47158e290c82348c9a48e230e56150432c898b13b6238c4ae89d910962134307860b0442135c0bc84370b26389c469c58711a54d263f9864d26925044691867b0fe64fb443d8e2927fa4d24a0b941d1b46387ca11c40128434f94a0fc9e711da1d1aa0ec64104823234883898b13b6238c9ea8e1f041608840bc81872837506471353d58c9a4f52a0bcd2327fa21ec71486410fe619342f186030bea195c646824d1c4e262c0c389db11c608841058e1f27ab20f420b8870a693348c9fe887b1c5219049f6864d0eae4f5432c89891316279c4ed896311c6505c2e48603269209347128559097a048428e541790e6505c1fb54198b0e5062a0bc87b1c524ff432093d50cb226344e888db10de348c9f6864d0cf6505c6d18217048232342f6941b023e08faa0dc1b30ba60ecc0ec8179030e389ca0cc6390b51505e43d8e290c8219644c489e711da1d1c69153d590f638a443c8e2b0a6a4f52a09c5870b514ff643d8e290c8221e471587f30cf64ff4a0993010cb2195c71385410a8e178c2c38e231c4218e4a0ac4470b49504e326940f1c3e504641e841510e1503e4c88993127e50361ff8422a81706fc4e654098d4a1d3a9fed3fd0eae21ec71488791c561fcc69193d50c8219ec29a86591312262c4c889e713b6264c4b188e313824d24a03c81b280b1b643c753498c0617d42ff8c8d1c4e38840c38463269208829fec86f10e621ec71486410c9a0ea49fe8c8d280717b432b94019322264c49f8426a7ff161c2d253fd87820fcc27887ff8ffe368a9fdc99313214fe60b88348a7ef17b49c08656a7eb06ec0ec53f3841608829f8c75511b113fe10281b709fe08aa9f7c1b713994fb643c8338a7d70ea421340af87fa108a056c0ad001e02ba9f4c3b308414f9e47689e727cb24dc21153e38b6a195a9f0c7d30fb64f7e3ba87790d194f76320865727b726444c9893f27b30ecc21353d78faa1f7434653d58ef638929e9c187120b160c48253d1904a21229e7c849279b27644ed893908454f0632093011312279c47692fea777180c0fd53b9875e0e8a369c6450da54ed64f389888da7195c4c489e711da279436950c78c8a431a9d9c215022608da9d6c33d262920362f4858310194e7e980938188424dee4c88993127d4de64c4937793ce27929bac81f260226244f389e522154da640f93518c8a1fb42038864a65f062448952f593124c0240cc24110321962885c6450fda1044432499b933623a233dc67b1c4e44263eb87df07f5441e2f68656a20b38842238e22a2072194880c9e513ce43d649b8420a1e3102432390c78cca24444ec85b313b6262c32b50c18fda101c4884fad88da12ba7d5c9db13b127363238401042208aa4e4c9dd129a16624cfc9731337264c4f0884892e30374395913292df123c4a8c96f13b625424a6c9d112e119ee33d8e2f1a46101c4a649138b06244a4a6c5830f761fb44888e2d0fb23874440818f1c52244e2f28599266a4c02488c645103e199443288fd93b2276c4f4480d8b320764404c96f13b62362369c22b0b82219233dc67b1a4624442f285830f7621544058809260238b41fd898b0716276c4b78599030e323440686d311f9244648488551c59242642283f6920b16644b889d111ca088247ec1c503f523764248657111b4cbc4ec480d901a368a429c5870fb61c5434648198a862f82406c6470f76101440c8421075638743ef8e2726022624406898a9033191c49b8939101b279c4ed88ed13b24c0c30788488fff0ea439e8d228ffb1eec42447b5932623d23c9c3c10c0607140fd81790346389c4408e2926024cc4110475593b6238a369c4150c9a180c3698989132a21ec43c89e7128638a471588ed11921d1c6d18241038a085c11f8be103fa04042a6806f02851cf620287470e2f1084389c8ed0dab279c49b46d38fbe389c980867b90f638a2332c81f1091198e102874709ff088447689e711c113c60e2930c89c719249a843e58c7617d42d44275807e09d21c2c639088e169a1b8c085120a274c45043218daa1b4c2f042cf84be1b549da42cd8d061a1c0ba834e84df012407e426b932623720f2c91f11f101ae42283f4800f098406193ba800b001488080ff21ee001c1e4826f21e9001e07f90f703ca442c3d889af21da1a841ae8005220209547d58fad059a43d400390f104be0c6418b826b2212431c05d82d5122a273c490899b06860e4400590fd0cde1aec35e888b220a01ac0348805103107964d790ed059e079434b9380859f001488080ff21ee4e7c135c30d0632223487a41e5800a440407f90f703ca0e7c1c890f121fa0c6488486bd0ff9079613581e5221109ae002910101fe43dc18c939e83cb07948838005220203fc87b89af21da09ac4ea891304da43d4166c0ff21ee0014880826f861a4e7a136c25507920b949bb426ba702268c0f291070f0226bc876880b0dc60a9487e41e5800a440407f90f7135e43b412a87b50d5a0794882830310b64da487a83c9000e) (q (ReplayFast.packedGroup 6 0x24fc4c989912602196473c85410fae18eca0a8e76a983190443f84f1298652e475994c11d19530e3208e7d1cea5306a00865292a727444a954bf883a52f6a4881dc9b47368c75454bb93b605e447193f2a973100c41594af0b66440aa5bd49f0839237e46f848912862552a5ac99527e623ae4a188eaa967081484354b18ee24c7a4f2c9e70c8a279443254af8c8220ac32b94ad9c3a2622490c9cf124152a64158645081a52a2a55c82b0416103c369c6d30b6a16cc98c54a98fda2192a53c82b081a4eb2a52c0dd225d1f862fb87e0a63f193c097931e8b2f160c2cb54a3830a2fd6a49842691b72fd446d54a1830e2032a4fc755127152764dc878ea937118c24654998e2222faa4bc247268952560bc94898bea368a38bc405288513c627882050c8e0f941d89303080a1c5aa41c18f044124160c78904912b00344c38894a8870814717c64728851f863f08e2ea83b06dc0ec45a98b0e18ec2d452ff881210828e2d41f1311421e323841125fd3a6e4c589db11c6088a278c88109e139ae3aa88c097eb2744a44497382464c724b1c99312e523264a188c8925750ec461471193ce258a0efc04101e907560ef85b503a916963248243283913c61f283eb09e237146dc8641076e1694a018c768b4b13c46e283eb1b720f941db860310e6372c2039101084224e449f89db1326238c4c8948b260205e46d18dc289e30fac1f285a51cde21cc73984f1193e0eeca1544f187d6104c10b864f038a13c411f824117ea19043888427025e24fc73589930a6e264432c45a587d60f941db892b1d3632ac0c2841310e63abc1e28407210e4714a4185cd039206ac0d387d70c7601442d24e9b92560f941db860310e63abc213893913b6238c74d91012917183c1104e9b82f2063c6d18ea292570f941db83eb1d360f1420988732916520c0d99101080e1fb43078421126e24e442a89e713b64b5c49588e307460d7c110548b8c82522c658549383b25246a1d893a9d3719041f283b7042e193c0e28603082621cc278823f048204bc092812b084e24dc49c893f13ce276c4c989e511c6264432c93011d36161c3eb863b0b4a368c218805102f2066c11080290c1e4d445744e9b97fe14dc74d4da38b0e368aa47c5370c8212d4a4688bf118a279c4df8963131e14242d88654a82b161ca0a548d81ba14b40a043858b0e0e124dec9bf1379522e0c281bb287d522649d8426a90f05e410182209b471f5c6d1548587621082a41c2170c9e4c34882823ea89317a4a244e2f8b0e18ec717547f838a193c120823703fe07ec089947ea9031d7c3c7547f83325182a3ec941084950b6323942ca8f7161c7174713880206dc2108713139951e67d58938a8ef06146919475a7e2076298cc6452631440e3229102833b06940ce8028a8e7082c691547181ba087aa37c4bd0c61506e320881f283551b64708222a8d723a44c989e0a6334c6411554698daa108aa33c179044151964ed88e30441518e04f9336a8c302540468028925f276c497545f8b0610e42ca545d93ce24aa4bbc9e712ee170aa2dc7f70ff21a32a2cc4050e2e502aa2bc33b074551563079350a8a7183c88545a98bee16a24a0c943128151464f68969937e25a2a27d2fd289b1834111544b80f60772a24c18703b11e4e32384110f2550ce06e9132a83721949bc8656a7c70ffc21053498c9e105c9864e2f834616a2716c36503ad194e2f585470ca538ae09093229c53162c3184e278d9e1bf2712c5491c4701ec0024e21818200a270fc81f2215348e0c28220991b06ec0eb48f580f6075a40cc6ab05091e4e40f941b25fd19ee2f585490ca90f9669193491c5e1e4c47a8819191a0ecc0dd9433269238bc322867b110238a4a1f8179030e389c2c383e49b4718ec2d448f5a69238bc20387ed0f26348c3228da30e8e23b447a89e7132626244f7910b10d2207c716888110fe38a41278e2b0cb21d7c2a385411c4a38847118be182464c8a40cd3491c5e101c3f68645048609040e28e2917c22064716887f1c5615349f186591c3e511e4c49445905638764f389e526a120661218e290c064d2471786450cf6207c9a8910113ca0eac4f38e1d131220649808e231c4e068ca0c53e3842e193c322854d0cb226244f389e510d21d7c7128413025e08fa882c11f04a51ffe49b893f13ce264c476899127c608aa3c9cd230ffe4d2471784070f2632341d99427243e387c209873d1b451e4e69193491c5e191433d86030f26368c3a388ed11ea279c4c9898913de442c40f8e2d110221fc7148e2b2602196471385470a82161c88247938c06348c3ff93491c5e07140fd81790f2638b440f935113ca279c47093f3284a387a3c9cd23284a387c105879307e113ce2c384f2a887441c0db8995045623de4a188f6a88318d42b5865ea20b18ec88285a4a87f17b488381d9287b2634a1dc9d111b550e63fa87f10d1950de415940b28374c5c88547ffa8361ffaa1ac9db13b2212aa0dd41b1c520ea49a48e2f110250ce7169431903e4402a13c82b2201506e9a48e2f0752101ca0d93f71919506e9a48e2f284e0ea4322867b0c0607ac210893f1326264440c93012836388aa17c93f1326264432b5427a84e1ffaa16c7170455509e9a48e2f284e38a44408e2d103e0ea4880c40722024d4236ac6d513c9509e6919427285a) (ReplayFast.packedGroup 6 0x556e4b4898eaab307140ff55578b7e1422aaac52929bd554e0758028aaa31834114554f8eae21c2aa6c96913da21a24b7c43912de165aaa5c04d08b5255e32281bb0fda255c4f78862aa931dc428d55478a0e514443148f1a87623c2aa1c89f13c553960c494e52a8555164a98488aa8706243e38598aa831f5c9ff553f8b7e0772a9ec5f30fb611349ff553b81a213f2a9cc101047d54de26d895f11cd259e4b39448aa6b1d544ae821f0c1a1362a99c04901e954c625f868caa5f182c431552d8c1e2192a29c0c101f1421e9a6937728a6421a3b3c4c30ece146aa95c217047d54a601081a692cf227c4f848f191e2259c4db55158822545488555278e3e1e3273bc7bb1ced146638a8519098d549609a8508aa47130427b552188c61422a8fc6e32a3b25f44d1551b808e1162a8cc4bf0c61545e2fd93f8aa2b27bc3da822eaa27048c28f5511836e0814114550f8ee2147aa86c0a10bfe1beca6a550b8b2e1baca84c98b0ca9254621c89510b2d227644e89c0aa0f05bc11b5505839200a2a81c81f10c954063168522a9ff522c42454fd8e561e32a7dc4392345535e2ff86fb29ae12b2a7cc6d9103526be07f8355135d32362f68c8ca9ef12f428d54f58c1a142299ac655266a1662a79c2c5103553c60e48176a9df202ca0954ed87fa08fa9c7c187289210e49c754eb912a25faa74c6a908b5539e1e383f6a9cb20240eb54e38e561e22a70c0530d6e0a2aa6fc4b50a0d537637d84af29af176c40d54d3a7fe504c0d2845aa993135ca51c60b109550fe028845aa6774cec073542f897a14729c7c8090b2d3236a58898d287632329adc60d04414d1e3af8506a6831aa422b533b911e22ba999c46d094d279e1da94d293b7010c02385a693ab01942f049d388a24ffa4e8c79b2681273e0bc85aa938f1fb443149bf908a5322429c7d310a526de32194d6936b0ee4a5149b38c8250fa4d6c641285d13fe32384fe8fff19043ff49ab86b24e3a4d3c64f26752676320933293330eac982467b8c8219ea13ac6a304e9265e12b89ac86df1a6c1b7488b84be222a4c9c2a1268d250e12a935a845b191c116434384b60d0a148c25705210b4612c82d085a7096416942d584b20b52220c42b0881110e2158442888b10ac222427384aa09ca13cc25504f1142632185088b33160c2cc45958b06165232cc6410cb1219632288648453191c114422f8c8e08ba433c64510cd218e322886290d71914435450f8c86143a286c6430a19141e32185068a17190c285427784aa09da138c25504e124ce4a189329253250c494497b932625ea4abc99312ad231e4c988c691d3264c474488f939e223a467c9cf119d22964e788a492fb27544be485f93aa217a4c3c9d5138d251e4ea8946919b275446648fb93aa23ea4bcc9d51355257e4df895e923b26fc48e48c5937e23122e1c9d10b85243e4e8890e924f2744493495993b625624aec9db12b924d64f3897882d7279c0b5492d93ce24b244cc9351131261649a89b6930724d44d3494f926a253a45dc9871175229e4c388a691a326d4468466f93a619ba444c9d3111126064e989b2916b274c45a466f932e19ba4bfc99d0cdd25f64cc866e8c232614308497b930618424bcc97f0c2125664c086108b8725ec2e1495792fa170a465c9790b8512ee4ab84ba9133256425d416b919605aa006c8990019223e447800c8ca7190432954c7837e08ae323822aa96317b432ac6410ca95106010834ea82b17cc31c941490d3191443453038c8e4c0a9fcc64928814e862ae94b0a6e7098c9fc5365807a4e829b1c25926e54cae1319364a1ef0de49b150ed8c964caa145c25d05150a2612e828888af10c422b445d886211723dcc58b0f71032e13080ca82ef16340bb428584ba0a12143c25d050d0a0e12e82828527097c149465f8c92197a2d6c5870b59169e2c385a68b57161c2d544c7886a131a22cc43108b1116e218845a8a3b192c28e4477886611da16fc26105bd147e325851e8a37192c28d45218c961482291c64b0a4521c63268870935f26bc87640ff81fe43da1a7c263069d0d461318350869b098c1a6434984c60d221a5c263069508f6327823c846f193c11b530d8c9e4c3211cc64f047108ee327823aa7db17e4a6347f78fee4fb29acc26126b14c463279310a9b71bd440d423f8c9e08faa6cc46f0bc1535e114860d0a115356236855f095d534e0dd94d18bda4be632081dd287a4be2a67c4bd09f5533602080a4a997192c23685e0a993218440f888710921bd43dd881aa767193c9d9546d892a17824e4c7c7139123b647689e728d9531e32486350aca197aa62c7c71209530e1028792a98327844b0c99312c127262c189c8a84f081411048dd8c8223724e4c849031e27224a8c951090d441e32091068227044c08c8028a8071dbc9ea4e7d838a4d2232bc6410cad27664ed89d91091368e32381b70455238e0c393f289e321cc278481984ba2062278c3e50762238c1f284f11b46500ca138e7c9b47368ca01d4c107621904a5c9403196153063208ca10776500a73bc1792825238e1f283b111c639dc73ec8811d5d39de47184f1284e368e4408e7a91c7180c1f283b111c520d641a88330d1926462ac84f491c721fc27894c11cee52e42138939127e276c4c988e313224fcc98081791b4539de3208e7d084e)))) (q (q (ReplayFast.packedGroup 6 0xc6c18a8fea9fc73fcc18b90569fa7017439f4fb987fe09d6326864f214d09ce12a82e104ea09c4139803100761a5c350869d2162401c1828fd31f223ee4b5c8fe2a14f369c2048e44a00f3ec480390b7214e5ae62d19686ad6f017414850b1a1620c147ec473f8d8a0a420a5c14b060f19243278327060d0c2639f868c860f093c805427f8d860a420a5c2f5029509f6102821e82975adc17e830704f609fc13e825d0c46187c32485d90c9e184c2e3830906e60e241c3824d049e3f740bb9413013e02340a5815f08ba033c7eb84fb1fa600a42678ab4ad6f0c1c32485d90c9e171c1be83872d655ad61e0824cad6707f412656b18bca1952b57ce9b0cb15ab6324864f049d5aae3f685e528355aa614896a78dca5a964c1890cad47192c3248bed17d214a45f356a18baa175c2ec85c71fbe0c747e64307860e3ef2b4fc03704e14f269e482d0ac17078cb055367807211049b380e4ad3b00c4979563b8d7a1a5cb1d969b806e4bcab4cc085129e22a2b4bc0b505a15a562fe824727f15a4e231852f0a115a463d9834cacaf01040a39656ad1b5a34796852f1ea13c9e2a08f26ad1f14ac2988f2a9e4f14d42a38f26ad1b14a429d8f36ad171c343a640ab80c2078c05555418bea18ecaa0476b8ed611cc28d56898c7212f42ab874108a213d2b43c49f0d52011c22e56858bd614bc32a40c782de031c01456838bd61952b40c5350ebe59fc43185b30b7a1954aad8506acff27b44f7896927f6141c2d88654aa9b1d7c9a387ed2a9959f62fb8095034207e2b3dc5eb0a8e24a2b3cc6f3103559de40d81fd08b7011c354849f08b559d631d863d272d02ae02180aaace7476c8f7829b242d59c60b88350acdf05240ad851cacdb003c00d81a8acd707a405256698d620a1a99ac5e52669599e4648994accb03740a256638d6a0a12b30c04b0505597e46c8755044924161058904aa131d54a84547385ca46a2953c2bd0505451e8a392a705ca0b8c8a952a7a4d60b9c89d5147a54e49641749146a58706ec2f69472a38700840d751bd818258fc07a51b1a37a470c93783652361470e1b18361238546f696191bd06ce498ab2ec6b10509596e02481ae9cf739ec06d8c1cacb3150432a5657817e03daa27c98b12ba1d54a275655809e16b2b29c04f00a6169ab28d5c90cad593e4de878cac07580c4c5564d8c16141ab24d3ff2c92504ab25d41327fe05c4b24c051034d56f620895bd2965591e2be83850af559162628028ac87148428f85dd2c8318b411f43858be60e12b1fc049009a169a089d62f022658f6b17823d0476072c258411b822a046c014563b8dca58e64c18902ac6f085c11d56358b9a1774256563388ea047428e56318fda506ab17c213039208e2b16c7c7122553c610994f0abc70364af15475914e2692a39c18528ea51cab15c5150af558a602080f6ac4f14a4b12c4b50a155136a2684da901b062440656238ebe21a2a82c1cb2a094d1e29e84b508c64d1ab10c0dd2229587ea53892f13d252a2b0ec11f047952860dd94a0ac371cacb0b561981ba088ab0bc8251095573e0c495ceac2b131c318561392f627824cfc99f0b31584641d8870ac1f4d74457560d8e62212ab05c16d0399582602793798d6a0a2a250c86926f21952249c4a109261782b03c6cd0d961782b02c5e50bd2179c66c560392ba136ab00c7ed125324a432a55ff8872165a16cc2d90d1957f6236855d095d57ee2a68658abf31014afbc9ad084151de1d79476abeb06144d953558e6a4d5416855f38416088aaf8d36b05a157360c295cc93cb50eca24492993ca26223a1d3b50ca906c631e874309e906ae0d8801303550da62cc897512520da24cec54301ba2672af7c187136557b60979322abd717fc37a84a6ab9f06ec3e395cea84f509c98055e99f5623baaf3c011014d579649a88e0abc7037406984412bc3253c00655df809603d2aeed3570975576e0978522abb3246c1684071a6fa01c400655d78a2a15f2aeac81f1391574ea8e86e6aba34cc4883542793161d54a1355cf875e20324f3c54313cd57361d781d8ab974c04ae4d0871311533603194ccab8f011c9cb55c5886a18c2ae1c06f0955570603e8142ab7f4ed498055bda62e21a2addc7c727a156e62ef823eab6f102c1088989269a531a207c211081e20ac36955b580960a2aad9c70d0d1956c64bf93890881554608595510a1508a60858228ab5f56bc65485ed1d4556be2f485e51955279e03c89e6ab5b1ddc3b9868cab571abc22d55a9831e2542093c029042a049c11b55a788ee1782ad2c7df2825568e412893493d71fb42e189eaab4323849a687112aaf555c114559f818203d2acec475025a4d0aacdc1bf045124ce1e6893313c5566626084fcab2f071c0545595821645eaac9c0590019564605f80f4ab1f20f4438558d886e0374a2684d8ab1711b428d55898eaa3eaca7f55878c16136aac2c9e12b074fec32c55818122071cab1557f896a24d2abec7f10f7155ee0268458aaf3177c0fd557788c6537aabac45d0d5e13eaab9c23f2ae304940958028aa1f155c25e950ea637155c98d537f8cde4dfa381c703126955be1e1956d813a07daab5c12f047d55a62e485dd03f9559e3f69502938f1d7c4e355658de61a32ab1c603078607f2ab0c6b7272d557e92091f50536478aaaec5df03fd) (q (ReplayFast.packedGroup 6 0x193c7dc8fcf02ca052c0f2815500820ce41be849b2016403c80987a50f5240bc81582e505360f920f2cfcf02ca052c0f2900f1f365a5c1508fb12055079613a83c702ca0d4c30985c71f360df41bf836b0702402ca098ff7202e40d40188fb502d21ec40f24fcf84ea188c3108315061a0dac1f34fcb82aa53327e1d6390dc53efe36a88689f7b012cb344fb982ae093a7dac68f0d461a8434e90ab216e01349d24fb18d563ea602582869f4f19242ec864f0b8e40040fd42759f6209d27c9d401260109d60b2827520aa055c80e432382920c8a600cc011f860b947ee4c0185c60ba4836426d9f7e40e4173904a82cb3e4c0b286490c9e09b47de8fb484db3e4c324864f1f7a3e4c1368fa902ca19243278fa71802093a7d3cfb91f4e3fa27c9d6c704db05941368f931fce0c6c80e4fbd829e093a7c9d6ad1f5205940a5814f02ba3fc47c98fa72d663fa2136cfa902963f2c7de8faf07d617642e3826d03fa0e2c8134fbd82963f2c7d4861f0c9a19243098fbd20360fac81388872d925b2c1c487df0fba201c3bf879b2d8613ec805902b2066115c15284792c753ea60b286490c9e3ea4b5a8fe69f9719343278fcb1b9610047404fcb8812100c6dd4fa9ad420dac7d486230c4240747d8831107cd3ea61be81651f520c6c7f44fa982ca0ff40a5831b1f6a3f9c7d48f931f72415c1f282991fc53ee6171830f1fdd0cde3d8834282cb0cdcb50816483cb0d0c0f282769f53192432781f302ba09427d3c6490bb2193c2e383871f4d233e4678914866f0cdc0b24f9d8dee221a161c6ab0586011414342b98572418219bc3371f3a0fac13a4f9d8c9a19247ce88869f4f093413681fc9f3b0cbcb564f918dc658e413b43378c92193c19b8fcf1f963e741f5824f04da0cac7c88fa705463ee27cecfcb0c9a192444396cb2d92409c3bf879b0f523f5c7ee83891fbe3f647df86bd0e02140c34b82a50dc61d944c089a0866f5ab40ae814b0c9a19246008f9d1f4e221c81383370f520e2484f83e49f4f19242ec864f0b8e0fac12681fd070e3ec48214f9d82ba04cc1a9864d0c92193c01b8f9d0f52221c1f5824d039e3ec48448fa90546016404096b92d3d3e76132814b06560f947ce8fa7054e424ab5cc8a712015ace15195c786560f9284fcf9d208130060ae86490bb2193c2e396b3070e0e2c81383eb10ae3ec484f82e9208505960b28fbd1802571cb62901d07d63ec2ae3c64d0c9253ca0b2cc0102020592a79c32f110d05967de94f302ca0fac13a96be82cb052c30f864d0c92184c44396cb2d92409cb61816509f61f743ef95c6a9e70d4c326864f06fa0dfc1b5838120163fdc80b9035006e1a8413c81690f6223e448f8343078e0ffcb5c50278bae193432485c7110e1ea440d4c019f7a052c2eb85c72d8e300409a81371f36409cb6687ad2d960ce442a94f2ad9b0b243d58338ad97193432487ad110d5b1e7de96c52d7e0facb62901d02960fdcb6383db202e5b2481782e920160df41c8901aad93193432487a5110d5b1e311862120260f9c171837320155b160a596c510ae40bc173830f20255b16326864907ee221c1ea87a520260b9c8174c0182961934324864f1796301c5da8c01040a1024a5586d317ee207c1f58c04ad8740847de861f0baa184c2e387a90f4a1eb481584a7205e13f4813847d09aa3a0ab60c7a106715afe7d8901cad7b12d440f9680ad7703b401456b988364072b50c3c11f5d42860f5824ca003093c0a981fc84e71b3c149414b87d23ec41f4864d0c9e106c0a582fb2085052e0a582e106a65a84844837f07024004850803b0d4209e447c936b04e541863678fcd80c60a4a139c2e10baa175c2ec85c705e20c0418190611f9a09cc84f56a38e0a0b42b50c2a31f5209b480e5697a01e402c14c8f9aa6c71c24af850b38e021cd2824c50326253ebe324864f04993e767ce82a9054641227cecfaf054a3e72858c0430151429e0e78080a0e304d402c8080a0cf20447e950578c92193c1de824ca0ab5ab480e5007908a3f1e35087b10f913ec6203864d0c9e0ffc2028de6860f17acb2842758c9a193c20d414b82960c1c1f783e904f60e241c3864d0c9e3ec413a8d0b1a4e103c69a4fb18c9a19243278db11cc650dc71f42758c26171ca09864d0c9e09d46da8db71b4e36bc20196aa84eb3e8420082749f430814138c7ff0845052e7d082f104e20d4c170814b2d3e240445388b1006e192c324864f06063ec405a8327049e3f9c02c8135010a039c23c84c90aee0c94b5190269f630b84325864920da3fbc0598059026a039c04284c909a611e48338577066a15d27d0c2f104e20d4c170814b2d3e23e49b5938706060c5c7d09055063e1cfc8384fa185c202d418f82d10e0a1c24859473f80b61cfa138c14b06a609c47d882f11f4209b48094fb185c25a7c47c936b04e71c14b4b427186063ec4817826d8c92193c0ae824e82970d4c0a5826d06023e44170864b0c9e0bc413983031f8623e47ee936b0e0a09c47da805f029a0b44058813084e302ec168426d82960b841a985d50bae17642e3803104e223e49b5830105e23f0c1368fcd2d424d8c18d8fb484db0c041818fdd05e23f0c0a582e106a600c413888f926d601bc32485d90c9e171c1368fc706ea0dac0fe824d1f793fce24286e49fd71c241684fe39fc6) (ReplayFast.packedGroup 6 0x1ec0a156eb9e720e147b75689ad125baa714c68d267a38a2bafd5510e222624a5855458a5e5514b425717877a5c5a710c5d3038e3882239c4730bc1531e10294c6aabb014425445cb8b965572baec1c3033207e22ccc1870b315d6e00a8025034d5d6630485c28be7504c2d685f326dd4e5e3579396aeaf00c434e82768f331e649115755a2065d4eba08420aea305c402781ae9f5f01447d7574f930a2432ba6c4632d0626243889554ae9710042048d68ae1718f4078874b2e155d260278282ae8f24e42134177833205daba2c1bf080a08bab1fc601034258faa33d46728255d0e31d8587106e21541ee93c327fd5d0649c875529155cfe3ff8420ae7b4714980573ba7021952b9cc20528595cde3dd84f2ae6b21bc91755c988da572208bc561022d5cce0bc93f2ae535ca4a315731809206a2b97c7312e1e5cb6a35884aa85f1564a17572b8f7616aa77acef50a8e14bc7864ef59dea14d477d57298bba58eab93c569088e13dab92c7a50ea15c8e2119721a93e088ab8fd4371acd5c7601882768433364c6ba84391b0105de10c8176aaeb55d427b571b84425c66a4f8422ae2f02640cf81f6ae2b13a4abd5713a93e5c3ab88c66f13895c3e07182228adb15b427c497b92f624c2b86c4b3239d5c2e25e855909f55c264a08422ae0f036c1115705880a5b62b1fc44f13b658fcb298054ae074f9c115568d91ce23ac4af89e32d1955de2939576ae03173c318408f888e17cc9db808f09515bfe22384aaa79f20949e756fd82164ccab7dc5550cbd5be62b884e288a3114482b5545aa8a2632b7bc4bf05ba1c72b7ac75713251336266884aab0f1cc406f95872c19568608584b52b42088aa9bc0dd2a6e5862b79c72b1b2d11c60e38470ade33dfc3f08eeca8a70b84a2944578d5e115ab77c891115d25462318950addb1c6c263532d8a5a4cb2b75d33d0c615ba69a69302adcf1d5cac756e593761e42279c5f109e517e62fc846d0ab612a29dbc433276d5b8e7d5884c915b22b4451534192761092096c46d0259490691b934124815b8621b87bb20ad5b7e2b084e2933f06244cf56dd837e50b2537c4b514dd0dc612b805b06e15b6e39896d9884250b4a1ac9390c1e50d22dbc4b50e2224d42db94de926724cc9e856d786420a4a81cc6890d0a10d481c56d58a461e6428e56d3992a01f45d45561a6ee21a2495c0532ac10f46495814285130e0c027828884b7096412d83d08e7705c41a741298ef604a2238c4710e755b469ac8630a9d3125ca7456cf8d6e13b2b66c10b0a115b2e02f80a4ad8f5b1c91356c9904a207c7224fa98d6a0bf47d456c7a352074c87056c5904a207c79156c38a8a490a876c64721d95ae6b3f8868a60f048c98356b58a5219524e8c64b08da1cea096c1290a4204b4014455d820215744e856b38e62037c26d55a38aba568ab45c46d022d5846b4596110e9930ae29d8c2aad5b1e3cb50c9bd12795a7e20383ff1bcd5a5e2fc855b1f595a3e204942d0c1e440ab46d587109559ae395884cacd30b7c339828aac9b10cc2c485e0ac8b1cbc3c6434586320c544384177868a070c0bb55798b9655e2036c1c700d958ee25784a90d524e5ab1cc05f008202a261fc5450a8214ac61f563593d224bc1e64a6f8b06256244eca6f14e200a2045c89d0f1d02260448001011510ee29e87290876135aad1c7712b1543b610895a2825304a4876560b954e2aa40145609882658daaf5c5f90ab6197aae6c72b0e62371aae4c1230ef61482acdc52b0f1917262b0865f0b92173428e862d046d20363e3880ca9cb17a4a72556583765732a8ac1bf2a2925be2f3896e92a3179c4a8550b9e4e5a32a7ec5352d1d1616021966a82d716140b544bb885e12ea44cc42f1131422632690889f5f1acc7d74fcb85663f2aa66c0612c154a9e02292a686df00e41b754c58bca542a7dac5f11f690e361c69608a84f0d1c3fb53d38ebe593443353a5831e509a369c81f08121b4a999d3e704594c1e290851f08ea591239dc5870e75473e29785b988c6141a28cd34d0c8e20944e682110b7224d2064c631019214628dcd4c50c1e272285bc2170c9e20dc31e8630a157085c11b509f848207140ff93b328c1424e25a9692a113162421986030fe61782840cae315ce2d343978b8ca0974204825835d216d41b604e86fca0c315b427b499f8f8e267a571d0610e561cc4571506196961cb456a50578be218cc9ff5055886a10cc2b081230a39410e2b48fe8a073210c31850339056207c590502ba362473c1aa91b8a04f0af4143501d886210cc30084aca01f58d499b50018b8208aa7f8c56d03611be6300843108661be49834fef8a4a3f8c0d88b2d9fde14a429d8b2c9fdf2cfc2978b2a836310c421a81b09fd310c4219809f0c0212a27f1c431086657aa74dce9b2d613f7e15f8fb09fbb17d42d34fd9831206145384fd7831e198a262d19d06ba465a08bc117098a14727e7c54529f93ee62ae93329f6b18cc2d34faf8b4611727cdc6ef2ac93e462f493d293271cb43c6476d8216566a3b4d5c90cb1184e3078e2e8b8f013435793a484eb1db43b4868c83cb1c74346416584ea0fac324864d110e1dfc0f2816506a61e943cd87a9204e0e241c58fa71f5e406c805902f20563fdc819869d054a00ec35e8f9083cb0efc0f2425784ae264a0f2c1650c92))) (q (ReplayFast.packedGroup 6 0x2504c2b40c7818e08e2c2cc87b30a9615ec2a83ff27c660741d48ba910f63134a1b956717ae27a40e282430eaa4eecb998bbeb0ab0ffc6238423126e24fc9a6937727f6502ca548bd7189a21e4c0f8c48b0a717b44d6981cb0a30eac5df873d17ae21ec6239401303f1964bc08525303d24ce412833d1265613e1e1845ea7cf4f9ca05584d93821e32c25c3c12775612698b8988aa5b24dc4d687ff26ee16cca964093838e024c99b584787664402adcc6d529512466adc8870821b043444a8918a83f507c47058458eaa5c3ac21c5ed2ac95b76204900127c95b4e1d596dcaa8b104c11f47418e821a32079c5eb08c65512076c0ed01e600a2882c239220a08faad8c42b2b614ea69d4899683cb16242c586250c4e07929c9c69f27251bb6376887097d75b4c5f5807f00f2309ab69d6d319ad6106354845cb07f133c23f8440a727164c9d593930f9d224e2c98893275515463c185030aa160f60ad80fab0770d6c1af91eab0730bec1be828485a71c1416958378d9e01a2c1ac89b0f9501a6167829300d217824a1c3671285419e8338276b06702eca755831a22a4e6489356c186065b02c17c019002202a2c16c01900220292c15c69d04f223e49b58705132d42ce3c190b2894b07d425280acb05305a40c958278d420d9c01d8276b04b044445d8918b0471a5c13b5821852e09da975d2eb0cba48cac0fc4190ef604bcb21581d87664f8ac0dc40909fd4fd61d993f4a89717bca2558198c024edc01480930951605e415840310cd17262b085c88233071c1208119046d605604f86010c72111c1c285692c7e12a40cd93b701d6548aacbc1fb2b2e07da9dfc2e5277d4e660b485930f62064c9cc87ccaee3064cbb88444b027008c00b80f8aa971accaa5437b86f64e8ac08c16f0439603e4c4875f262d60366da8db30e5636aac05c7c7120909f613e98098eaa262c32c5603896a14a439596030cb1601ebf69805acce0502c01c7fd09e5600690f920107924842063c1ff03f6017c02180c6afff16342c381aeaa130374a8495f2affb0164016813501095fee34886c3090a1e1c37257f98d2a095c2208947120d5fde16281f301495fd629b8658891b16d42df848ca8f717dca3d471d8a6e1c7298bc71126ee5da26d1c409103e219c98b8da2afe70ee440657378eaa3eac9f993d102f25cdabf8cfdd0fc559a61b982f507b65f841a780212cd146ce8d9835f24f55fbe8f591970b2647821d3c7ed074d549e99181012a4d5fb62a186589383560c4e0557f8c8655faa4cd49929195fae0b781a6afd3161c2c587e2afcf1bec0519696aec31524bb057698a1a142c2de952e8b9304842e482450c2e186c28e85dd046d514629b976910d7262432c422d845e08b42df85c10c1a183c287945110d55f960e2824304795f8e009800f069a19f414940d58856241c485894710be229c22080d501095f86009801107b60bd416f8683069d5f7e016869109aa5f762418440afb7101cbecd46926d15f5e2029420afab0814b8157d392824f8abe8c3c128ff51fc109909eaf9f5004afd57cd8b662442be5c40907721082be4d3af28dd45fe3af917eabb3061c27f45bb881216ea376c6f10dda505a44cc8992bb116ee9bb934d0b755da6388934d2ed11d0e47987432d3f25a42d8850c93a71f6c2fa89d2ac731014b4f45c9848a17222cac5e50b2957fe2f395feab53051cb1c51bd8b0e46f2a3bc1bb28ed4e3e2f395a89e6f17a49c7485390a6505238ec54d0a923cda25fc4bf0e395f1e3eb9414af8b10243af90008eef19343bb552782820344a9357c38fe65ebabc0c65926025e02be0c7f32f7f1decbd75551821614dcbdb865907fa2624438934d0e221d5caa857bd87561082b84d70913295eee29b97868b7708b4117860f0b755ee61db8426af6f14dc32c978713113cce2f585e51e655ed637690fd88de129a4d7c9af21f926de29b810b0bd619ec23189890e861c444db57b3875657e2bd8c7572f5f1054ac757ad875253e2bd5d42d0842183c4ecc9d9127140069a6937710ce21a43079000af530ea440d57a7903e391e1d5910097d72fac03d8e46907f20fc4208f9b267a1fd440d57a5886a10c427e57a3903e212a716ce2d03b95e862c6858b06995e7e3bd9774af3b214cbc65711ae221f22bcdc8690b7a4f4abccc7bb12255e5e2f683b32bf15e5616d80ceaf2701bca6b577d8e5a5df21dac07907695e469fd9106af1f17b4b2849bf8bfe26fabc6c5f528315e2eac189ee876b0ed40ee57898f7a1f0c4bf57878e224d3408594f5845e08b42df94f4af0b06dc11755c98abe5722bb3c3bd2ecd5e0e05181fcad17157cb4557818a6a30f2bbfced90a6a3b8abbec5350f1957162c495c4aef7153432a5561aac22622bbcc4fd09f212f42be577781264ce2bbac1230ab2147e25e851eaee72234425577191a2252ab80c4bd2e02148abb7c8252edb1cb4425576781464ce2b44c06f03f91dae2c3864b097a155c3b59688a8df192ca3755578a6e042c388934d0c1e182caab45a788a6169a98dc4bd2b4538a632584bd0aae1dac98d87410e7238a297cc54900f64be25d3c535174d5546bb39550aed7251c4d155518a6e5542bb4c10b2ed1549e25e85532ec613ec3ab9526aed35544bb3c5bf0a195d963968790aec712f42a9958a8eef12f43bb8e28aec3) (q (ReplayFast.packedGroup 6 0x482c904920523da5f7c24186c3262902be05782e1221102be03780af0be62e92ad2d247090648ea2f9c0e305c217d42f9863b178a1cc41fd838706fa07dcad297252d8d2e9617085f50be6186430d863b0c6630d417083fb07ee0e1c1b9837d07ce07dc1fe8ba52d9f108c9bd9106815f0b8406d80df0276636405745f38be65b3c9ff58d98c7617cc27686b72a8102be05785f3070e0fea057c6190c3618cc6be83f707f619641b9899507ce250405747e38d620e2442d96630ea21d4c14a877f0d061f8c37b858f24121a5424184432ed75dac37458d78b262ea406d80df1af5634617080fa8f6f1edc1a758cf87124de29cdc593007a05a43d8835f273556965cd80df18cd2d3e6c18b51169e56947b098cf31ae3b5cbe88ceb07666342c6bd8cf07566342ad2cb51169e569467597d11dae0eacc6b55a5b19e0eccc4095a51e0d635e5a88b4f11021cf46fe98cf31023c1cad28ceb31ab5f441fa55a58842527cad258d3813a62fac67c3ff319d63465a88b4f30e210846758937127e5f44a2e93fb1dae195c2da85b32616633ec408f06b0ef14247a95717884224ec4d3d43b27e9123649d895328761234a254579aae2269a093c1c52e2e0ef4c3b81ff03f615e40488199024d633640e87fcaed30ee4afa47678dea11b47dc89d10ece1134a1c55a591c63d6c31985f10416348c9f98ed702f25692800c40920015abe10580db2d5d23ce47b89f111e625a4085875f2ed153d63ab886880ef259447794f480e301dc038565580a65952c65c253049e0714a9558c9880a5762c63c187080213fabcec64f0b0e20f431c8631098217d43f993d50b4e5e7436898c5aa0a1782c61c2112e0562fe30198beb183118c299850cad6712d4b595849b0925ac2c5fc3c303fd62f6b3395c0b1770814b8184230b8224dc49c93770eaa522c432552faa5e473ac02c0db300962e60c38596b16f1024a21589daac2441a05cc0b301726272c5ac0590372075aa60d4c1109562ce19d98b184f60e3ac57d70f0c1e5832c56c6a90b5562ae0bc989eb153111c25358a5830a0ee4c5298a7844a1d54ba358a58276628e2139491a92207529a1c5ef0fbe627c9ff8179086e4d0ac50c0d311122514222589f8fbe5e32002c0a7000962760c3821ea9bb0efc2ff94dcb1371becc3e58998fe6117ac4bce6b04494d0e46f81d488a318cc2c384510a3e51bc9a186d126794cb606e932cb11306ccc4455e58c8a160c10588e310565792c4ac2050da5624e470875526ee262c43285b30cad624610b81c5048208e2c47c603078207f2c46c1c5048242aac45c1c53113104ca9557d18c065f42c43c09903f962163ef947ab107581c37e5805b00a1962b44c42702860ea4b4455a1840a037429695a0890f182c24385931091620608f9608a68350ec9a048c7918e24faa65c5ff29955c9e0e193ba811f61fc316861b0ad20e14b93981502de5fac075808f033961fe316861b0ad2112c07784f6812f112c04b84a8828f12f4991846d09ee051c254587d8bfe12ba063c1c5018d5f762f0849503fd265e34a97dc8cd34e1c9b5934f0cd2265ac3dc2912d4a1b8aa4cc4b529321422c3cc639088e13d2315c419025e21c4315862f0a46177411f4f9d9f3a206ac3bc3bd30eb028c99b587383860664c255871a702441ac15c5ed220e2634a1d9564a92b15eca0a857ca52f1cf42038425126e24fc9bb93fb26d24a5ca4a8dc3260222046e25495880e109449b937726d24a5c39e87ed12721d549a8860f292a36e449f93fb0fc2220463b91071b895256a419755292a370a955c17909e54a5e6e4873d1a8d4636938918d25564a5cc1592d2b0df0d5496653c98e0a311c05a93c8b0db098c13083e6b0d7162c1a7586989ae1e0424358678f8e24cac2ac3ff1bc560e64a788a901054d9e241936693ab071c4ea571d8d425c72710c1c31c415e060bc96fb8bde4fd2365c6cb2c0e1244b4dc5f508b9541e0e281ff213e0534a835635842a08da40cc2bf103155ae1d5873ca9ef090473e544d805e1a4c241859308864c56bb586e6989b0aecc1c4c4985f64a9a623c69d05d25a6a4b0c0dd2f4627844748961289930f63af8539103e3f3c4dc88638e224ddca6f85bd10c530ce31a96fa984f150432c4c1b91fa586a5ffc82b081a2f5e19e963529512efe412931497532ea4624887f17fd2ea6c2a8c4d080e1fb4c338ba9177e26249bb9087295221a45eb8c1b0ebe071410b84132ad630f25dfd85730aa31342038bbf0fda311c32c86532f0214942a08c2708da30cca7b93230eae04bc4348bd713de1ed43a35867b0ae61546268407188e0ecc9fb585590e62ffac28c9ad0845607e4c493dda6ee4da2625c7bb0cc92ffe6258bff2fb631325ffd85730aa615c6238bff1752303e2f693dc97ff21e46248c4b30ce2f5cc2b8c47082a0714a95812f187a14d4c0f898f137a1fccc2893d5181e1d5c4c983e917fd619e20a9857188e1fccac78bbf0ef61d1c9da9780b0ab615460d5865a7a205e419d87bb071d615e4408c4b10f63134c2b8bd729862efac31c40930c3108c8438936b0bf207cc2357e5aa321a3228fc5550a3d031e12185fd018e5f92c2bc87b189a2204625881f30ae306cc2385a5175161761dc818530b71fb42039754b0af615c4408c4ab0b320acc23585787fe6164626956713e2) (ReplayFast.packedGroup 6 0x51cc13282e10b4251d407d80f5099213a42758021018263642c99365135647fc1ef87b68b430554020901328e60b8407d80f509d66104060459b85ca0ba4892808921aa055402090130e3e51cc17080fb01ea00840d781a70c7217dc060859b09d261049ff459b85ca0ba4892808921aa010417081550e3e03d407d959122e6130434e920730f260bc14a82c9056606548f687870d8602be02e987a81130b9417491250d3a1c7c13282e10062166cc6c80af2b4a0a8c9018089233601249069207307e11fc9c49007120203ec07a8277004213041b181af09ea1684907520d8092056c07d80f5099213ac01081af034e163c2fb844527fe4e24480969104ee0d548ff520384ca02bcad282a30e3e166cc6c803105ca0ba4892869d05c20d4cbab8901271260fc903815b240611044cb847924121eac906919b06ea47fc19c82b527630e4c8f6520da6ca483c353837723fe0e4c8f68e27856a389a901c2e10d67132407d40af85ca1c7c132859b31b20ba489282e1015e0b1c3d483390d66056c23f92068d6700c434e8339026605240ad900722e6481c14c983f099e47b44a4831912da154490640af8e3e09942cd98d900620b9417491250d3a065415384830d66401c90184c9015d480e24182a700621a74bb58440a00f04cc0a4815b22e6481c02c9699307d1ace38f82650b36636424182e500620ba489282e10efe1cbc3c3920702b60ce415897f923d9167e37286c30d7a47b418c920c8b370b8438f82e531c6166c2cf868f03a648041c0947506ce609c47c88ff123e4e44359836b23fe168c1e3900707ed1acec1388f9123e0d9c17282e9224a0134809871f28e60b841fd83f1078e20dc2d191ff07ba21649e545a382d20cda1c0c38110aa0fea2cfc2e10e3e51cc17282e9224a638c2cd81cf009a00c4809869d04ca4ec413b88ff2722167cad286b3241e0e2c2d146b38d660dd48ff839323da0e4418a92028d67073c0d581a70b1e05c48ff87b10f95167e026837f07f60fc40d597eb282220dc2cf93c28b370b941749125009a00c434e871f05c21acc8cd957b276209dc48088a70b3602029d8c04d202651cc17083530b4651d41ae91ff02e20fec1f881af0c7620dc2ce80c12e8603f22d1c04d2762168c27784e1035e05bc318984190a20fea359c2e505d24494809869d0e3e51cc170984106a60d6c1b391ff241e1accc72804d07f60fc4b3a83dd2795639642883df07e56106026803105c2610413b58e3854e0a8c90488152401610648088a70b360204abdc133009a03ecac884e922e604e4903459b80b245cc0f8c0bf03e1022613295a505460d84bab8901114e4e240bc806f03ee074c01d82e505d2449434e871f05c2166ca3a98e3112e0134abd808701120164099959122e555ee17282e9224a1c7c170869d00760d840e982a32eae23fc480938928ea638c44b804d191e229c9c8817908f255ec2749207090a482415a984123da13cc02d8cbb0a920202abdc2e505d2449434e8cb52af61cc42c787ceb1c760fc9b292072a971324c1e459bab4a074c1b082a302f201bc0fb8c8f2eae2404453938900760b9417491250d3a1c7cc7192090d4e0ad48f6805b010e02042cd98d9307e481c3d58cbd0e5a215465f459b88f2552c026845d09de13a42cd865f240e152465d58e382f201bc0fb8c8f00761b6416598e308f2120c2428897240e13a4aa558e3810e016418b9172b1b3225c8f055a5a3ba0b9490049cb85c2598c1c686b526f256d414a802b00a60114c6c89cb10320ab415d98e3241646a491d95a52d8e47e412c80b50856016c04388a1111205a487b9218b1c70b9c8cd9205241248048f684832fbe074c02d98e1929e22a404358d9852a0b8488a9133225a42e440c82ad05761a6c89891232252120c361805b03a6021c45188a931af251c4c184410e5e1b92a3ad20f05ca4932a39d01105ca40b244bd23b05ca4812347d4732335065690482e5248d02be05782e1032a0b94170868e91171b0cc3d468f81f64424899419581f64492057c2e1015e51d4171888a815f02bc17088971396011415e92a7204e633c9af8353070e0dcc1be868f032a0b9c907920506df466c8ff92010b2626ac1b74195a47649348d49219244e00e40ca49cba1c20b9c86a489785c244220cac5930f6205a44d587cb088a272c07188970329409e0229026a8eb476417082e731ad02be17080af28ea0b9c17198d7a212479ab92cc3701c62f0aa3ac0af05c24764445c2e92212482a3f1c3dd059902be3f180af12560b84358888b2213215cb92488b85ce24ac016806f05c248ec44586b50712313440c96632d8e491cad28295055a1a548fc86c300b62e963739475010d222e17391a9125648ecc6b924c8d630b8435847e3815e24ac17087e30d6313b41c3868f0d622e923f1c88b240202bc4959205005a01bc170919b03ee074c88487e331b2483a884c92b240a482c884869b07122064b318295055a17ca445c0af1256481401682e1057631341be82830ce21aac358800f2412482c24184d52ff2222c8f658dfad4a1b9ac6ec8a131b74e1c12b58d98b262ea406f8ce2a21301bc0fb920b2336483c900920503a613542c98ce2974b0b8440c802d009e0a0c14a82ad0be60b9c923923b2b4a47e4361805b0dce268c4d28947114e110406f80848be7))))) (q (q (q (ReplayFast.packedGroup 6 0x47f20f1c1e705ce015c1709121051a475c0f1868f063247a41bc84cf307a478a1bcc69b06f21102347c03321a2055407d41e380ae02fc0f382e722420a348eb900b20121a6c264831923d20de4220802b006600f4868919702aa018c7e580a903c61804b6b43798d7a1e049c483788b3f0f1c16a428d80ae0a3486884a38542128a146c59f0d86015c0f382e7224202fc36c869b0e0a0b840aa80410d1e47742f9916f01f603d4264982d051a07b48cb428d80ba02ec146842b04b256c422087af128a4e1c444934f02ce05a4b39836b06991a3e173912100821b0c170829f0d624d3c335d59122dd167e361805703ce0b9c89080bf0d360b840158033007a43448cb815501ea5644c16916f03da569414f866a817f1a6c0f382e700ae0b8414a80bf005600cc42e86c30b3e448486881552b2219ac8b7459f90ba1b0c14a869b05ce0af42cf866bb1be4d3a05fc0bf0d8619ac0f382e700ae0b8442e868f05760ab48f891230096633c8fe836f06a60d941ac95b5233247bc33a93a28d1f015c05f86c30d7a224a05fc8970d1e0a5434d81e705ce0b8471882ad224645c4373804b017e05244d180f9128e1eda718c057112e1a3c8b7890d862e475a44bc2950d621a6c0f382e700ae0b849a78897134626944a388a70882132442e8059010a04cc48682ad01f64482486c0fb2245225e14a869b0dcd224e8eb888b863247a242ec85d21a60ab4868485d85660af48eb46b18d36241cc6b890c8d1f0a5425181e705ce015c170859f057a44848b785f380820554ac8459f85c2434485c90c5009607c2251c6c3090600cc34d97f904ae1cbcb53449d8f5a0ce222ec03d0d3612549c9889327121cb43358379934a1b821b7c69b00660aa41b784410e621cbc3e493a70dd10dbe4a59389272226943e4872d0dd1079e1b7920106f248140f3805723b21c7c170837d13960aec907837d05064e2c142800f0026013c02291250ce219d4355919b21aa1354904859310ba1174150829323d9117671894151c650dbe1bc92050d36079c23c805723b21c7c17083a906de1274907845d05060a1402780450d56466c86a900f24120d9415481d3191d127622e89ca86df0a541bc92050d36079c23c805723b21c7c170845d1396206462482ad241e482486a91ed0d8617cc373944d224a268c8cd804b06dd125601e93aa88bb12741c3803d23350de622e83792401117602b91d900a60b8435b837d05150de602b91d905c24d7c1bc82ad23d90de602b91d900a60b8435b828b07260dcc8ff41e780ae47641708495055a0aec8f6920103ce481435b84ed00a60b8435b828b06f21174bc6936e86f30de41c991fe83cf015c8ec8495057e482415691ed0d86079c34882bb052a1c7c86a8483006610dc170849d1396483c2cf804f0d621b9c89289a306df251c1b7449d870e0e2424e919a892b015c8ec82e126be481434d84a324121aac40c8fb1050e4494027838909aa466c907849526c9128e02b91d905c2128c2cdc04f070e0a0a251c1e721aa015c8ec82e126be481424180330d36466c251912509aa5f7c2cd8013092a598c142920f0cea164c347885d86be0d348ff468f9d8a3b0431c96548b3f466c86a920103ee074c1b28cb2892b0e2424a459ba6be481414198cf092b483c2c9849489474d7c902869b00963ea4141849da41e164c9d5849586e60df48ff89ab24010dbe01984830886265c2c784c9035e0084137427fb06a23520f3c05723b20b8416192090d2201149539027057a1ad435b920f240a06548928373070e0df41b7419582aa0226c1780f480af1c7c17094730d3a0b941749013224a022486a804102aa09fc16283390efe01840f380a9015a015c032806303ea17848f68805032a0a6c44541e780820554170849501e9018603081e70149125623c82c502aa0b8419c877f202651cc00c80bf305a45cc0f381f5092a065424e859e892b125440285e0893b0a6c361805d2d5109fe17282e9224a022486a81550082404c38f947304ca0b84ad2859b04fe00fc01d889723360e2c1ba80fb01ea47fc00c80210946505424e81a903c6028c1c9859fadae47b2251d82f05664ec213fc59b06a60994ad282e505d2449404490d502aa010434e82e101ea09fc90482c9305e128c9c4890130420ae48f6427f8e3e166c172827f23360e2ca3a837523fe0ba4892808921aa0104170815501ea0d4c13295a50d3a0a9413b88ff12064e444c183931f8e47b439682b30dd211e4c17427f8b360d4c13295a505ca022486a82e9224a1a7438f82e102f21a3c47c890112064e1c9c4898310ba0654152827f08f2167c23c82e50112435434e871f0e5e1e1c22092070932225a13fc27f056647b43618155008203d405f96b722e509fe0aa80410152015c031827f23d9217634e82e505d2449404490d504ca56942cd83530d1e24049c4815500821c7c164885d0946180cacb44a385ca022486a869d04ca1c7c23c849f0946636490384cf0881217602082e1015a60b423c849f01f263643dbc4c908811a3e13b9821054a47b415c92088b43214442e959e8b370994ad2871f0d3a0b941749125011243542cd85a102aa0104809947305c203ec07a868f09de030442783fa8d1f0b94174912505c2022486a815501f6010407a84c10e3e13d431e83fa8b431a3c0aa80412026) (q (ReplayFast.packedGroup 6 0xa84486403d80de040405d8059027200f2146c691026605540a4815b21a245bc8f180bb00b21e1c01ec28d23d2140c989803d02210a36868916f090a03140f7c31923ad031636182a10dca5a949a740bf818a20548f240b18f061b1428181110eca00f64c288bc8013079c173805705c200f40588009017e03161be82bb10324e2c89840bf80661a6c382912123ca0b1c0f791e3099e11fcc1f894512924dac4b687a9067204cc0a4916f0176154416a91e9078e0c748ef83c923b60dac1f84009816201bc01e81e705ce015c17080bf224256948f280c5232e07dc0e9800923ae0ad418b916f0326478c0f7c7ab02b60ce20c9c05900661a6c23f983f027260e2004c009232e074c173912100661a6c21b805b053a064c8f1847f31c260fa0c9d19703a6402c80482e102b60e4c8ed819323d65fbc2d683651971064e35380fb0f66137427597f110a21684318801307ba4caa004d19705ce4484019869b08560b8400483770d4e476c0b48193128a60fc8f187ab02b603ec264844108f2389c2cf4193852245bc18b859e80130b9c890843705c25fbc22284372fde47ac1a9919703a60b9c89080330d360b844a5894f11a222a40c9800903de11742d641ef83de33ec39687a919f107be4a5939106a621143e740c580ae02fcad281e705ce448405882e103de0dd41c591eb06a60b841739121009207c48b78059051a402c80491db0f620fe407d80f5018a11ec27584a50181167e1c991d6894b0e448ef83d90903213c1fb447b80b200cc34d84370e3e478c27a847f027260fc31c894f035222a40e7808287f30124019869b0266056c8f1847f307e252c4a793911152020c0e7938d035107be02481f122de0164146900b00661a6c21b870503de073c0d7858f0bee11144a2894f26d622a41fc863b27fe21448de845d8266056c041847f23c50fe68b780bb0b3e0fe2222c0330d3660fc222954b23c50a4612c80bb00b22222146c0330d3610ac12c802102ce03d40a4815b22de478c05d80592bc260fa0f7c049006610ac12c81ab2822069c2c784c90042059c22280f5129e05248b780bb2b2502fe058803d03ce0b9c17080bf226248940f784ed070e19d49c582ad23ee4e8c1c9921683df0b8402598cf24924894019806f086e469c0fb81d306ca164c0f1921706e611720f1c5930d36078a05fc0b100661a6c0f382e705c21aac27681ef2252445440c81d306a60e241b99137224e164cc188169017d07be1708fde83c705a49cc80bf8e625dc2058c03d03ce0b9c02b82e1016202fc0f190b91fbe437a0f1c2e1058601148989225319e31240aa9249070e0dcc8d3828d242d02fe02b90d100ae00f48f282e103ce0b9c89082c902aa0ce401e80570f524792058c1ef2012402c89090d123ca0b140208155094a0ce437a80ad015220144ea403d8d3610dc21581e705ce1c1402b82e1017e11e4241847d016200f40f181ef86fa0aec9c58283008a42e20f1d12121a2078c1628041011102c612c847b2012402c89090d123c6078c02480fb01ea56442758019004202c4c17916f014e0a5442e805d03de1b0c148890726a625f416a83c709020e2c2d083f8890347ac9ff87b1035e0dd48ed447b870e0e340278c49217243740f1836f81f603d4275802103a306bc0d381958bee4ffa01ec0bf090611e40f382e700ae00f48cb90c9233e445415e804518920554054837300c646741c99198807b02fc23e848308f210ac0f382e700ae00f40ca912121a2078c02081d108f6476c1bb91eb06de0b9c89090d100820b8414a885d0cd61b0c34d805d269e61ec483872f128e4d9223dc2e102d24344020825901ea5644058982f22de0a5442e805d0d862254485934e86f30e4c42e41d180ae079c1738195017e120c23e95a5086e0b840e882e12012402c173912108fa120c0f190d1008216841fd41d1a242078c8f197ef0b5a2ea40a287ad118a0ce449e8423073221720cac0bf08f6120423e8483086e079c173871f05c206544e583790b260de462490b903ee43647cc8f9521ba4e2c0f195b506ca11740e885ad17521a3c0a29679117e1f944bb45ad8b5a18e407d468f8bea17ec3d68ba91dc23b8c0a296672ef511764698cb886f331248724195817e120c23c81e705ce0b841c4837921ca065489b4379817e120c23c81e705ce0b841bc90d92252065615e804503290de62c9837306a600f405f847d090611e434d81e705ce0de485c912f224e0af40b089ab015a11140e7873130610de602581e3051a435c15e836f815202b40e393ba851b164c01e869b05c226ac359844483c705540ad90dc817f02fc0f3870504b20b840f1837900964e2c7d4828706a60e1c1b9837d0ce20dbc7e6828d08ba48741c9922a88bb1a6c215845d233a467c3d886c3053e574a1b7c1e3017e0de49c5837d06e60e1c1a98fa90d1e43641b790e48d1f078c05f837927160e1c1a98fa90d1e128c146468f817e078c1bc8fa927160dcc1be83150d1e48d490e839124551a3e05f81e306f23ea49c58353070e0dcc1be868f0d360dbc24a98012422251448f85a28d1f46b41b7919e86f3079c05f81e30d360b9c38f82e106f2272c1418c49050a44dc007804f217219c488a8495128a4e1c12b829322450de61a983870712445422e913686df1174864919d0f620dba146d19908ba) (ReplayFast.packedGroup 6 0x3a143af8da3040a34ea347c4ed1946138c74395d91a75167e27688811d161cac5fc854510f63a344b08d3a89df04bcb0444eda7da13b42cf8ca518be1a3c31b88772bd64d146588ca701f62e7c3af80dd226a0c74277468fa7da3294657872b10f632c4bd193dd13ad16b60db810b081223cc11745a1a8d2219a2cfc4ed0efe4fb42cf95eb268a03ec44087510d1e168443d86b112e216b2358d85f180d1a3e69e8d3f176a351c61e866d90f63522335c81104ad168607d877f0ea23a5c6a38c0501ba50cc19c87290b420ecc89445a1852a25ac16382b1058a44c489190b904ae2044b4e459f89da4fb431b859f0b42196c33586331d4e061c74b86170cda1a3c74f852b234a01249fe81a88d1f11b4b37466d8c6e167c2d093ed0cb619ac74b86330c2e19b429589731d3d19b675381870bd23a5c3bf8751248644bc26a98b912ea227c9fa466b9d2e03ec60286618a8a52922d0c59f0efe4fb431b87510c66196c2d080fb0cc21caca1992432266615c26885e93172253443d89dd2f46301a2d0d3ed0b42198643d85adb0be3a622d0c65b0efe4fb431b87510c2e1cac921852b10f625ccc2f8ea08b3f1dfc9f686370ea2185c6a38d3d0e56196cb618bb50a03490c29589731a7d13be203912a89db221465688811d6221ecc2f8eb2894b1d5c2ad931e890317bc47a447b821614cc23181b711e2512a22ed65326f1111606e820511da4c0a1fcc3b329410f7e1028f9087a34cc4b0c420184020f9a1e5d29f24a60d74949437b8f660dea1e4d1f7054a475a1c4c3892cc50ed6a2e930a871f0ebc9614379876606ec1b7c8e327e2512219bc033132d0a3600f8027039a593210ec1bb07664d04a2541ad808606b20facfb91d3d07be37a95fc83cf17b40edc1bb0769064631c876a8223008c013821d2b890316a53820b126223a4a4140af9012076a02bc0dd2cbe512a029c75511c500f603d83d128950026a1e93f480070b8400183fb0006015c0f382e700a6448400491e1007a5694170900b20120fc441b80af10b202fe02693ca815f0f741eb80ae8007015c0f382e700a6448400491e1007a5694170806123c602fc0aa814921a245bc00191e50d2212143c380c523ae0de44d089812092222a001c70500c2478c099815521a205248b780bb009a000c1e383f703de402c80486a92cea044407e884f0181044602686a92cea0554868814922de01641e380bb0266402c80484c909c203ac0c888a9117a044408785010a06089c8f487970d920a320c8c845078e02ec02c900b20121c140c891e90f2e1b240fa88a3116e04440878501044e0a361469811232e074c0178080851b18c4418933e83eb1c14422819123d2226c1e380bb00b2402c804825903ea213c42a8631051a00bc8cb837523b60f2418e91de851b47ac02c8353051a465c1ba981102de476c11387b1021e1f3445c858f114a429c0d4428d80b205e40e9838f010205d4450821d116a089c08741f58cce1a648f583770716476c8cb8169005e217a0c8c98513621e0c281819083df211402c804d0862402c80482a9053a07bc8f291d723d21aa4367825f0f06140cb3a88350222030445b88bd01fa25e44c284c903231d943308732800702ec02c8705032247ac146836f23d207bc00188a126d60b520f7c29d03dd000e0018081010a074c0fa919723ae0dd41c991da80070d4c001802f232e0dd419b91da86f31e1c24282a90dd10dbe05d8503304a0b52146c0bb0e0a248c48b82d483eb11e424291e50d521e5c7134191817601641a9825906ee0e2c8ed919702d200bc0c8891505a90646490888f0cda0d0a05fc05703ce0b9c029912100124784026803d2b4a402c80482e101f603d427780c109020f7c1ec80afa3b60e448ef40898d860a7c0574053807a00240f382e700a644b49108089246e02fc1b9921307220e4c916831523e502fe91082e10096633c91f815b017e468c1b29021203e312486d81f703a61eb465e872f0e5a32d465f84eb109e567a05fc04b319e0e1c1b7408985c20b9c8968fdf2472012cc67923f0d321e1c044838703e24e2c6249179055a436c8f984850189022617082e7225a3f7c91c87870096633c91f92210d32468c1b2808927160a1c1b98671242602fc86d8fcd072647ca05fc2a9017d022617082e7225a3f7c91c8295057a0ab486d808923e5014e01e81e700ae014a05fc7b1090a1ba44d089a3123e261c2d187c9078e2422029c05305c21adc145837326be0b9c15680bf0322018489491270726448a0c8d223242a0e4c8fa40bf85c24d7c15682bf0d6e014c1458373017e485c912839323ed02fe170935f055a1adc813805305160dcc1a98295319e13b41738787017e21748cc91fd23de47c424286e903a600bc0b489a11346247c46683910b4606441e59722817f0a5404490d906f2435a044c4452ff501860ad8060807b00240f382e700ae0b8401e8089225a25ac9af408986fa56d49c586b7265100f605f912123c20a3401e91e300c313a407d403d851a01348059009007a434416280610112475c0318fcb03ea5b5a044c2c50be601343c386910e0a0fe44d0845d08f2022222ec6c30dc10fe68b780bb26d6260416a83f9209247a21fcc31d07fe477a01ec7870d22121401e916f07f20c5c8eb845d063e47a222ec6bd0dca1116c6d89a087f3))) (q (ReplayFast.packedGroup 6 0x105c0e28217047e04040fa81271d5a04b46029301132a23244a08ae715ca0eac73881770c0621e475895710a9a1ede0cf96888f6739fc1ff81f5024e3ab43d7d7092601154e38f953a84fb351c0fa81272e7a3ab20fac1271d5a04b460281f51d2e5fb44c5875504fa58646a3427d8f6637241028d4683eb3a9c6a3827d03ea39fa13ec7b31b923a9c3d78e8b1a8e08140938ead070a066c0d081790c72111c0968c0515ce2b943db865904fa2624068934d0f9e154c3b68e9e8f6f04b460281271d5a2b9c57285250a9a14dcc0c8eb11d3e086c71443d187a25fb20fac7af1d160e142238179296a07d23d9c7b30f6d20261d597ce8f9f548cc0c41f5824e3ab40968c050f5e3a2c2fb86592bf614dc0fa8eb08f930374bf6933104491ede75383fb024e3ab40968c051a8e07143d78e8b03460e1499c8e9700de150cbf696672cc91ece1e083fa8f5f04b460281271d5a19ec6a381271d5a04b460285490f5e09a4738812d180a262c4ae87550bee627c3ef8e972b1a16aa3d7c9951282068c73887ab8756109a3b7c1a30b5516b680092f4825b04b46a341ef80a253a2096c12d1cfe049c3b78ead1ce216b40f78dc913162654120875512824fccbdc81792ade0f92096c127025a3ab20f7c603024e3ab457293010cae196475385eb1d16027cc0a8e970a8214a475881ef1d3d1dbe5738ae52fa237240938ead025a16b20fac6f503e91dae0d1989e825b04b46e4844f838a0904a14412d8c06351c5738ae5040a10143b58eb5210e1d1c9e096512ad61fb44c488f71d4e17ac738865913e2068c3ef8e8b02ee627c29288690b563a5c3ab844f0a5204b474f476b90f220f43f984151d6221c43bd8e9f0a6a1cce8e286588b5b39fc1088401286e502c9e08eb5269a3a9c49b89891a8e55ac9f186571ce20ec42f587df07ca1fccc278e8a824f049c6a3876f180a091c399422d8a721daa093c22d024e221475885fb27f23a5c29e875108f221ec75a85ad2a9a3a7c2e485611b92138c9218ea7087249043c096dc8edf04cc1164733995e0ecc399422d90f6221475a85ad045a4f92399c76f1b92236c399476f836e16b4b9c47338e660754037876f048a301403d80791d160f9437d96971d3e16b4210893710f6221475a86611d611dbe39996fb024d1cce0bc8185030e39c475386e98fbe13ca116ceb1180a4ddc3308e9f210e3724116865d0dd108b6097960904591ba61218caf0dd2616473f46e988260ecc212893726ee198474f812f2c861fb4a7a4661a6ee1c443af85392f3516b643d84071d69167e2cf85ac8cb757d46a345ad8ca2073c126459f8ca2073c5738ae5042e351c88291070b9a06cc2ef8407131257d4af789b31d6a1c447388ea702f25ebc3ef979d0eae1deca1385ab1d2e3a7c9ef9577089a3a2a2b7c7f310f63ab42f697af0ede3ac43bd8e9f0a6a5cea276d4431a8d08b6a548e7e824f167c27681270b5a08b43748881040a17f43c993ed01f6301432d95eb0cbe3a7c292856f0ed63ac232dcc0527da3a5c06e86170cb61984897852d2b463a7a374c22d0b5a089c2b8809f252e0ea41d8946307ca14062ee989a845b16b49f68d3d110a351411694970ae2185c31b8d470ea21cac280422d976a4fb469e84091a8a15141168d3f0ab657ac9178617063a562a2d6c5ad0e661ba431b83f68dd31ba45da93ed1a7a17f4af5865f1a7e15bc6a28881187a351a2d6c6e90f5e16b45e5821711020fda2d6c8850dd24fb43d581c51b8e36fc2d688811b911eae3d583388f5f22049f686e9110a1ecc292855b0f6e1ebc6e481c5046e0c6c11c47af903e1ebc6df8e951d1e071411c875f07fa16823dbcbfb1796300c5fe81c5046e08e43af810107fa58944b489ed1102219c40f8c048f6722149f686e901f617f432f86170c6e19843d98bfb1796300c0e282370d6e04bc5fe47b3903e1ebc6df8e95038a08e41fe85a10eae1d7cac58e8e8f5f16b46e38339038a1eae05198be8cc33ac460286611d2d1ba619794970c6e1ba43e68dc6824f167c27681270f5e22143d586e9a92e18dc3e686e8824f13b42cf87af27da17f43d98637110621dc32f8d4915d62ba46e584f1024e50941f847b38b3e13b43d787b717961ecc60347b7a7da1ebc3db80fb0f92372c3e6d42507ed1f269f6887d0ea21f2439983f68f93037489987c90f6637223e4c7b32b991ede74c8dbf0f6739f41fb47af90f65f5c6a447ab90f63aca3b5c40904591ccea128d0c8dd3525c31b861727da36fc37489731b811ba66e486b710f6372a35bc52b0e56207cbd1875f10c6275a359d6132c351ac60e2811f046d1a3e213842307520ff4063422d8ebe23cc085822c8b3f221469d88811d16167c43d8e8917f213b42fe8e8d298636f40e285ad1d0618d432f85551d0a1d7c35994291ce916b6395854512c1167e69d88811d162b4456984ed10f60fec74697d1298636f2276c4ed0b3e2214744459f89da328c2cf8e830c6a1a3c5fc86b11b7a21ec74685fb0cbe14942aa85ad1d091ac643d84ed1946167c74186351d1a17ec440865f1d1614942aa8e850ebe1acc73a83b30d611ace40f84030b411ac6b048101080e4c5c87a468f89da167ca8b8e828b3f13b43478dbd0b3e22047458ca3310239d4b0d83b32fa6278a347c59f09da22047458ca310f63a34204868f0ac2) (q (ReplayFast.packedGroup 6 0x221452249338bc6249c4888643126628f42fd896b144228dc1058583156a27d412293f9110228cc52384b5104a1aca55aca210416108cb9189371272034406e86611f5628cc527863510e65e94523871f2c2d24ce3bf85e312221a1433f894b0efa24cc42f8b8a916f090445b499f84865a5445b8ab49267090c0e2894b12662a14105899f02f22b46b8c93f2933f22045cc84311f6a4eec5bb83c130ce2c22499c243078e009c344864f06a2180c0e2964d0ebe48cc90d880324520e4c18a91fa9087178c55088810bc6249c5118a53003e008c00b80272c162a841ff8885154a24cc54e83c70d0a1a241059867279a586c4cf887b108524ce2188fb520ae294c0d187bb041624cc5484a9988062a622f1c9110bc62b445738af1837e2b5a573c3ff2e125a1432c97f5152a14947f489fe95af1004c614ad18bc6249c4888a23042221ac538d6e9131121aeb428a710cb1178e49389110bc6252c4358873148d21ae4a583ff10d66142538ca310a4a14d47f18a4490d728842f28a370bd628c42d78825002e009c105876f14660e1449894148edf14a4abf886a8bc7249c488843115a21dbc52784031442431c3dd94a92c6227a42f185e50eaa28dc4e793f28edf503c412843126022b5c47088eb125a4ddc4f1884907fe52a43dd8b770ede29c49d68b0895af180c53896850c9e0714b2687e5104a10c49f986592fea05e42928ae708062b5a573ca1d1fd22cf256bc1c52182440c3dd83a90b5607ec1208ba894e310c45428a7121821eec3b797a714b92b464938ad11732291ca5489ef27f62444b428b350cb2149429b853515ae3fa462a4ad1922210c4aa08ae514da52a44f793fb0cb221fc5684ae587fe1eba56bc9110a5e14947f78fe3166925f62188b6b2a822e32493c92712f92b4e2b98fe293d706ec4f594a895a314d45b54a9990561d7c43349cb87661c4a4bec9cb15322a044c38a85295227bc440897c9533272c1bc985914db10c45bb95411731265e2188996946b0ee420549cb939620944ee985f30a62e2a4eec1cf12d6611c5bb49cb904a0de4c238a84934f269c47249ab8ebe46aa4cfca91152e2a840b286350221265e5c2954116c5261e2188017004e008c00f889d2a822a024c2c211278125f69fd88e911c64c0453a4927924e06ec1d9836f10f625f2493c92714e2082c1d983ff27c624dc49c892d0eaa3eac4398b6f104a2efcaf98d2327a20f3c4258341016a0b9c38286990f971f2caf889c493030eec21349278fe6193421895410bea59340d9887b130a16ac4c087bb0fbe261c41293d1124e27840c293fb220e2be24c3cb01075e57d45c2498590f605e4c2983b314ea4fcca4f93e2924f614c1d98af9260a249c4ee8848930310c47da897db0a629d24b5c431002e009c7da905712631f7c0d349119262244443d8b5a922324c4488896a92f320dc48b49119222617c51a49738bd2267a4b0c18727e912062fa848092632d5c4888c0f146924465368961153224c45ad891116ae52cc47b89f126d225ae4408b5892c324445ab86490bfa0714b26843112c22d543fd905692c324c45ad840712222d5c12185fd038a19244408b592c9a1f94a8189e91f561d544b087c715e20f0453681fb02f225ac9f98b0e92d724442d28b5692c324c43328b5a929707148444931922221ec5ab4923880e58c2488c60314da10d42c489231532193c0e290892c9a2d6c3f2840712222d542f293012c6226244c58b5926ee1d549a894a90c1e2c3c85b8b3f2e1e0fb456b4911880e10c4aa08b5912225e9c3dd876f15e1248e5368431040a55ac2028af127822d54490c7df0edd245e32782172b891dbe2fb876e921b46c4815835706b649ea485d44511c1188631386210bc1242689e914905ca457a47ac223027e080ca9c48f385f60e2245dc63b27fd02c638080b0800322c445d80e70002043a387c70f281123c63498483092923b62a696ae88cb118c23295dc815f179c05795fe919b262c3aa95f2917b195c2d99502887b10f4a7548b7838a634a44fc63d28dd226e29a875f3091225e43f8d4491270914c40488b8122066443ec0292ae258d243bd6a10f19217ea3494a890bb101cbde4811875634da3e7c4070cc243d232dc881024d167e0c298a28adf04bca8744ed88c64e3a205c599317209f634f9710825b20ac2d04127824e3ab413e8dc9025a32bcbc78eb5081639fc20283b30add102e13e8dc9025a32bc20584ec84fb20440968caf04fa39c41d781bb0cb509f60968caf04fa1f3c1228ead2d9e04b4657827d0f9e0ecc1228ead220e26544a093e31cfe217475a84170b3d21760968caf106b0ecca1547cf8f9e20460938eac8f9f04b465783b304fa441c4ca894127c6620473f44818fbe16aa13ec12d195e049c75685ed180a06ec6a3910713162634375943b03ce0f941df827d1d4e061cc5c85990902075c21b87bb2f263a2a13ec12d195e049c1d9827c8f670674b23427d8fbe04b46578ead180a351c883898d2876079c1f283bf0bda06ec97c8e8b282a3a5c07d80dd04a644a20fac1bb067a4ee2096c1f5024e3ab49808995128204b475a8407290a0f944c4937726a2182ca548e7f0e2209f46e481c515ce2b94209952b020204bcbde8e9f1ce25a4c0bb8e8b2ae2067cbb3412d825a07d40938f931d5904b613e8dc90f66) (ReplayFast.packedGroup 6 0x3fa125ce23165d08a64c6943b12c1079e2f685370caa2634a1d89890c86005c0138023003e06ec0f3889d14c629e42c184631d2a25dc3f68a8483cf06ec2f693f5030e2cbc1d9944a83b319440ec841104a507660a585ff022217b448885370862005c0138433126219540d4898d2876076412581bb03ce08a452a424b8bfe17b42188433030e06ec0f38ab704531bec256806f076607720ecc5ff086210cc2099429234206cc0eb81d900de12b437d867f003e0a4c1cc91988297044420886511222005c0138023003e04c4498824b0352052c2ff8e9f0452294c54e818713563fdc57342298bda14dc32a8989269a10c400b80270046007c0858743036e5eec114917922da1d5c1fe8205113a29e42c9875f23022a143fd958e829717b429b865513124d3400b802703521944125801f014e052c0db8229136e0814531414b952a294c54e807b1d2d044620885e31222282429b8bfd000a2c2c32c898d2876044451785ed0bfe10c421981bb03ce2acc37d84ad00de075c0bc8e8b1626061c53041119222178c2088a0917fa2c6c0028b0b0a6e19644c4814b0c7a04445948553880e1982088c8610c9a1fcc4a588312aa204420a5ca610a6e19644c58fab0eaa26249bb85ff164228ac5898553029618644e38b290fe6252caa88a92829714dc32c89890aa62c842f291b915da052c4c54553a066555c7178b2882972c847d585892eda154c5678203040a052c7179038945710c431c93ff1d161eec0bc94fe800b19442f18b1b1222282423c857d000a28bc5158ea7931219ea515c4630a6e1c44515850d0ebe2ca47538e2e94574ddc388810b1526252c5158b28800b11e45048537002e007c0e7807b00092ff620885e31d3e2ff45854ea7afea262408589b70b7606cc8448b289d3f159c7f14bfd97fa282274bc18721912ff633d898926ee2ff2717c94b15252ff643c887f16524da45904bfb8ebe54ba208c4110bc6298420885e317f628bc1d981bb126257bc5894bfb8822178c48890431616118c2f5852f14c219544c4934d0e224ddc3a38a9312962ca49b48a2b16423fc458d4a2b880e4f4a4d5caaf12221a1433f877d13562a92435c6df293515b63f68aa516ae101c3af95612d61104671789110ada21ac5fd8a8508221fb45fe881f125217ac5154bfdab96261a435c56d1c5e24445fe886b040a29b45aac405278121ae10284112ca2421cbc793c10bd62624435904316a92ff62b682051c5e24443c9820517fa29c653886588adb38bc2b68911155e1fb42038e9720862a5423185eb0a5e5a14a0d898915521c449bb8ff127a62a92717c56d1222190c21884350b12193441e88791c5e294c55285350cb226244c589950eaa250474b9089208606cc54a84630bd63a7c54e86391d16521c3184e9f8b0625dc213839d08453a5e5298a23126206ec1d995ef153924c62188017004e17d431c93ff12623a2e31c8fdc9c5f1fccbd7875710f221cc4888e2f0cb227044c4934d1d162a0453c93031326080c7428a589d17244443c8e2f0e653a1616b8415107a1a2401383e91d1538be29a8bfb0a5e081459984051c5e410c522456d8ada6202515ca630bda410c510456d886a162485b82170ca22444120856d1d0a1fcc41e841727aa245c3ab8639220a06cc5158a4715022dbc56dc3b32bdd28ae00b80270046007c5158bfb144229e444e89c113265fcc52c83e914b928ae74f898d131e50ec4de8adb148a28dcbbe85e5237228941f48a2a95b717b456d977d12c22daa56dc5ed27ea061c0c28adb07d22bd2742c56d0ca210d42c490b7110d2c062f680088adb3a542188241086a162485b8911160215b4742871f1d2e3a7c4c5898d0eaa3eaca1d8ea72f46212c527848129153a9e5238b6f0bda258274fd10710d53a5e5408bfb150a196440f977296033a5412084350b1242dc0688e9716022a04c2f8a849d2f291c435981f149d2c06883898b0eaa08940bc8187030a1204580989f30be2dba580d85f160112060c2848116113a563f994028e8706dc08585370e865d7a747c83d082e085c344802707d20b5c745c34d07cd3a26adb86588aa710c421a87551f56088c2a9884a91fb23f44254e85886210d431c9060822304445574e7f8a5a565273ac5370a6a28426d1c241038a368a738c2411c630714a314e2987fe5c8a6e4d5d111c526161ff89849b834fcc47589e327a136fe3af85a09b7b5964aad95769b471064b0e4d4784825872657c5352d6226344a9898b12ba17ac23184b5087261a4ba646b3904a190c25a86b2822320c40884ca391fa5e8a602c9c10f1d300e3ef9414890310c40bc818709022dda5fec52f0a6a2cf45698b9497f714bc29a8a6315a629e2486c90d23620d641ae91b297f32624b5a4bcba5460e4c96a48058c06005c00f88050dee1bd405481fe973f5e2ca544b5b81461bec80e4b5986c248425abc431002e009c011801f153a5504b054b5588622cbcaa08b3495f309149fc4ae78fe60a32499ca692d2a27ea493c8252be64fcc4258035016a039c9b896a2908721ec57c45e38bc62bc44214803837e5c0a2f1c5e3124e0ffc4998ae71296200c5be8b8b10fe5f645c24b3f8f8e4302401c803161f221453c48039296090c301864f038a593457c8881110a2e344019369277652ec4f44af9910a2e52573ca3d156b)))) (q (q (ReplayFast.packedGroup 6 0x178c48884110aee081453045778a5229c2208c0ff000a04c42bb84110fe624442b688732f5e1d5c3a1872b0a5261323a1c5290cb226249a68747150115de20889110ada178c58d85290cb226544a087f30c9a5ebc3ab974d166617fc1468b5b157a1014a424411922215b4208857717291046488856d0a5219644c4934d2f8a104237cc09f267115de29487688adb178c5498a97122215dc2b697c3155d15b655285292d7a15b22bbc6850cfe2a944888a970eae1df432687f310e61be4294843108665d344e08a950f1217fc36c828d013e12b2098c00501fe24445698131152e2a542f596b513124ddc43c8aaf26d221fc554413190f203fc0028ad3165a04c459e85eb0caa26249a684118e8e2a12098c0ff000a2b4c5968768822317acabb871117f1001607f89110046007c0888005026210442bb874315522d34ad08a808e871d4c3a188048ea71db440f95150d0a19dc54b832930262a2c3a9873101be44423b6c53702162a5c5548879155e207c1948a8b2d66257c4ef960c8aef21fc208c911022214dc3288431086615ec20888450aee042c54b8aa516ae21cc65796b1155e2a544c7875f0bfe129c4de94048aef1044328857b003e008c0988911022214dc342867f0eda21cc3be91950ebe2abc2bb8b508edb19445528b4b0aef093c73f44118ca215ec00f80230262244408885370bc61a1433b874d0822154c3f9883d0aee464c3b6955115491db637c97b728a20ff4b7346f9952e1cac55445778a6e042c54b8aa515525ebc3ab89c11f9d154e3288886882319dc342874d161a2c845498b1b02161cac8c94229882606c6c659608800b03fc11480051222044429b8651002e008c0d880f7082215ec2bb865913121be42a98b4a8df314dc20983ed0df2037c06e8a588df3101c8b24577802e008c07b85370ca22d4454280dd291e44bc0808413319510a62038868882321fc0d8c0ff022208a400281b1122214dc3288429173227cc5a684b50cb226244c5899526ee25744a088870efe1fb4203935110d2521441388290ec62b1420986f7082248c497485770df2094a208d51f0d2a1a4426b4229800a06c448881110a6e194421884330fe63a54439894b27aa15ec5c68b4d148e1d5c2f68dbd13821e3c59a86d90bfe129a002c5e303622c8443f8911022214dc32885e30862005c219801f0af62c6c00286591616263c2ff84a9094e26f436c86fb014a252ca408b28836319442f189110862005c219801f036215ec1148b0d16360014b5e8b0b165217fc25484a712961bec0524229908a19dc34281b10e9a19442bd8911022214dc114924315c63a3c4434229845219441294229908a06c4328894b110d06c648885e3022206c429b8e950cb226244c5895d26ee092cb598e9526d208a2125d36916a108a61948aea83632c34bfa898b0eaa25747d58a61086203749969619044a183c0bc88490f76164c4698b128223282c0d88a11122204444ff8229142a27ecc4a8879143908a629484312a822ea4b588989269a1d1c4fd41118bc628244888e95143a14a432c898913164ddc3aa9369142a27ec9a8860f2e1e04420d8c911141614a432886850cee1dfc2bd81b1142a1d3439596bd143a490c127894b04a506c64888a0b0bc628242189541175221cc50e85292d621d7c4c789bd2c8a04461f68a0081ff2444218841101fe04444ff81b1142a55045d485e510fe39d4508865513125f144398a1c83631044088891113fe06c42028a1d10f227ec73a94c703cf4ed432c41b19c3e27bc3da94b313f504460888411086a162485b81b113ea17b42188657131a50ec0dd93f5076605e47458ba9289227ea0d8ca150862252c50e87ed080e5e9ca0d8a050bca24845d440ff81fe10440f381b10ca2093a0d8c1e7122214dc088824b02161db454a82290bd626ac55281b1155219544c4937710f24da455749ab8a6e408c2f584630c865dec4c4871126ee26dc5579089082a26ac0d9922f150e25dc1e1839d244526de3f68bfa8edb2444125810b03ce3a7c3b649ab87625f3a114c9110496042c0f384110ca215f4114880590f22aba114c4070451092e12589110e871014bdb424b803e104401181e702623f9c21891790c06005c4d590892c9a2abc12587431d3e201454a917d0906431405483c322ee0e6c11449ab803e104401181e70262244429b917b0ca206cc3a188790afa1db65528b5b2f9e0ec45434743803e104401181311fca24443218aaf0fda092c74f8a9508c617ac4bb8ea684972abc48886850cfe2a943be917e84533a7c43f8a95155217acb1841e7822210444889425129610d42c490b70a6e194432c89890e224ddc0f38b99080e4d44330860b171a3a7c59a84132d260404c6541e7929614dc32c898b1f56071410b860303b22a140f38b770bca46e4584822902025512114c94b0a6e60141f48aea83cf10c431c93ff319a245a0ecc5370297207ca56865881ff244429b84110ca203fc4988a370296094c21a8589022242dc52396b1131e26f44c493772852177c0ec9369149d076610b8e9527aa3a145228757132628920a5c9110a6e24c451b96b113124d345108a23040a1db207fc1d90bda244429b86510caa2634a1d8989002e24c4208801f014e04440a5864303ce1dfc2be81bb0496160c1148a6308c601eca258977072e) (q (ReplayFast.packedGroup 6 0x417a54ec35306aa2a4ebd090589517161c2c68a8783d206a22a8c1390aa11d9609b805c8aa3133c2a846c58d8a3f4cba7876494e30d8cc374a478f5a15fa51bc4d521451ab635697e894671cac6fe4a3189a64292517c5490a9a3cb2515c3d3121928962f3945e8b7716ec4c44a238c02028c7d64a11942215142a08c28942330942a68f2a941f081499946d5884a1b5443349dd8e121cfc9b082d0816300b409d808480bb0174058455193ba11fc4a4896d0aa102c605980b094175dcc32a44438906110a504c79d2c552816204952c940300ccbfc49f58a865422436c02d20e10bd617a886c93e71a7c9cd49e58bd262e24eec69b307d274e1ae8fc6938f0574bfb49b78d3a4efa2d1c35f0b4526ce18191088b3317a42cc44958d3e12521b9c3732fc126ae82a8004933f0bf47ef430b86163ef2066c0cd2dd91dde31c89d28ee71dcc3bb49978856578a2dbc6430b6d25f6325970092f314d460249718a86601a4afc95f0c1a182cb96961892bf037426d953712be183c4ef884a92cf62f433d4933842209c2494c425127e4fecafd4919838a59f408949119982061c6ad48f783a6021a1c1c04f07060a0a46dc8db2c1e311a46dc03709a604dc07347e38fc61c522d3c6390b4d21b61be886c917314a4620486d850a0a0c339801105bd210e96591d306ae4b82402d11b223e0d6488c476d8d3a5a723a6c35b16b118ae3bd862a8d0b0274ab145e3ac36249a2d0c4190ef604bc315886d123115de3bd81c5083204bc315823f0bb65402240c53513825df2208c5db30f9087e06c818d043d092e06d8140845f07146a340ff8c7625e207bc5373009001607b80ff000a24441178aaf110a2a943af824b11022aa2125c81f080e1682117c87b000903fe002887b000a244407f82050e8e4d3447b893713e208bc9b4866302f2120452784052dfa521450e8acb048e55ba117c885045e22045cc422f8e8e23dc4f884050fda2204b118b8c81ff001407f8881150103fe5428405037e4da44f787b501fe211400289110d0a19fc33b822f021624cc4fd84c9110a091c3a68a790efa1d7c12540ffa6d227c44a0840527d22882002c00501ee2a84beb8a7481ef00142f18911002e10d42c4802301fe104458b8a0f0aee28f44a58b8b080e29d4bed8b85216e2d2407b852d01ba104c8b2887f0af515de00280ff0822178c58b81cf04a615dcc2f8b8b0fe64f5418f96088aef29d40e78a0f002e10d42c480270046265c5c2858f030e42dc0d48b4901ee5882208c5e308221db44218243156a2c3c4b583b30376221458d8b6b2892235c9bb93690aee2e323b6c411048625ac07f85e312221a1433f877f10f61df43b6875f100a2ea44fa89fb080e1fb41d981bb12ce21a2402c75f048614e43a18a2f080e104c97541318262109a3b6c96b150a2ddc52784810ea717a431bc3b311b64fd22bbc63712f1104607f85e3110210442bb875310f62ca4a128a4f076606ec3b68917103a2a14213813113b91db65cc877f002e1a1401186770c6a2a1407b874d12e22d423a9c8430aef22042f185772fb62c822bbc8610822220448886850cfe50942bb877f0efa1d4c3a18a468ea7005c00f8c3d0ea64fb4053875f0a7210c491e90e30e8628c420384830cc252723a9ca330e870ecc3e74577910215dc4428b8c8aef2214c2f8a44882322042f18a09142a50944fa887b30be2872125c72b249503fe00285e3122203fc125857708222204442988116361adc59044118aee178c00284108aef24442f1800501fe092c1228241147a29d43f68407076606ec2bb985f132d15dea248f3711ae2cc49bb8ad32c462df2125c4350b12092c1228241162e2d2451e90b730be2e12125c24b0823620458b424b90c217ec44093f9169a092c20389f11282617c5199485133d03fe00280ff08222e2c5a884298bf62be2208c0050bc6252c208883d10f6245c53a8a3d169218e41d981bb084e2d8c098c9e5127503fe00285e301fe04c4208c87b162d04c64a587f3000a244410b8e9527aa21ec742875716fa28f4570852b07665914b50842681ff00142f18b8b11262ca2002c91101fe001409884110a5210a42bb874315a63a5459e85eb089e293c54294b1090200223a1c4110aee085c4888529096a089c09986510e861fcc43993d5107a3a143ab891721025d344e0863f0cb2163c4c4898b0e2225747d596252aaa135c26d8469016600e408788b91292110c34a869f0f1221344be47438aee113c5278a85076606ec24089b28aef178c4888b29129628bc2f6852927b61952214c91101fe001409884110bc615dc214875f16362b4c585968513124ddc203956710fe2c82214c529096a59fc2b684288aef03fc00281310822244429484b5080e1fb4b5c87ed080e14a43af8577080e1d0c2f584630a52190c32a89291312263430487112126170c08098888e87113c5228ad3146115de2f683b32e7515b629485b30b7a1954aad94de882310444888535165a2b4c5a544118bc62c34488841116a21fcc74a887327aa2d2c5a687571d1e2704bbe8ad48823178c586891108222d2c5698b2b0bd6118c3219683131a113c51981bb0fda101cbac96008823178c58689110ebe113c51987ed080e6272098c00501fe04c42b6841112222d2c29a865913124d343a38a68882303fc00281310ada) (ReplayFast.packedGroup 6 0x206005888307021a84030905b06720ac415c808120a501062c386a28017018482d800b0562414c163906900823e7c1c086a1006203e415c80818cd609da005c00b01f20f940d68fc100823e7c01883810d42018482d835104ee23e44808903270e229c4c180cf20a6205483483170b023fb402c808106721dfc13940818266056c0408084819f095c18a404181f2002c1c086a100c2416c16283e5035a3f040aa8041067217cc3cd8fed20de033c1a88aa920ce414a0d6c2e910ae41aa07cc0f90253018440a905a81f3002c42b906b0702018482d86250b0e1854834829b054e414c7cf803f1ffa033c02080471f82418c27e82e90b26135474840cf80c2416c0318128815316242c6825f00c600a431486251f9602940a680ce807f161c2c6837f03da06b2005c38100c2416c40a90690b0202a4835803f001641943c380f905360a9c8298f9f00c6011c094c9c7202103e6350842a801700fc054906b0b9e1eb444380f91f820ba400540f9809a056c27480f9025215ea005c06120b6205483488870e46002c1c086290c4e162c2c3858d07ca0efc1e183f32b5e0d3482c83e72bf20d7420b8db8807f02a4835806120b62054834858107021a8412a9063007e0acc3d688870e46171c1a1872f08573f0c4b642b3a0c610ac83590690c4a161c2e786150b8a419425384f508fa133c7978e8308823ca439293892f1102a6030905b102a41a42c083810d420acc3d288870ea21c8c26480a920c60d0c832847d262a11021a1c06120b616041c086a1085a4e2448089a5304e1b9c7fe847909060d0c7cf442da6ca0cdc2208ffd1f3e11e41a1c2c502c207b405640a98f4a1c8c3a882b30b020e0435086270ba21abc273874f20ca1c3483788710f0a1b8c4d188fb04ee609c1ae8ffd15664162005c06120b62054834858107021a8412a858700161e9444387510e4602a41a1842d0d5e139c3a790650dfe1c34a8f878520dd10b6030905b102a41a400587a5110e1c8c1c0858720c610b43378e570f8e164c71a837f1ff919be83190690702018482d858b0b1a173c2e282c5077e3e7c256834d09063b1c1ae9058885b418c83485cf0b8a39841628f9f095a120c7a243438b0e0d0c7be8e610f820efc77540a997062d8455d87c7077e2bda005c06120b620548348581070241ac36d8343085a002c05445818d861af4829831920dd10b639087010e4a41bc3cd8eaa8687161c3df87b10f7a41641b58ee08017247c1c086a100c2416c12a8f8f0b02161c337842d00162b7c5b0872d0f8e2dec57b887906d60dfc1e08b8920b23ff451d83430b2227aa054c06120b6205483483810d4218942c485870b1a185447c89a112da0a5414d82a720a63e7c12f8063063241bc3c086e108f21c8c44387ad20ca11f483180472a3655d4aa980a892db018482d9827188e3ff47e0837f0d591c8e31385d105360d1482946dba0d6018482d881520d22e0c030905b0702049c1748fc106a23bac1b5905912da1ec45c186a104aa0efc43c89d31cc23e1c4e287230db619ba4b6c3810f621a84030905b04aa221c40a879b13a641a483789c50d7a1c0433748a3890628021c0d07300c20e0482d46e588260f9a333c15704a5171e831803f20d2018482d83e525e60b1415888f91f3e636c829454f83e640421a8c35306ce1ab47fe4315902a41a215cc35306ba2a4a15ac58b0b121a94ad942b38b0e00fc01b90630b8e3f02152c163202109ce37287ad01031214832406186a2414c030808106ea416418a839120bd02068088ffd007602041808a9d06a2414c1d486290ba617140ab80fb09920c5c7f68319062a41bc11f8249049e07f4328806300820acc054833908f215943bf90650f52140c834854f054a608c9ae896c81032a741a890531f8200dc0408f9f054609cc83498231202229c15a8ffd03a621b415c42b5a0d23e7c15a82b9862e3fb215ac5870b1a5ff44368483039e418c02881a884e702047cf82a31f8200dc0308a9d06a2414c2c382b5062e3fb402c80b302d221b40e781d31ffa59b4139416984aa228445188fb04ee5c74333907311120ddc1c5905902d23ff2040c35120a6020415282b920d102061a8905305660c647e0825f0c4a161c30a901102ba2a1c7fe8ab520d21b3cb4396c103ca418c27e906b0d4e13540408e4a956b0d44829831920de0acc55a906b06061e9419c4ab5806e2a74c11890313061af434b8ab48d4711e4241848520c65c5483240818b2641ca030c0611f3e1a8c7fe803b153a0d44829831920de0ae48348697054a608c35e8903130602041cc8ab7a0d62ad63c086e280c31a8c7fe8a9d06a2414c1d485d30b8a01bc15181d303fa323c03082b501030ea42e885c51035018654e85c50d460ea42e9806f03fa3ff40e982a3191e00ec1a89053073241acbab8901114e2ad47e083171fda016404380810272419418082b500c241a42419062956b2a74151839920d65d5c48088a70d463ff40e98ab48d472a742c3858d0d5a3f0401b81af0356010c02881cf1f3e418c15186a304ee24044538ab590da3fb41a8885b862e414a356c0492ffd0e6642d86ac86a30e641c990590b1616341e983509567162c2c683d306ea0d3a543c5870b1a010c54344598c4a161c30a957508b12abe0158aa9806200ec7cf8ffd15172a2c80843998732))) (q (ReplayFast.packedGroup 6 0x134c8168311010e002c18b80cf016a4034818829913b9115e636854118dd10b62c3892b085501ae0a785e10706161c495806b085740241718311001501ae188806a87e7161cb1d845880d704cc0a6814f0b0e24ac005815107e602d47cb9009205a00b434e80e7115e22ac459935d26d626c413c82d3136e0d4c1e3806a87e702d42c3892b272e115c0438015005611e418b80cf01ce22bc45588a526d640347f58fb3209a016c14c80848707053c0a885e1070640921b8c2a106e10e4e7a184391ef50e0e2f0832f070205240a886250c2a13dc0a684a9029e197c7cb901f08fe13447968f2b02463c9a1c0c149029e3eea1bec7d10f710dc6016837086db1aa4248969b0bc10d46001913324160b8c8f343458c7251ba1a1c6ab057e1bf218ec5ff09510c5695b916705c64a02185d80904490c16306860f2982136a163c5612a250b16b2481aa858717c4b2442b9aede178a15bc4b512f64eb215ac0112a510aceb0c872b01ba5a32153c6cb0df909c61058270854b05e49ad42878f064f3442542778656094a139c831107a0fd2134d46103f108e60e28243047107ae0f594ee84ab276421341f5903a18643aa8fab044239dc42441f387fe37920f6d60708ed078eab285b303e9074e4968936832f1634c354169832e21ec6a48169032e618c686419782d221ec32d97d7032d06b6123956c832f5f6c6e541698cb6211412187cc8253104cab94081810228dc85640f9904a082c4bd83ce815b0efcb3c40a9a00a42d42c990a4806f00dc01a8ff8810f161c2e785c5272e115c02384ae81031344518406187263fea020c5870b1a06a201dc5870b1a174c2e281af03f9002e005903705f6002c81b803b0712002c81b803b055a0aec829905b072643dc82c403b801640dc2e885c520e600ec02082bb057e206a020c00b206e013c2e885c507060a1c355881a8077002c81b804120b600ec83486ab189900ee7fe800b206e010482d82bb26be418c2c9803b1f3e00bc2c385cf0ba6171436c8483095a3a1c03081cf03f202047e0804b06160a0c835835306da078c82c40818b0e3a1c312861501a2020479484f709fa058c3d383388103038c6b740618b9e171401d86d9095a3e7c83184830c4a161c30a8beb2022055c0b18fc120ca13dc2688f28808300ec7cf8ffd005e002c81b85870ba617141d481d303fa010414a82ad057e414c834805b0d861a4ca26906326da11e45d2404180763e7c0e9800b206e097431386250b0e173c2e8935f20c6164c64a829d0552414c83486ab062e1b3c18c8345008241bc2918cfd19f21d7c676403b801640dc17d803b001640dc2e885c5204e0b0c01fc6b5103500ee005903700760df4953403b80160bec81b400b801602a47fe400b801641cc030880b20b5002e040800b05c200ec09490690d2e0d9c13c88f9270e00fc030905b015a418c07c9053058a04a483486c30536021cb5b8fec810f00fc0238061010e416a07cc03f008e018482d82b700c6153c05240ad80160b8401d812920d21a5c1b3827912024e2447f88d1007e018482d859326ca125423c82c50992161c5d480ad305e073c0cb80dd2c523f02054c03f00862a2a043c54f2d9501063d0879703c900fe030905b102a00fc7cf803120d21a5c15381691202240c4538983015204cc0438479090a010403d90651f8221b40f68fed20d603e437186c310b503e63bf87810afa14548374087a0d23e7c01882a702d2240c4c18697010e41bc35e86e6810f41a405481331f3e00c415381691202229c01f86290ba603e47f68059010e40440e78251063a08fa07cd0691f3e00c4153816911f24e1c07c40a99f3e00c415381691202229c458803f00160b840d6906503e641bc054879d1f3e11e40208fc104aa132407380b31fda0544aeb425588f20a942bf41f39f3e00c434b82a702d224044538903130606b483288f9270e1af40f981ed156d07ce042805901f23fb20d6c4850153021402c805b10b63fb201fcf9f0062002c030905b035a00fc14a82c7056205a483490531202240c02d88a7130602a483284852ff602c483583051f8107b62c384790906418c2738456835b00c43bf87a520d61a743d49069054e05a448189830f361eb483790650d7a3fca01fc081015200fa0b4c00b05c201840d6905a807f3e7c018800b05c2018482d803f02d206b697986a10d2e41cc407906882d3419431285cf11f224049c388a701f23fb428e805902722fa45f78531010903e618f831720de1cfc82940cf8d920ad2054c65d20210206193800a807f3e7c030808120b5002e030905b007e002c7cf8081854e0c52005caaf007e0a5400583810d42018482d82550c2a171404083390f4a1ea444187ad20d2197c2c0829b03e60acc82980470151020630a85c502ba058432f403f80c2416c040803100763e7c01f8ffc8103018482d8081102a41a406780f906720b141588f9f20a6095c48388fb04d2608a07cc38100c2416c3d2906b12da0fec1fb88f906fe0dac1e3891f1ffa168c82c40cf8016033c7e095c705d203e43d2906a81f3002c0678fc100c2416c040881520d21714174906b0ea24fe42b5815d029e0fec8328f9f1fda0d4c24297fd016601640b440818016018482d88451106196c0d68fc1019e0ce41628f9f058e020483440cf8c2a17140ad81570cbd) (q (ReplayFast.packedGroup 6 0x271e4ca8941138b101c21149bf9cb60c9409349a1825e113c5d48879136e14dc32c8995134225043d58ee6936f3b647b797a71ed926864ca894113124ddc9b4885d1dc910463288e0d12f6383c9b483c1080e207c88089e913de58c41d88fab27f617ac6d786591bd61bdc29289bf014610423b0c5370cb2262498b87630ec2262c7d5881f0cca212c3df98050d2d26467b586fb144525fe29a950d1bfd25ee7078dd32f4e383248fd583127d00fe355803e920355ac77147e9a7ae501a303c523000906e62a6853519ae2ea45f08cec836b06d40dc8c0f1201000623187110c8214348e7860d0c16181c05e84b70446212c4bb80010e4e1fbc3f4897e9213177c2e683bf0dee206a481d7070c1e5db2038c72100e124063288cfb199223f410b8413220a177c4808cfd0b424f5474a8ced0eae33e429a89c113260fa465449018ca2101c40f9369220258c44f483a90bd63eac4df8cd691fb31ac64186dd880a3e82246c3af121106e660781b5030631ac67d8cc9197255ac1d58c832f4e33f474a8cf92f9e2ea4a0086590ca614d466b8e2b19d906d60c18c0f036a21fc67c87ed080e108c49b893f26ee4fec43496230ca61d5c66b976319d906d64398cfc8307060c7aa88fd1af5060e43d88811eb25f6c7ad406b884e24f4462893b287601ec246944b03aa051403586dd036a06e40c198a091ff0eac1ff95f727c616d42d983b5126d23f632888fd1e020ffc4bd885f1eb523f67aa88fd1bea240476783ab123e2ea4be78f571d2a3d6cbd388fe920324047ad890307d63d62481cf55080e1222480c8fd1bea3d5420b88731d2a3d647ab8901175206c42a68101300a240a4bdcf5511fa37d43f988790c563d5c7a6896d8a6a24aeb848658923f24047ac891f10e63d6a48fcd7b07563d5447e8df5080e587c9fb8f01089e338a480c91f12023d6a48fcf5511fa37d448f8ecf1af624ac8838ce3048239f47808957904a074a495cd7b075623f46fa898d132a50ec4a098432f7a4f8c67183fd31223c0248fcf5511fa37d45a18b412fa2303c6714909a802195a481c3e91d212406bd38ecf11fa37d45a18b4130be5f4467148fd91fa35ea2e3c6f5013e171a47ec9031eae23f47aa89011eb6625447f490391fa3d544808f5b140a10243f69485210e5944ade8e4b131217ac3af95fb1e523d34a868ba89203101448093e71e0124063f988fd1eaa21e47ab97af0ef63d3429a865913124d343a38d7a91ff21fc7ac48fd91fa21ec7ad48fd9af608143c988811eb123ee0db8409103e5f2c3df87c5077224dc49c893b220650b49a690011f5650ec2d987eb041a083cbc297a31c5a50743808059005e53aa246c07b091a109a46dc81f11fa442a46ad5470c0e255a435c5ef00fe21aa0fcc5fd048607140fc48d18c6a51ba45ec2e721fd1b9641b86e4877b0ef4959890905c649da010c0212cb522c68b5835f22a522b62418370910710cc21a851b0009158e2198435000a158caa4486d998a33245128cc290b71dc4002827481fb190c53740218042004c07e483186ca47aa407c015004a06ba3fcc01b001e06ba3e8c003244d1f360c7818519911f06ab8963c8f730124025890c8ce717dc33947a78f2e60423d0c003241519ce31d94e108ba22ea1b9c18f030a33f2145c67306e60a2a3cec021002603d23cbc01123851d3e061826e8e4b0d6481d472383d2010c0d346738ce619d4a2082de8e1b011414147038ef21fe4bd743c98e060f248f847038e06489414b91e48e070a6c14f91dc8dc71e0489846e1a35246ac3c091a68db7278447482248d9f478c911835524291af60e39776868f0d1c3dc46b58c7217d49ff46af8ad21d2c27c46a38e9618f4bbc469d8bf6197a34bc69926fd17c660d94a8881b17c46d88da71a1610346db985318ea20941ff81d31b4a21e46d9866f1b561dac3d78dae8cdf586c2a0958483a70ffc9d681d32f7910361058641104a1fb42069503173e58c4c4989e90b5e17ac2f293f32be625646d48daf02f2132c1c28daa8be306fcbeb85f08cd71cd44d888d48be32b5c69345e38c7256622e3c60129a90c162a2872b0609168e25e89908b131504a714581a916212a2a7c3bf0142535a273d7070846601410184e689ef208c381884a89cf0404a7644db880e5802268c3c32ac607dc0e2824e895320f41f3449587760edc63c4075844a08840ea802d0412081c03c8075267512262118937127e12169bb93fb117911fe2a280dd0e560c14b0c447dae421072216d4b72e0d032e06596d088570ba446d43f3a3ae477c1cf91da877b242417382e924b50e0e060826e87030ef4c4342bf84221004b9f40cf8ba21c54a1c40b1a0ae50fc279408784860714c25406b8bde254ca1d953f0911010634d8039088100de2f083810706053c2f0815102920534035803700a211642578041102a07fa01bc58702a205340a486250c2a13ec01b82ff26da4d7c15f84ae806f0c5c0a7814d1f2e00dc0a786150292054431284fb0622002c05a84c90266021c067845908f2403402d814f02a204cc812900908560a6405840cf806e0c4400580b509920054067900d00b64094804842b20520a6424280b181ce22b40584087899210ac01b80b501ce22ac9b58feb206101ae1c1814f0bc205440a4814d0b0e24ac1f9801500d610b47cb90252012) (ReplayFast.packedGroup 6 0x2bce2c994c895db179432b898b0eaa26249a68aed11c61d1c644866f190d2bb62f28657131a50ec4c4934d15d71d1c4b08c7a95cf2efcc3293f295c7037423e4ae183760ecc20394be95bf101c10e4ad9877601e421388c702792b5610284012e452b4e1fe810103612b3e1058e289597105c0d848cfad46233cc144ac587661cf255ed713084d2aee09796412639025e2b48217220a03ac2e685dd012e54123e5c20b104a0ffc55493e303a624dc49c892d0eaa3eac5df83cf2be64f4442583410e0a02d439387ca956f109ca4f847e956b617c7bf4ab38f1a26e44dd87111f56528c285406b8a9601aa557d87f275d2aa6bb78955a8f2109a435c86b00fe4e744aa4a9d8f7653e2549c5410a763cf2545c1c703fd23b670488ed1ef92a1e4f793fb2fd929be2a08768947704044b84a378a5214ac7bd49e793ce3972518c72b0a8a257a511cfab0eaa62ba4f5c53d0a563cecae48f6893b352a46ca49b784165c3a4bfc60f04163c542a0872b141525b67a094c31e7d23562f784630ebe1fb446a48eda9863dfa36ec8851f051826b0f8ee084e30894735814483735db4a359706836b100cb914115ac5e55c411e403584e206e408a81b5006a0ffc3048da317521edc752857713d65aba304c3ff0c1223fc1ff81c50482047c11b82130dba09040e2820b309605e4b8d46dd9dce2bcc57a882b2202180c1d4909e806b06d408a82710372073c10582e107fe23fc36e88ed175221cc3db8f81104a15dc4f580350cb123b61388da3037120be5b38b6b2fa11b761ff83270c132ea43b087b71f051046304882f29d607042348976836b045443f841110f20ffc10581b5065e2ea436e8ea90e83036cb9140359312262c49687551f564fcc111884b27a200d4335c6990cd5104643c84108cd70f3c1e687050cd660a2208c183022a06e4138887f036a0ffc105841107820cd45d486dd1f0a15bc7b797f51312262c4ca892d0eaa3eac4a083cd27e64f44a42833b02f21eecc588e5c882323fc1ff8ee709123b9215fc0a309a109c60c1811503720afc13883ff15e2382c70689a1104a082c9f2892d079e060c099874113161d547d582b884e321cc13842bf90f209c615f841104e2382c7078dc3080623b42118ba913b224fa138c40104e1104615f887f29cd0afe20882bf175225b44db42bf946e0afc1d888ff078e19445188a3b14462bc4206897f1c1528eeb8583ef2efd28c651b8af11462151c7054a37841619645cf89892dd2383a15fc2bf2972383a208c20b078e194419a8ba9049e180c43f8a23082223844c489d707ea088433d93d1078205e451887bb2af2536a518caf11bd510469a6940b0821288e7c294ab1c191a1e343802894034cc432949d9a7f61d024e3cb6d16de5f424dbce0b1c1e15345cf496da9563e0c2a68e8891fb027c83641b98372614c08a41b9822a060c4db8cf907fe06e467e87f311fa18ac4b68cec837320ac3f68b9f2cf606e24dbc1150ec221e467e476187fe217a36ed46926a1086e1059706836b20ac4128f84829714dc32a4115830606d408a8d610436346410b81c5089e104c11f8ba9020204bc6c285370296364436e8d950fe621ccac78d930eae19644e08995132625046a0842707d20eac6a946dd8a6e1fb420386612c461d7c4c489ed2d3e5dea0a5c8791b2a21fc0a58d928437101410d8ba90dba3644bdb8d850ec2421cbe08d948ec32624afd46dd880a21e46ca90872f6e26246c2867b097a568c6b7421b865e364410d8d95082a1fccac7979f10e61d5c6c28d930a6a2704bbe83271a81086e2029087126e52141958d2c822b06d40c186dd04363c5408a876117521534afd8989131626549a6875512821d1c6ef81c509ce39e4be783b1064a38f23b0cf192f3e3c2429a865913124d343a38ddf264a08ba08ac407022a1d844d0cba90f6f5c24afd41158fda56f44348ddf13de0454ac147618eae1d7cbba8f0884371b7410d88791e31086e3b08ddf065e2ea410d840726d258c44f785eb27f63bdcbfa93a11e111d861028793043721fc78b41158a9a151c29a8ba91dee38ac78440eb81d6130410d81152f291b760c181b50dba19444d08761136e5094227841331962ea4080812f13d61964c02899512822324002844f1752104c0e2821702ee180c1f48ad90f6e55ca4dbce0b138e2ea42a695fb1312263c9bb89bd136e38349b497cf1c1e0ec46d787f3064a5ebcb7a8dc2936f57ec4ca8941136d271e3a08989132a263c9bb8941137a26dc70693691c1e5e7c6ff85350fe65ebc3ab8993064e370a4dbc423080e21cc7074761934219444e39425089e104cc658101025e113c5d489eb0826071410b864f0c06280432c98051312276438882d70ec21fcc25497af2f421d5c2f084610a1a3dac4048ed88ec327ac32c8995119225044c58755038a26dc3b097cf2d1205e4a4582210c1a5a041d58ee68ec32d945b48ee31f061d847c04a0187da60144ec49eb8a9a14dc7b549d99d4a202473649d3b01e19624e3c1831c16374c1d597cf175250043a0c6530cb237ac29a8be11bfd1ce639c87409343194443c887f0822085c0e29425089e104cc658ba9020204bc00289a102ee271c32c86570a6e3ccc5a98129033e026cc4749c782ee00142278ba9038a085c43c8603132a250446489c716e63dbc09485370f6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x509c40d8f9b064e0f9225bc3e91511000643d8000872b1b64b56402b86f23082000c3df000200aa13cc7f30bfe1bb440d402b84f200ac2f28657131226344ca934d28762504a068aea84f31fccbd788730eae1dec01585e50cae26249a68747190e179432b898f137a26544a08989269a1d1c6408c892efa31dc493832518e900aebeb8c8480030f7c000802b04f217944398657132a25044c58fab0eaa2624496898d0fe618ac3208583096e290c51f8ccd19e234145d6820b07fe4f8c41289f5177e4f4427b970710960d041ca83970d2e119c2e144b784f217944398657132a2504a0685e50cae26544a0898b1f561d546678ba31206249c650832519211106a41949f2f7909e60158ccb07fe082c5d5825310e62b3c3a084231a02034c06c8cab126e24e441293cf125a3eac0e9884b0f860f3c20c96a3122a0bec9ae827923bd00ae20b82530fe600ac9ea40f383760ecc1b795ef1e3501de21f8f1c80ab3bd478d8ef51df23bd42988f0a80570c7cb1b400190f601dc1ef80550bca195c4ca8941000200aca068ccc80570f7c2f288731a0a1fcc9ea8757082e085c5228a3f1486290432b898b1f561d544c48711131a19042c1862b220a33c40d98327195a288c673809701d6336ca82852f08c6473c015850d0b86183430584b709721fbc11088492f1205fc2c9889500b203ca000c0010bca195c4ca89410fe61064439862b0882503466744418fe6179432b898b1f56263c4de869f0eaa26244968133064e1102493c3b1084d22be1ff8ae68d3f5dbcbb68cc7103a553cbbe44419942075e105866f07fe249c41283ce80031fcc9ea8757082e20f410b986d10e6179432b898f137a26544a0862b0e0644143ba80050b9a075c0c7800119e632fc086c53527ae1102000c417042e44142e681d7031e105c10b910503661fcc315800527aa1dd43818757107a61b42f28657131e26f44ca894113163eac3aa8989044e04cc08682e107d2289c5148cb70a6a2bcc0008cb5012e32ca086c217220a1734002986d084e0ea41d8810d2efa264c5118ce10a8e025c66a410d993e0f949eb83470219075e3f9862b27aa1d5c43985e50cae263c4de89951282244c3dd81d719e614d4220c4272f5a1e3a0ebc9130bca195c4c586eb0b2e1a7c7d5875513121c44099948b044a0884bb6884b00721834104872b01ce22bc4a48441239e0c9c653405587be33fc02a81d710e634020ebcccb07fe075c9e6976e88ab0ffc568405580ee0f7c02a8cfe8503085c986823b0ba6032202ac8731a021fcc9ea87570c5633bc02a8ce50e5614ac22a8281031e2bcc65d89bb134d1156295872b2c9e239a140c4b52916089442580e313ae32ac38883e90a0e32ec2d891b880ab105c10b91050fe618ac677988127aa1dd438188731a021d5c41e8a39147a025c075960519b254148dc853108c603bc65d93d7068e4f7c22a8281139a260c0bc815d00a9273647389bd134f264c1f48caa9307522c110860d0a0e25947d5976d03ad22d61bc8f1c90db0484a1746c1830e17a49fa858111b21c7c37584f9086e279235fc327024d16fe3958581830e17a49fa88d90eaa3eac2c040c98c7e032203bc87300ed16669d28cbc80ef21ec03b83df02665f5c6448c8718fe32142f286571312262c4c7892d0eaa3eac4de859918f6082c41283ff057116663f9979f2f5e32043ab977d064e31da2a7d56b19750ae615c83ce887f06ec56d43df830e1d4a087ce172372375a086d6790d1901de439807681730eccb8b407780ee02e4087843f07be043221fc87b1c250f7e0c385e92372269c11280e310f609aa1c9d543109509ae6ea83e91b89043e03b80b9021e0814a0f970f10f6075e1938caa821f08140c3810f0442061c2f488e528762534a0e85992bfe0ea41dd87bb10f63984c4c8f44821f06dc0c385e9040a191c09987f30b1e160caec91b907be08841fe87bb0f86238447288e710f6563c9a6943b129a26f43ab9511283a075c4f295ff316a0eec0198437010a22a44c180f9021e0e4c774854f1cbd043e395878a81f31b9c35f86c112ed01de05c807701f2043643d8c8481f317a40c389a7030e17a44718de31bca1caca45884b13c209ac9fa4077a83e043c21f85bf096a0814b8785830442088c06b80770a56134c4368ccc80ef06340bf807715e623bc3a34077896a08143238583199a290c51f8401104a03e443680fd0e0a0b440868076887f043c10285830b7e088c21f84d3099621b46668cc70a7a5724661486d904a43b44eb884a887f081408785bf044210fc2da85e70b2221b467895c919b521b6264858f15e659ac47789e1139a258c66395c910d916fe43d8d00887f0814b87810f237208843a3873d080a23bc1d483b1125e3eac5798c99199a32b465e843984f62b9a087c2050bd2061cc6382211f2223943dd943b129a5074aff83a9077621ec71f98991df102e609987f315da179432b898d2876262c375875513121c4457b85292e7a043cbd889e50872061c29485e52c4a5554c5a85bf0171043e2f2865713161d546448c870e562bcc57a40b993ca061ca24843f03ae0eec04288a1116a02e40874af39f5625743958af295ef179432b8989269a2bdc2a087472f7e380a579caf32cd52bde2f2865713161d54bd7877b2e7a380c6408e05030e1cac57ad48b1415) (q (ReplayFast.packedGroup 6 0x1fcc32688730aee106443887570ef21fa40eb854d2f9e1e343c783a90e3e1b6440d87bb122616540bc818f086e5a240fe810100de4c4411f88f52cca186c314862d042a03442f089d509fa11dc577809b276d075e2f28657132a2504a068c090d3e3082033c001050e043408784190aee0f044a581c50bca195c4c789bd132a23244a086030fe6075c287854d124a0a94438862f0c4208fc033810103da050c3dd806f122605e4c4749258846249c1ff8ab08a1f108c49383ff17c9075e1e0894b038a179432b898f137a26544a0898b1f561d544c4892d0c82180c2c1843903ae153427382a508460ffc1928acc887310643f988710c4211842138423073a0e6c4bb41d78aee21cc1e0894b038a180c3f9864d0eae1de43ba843903e6075c1928bf68873308450983ff12490a1e0868001050e10e4774850f1fae3842287cee9031e09cc3f988730aee10647c38f7110e21f1c3ab95891b8246e44b28f1b0b6206c4080850f0c1a182c4cd948291fb3eac573443990e60f044d38e1111fa10e24d3c8731f0e0f045bc8b7d0c061fcc0e285770832043c78d83ff134e21c431793cf047e1eec09581ec934f313c0878f1b07fe10642bb81c507820d4c5bc8b7d0fe619343bc877506320c4c18f89251cbe0ce41d882e1159e036418182fb231926661ca93d4850f043400082871076266443997d71305266643989991dd63f5c7094999afae27d241dc8730fd20fd21bac3b106e920e610583ff08811fbe60e895718211fa63f98273083221c41cac31f03610dd61d58e34859f152c0a14287821a0004143887307820dd416783951e3a384c73084010fde1d1a1cac40d2fae0ec44938de1155224dc49c8dc505f60e521bac10d00020a1c167887307820dd43f48f1d2846384a3f4d7d71bc2082c1ff88250372108c6e2878b926e24e413d8395925a1d547d588ae859f5f5c4d341ed8fe621c431086270c9a07b2152c7f30eae1de43ba87e8850f10642bb8873021e252c0e283c10c061fcc32682a510e2189c40e862f107620e4310823f00ce04041ca82cf06ea1e2c10583ff084624dc49c893d125a1d5446283cd27e62f2c0bc988f00de050c29c82871ee51e2e3f988710c422074313864d162a3c7471f83b104aa1eec0f6c81b04f207b21cac375072a108c49b8939125a1d547d5878b04ba2c544578b808f170a547cd881b0f764f5c190846f0afa108c49b8939127a24b438887551f5623144248f1d1ee63d141058acf079e086c29c98c101a64a844ee8142872b11842c183ff162a3c747858f9b0c86206c3dd93d7109209542378fab073a0e6c77c85e711950dd660e83ff07290a962bb894b038a21cc1e086030fe61d5c3bc8775054a0dd41ff839507fe0f04301858f159e108c06880dd127224f43aa8fab137a4fcc0bc988f0f16206c3dd93d727a22e023c5c6d92d0e1e3c3c585250a721c7c27c8f4e872b289c6284375983a2c547858e3f27ae14e4493839510350a963ba87790eae15dc4a581c50fe61934152820b07fe0dd44928741064a2b72492c3c10c064f5c40d984f1f36108c2c589390bc21d5423b93f302f256021bac7750ef215dc4a581c50782180c3f9864d141a4f5c40d984f1f36162c3fb85e108ee0dd4ac042a58782180c60e8b151e164f5c29c881b309e1b647cd8ef90f1e162c23189b913761784388875508ee141c1529580821f105c0d887f3063e4f52086c001021a24944cc88731b4617940874a898cae26244ca934d12821d1cbde8dd6948b1794439810f8cae26249a68747021d290e1d88e36933300046d189990bca28fe32b8989132a25049a68747281a378a4ccc8730782180ca7b84878bca1fccbd787030eae1dec3ba8657000a26244c5898d269a1c443aa8fab12a61d1c5518e171c064f5ca13881b27be1b643788def0a5e473c231860d090d249608680011b4638444928da31c2223f443983c11b46384421ccf871e3610043a3873d076223bc1fb8e5f0eaa24bc7d5843891fb1fccbd787030eea23f4492cfd71dd123f65bc8b7d0c061fcc1e093d7284e206c39e83b11f36397a340c1792f31097e12088b7038a180c1e0947f3096556433c868104be09740bc88fd07924fcc5584369867a26641b48925147b16d42d983b494730f0430188b70482252ca3f8e710cf21a0412f825d15721bf41e447efa69a0ec487a44b987621cf2086c0011472179432b8989269a1d1c08641f38e5a213454e878a821b04344398da30bca195c4ca8941124e0cac3f7410d8bca195c4ca89410846263c4de898d10e6368c2c1810d03e6160c2f28657131a26544a0898f137a04346d1892706561032086c8731b46180c3f997af0e061d5c3bd8775000a12e4553810d1c0912e63f997af0ef61d5c21383a9084619046d18603124e0e6c1ce85c308c212e4bbe89931b5a14942a3809d313637a225cc4b7097128e600097d71471200e2028802947321cc6d181331c2627d46f08a2987fe289e412820b084624dc49c892d05731d547d582b893eb269c6ea89e5831e0eac3e389cd884e562449c49a78fe65ebc3bd8e010eea1d5c3818aa1153e180c1e093d7284e206c9ef86d90de23e6c6f68db10a625ab449349839c2637844ab8dd4912b10346da4487890e08823f7cdb11b6a369434fc18f2c5912e63f997af0ef600143ba870327ae) (ReplayFast.packedGroup 6 0x5f5c6f34439935622dc359881f146a4da488089e911c610e2585c81f116e28d47208a458762440251ac5c92d2a5e9c9b4840713d22cac471c75504bd1ace12385c92d2a26ac2c188e3104a082c45b86b317225f440e98ef08d672d3cb0d86b313c639544a0892691c72c94c6a4865ac3e3baa385d447260117c63a38de68b7f17c4201881f26d227a44f88fab12825db4a428ca50662324a1c7cccd0b7e31ea143c38f050e17ec0d68a450e163414667820b10ca50dc6444865905617241228cf327f22a645998ce88e1706b4143838f148a2c2c10588e3080620acaf28f9111c223943aa842f125a4ddc4a68939079e0f3412d870b0f6217a443284210fd628d2585c1ad050e0e3c5228f21080e1fb4c6489611616235c2e493772c463c3a522c5fb30be29141058a8d16612cce07e89e89663207c322858329864da464389e90b9209144ac8cf127f212d46734a8d82662cb2522c5fb199a16fca618c7a8b7f17241228cc727f21adc662438f835a00041c78f2506f234221c7c1ad050e00041c78f230ad70de4683438f8bf600042c1838f19a2082cbeb856b0b92091467a93f90d662d3a1c7c5fb000263242b5824527f216fc5a74287835a0e3c5228077850e4c044c4898b26ee1d5403b94a9199d01de4718076948b0004598881f148a101c5464b318266617c5688a2919952cb62018a2695ef3c947c58dc91a110e3e00081ad16622cb479282871a120e3c57b4b3181e6341a596c13314523c7c21f8cd09657207c5908dbf1d992b063e397cd2ba9053630183c1029a55622c0c7ed0c8a52cc0df934a8a03102410298bb2e0605e40d993ba835b2be459580010a0216044d59695165a081484388e1035a3d8cb87832702d106b63f695bd0eae421c49b84070ebe521412386630e7a05e41d481ad03ee4eec5608e53012a070c2b09306965f063c57a4b2dad2a224c6fd832b1b6a0ec4880860f064e2af40b44b2b80022be4280858116562be24b0c5e912c12cae20388931616421cc648937290a0cac64d4b0b880e2ac464445819126386c2028747269a24dca42832b1cd1140657c80011126160459f818f0f8e562449c91b90bce2c2c7eb82471be6249c04f85711b6e1404c5f4b0b9fae15aa2c0caf90b02530c40f889316164404587c3b1065636ca585cb0f16152c869b4872b19452c3eb4a8893103e4da488089e907623eacbd1976d301a0c940b44b0ba986224c585985f190d2c36c2f8c789617224c3a84b0992aa5db23a8c81f30be4da488089e907623eac63a976d064a31da2c0caf900021604beb82472d2a224c70c8ddb1bfa0f0439583e90ea2489c360c3b1065636da2c0c89300025f5c2b5ce1919161604395872d1bfa372c2b580f10d812be60008886881720a42054af79de63e2c5cb8b990bca4c044c4898d269a50ec3a389611c365f446844af58756616a579d3770eaa2bbea45935095db2d547764aeb840a2d5420295d91a052b766428c8b1246322256dcacd198232fc65d8ad1880e5aaa566c3b3156257bc55cc4071dd91ff63fe8d089563061c2f480b89553207c6818581108e0fe2546c5e52c624e7c1d98d06948b3e24c238cfe9487085c2099104947f1eec86048c7918e5232506c3ff0f6d27d63e3958891fb152cae048e9884624e47d58937125a20949e783cf10961f0c38293548e931d5449788fc86131d2418442918c1e081c42589e113be23a448e822505d60bb40c6829111f2608a4eec54301ba3a6a1c0c19f070126e649c820328c9240e3aa8fab1205269e37595fe93371554a67499787725002492d311069922d60a78252847b106411e962f000a1f0211ec4190c5604bc2ef823c8fd31fa49ea483b883221c23f4c4170bbe54aa340c417042e0f9a317c4dd09d618c2316c01b0386569a310c3b1273d121e1d58cba800321e40004287916a34020ebc3b1192d04362f285e91909000643d800080cf1dec00293de80030004086828700ce121c0eb8a44890f0434000828700ce075c2f28487147d16563a398548a1f1d1c70b8dc71bc636cc13d88ae890f21cc1e08603090d075e0eb883a896f109c21cc3ab1485075e0eb83c11296179430184b70aee252c0e285e50c82180c3f985830cae26244ca89410846109c1ff839d07360ec458c8f0d1c8225dc21c84630ef21dd477d93d7309d12de20c8577038a085c41e81b102ee61b40948101033e195c0fe899501362504464871d2d11075e2f28657132a2504087940d183d019e143810d0002019c12781d7096e21cc13987f30a1e21c41fe87b68a1f15342f28657131e26f430187f30eae1dec3c6878f0db21a442f2865713163eac375875513124d344c686410b061d1cbe787b707520e741cd83ab1036170c6ec8a8d1ba21eec424846308d2244c2ca860f02fe265c11144b78bca195c4c4934d10e61d1c5ee91b91799075e2f28657131e26f44c4934d03ae179432b8989269a26544a084b70bca195c4c4934d13161d547d58995128221cc3a387b7124e0ffc6f28da712060c946dd44b788461d1c1ff8bce83af0f0430187f3107a1054bd787570ef600140eb854d054a1e34130986d0006080c40184b683af1fccbd787470ef600144fe8bd50a6a0a92033c287021a000403381d683db1a0440d41d784e607142f28657131e26f44ca88c91282262c37587550c06))) (q (ReplayFast.packedGroup 6 0x22641e740bd8002333c7928b1d163e0e8a015c02b175d01cebed807281270714121808727760f0c5f14073817a00c457c800100e6024c2ed411586120512049d639084624dc49c892d0eaa3eac481847f02d21accbeb8ddb07820bec573407380e6090c0c6809307e903e64938e3a8127090c2fd86490782021cc398179033e55640e2845516522c9472280f9022a0ec40498065264e40642f086df100248920c6c1c5078662fcc3a93bb013202440bc84551dfe03e42f3987323723afa07ccb29164a21f2039c073035a063407c8dc10f8e33044888e3a831b06b40c6820b104a06e41928dc10f8e39ca0c6c3df19a1051627c84fb089254c207cccd1028a3912039c0f900e505160c3891080e70f7c6688a4d149232741058825159e0ffca4283b10372036406993cf126e24e449d87bd0f8624b43aa8fab121e0f3c5df93f310960cfc39096a3122a4d749ab888f12860a3c03982aa81f30efc1ef8cd1041620941ff81b908461e2c65840bd81fa00040188af9074e308c1bc8bb1104a082c05e8c172b76272451e89d6817b090c0e28c23104a287450d8a17143217ec32485830782021cc3980c72ab205e40cf83fd00de55c411b861b0c52085434e80290a4a024c048806313aa30bc5f987e50fe21fec40085e70dbe52141d8967125ca4afc848896f253624dc49c893b23221ef43e183a1126a3eac2e180bd09ee1192018caf901fa000407c8031028a31547c685a51c2e102410294b311de4d343aa89372e0e049c19294851cc905ae204818f3175051600080fd15f203e4018816b028a16940c684070fda01f4102822d0e7a06fc84395bd07624c6445f88e112b61d5c3ac875b15862afc729860b104e087c1388e4f01ba1514a38930f09b205fc0838103087909c62c18555097a5d8c28d8e4908c2179c2c0407d8fda101c6da8b0f290a1f3c49b893d1c0a4ddc46288690eae09c46fd8545261e5994080807d264237c2138c51f2ec6040447e8df084971d0432d418d864a25d20b5c1450b4a386c102874711de1d54b83812709720c94734414598b21694c318bdc8063000457c80f900625f6c2d288e2820b10142114031afb603e457c800100621694beb89e51bb500c607e8af901f200041fc85a500625f5c6db89271272240c1f48dca80630004beb8353006205ac5558aad052a1cb44818939118226ec213842307360e740828e072fce37cc2a5878d04960a443ab81010566147c6fe41059376230406d817f031a160c32185390f1a092c0a28505020a042446588890bce228447b4031806205ae1928dca80632aac556872d01b6240c2c88225127223044dd860f1042208c47088e511ce23ac2138423129a24744f1839107360bb4426816b0d4200c470397e71be6179c2a5859704e2120cbb2403181b60894473891d05da0bac29c82710f1a092c02c80310eba60ca1fcc5a5074f5f5c5ef43a38c8a160c0dd85e90fda258446b8977080e0ecca2e83a70d8e0fe41d187b111b21bac9bb8b2f08164d4207cc0f907be000407e8af90c0a211c5978cbf07d225d6203865b08461d04489c9370c1e3872488c3bb00f2628a423cbaf0db7101c558460587be342207cc00101f25f6c1ef8d0681f35f6c07c459181b61b6cbb640f995f203f4000891101f224442c8842281f303e42edc0012fae0f7c64540f9800203e42c8c9391276240ca1d896119620fa4660847f831e27d207cc3fd0bf60004493842707520ecc1d5839d07363274660859108fe278c4e180f9109a244c45f87bb0bb6206a23fcc9d0b22293447588c908fe33ac2ed86050f7621344ef89bd064a32c442382912e0d211e2a5853919be57b467a429181b61e441258291028918162c8881b122626ec48189748bb7177ca958101025e33d429c824b12e903e664e859113c6293c07c884c8b231cb44ba40f99046182c30289c30e2232745248a4d0bf6160c3dd87bd0f86211c2ed859112ee244c40d85df2a5604040978cf50a72548423387912a3a03e2489c6d90df61e442a58cde8bb71eec30585fb1226522c40d88e70bbe176c462952b261a0404097865d19ea14e4a90814319be01bcc4d4a4faeda25d61928cb09227270c4ba8a4b149e1b6440086ef0de61bec99e8cdf068e152caff8f9b0f1e1e4467587570e3e5bda488c3df176109f6980898b0dd6179413e44ed880e1eda21ccb2f1dd509f6489827d0b2d0ade097988a850f1d1c5ef41ad831e244207ec001035a0a1c57c8439048e03f420d9639056e13b45464b2bab725212546ca8d07ea0f0490f9437161f0ec46da4a8d9bca12e472144ed86620fda15bd6390836386c3318fd702f23bccab783c11cd20ec490f40fdad2a160c2e488b7029a13b432280fd1e423bbc7b18f770416100c41582b681fb28d4415820b2952587c4f48ed501fa3b72407c1c50c064eec4079506946b3c3c721875f0762101c3f68fbf083d13b60a681c5116e172412396951ece3de47348f8d1de614ac08f82370c36525c7a586df09d91b065978ebc829b07141238603078255640a682370c36058434e44398d8200040d6828715f228d42018439048e106c1fa83c1243e2a34a618b0e946b10e4123841b2c720fd41e0921f29860ec41958da68d8300040d6828715f210e4123841b2c720fd41e086c1243d238ebeb8e188d830004beb86c08d67) (q (ReplayFast.packedGroup 6 0x3402090c5df0b9a4304a1887bb2f5104361978413036204bc0808a43065206cc08683b31a062ec467a80f7196104362138131127e340c9fd9300820f0ecc1d88c9c81e7137407d403182426232015c02b110200c4015800101e6041c08680bd028904367c48ef12602063c4c5875527e6089479180db07da3aca083c107017a0fac78d820b08061d041f78eaa820f0fac7c48f232602262c3aa821b07de3aca079c031005600040798107021a04b40a285e5080e2a220a2cb2f1dd104b60868107025a0514980898926ee2cbca548eba828b0a3c627412d889e2cbc609410d820e0fac086812d0bca4c044c49377295259446f1412d9c2250dc78d410d821a1794980898913164ddc3aa825b2952307a086cc4f16fa2de4be840f380620004083810d01e604b40a28cff0b32321a0a2c187303638446eb8997260104b652181b3165e2b3465e410d80620004015810707d603ce0798cff0e163332083cf8918ae041c980898b0eaa26249a6810d1de2063c9d293f31c32113c791410d8c062e445ca83c128fe1d1c70c41079f124c044c6943b12c2341a018c02b110200c2039d7d71bb500c60398001020e00c409684ed021904b6086876104e1043608687b72f9e0eac1ff8ebe821b3c7c41c8eec8063041c018807300560004086812d09da5f5c0a2412db11604bc2768407165e108c76d8661126d043609683ed31160404097810d26021534c0289951ce605ae4a087aa821b3abc7768f7501b6063c29c98970281041e0188073005600041e08107021a05ac1f78001035a04cc12785011b8a06346f0416b87de05ac0d6d6390f6d05ae78f8e151d5e036c56a410d80560fbc000802b00e600c4083816b0219063606d820b036905ae09984070f5e101c211893712724ddc3aa93512952183c73d8222821b0fbc0e2810d260215344c589950eaa25042738a0d1d01043678f8eaf01b62b3a083c3eb005500c6015888100e600040868107031a05ac2a685e530a200c4be78409092a31e463a818f06160c9406d8c7682d70004642803102d632ea0c6c10700021b6c0184107800200ac039810d020e04cc129960928520fb4209810103660634980854d131a6014a1d896119622cbc64f418d8b1e06ac0c68d03165e32ea0c6c1870bd226d455c91a0821b00ac1f5810680e700ac4408073000204340dc81ad260226244c593770eaa0634143820b290652a460b428798122cbc611418d800206b4143930113161d544c4934d031a17c4105948315da376a0c6d73d03190a1e2c781c5045e090408f83fd046e084c14383a9273d06b60d68c1d1822031462941ad851e06b47768fd71c290a3e2c781c5045e090408f83fd046e080c1098271050e0ea4210893712724ddc3aa948329523bb2143c241038a180c40781fb002e06ba138ceb9165e3c7a12fcb15162e5f420decc53170e2e2c84f8e14837301cc08680010372179408181bc84b7059430181c504be08bc08f8433086a0014b2683fd0a3a148c3f285250eae12820dec1b9260226544a081bd281a308a0ded301132a25044c58755037a58e421141bd838a097c120984b2e662ca20dcd7d7037237843b08e14837306e460e876118a506e60e2822f0482047c1fe984b046e05e4101971a835b5f5c0c6c0bd028b2cbc6ea412d825a08147eb8aec825b376c0968e14821b00040158073021a05140c680bd2fae2f620c6cc532b7e0a1a0a2c02b00e600040868327000205140c680bd2fae37143f68407084624dc49c93770eaa4d44434860f0eae5c3cbba8df6831b02f4beb8e010fda101ca349622828b05149808995128226249a6832b0e8e249c6db4145afae3852086c44f3116040409783eb021a2cbc629812da6020eaca00410d9822305c44d8c0c80e700ac4408073020f0004083810d260226544a089c5260226544a0940d19a1043666587611a05041e00080fd83760ecc558836f2bde101c78f407380560004440807301fa1b6c59783eb174103f607e83df2fae04346428103880e614207ec3ed148617741ef80fd080e1fb42118937127224fc9bb875527f64d44b1193010c1e33bcb87886d19c903f665580bd880e1eba039c3df1a064c044ca8941084e0eac1f58cc080632bac70a843f191500ae01580730062000479087611f19024eb0f8eee80e700ac000803115f203f403997db0126315c5c78b930416160c05e8e190c8e100450797d515aa108c083810b020606f406e80d9126e24e444785191f5613dc25d40bd84860634733820b07fe1104a4281ad1de1024e7918b1b16322cfc9b494c31d7627a46f180870eaa07141218179033e06641109571040608da039c02b000200c4b6280fd0b0601cc105856b0c8a100c0498741025a108cb9193cf126e24e406e87bd125a4ddc49a8fab04b6540c21787072f461fac34b4093b0be2eb2039cf2330be3332015c07300622be407e80010b0600ac04980bd0416051410583ff08823bcc1ff820b1006108c70d81ad927252ec04340bd800203f457c803100e600ac79286c1080e5f5c2118de5126e24e404393770eaa05e4577409398b230842018a15142617eca54961f13de27c460a87b512821d1ca428bdd17e2024c0e28243317e0e04445402b8002160c01580bd041618140a2c645080620ac096972308461d043ac875f01ba034c49b892d126a) (ReplayFast.packedGroup 6 0xbae00080cd05da0baa184ccf9061233ea176c0cd1b460bb467d98531e2d0bb60c182ed19f20c263378cc885db060cc2985ed076625fc55e83271cf10bae0008f7b1efa3c4c51c81c119ed033606682b3864e0fea066c7f327aa1d5c0c182b30fe64f543ab8417042e20f4c36863f122e53dc0c1864f07d216843bc8a430eea17342e993d70c62509c06680670d020dac40d86d90de2542c32c898b131e26f43c78f8114463a92159cf7b1efa0fa44f58ea32c8a288c4dd409788520cbc04b421b85560acc14d818504350ace66888ff19810aae78f8f8b12ae3bb20dec6f52dfd025e0008097050e368c26480eb0fc2180c45b884514da5f1c12094890336113c0bc8133044e08bc35883fd26e6080c0de82210eaa24e44c584210cae0ea42f582919672427a0dec6032de23c7c7c48e631e8e06f436f833d102a485a143cda3110d025e0008097050e132443980eb29125f1c0bc82911a0633446838cdf14024fca148c17905220a6e5809106852305e478f8f470bde0a3e1ff80b8850f18f4264887301d61f5ca44827d8bea0facb24816d148509c688386570bd6337a12fc75527e65624792425b82f21eecbc6421f8ad25ed204bc09703f5086ec298ebe83f70c9c1fb41c180020ecc3e540978002025a0dac03519ed06b601a8f7c812f025c443418f82f20614c4f85a7160a00a2075c0351efd025e52185dd10da00140e481cb0366104c075811f042e132441e87e930da025c014811b006a3dec79d8cf71ed20ecc29885ef10d60cac72b411b88a64f8435a40bd800a046a015c09f0ae661f2000c02b110a0002022d4851c9d0006000802b008a02f42049420817b02f443f97db1c250636a428e5082971d1c4778fab125e1d54a2c8ae707620fdc13d840c8003000401580452fae22140a583b1065a36da0a5cf931c2903e6c2f8e12818b01fc0ea4045805621fc022409590b610d4aed800480a709040e2860303f6556404a81af004e203a022c02b110a014c0158001008a03e4062818d035a06d42f28ef31e4a063c105899d27e63d9c3aa856f1316052c7bc41ad8bca195c4c4937726d2179432b898b0eaa1a7c75f821b065239ca0c6c0c5031a06b40dad30113124ddca5486c0835b0cbc62c418d8bca195c4c493770d3e4da40e088b7045e0ff40d640c5831a06d47c58f1d018a3baa0dac1b504e2082c201874115820ca473741b59dda3c7c0c787c7120a4fcc2da85b3076a23820c6c18d065e31420c6c18d036a100c560832f182106d659f8eb8831b163c7768b8b1e3e314c0c787c70482203c1d4836882ff1d540bf40f981f20114029802b031a4c044c49377036a52a49808995128200ac2039485065a390a0dacad1031b5f6c78e8b8517025f4462884030416061e3a0813082ff100ca5489e9028b24bc7d58186825b04b41e0817f295250c44f483b10eaa24bc7d58bed028a22ba0bfc90b027904b612f8c1c81f3014c022802b000204b407c8f2504162e5c30183c1173251fc62c89dd1ece15bc7bc85371d36036c098c329024d03e62f2865713161d54029800101f204f409885e50cae26544a0898b1f561d544c4892d131a19042c189271c8a2b1c56496c90416086c9f995f327a24f8c1ff8bbf10960f3c27b821f02fe034c3de87c3072e5a8c0c68914827b0714120811f046e521cc25413198460ffcc28412d808a00047c58f1f0002014c5c58b872fa2314c10583ff00561dfc07c8e63076210b423e80dd01a623a207cc32d0055011609880530056000402280f9025a2b44029988b056e04049808995128226249bb871100a6071430187ed080e2cbc9a8948510d22bfc76e8afb0c1620a44138e390ec65a4c1e1827d1d9205e4bc1412d88720cb420381b481f304f40e080f904b639a4779818f0bca622c15b81011ef2523c29b8f670caa53144b38995086e04b446486f50ace570c0a1425b8dee0f0c779818f0bca180cc4582b702023de429b8655266a53144c4898b0f7610dc38887551036520c984860d2d2604b207cc5e50d3e195c4ca8941065a03e20e0cc590d3e305a09eceed13ca3e2a022c13100a600ac0008045056e04f20dcc4072e46244c211413d865a0ca405e8413311600140bb83c1038a5f6c6288e611702049c1d89571080e036c0cf91570be6623a022c2b7008903de080832901ed01160bb81c50c9e089cc4581010256049419480450bca0cb407bc657132a25044938bf307ca03dc72a4045820200141e08603037a2e1c7ba8eaf0052036c1c0819f1cc6623c1d8806f01360114ad48fc9027a3d1c89e96d71186179c299914512a60a6ca4d41b5a8625aac1ba41ad9dda188471d4131889e014a096cf4b1d961a7c7a3410d903e2912029c02b110a014a07ec6f50bfe3ee203bc5cd1485014e029887f0055014e000810d01fa014c096807680a7014c0988d0880a706b457b85e50cae1a7c4c580531d7d06b66818f8b1dda3c7c2f4980a81fb000408680fc831b223c9ab81c108d6170a07ec0fd00ee101c40f985f26d244044f489ef07521d544978fab27f64c0466581d7030f2b9c0a2c27b07ed03f607e8cd115ca340a098ccc10d3e340a096c12d165e101c3f6985f15b632ec2da941a825b04b46848f8b30563bca096c12d0d3e2b6c0dd8cc0825b3bb46818aa912e50436000802b021a101c36d97db0f5e)))) (q (q (ReplayFast.packedGroup 6 0x47e08c84070fbe0efcbed8ccf041620aca54989313d24fcc4978179079a62cc1fb4119880e332c6809431028a075a018c3b5023e0faca44954100a2193c2c38217106e18ec31880ff038a22dc120811903364e149d980310052137c270826106a20fb4278411f876a1f5c2fa863b023e104c98883eb2c910ed643094f2874f340424394308747186c10194668743101c1cbc3b3027909a6c2f98591e39051643083bf04d21f94a8189e90eaa0512134c3bf0fbe17d47ce40b980aa20d405c42138f52221a0bdc7df1212221a05cc00100aa02e40898052827b5d4c03a41138fda101c1d9985f2eaa05e40c294891dd502e6000805500a61fb420383b330be611c21097550c1e24e40bc8755313e52241118f5f01c61afa03ad103084217042d9949280a702e4089817b080e1fb409e80750c06071412086b100a64ecc10983a929725d545888b1302f209a209ec035080e0e5c120813d07821d54c498e31131620ac77b85eb0cad0e5e6648b9f297214ec29483b1072d05ee08980b916c62d7c67b8f132fa21822089c407076661c405c98591e2502e60bd83a10172044c0c1840707da113c6548cb92f7a391c49c860f308905ee1d083b3080e4fdc0bd43a187d602e605c8217045e0e741488cfa873b0434bd38e33116e32e205cc22f0172271c67d40b9880e044c0c18861103e02e49b4810d312658c44f489ef0bd63eac9fd884b0cb2134c294822502f20e5c0e2824130950e5e6768c952a1a335a1b4c82f19f108bec2f88351ef9044e2648113042e08bc0da829184821ac2117c4c9006a05eec2e8ee08227132401a811307d63df2089c4c9006a218405c97a71dc102e65af8b632fa2025e55a8cf680ab015404b888111260fd204bc09700aa21ec440817b1126221412286332df2172400285fb02661f7c06b94d309e619e40bc81a502260ff405c8cd11a12289c68340b9817217bc7a58eff03823d220bdc001012e015443d8881110a060c7c28f8302f633f445b8e5d124e24e47d5961b0b4a3c620bdc055110a000443d8f8311023e1444981c11e31015604b800100aa05ec4228a6d072e0da42fa948902f20e740cd82410d6208bc10183fd04421d5449c898b0842195c1d485eb1c620a42018c1c504824ecc3278217106e00c408c86310d0e131a1cec27d073752240bc829b067a33ac3aa898b10fe19642a08d0686d321145368b7307365f442278368873733f4883899512824f6467e4397908a29b47bf8b87291255040bc8051072e071445b82412de2066c73193b312320edc01483fd023226e42104397a91205e4681827d1e3e0de69f9875506eb24e4c0e427da9121f5c31d827c86d33dfc77388ff1e310cfe9f195f7127225042d787551f56184426695f2867b0a6c9f98cd082f70cbc0bd42eb9ec23c1cc298cea8573556c32c42879dae60ac6754279931609c20bdc055110d03362a080cd0cb103862a0833c819b262c3aa895d1f560cf202ac87300a901d665c88ff1991015643c8075012e033402a83f481af071412081a3309501563f9862b000a10646d187df0266015406b80e102f633346828cf11482082c1ff88250a521dbc32c85af213a2624afb85750b6e0ea43ab827882f704cc07085f50a8219644c5875512ba3eac1858ccf136e1afa070ccc519d2339c670820b07fe209429a93e50cb224b415c898a81af332c6808a2919fd01563f9862b0832303c14380551e363e1c10588252e5e0c9c75540558fbe17d43f980551e3a2dfc5c18f7304160ffc1d98643096a14ac210893712721c443aa895d2be64fcc06b80e102f205eca0985ab0c3210dc43884d70eae1ca4a6f85b70b6216f4233882d082101563ef85f50e560cfc49c83b300aa0baa19fc75512ba3eac185961b0a563c2a175c92727c638fa02ac7f3077e02b422f96110aea4b4c96f83ff00a90a1e7818f5f03823d7203ac0cd012e0a1c03a82ea867b59ac3dd830b8e560da442542eba9ee1fcc9ea8757107a085c20b986d0bea18ac002832b27c20f1440d86d905d60c2c19e8d05064e0cfa19ec54113820cf2185cce712f23382175c3751a0233fc672832705d501d603a9107131e26f44ca89410fe64f543ab883d042e105cc3694f70bea290c31581b3000a0cac9f083c510361b6418584b7067b15043c7430ba20e2634a1d830b30863b4a185d107131e26f42f689b50f1e14d476641f38a3a001203ac5f500ea1fcc9ea87570c560cac193830a80eb3b440c283ab168a2d1c7ae8f5f0fe64f543ab94f706560f1472697b9127224ec49e87551f5650ec4de81f300e90a1e19e828686df15043958a0b06d35324a458437139d0cf63ef94270fe64f543ab883d042e105cc3694f70bea0fa43158067015a303c19e833f1a0a049c2a0872f30990cfe19f8cad1932288c49c8926867f1cac2a0984c867b32946748ce10902339a184d107132a25044c083e4850f53dc3ef94270fe64f543ab883d042e105cc3685f507d218ac0338287015a0c2c68081d706110c2e1d983091f0e3dcc73081270a562604397887686130bac75582ed94465d1a175c72b084e24e449e8a23137a566c74e428799ca3d7c7ae8f4f1d260ecc2138b09127224f43078755137a08844c9817929fa11342d540cd812e00040c180cd05d60bb4143830930a60a6c3e68eb685db3b847be89571e25) (q (ReplayFast.packedGroup 6 0x3dc41ff852d245d046e3f9862b083200c4129827f02360ffc1fa87df292a48bc0ce8f5d16f2627c35a80510479067629c81c119dd046e3f9862b000a10642fa8b151e0608f400780110236169c438819d04e509fe0188c510fe609fc43c8c4e84ff00c460e85f503821fbc5d587df034624841e081c504eb1dacb3b409380a600c40008ba9012609160758f7f1e3203742a188cd0cb1024e00080311752024c43c8130831f4e04bf64131806a0374bf6898b0eaa57cc1118f17060a3c52049c0011e2600040188ba904160ffc0988cf701260ecc5714131800200c45d481cf10f20ffc0008f7d104a3dec0e993cf159e108c06c8937127224b43aa8fab177e4fcc425834130521c9c13f4093800206d40008f7d0002070443c8f7a80a700c400080530262024a09ed86d2ae504c643f827d038a52240cd8131031e550402883eb01fe21cc2fa988b020204f410b8b910251063eaa0948900a203fc4398217143204a2098d48904fa066c0e2954100a203fc4398217170e04a2087c5870eee18e407bd33d2fc9033e0bc82be812700040188053021e024c067818f0a86037407b81c50bea5fb43e4898b132a05e43aa895d1f562504b0c84e70c1a183c26c84370b561eec4248130831f03dc0e28e9518b2063c4c58a2303970ca4603418f943a28642fa86570cb217ac2928529185e1d9c62240f79d2a03dc092c0dd0bea5fb43e4898b02f21d544ae8fab2c32183430792fd086e16ac3dd87df10923bcc0c28d0881ef094c74a8bb1037617b4bb480f7182d033e0498e9500a63e2c74a80cf311604046298b8717160adc7ba81251e8e06f415f8e63118e249a092c52d08c65262067ce9518a6094cb04812f1eea14b44af873106523aba049c053019e024c092818f1d2a0adc7a997f5132a2504493832d1ca106f60cd81a12ae1063e02980cf024a024cc458e95284a0adc0de85250a9214dc0c741bd82023a5432c9805132a250449381bd06522ba20dec2b7000a040431c87771d2a161c10b864f03d606f41948ea0837b17d42c3864f038a178423086391d2a085c13a832d1cd1063eb758f3903d206f2092ce9504a6049467582870bda03de5219609025e05ec07b412584a63a54b048a430bea1774092865904e2149437a98a8824b262c12281250392072c49885f52a0a292c0c7829a848b3eac3aa85f50b4e114c0bc86b50536522c3fe40939d2a17d42c382170c9e316461d8a19143a024c3bb8639032207143b581eb188a178460b84610756091408082750a4a14bc6179415070a111cb1f846f0fa6066cc0c933d0e7203042f142758cb2262415c898a848b3a5410b8a1d1432064462281c5036242ac1fe8421127e4fec32c96850a4a09d461740cf9d2a014c7b08e951f16314c11482451d2a1dac77683ab019d07ae3fa9439267a5462067c1c51d2a085c5c58b8703223dd431c87770bea193ca1281eb019e0a041b487f50fe250e499e87392ded0da60808b8b170e06447ba86390bea161c2f08461084e24dc49c82b98e22035c28442818a4a14cc7a382758dea0e1422381e90955033e2fa879504ea033c3e9881a848b08a474a8f8b170e2e2c2fa82531a060ecc2098a43024a04acb179505031e114c35a81f58f762732087c031021d053662c80cd18ad050629482b92c4d043e0878886827b071410b95fb0a9a5f3c4ca83ab1282232458296890336068409440d78b0e183425981f50c610326067933f0da2178205bd46f10824cf4a1c84728127314c61d8bb103760a6cbb48179313e305a02ac63910a5014e5d4805310e603ac06e887f1efe2ea47c187b715a625c2029c0531752015474a80eb1efe33f406e85430f925fb40e28179131626543aa89411192249c72e841309a201bc47a4055975201540c180dd012628c47c28f7d14762b2a049cba900aa060c06e8053042e193c7bd8f8319f2150c3e497ed0fe62b2c41e93d502f22654b1580c912823f54493965709a2396202ac4c9006a03ac0d687f300aa1fcc9ea8757159604045d48f7b16ba2d8429c8ab30e4e1c843968ea307d23b841d58427126e24e449e87110eaa2314285850d0282183430580b708ce11a406c822104aa05f43df94ea80a72ea40298e9501d63dfc7c289e70a86257c39883251d51014e0e7825307662ea402980931efe5f3c7c140938c9e1fcc20b883d05024f52029c1cf04a60ecc5d482170c9e132401a80eb16c22d747bd87f315964d2441e93d500d6109c08085cd0ba617743ab8f3b126e24f438888c5137a014c02ac62b1ed1014e29c850b02861e3c259806f0db218c425684e5095d00c600080550062224c09e814d048a5be421485c9110222141b480531a0a3c8406b809280a7101c02988b701ae28d4b0f8b2b1c71014e6798ce900a633721b4c885135617ec113936913d25cdc585838e829b0004018888100aa224c09e840706d233ec78b814d041620ac5eb8ee486d300c4214800100aa224c09e8885073a05341b485bf199104f6449888101720ecc20383f5027a0fe63ef92aa8173617cc2c8f1680a7101caa6403180aa000402980b907de00c21e6c40307990fbea4483df82f20ed620383b508450f36415989327e50ed649b8af31271047e3f08761199500c60298031023e0fd20ebc7550745047e029803101ae046408f97db199e326c0a2c3b12971) (ReplayFast.packedGroup 6 0x1f7c279887b176205e41d98c59012630ec17683e9180d024e3ef9415185e014e2f78636808b21ec7c28cfd07660114773837319fa2ea436e98a516e22dd42fd8a311222109c0c1806b0b3e397449b8939127a18d47a0806f0df61c443aa88c5137a549c2b284af1a4608947b784610c1a5492022c87b19fa2ea4442887b07663e0c213893912060fa4754400f806200040078053008a024c04b80cf291205e41e680ff0fc252240bc83cd080e2bd43db887f1d7503fea4481790fc22bd460440cf81262ea401a97ed13124ddca2a83d0812f024c04b948902f20f3406783cd0536101c3db887f1999033e14d8ba2812f024c5d4803501ba5fb44c587552be620d4664409381260fbc3048f128127024c3f087611e25024e20380932912047c0bc839681273c4cc2c8cf6808b014c00780310002025c0498045019e101cbed885f080e3af41d58af52f7a063c0bc893f1e0a0e149fd867b1df9033e07f8045019e308447f8c14819f101c40f9631021a5e9cc4985eb18122f8c9f980cf18150116049886101fe1dac443832d0232101cbed804529523c1472197ed26f6521208cc407023230840a28bf08233191440f963126d20434c4985af13d22f945f395f304162e7c265895881ff101c41a97db10be333a04bc053000200c40078093012e5f6c4328f1c812f025c430876b110e03fc1968119024303740dc41199ebe043472640ff825a314204bc09704d20462049cba9012600d4bf683d11312082c9bb93691e2d024e7be8f13295250c408697a713d20ea472b817f1dc1014e00780310002014c04981c5106e048407f948903360684089412181262ea420383ed056e0facc458101024200d42a1818f300a0eac7364121880e1fb47708f692f7a24dc9bb962310fe3dea049c27d080e094c5d48093006a5c24bf6409399ee0ecc20384132c1204bc90f8f690e863dec1f5832d0789014e00780310002014c049813d02410536bf682750f92262c21b81791f56312c2d5404593de27c49fd89412fda011209ec13d080e1fb410b8413056e622c0a6817b030e391c1d597bd0c1e207449b893f0e8251749fd81270cae0b5c2da945707cd061e0808005080e2bf476e81bd0a6e19644c489950e224ddc4a09351290a182c71c9521057e3b220bdc101000a101c5098c43037a305472397bd0c1624dc49f871127f65a4c32c8c2d0a520e1461c413d880e1fb49b4810d21825e9ca0d89ef0f7617ac9fd82b73116001409e817b2fda5fd476694151d8505ee5f18a03181606f415f413d856e00140e281a3124205dca3d813d311d04860188001001e024c090840704a621842099609025e221c41a8baf19e614dc3d6922e8243003c4308a4304260482049c053012605340bd8407056e5f6c7758f731c8e0eac3e7860f030e3e1a0bdcc512f4e30420a6c1c50fbe068c490817728f6623c218813d8c32011c089c217082604f2049c0530126025e08983a68127094c0498861148658240bd810107d25f6c68081271cc2036c56c409398a2617c5d540539752014c0e28093006a150cbf6898b132a1d544a084e7006a5fb44ca894113124ddc2039369290a26fa049d7db1ef9014e5d4886100a600d4bf6898926ee4da441a8cfa80a7025c7be400f80620004029800f012621cc0a681d30fc2550421b948902f2086c13a81cb27e623fc3aa8ed713165f1c33d8eca839721fc0e5421b984623fc60b41d3812621cc0a68f1f2de252240bc818d87fe074cba097bc829b0534439948902f20cf41cd87552f8e09e20a6c8731e3e340c629820b291205e4147981d0bde24e47a387552f8e58647b04093975221cc122400f8062014c049800f0476086c0e2814d0002221c3bf818d04f6082c47f83d11de63b5c14087551f564fcc12d93d08503262cbfa856f1dbd09ee2fa8f2504f63c1cbf687c907a209d44c581790c1e10dc7d5972b109109ee13d832d1c8909ee493893f27f615bcbfa8f10831b073c1a981a312420f043b5843704ea3d9c783882504160ffc3a08e9904f6063449b8939159e4f3c49687551f5603649f9866b109509ee13d97670e923cc44c5867a84eb0374a2797ec83973c8c4048ebe829b17d462c8c23104a082c47f8c170ed630ec0a6972f0395086e01880530126003c11d827504361f7c09282eb313e50540bc827126620cf213acc2330a62ec211dc0530126003c018823b18a63c7c155876b1ec20374567423db1662efa11dc0530126003c0188c531a063c7c10582ab303a24e43aa961927e60696c558f60801f00c4007827504a61fcc43c84190c560a040d283ff0f6e0fd43ef9495245e150c29b871d282a3d420d2c3f50fe6106412985f50fbe0694a0986190c3621c418f823a834b05e40d2829b145a08f2140c7f30c56106443c825305020ffc1fa87df292a48bcc298ba717590a0643c85f51746307c6108a07037617b4883829b047a5da44c5817918121d544ae8fab0b4e1f7c1b78c1884ff1fdc033400f90f2003c13ac7f3038a0fd40cec5f50fbe068c49083c104e9046e22d881a80230ffc412820b159e1d040e9842301a6036449b8939125a1d547d58bbf079e4fcc467884a801f00c4129827f0fe61064315800502363c747c38b811ee60ffc11e8539001e004491787b307e9046e3f9862b083200c4129827f02361324518857b1e36))) (q (ReplayFast.packedGroup 6 0x68c7098a9f0bea00043f9881b0d5203646f0820b07fe2094b0d87cb2e5e275c1d88dc5125a08f444a40d9a84e034e03397ae8193006c04bc00d190a09347098e110fbe17d407c81c1076638546f087f3012e0efc6d8892712721d541d187df284e2a8454f816506a61c0c135810f05da37da04bce131c221f7c0b285f50b0e206c1f48dc505da1cb42138df7244e24e431c81d70e1d006e00680010036025c04980b9019255ac77240c9b12a21e4ab58ee6817321e44bd40978002006c006806b812600d404b97d700d5025e0498035012e02de0188900807b1fcc01a80572f5e1d5c3bd803d0a821cac32c898b131e3eac4de966b153a1e2204bc093006a015c7058dd312f615043f997af0cb21d5c3bd898b131a26546ff8fab28762504088966b30865ee46f587bb1906613c6d740939c1255ac770401b801a000400d406b812e383200dc0930035014e43c8f7e8037006c02b8053006a025c20287470e7a530c9a683a91312052c32c8f1500d63c6204bce0b0cde377a00dc01b012721e447680930782180c01a80970cc61d1c0bc934d1312195c32c85eb0a4a25b404f86f52ad212ba04bce0d1c1e4da44f48a23066a370a049c0932f2e33f4c4a8cfa8127320c41a8e0e80e300d407594c31c11015e7068f7d035a00c47c0401b910e1fccbd7877b003600f67058f7b1ed61d1c01a852903cd006e44387f32f5e006c1e0860300ae01acbeb877b000a2a6c01e8e0880af00d4029d7d71c11006e00d800f190633dc67c80318a821cca00dc8870fe65ebc3ab800f049a006c029806b00624fac02b406b8a8227aa02bc3b32445014e00d88870fe65ebc3ab852500624f6201ec9c1054900c649e893f137a4fec3c691070e563df200dce0b2f2e3dea007c035036a2b14704400d801e22040078031000200f4029800d00360fd2029c87b001a014c5b78b6d1e2e3e14adc868e80a72ea4006887b039e5f6c0088f18807b0004018800f001a00f4029887b00ae01ac3b08ccf30ba0e841fc8ebc80d73c94684820b076606ec1ff841d126e24e449d945d0eaa50ec0f1961928963bcc7b38c031e95015e43d8c59184261645d74053801e00f40008031001a014c442887b001a015cbed801119a1015e43d800d30be01ac02b973706e9015e75f8057076606143dd842704be24e2035c7df09e605e41bc805796463c8c59383b3156e3c1c03594151dfd014e0078885001e21ec018805317622e8c5968bac80a7617c61181c118ad00f60008031001e003401e8cfb017221ec7c2403d801e221401e40458fe618aa01ec00100622ea4007800d007a617c022403d800200c4007800d007901160088cc8807b000443d8f1919fa07047c1400d8b4a003200dc1a3010d003601e800d003622140228587042e014c02b8d05197e101c1d597bd1c8e1f3c49c860f103a33cc3aa88d12c3233a202bc05730ba048476a4057b0ba015c56f95ed1d91015e77787431db9014e5d7985d182901163ef83df09e500f62d288851752003401e8121030500f65d4800d003633ec7c0874315be3db4af68f3e80375f6c006c5a5008a024c43d803d00a6342400688851a0d003643d8cc114962924526863312d6161c10b85fb0c9e28c467580cf19be152c3d589371272006c38887551f56035c0bc817d031613cc3dd87d3109a212408787270e42183c40e88210d76088c468937d01a633d400681092a41006e4b58a4b146233ac0678cdf0a96161c319877703d633045248a4d0bf624dc49c87110eaa3eacac480d7044a522c110884b0f761a643df80d901a6081c39084f30586006c0b685e1016e118423b8cf50a121aec08494ea80a7011401e8093110a25ac10b887b0c9e014c5cb8ef3030a0ee4213859f127201ec3aa8f4b044a033c06e8f6680a7085c43d864f0766014c038818500ae0324c528185076618cc2fd8427122218dc518859f126e24e42d88e5100de1c443aa80d70df60894b4b813530ed01c67788a311dad015e0dd83b300e23d9402b8f4880e318dc51885ef1e61014e4b58053070a5d6c067405389920ecc0298185160e2c0c778806b1d95014e1d981f50eee06ec1d9863312d6161c2fd84f320ae0b0cbad84370036059c0b681eb0bc202dc23084770d76014c7a48ef100f617bca2598a511bd014e1d984270c6e24e449d85ef0eaa3eacac4943b1d962cdc59d8d232916212c3e287bf03aa0824038403d910a1f7c049863312d6161c10b887b0bf6193c01e8d091496341c5188ceb0eee07ac04b83a900a6041a04bc87b1a0e109c49c890307d232c2029c81b107e1bbc1a3810e807b1f7c82b843709e605e41d981bb00a63e3401e8f6701ba1514a9a9746807b2e5c3ef86330bf650547a5807b0a9600f49a1810108c611447bc405387661f7c279817900a6025c064cf6501ba629a04bca31084e24e448183e91d31014e3ef84f302f2505404b80531e91025e1d984270c6e24e42f7890307d23a32049c88510f6024c62c887b18ae2ec460b83b9012e30ec1768c070e56061450c82d701fe17bc61781f50c6654f4209896b0b0e085c43d85fb0c9e13cc161964b02da0f9c55d80c910824cf4a1c960708de0c8436b40ff830a51dc9fa860f0725025e43d8c17176228644b582170c9e033c04b8c2e819f17ec2b28447282a1f4c40390fd021d025e0c280528127) (q (ReplayFast.packedGroup 6 0x52240bc8e1507423212008c8731c121014c308f7e801f006c0068001001e0074beb8011049e00f405c887900a621e402b8dd91c360eac2038af52f7a063c0bc893f1bf60e149fd867b1be1015e43c860300ae0eacbd38069084e24fc9fd867b2fea5fb46f98e072ec637f2034c7711c0e14dcbfa89951282249c6db83c30f31015e6ed8407029a431cb188dcf0f7617aca0a8dcc807b21e4083401d801e003400d8001002201acbeb801d007a04b402987b72f9e101c1d5807280a72f7c5ee97a7179900f600e803d0c0609cc02983ab2f9e2a8c55288ff1bc61fcc3268587049e015cbde8a89031e24fc2f58df927f637bc31c97f508e258fcbe48e0280af2a8c55287f307fa21c43bd93e1292a380c29b97f5244626541e18941124e36ca029c7f31bae2a4454787b72bf65f3c2a683fd131e0ea443889bd0eae4f84a03403d84e61fcc326801d0c06093c5ed8bdd179a03341d588ff17a62f3c0298995128200f421040538c7227f44ff85870cb2194c29a8bd117aa11c4b1f97c8807b1ddc5ed89fd13fe1fcc32685870c060ff443887030ef64f84a4a8bd5283214d491183c3102a0a245e480692abd0076301824f17b238446ea8a9f1c26041c4c183ab14621fcc13984271bee24dc49c87770e221d5400e803d0fa6034a01ec6391c222f642c39415074637b4a37854b292a5cd4bd7401d8eaa28c46fb86390fe619345508a9f07fa21c43ab877b27c23804a0a83a30a7237b406b85b88023004400e887901d50076008801d10f205ea008c01100d50096202892880235f5c0088025007a321c4048c78807b0ecc14d97cf030a375a012cb9d30562f32008ce11019203e2007c00d0036093c000800f004a00545d4801110c2014c01e88ec80a721847068e0900e22a1c9b440118022014c01ec20500ad00960128861012e00f43ef80dd312a62dc3b48baf02ce150ca0a8ce881bb218406e4097804a218407c80970fbe052c04b85f530be218407c8145173a50540a68c7e812f08bc6414025804a00f404b887902123164331844502f2627c7b341098fbe08140b29415158a2ec41e88cea812f21e4681840518a611140d284fe807b08145d4803d00af0f4401a403d958a33da012c011003a21e45ef8c8b024a04f414d401d90f203e2008c8791c1d003e0078861110d003e006801b049e0004007860307820054beb8010802b0f0430187df03461dac49081f72af2046a008cba91c1e382401e8130801f5f5c006801b0002003c04b8015004a00741d48010803b043400e97cf190d005670d8015021100460088025802a221a008c10d004a004463d400f9752015c0078a311c1505feab58eec80370cbc00d40ff836e0ee4a1640eb81fe03aa0bdc17b029605f6bd38b0c82f7322cc158dda8057027c37a95690055059e0b287171a120c1c66e4165b12a4714138414b906a32220a2cc7d0bd62b7209ec179313e37f206ec0dd040a1cf41d987931a05006e00d82b2825b375c70c97a71c2d0486bd38df2823337f4bd38dce821f06842d341079baa384cbd38e1481ff041c07f98b7036e5da47794107b12a5e5cab58cc081f3321407c8e1481ff55ac65f40eb958a153a064cdd5190a06147098a9f0fe606346f080c901c31f4c3ed80d2819337546428185031a37843f985f5019237dc39580ff0b625ebc3ab877b1c0214aca6f811912c9032654f87f30bea1ddc31c964b0fee034a00dc01b001a032408788870fbe1dac3f9819d0366038410280eb06561014115934d1312195c32c85eb040a1ffc08384b91cc9041ea4285411c9e613c79740eb81c224842fa83c10fbe1fcc40d86a928f603ac195810682331d544ae8fab0615038649085f507821f7c3f9881b0d521dac0708e17154e37ec2a08659132a250406c832b1bca2c3c9f140e18ed624842fa83c10fbe1fcc40d947b023203846f18df907fe04841d8832b11290486412820b0c820cfa070c76b0fbe51ec30c87f3078217d440d86d9124204640908133065622544938939144e1d544ae8fab01c23772090c3fd07fe21c46ee8757023f15044e0858882331aa43f980ea821f043c4434111b0be3862087c00d0192006cbeb8133002a043608481110752043c00ec7df0bea17b4883801d30e226244c5934d0eaa25747d5810c82230424012810f98f628a464340258fbe17d42f69107003a00944c4898b07764d343aa895d1f5661c4086c36f0b29042664498531bc900963ef85f50bda441c4c4898b269a24b43aa895d1f5600741b78a230a1d00763ef85f50536614c0bc94191bb900563f987df0bea5ebc3ab877b002a32247028aa7220e0a6c06c898902f21ddc38885ab1bf655dc2268df0802b1fccbd7877b082a1c0c2fa8165051a1f7ca13883d002a0efc00e8c871546441c06c898b0eee37e41f48a230611007600e8c8118ea14d448f8926802b1fccbd7877b0eae105438185f502ca0a343ef9427107a206c36c8015004a321c551829b01b205e4c564025803a25e4640401d8bea17b4883898b132a1d544ae8fab12820e8c1b7898130da043c6d540158bea1fcc3ef881b2f5e1dec3ba8703051a509c2c380ad31323e6c075801d002a00949ff81cd08ee0db2064d7d70191041e25c840c81d7186c30c841530da036206ecac51a01032600d800d1c22032444387df124200343b58df70782) (ReplayFast.packedGroup 6 0x5a5c689427b800208f4b358d5b0f8e365213cc0011b06353c59f818284eb000412a827113d209d49b48d2084eb09c449c810484e300047d5803d047a15145e3426b91b62f1a01ec72b1f5600f41254269800231cc11e8409279909560008d832f4e353a0b3c001039e092412f872b04e206dc13483b911b6059c4068d9482cf1cac13483b902ce109c49b871111b606dc000863309c6149413595eb1b1a095425a85b12d9909c60008d211a1e08f41dc895484d71cac00081b704d20ee446d82550bde35da0b3c001178e27e44fb816684d3000446d8d5a84ab2fd42138179127209547da425f8002360c5338a651a2a059c6a7425b841a00044428d5710f60004bd38d9e84ab10dc125c95d1f56532211ec72b2f450836440820c847714e4bc3420d841a000443d8da1047608f4122c5a51a3d08f6000887b30c6368211dc00107ea359c0fc94371a3d08be20a84a8841b2204000822b110a367443d8da100ea347c10683b3000208bc4498bc4845f000443d8da1041f109c49b937700021fb42038adf0f9e21a46ba84a51b1508360008da130b2359a03ac3b3005f10240db800114fe29ecb47942d084216cc3f387eb0c1a183c106820f126e24e449d8075269a5f14800895d28765e146c587570eb207740808059005e4c8428f94eb1aea10ec6c0422b910231c2112c003062258220fcc24303f1088e11190be83f317f40fc837f2ab1088e45e90f2844342ec86182e52179086e174915a827304e4889813b232904e609c813522d1084e0c58c4e81c700cc071420b800229ca104d50b1e863d742938f7083e705cc1a4414b9e4e052a04bc433086a07ca00cc0192bcd011e24f80470dfa11640558096840f174c0fe41f585ca07d2102c0c305ee577a100c2fd2bbd07d633488f90ed907060008bc281eb0b8407a406580ca07020dcc05b0371078e0008c6e83af071411f41d3800234c20e6c0011b2d06b6344843500ce06b20e5c54b142105fe059813502fd070632798c4837b541411f41b9805a02120dac70100e506b62198606834b1c1417393a881cb00b409a8fd32dde03920d0cd3d0a5234fa0bec17d031b150c517418b917230da0bec17d0a8230aa0c3c1610afd05fe34884d526cd05f661b8547184905ee06f8d7e82cf23ec33294792f9505961ff84071ad105361708338829753f479a853d1e9d051e29e8c34828b0b34318413dac3657a49f741319b325bcc6be412d848e027c2b897288253000c8d441258bee538422e81948243448489b835106ba0f6c89340b982e2596a035c0b900d5046e31a83030602266a049c09303fd046629888d48223145c2f0410f8656093a086c217025103ee07d8639237904262008932815b1f74056410781e21aba07cc2e5279103ae019855081c71a5422140dd816610aa06bc151141101a6219806881ab20f434040cd85f21d3a020c4d5008103263f8837c817317dc08740b7805a0352058c6012fb9025e33886ca812b14d44e040938bb23882047c7f30dd9022e2f58dbc80fb157c0a340738a061b12038c75f01164d1a035c56730f213041c284470ace066cc0c40698cee1a2404a4053886610d4303403dadc259aa007c4071655000600788850001007620296d2801b4cf4100868c8003003c000800d003a5f5c3199885007a21ec440812c807b21ec01e88810c66621470d8dd90fda101c72397bd0c1e24dc9bb96231c0a015c029824b064a01f202bc2472dbd00f643d8633310a17ec422803d0f7643046ed83ab00ae014c405806880af18cc518842704aa046449b89391276183c30587110eaa3eacac48953044621340bc80d10e3e3ed41c2843700ae37ca034d695048e046439589b3244d00f642286330c9213cc82b8179086e00f40298a31076a04646ed8447075604842138937127224ec38887551f56254c1d182252916035c068884b0e3e015e02b899b1c0d015e2a584632a42141c09a8781091500f627981a102f2415c3199695048e525c058811926de56ac33a872b274648648f3924d076a0d746ed4031811e033a00ed7d7001e2204007800d0062007443d812c803b00340188001001e00f443d8ddb1916386c1d58185084e18dc49c85ef0eaa3eacac48df329161eeca0a801c807b05f4644985d1bb100c6007800d10f600c470b8111190d00c6006800f000221ec3ef84f302f200c41d08751191100c60bc87df1916386c1d98637084e17bc49c8df30eaa3eaca0a948b003b28cc4254001801e2204007800d00025f5c706887b2fb6383a008d2d724e20d7495d400f801e21fc006800f0002004400e803d00620fbc4398ddb1c320eacbe78bdf00ae0c9c6e54057a91205e42138939127e1d549fd82250ca6038c6f997c71bf900f6439948902f200f4439817f080a52240bc98ba807b375457a8e14803b00444398093006a02dc7078407006a382c6e985410037247cbde4011802221cc00d801d006352240bc8662803b52240bc87e1003a52240bc83cd0fc20a6c1f58c7a803b0a6c645401b90e6004401a801b003a081420287ff0062521472c401d9c16383c6d78541080e247ca42401b802221cc01a801b080a510c00e80311f061da42928a3713222a4a018c0310069007667e8a6f19f1006e01a8e0b1c1e1504203892a802321cc008801b080a52240bc87e131762b14681401b8fc2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4031806500e201d46d0809d978a0ecc107407592d60004bed8a83003209f41388d8280e3000406340658dd205e40188001003a01bc0b2842307665242031c0310002007403780631b42364c2f48ae080c70004bed8d950bd20ecc0dd8057a97a109a018c03d0002018c63840198c6617ec4ed8587042e19243bb80cf03d6006403280a6805f21ec03a8071005e01c404e81b700ae01d40008227003a01bcc2f8d5b077253946ca803104be1cacb8240318002356c1dc8a83036e26ac01884051aee10842f794bc810f04f4639405780ea089c01e824900ae021c017c881000235646d083b9005d027603a888107e9021e01e8001044e059c2fd985f033e356a02bc001045621142fd805680eb01c40438071000202741f580751b41027600088812e3e3682043c1b70002021c1f4985f03323522043c00130be272c6b44071800200f41158001007a018ebed8c7280af00046388c73173609a41168c67186631a201ec88100c60fd400e806f010e027404f887b2d2a000401e8d591b4236041228d331aea10241db853d0dbe107c038893b1b16254c02b8d930432179c247403dad2a0004449821d0286342c689803d1a2908760008d831a6a35dc01ec72b0a7a1b7c01e96e48287091cb4a881f0812050c2b080570d3a185c11d823d13ae4ddc10e8866847700046a78d2903060edc3e3841f28f219920a1c81f0002050c35b823d1aa234ac4f183b728f9050e0008d4f1af234a43af83b70da9021e03183f5010e21ec0008143048a08ec1468bc6848b0004122423b800208ec2d28d20847709549b4811b13d1050e0008143178a2eec395826a8287000408289370286421c6d04143820a24e4000811b2fb6360a08dc5450079021e43d80010286090c04380c7846e347a043c001003a01bc0638bc51b42021c20496dd0846362c3ab893d2ec6147c4628d7502020b3a063c001018e5f6c5e340c7803a018c1fd806f0236021c00080c6810f14e404341438c6a018c1fa80010bfa00740378c330cbe14942d281431a3e2f140438d8a8287050c11bc0012fb634820a1c00100de050c5db97a7178d050e2fe86350cbe14946198001010e031ebed8d8c810f042c0a188bf080a08ea031c063000221ec00e8287048622041e0808730e629f454080c7008616940008d6707fa2a0453e8da1038a55c4595823704f634ca143c00100c622046d098631a3d018e03185a500c60fa4bed887b0002352408b8d2080c75f6c2fe801d0c920a1c12181c510f60f04c39808700860e1c0008a85150655c411b8629042a00a403189d5012220041e48d34850f21ec00096391ad24f9c69042819656357a13dc091096109e60008d1884b700045dc423980022eca10ec757058d0836c1d921d06ce476a0fdd0d9225204d48bb41f9862e0b2a018c6490061071eb1787c0833310140964117880a06fc09640ff9806344a00ec20d108a0004442864910f6045c00e89ab2d2a10a4bed8d9f150631cc69081b703320fd46ad83b92fe6365420280ff0842080c30789391276033c7d5943b1aee5e04c01419980025a5463984291a4206dc20283b3025a1c4c6a483e91ad104b63968423286a5c0a00ec11710f608344228001110a04b41fa82811b3e2a0c5428d5b178e06646908405003a108c101860f126e24e49a6823b1f565d146c6884902021eec3e384511b29067e0008d21178e31cc12483b927da30cc6bb847b1b190666140820d108a04b41fa8117000221ec6ad8bc70756085c213893b287606642d28c7283330eac0008a8515061924ae781bb1b2a512c0678d76827b5e9c630412d822e21ec1068001110a04b4140819907d23524396813d051e348209ec00107d235243968bc703f231cc13e81bb07663eac213884d12761eeca1d944b1aee15946018d950bd2076c09e419980022f1c5428a830c6a21141fb8d69038e3484ba589cb04222b5c63996fd266606cc3b58d8d0202623c2aa84bd2b3a4c8c0cf81992d7655d20e3c0011ad22f1c0fc8c7302ca09f4211821d1f5624ec6bb943b0aca300c6ca85e927a2076c3dd813da9ba34d2096c00104e9045e43d820d108a221411c8117056500f67d5803d04f5045e4d585fb0002096c0fd8279150634846c1813d18e60f0412385cb2eba00540ff81f71b2a17740e38179033e0e2c0968029103635dc36c853d12a2045c6c6413d8002360c0db813d1ad20fa46a4840507665b6a13cc001103e2c8468a8409221627c44a09485065634a20fdc893108a07ea12dc5fb0002367c6bf881f04b631bc0fc83c1048e347400a81f71b2205e40cf910b025a27a44d38d7284b7000412d423990f60834000823904f20a1c14497db1a42360c395828f880a200ca1a8422851b2c845dd4289800207e46398b2118cd0a1e13c887b041a00041408d83178e1cac2a2827d1f5609c4125966b1b2a164c3a94281afb6083213cc87b041a00044428275afb6367a12dd85f1b3d08e643d820d108a0fd412d827504f2095411c8fab04e209ea11cc217000224e44f4936918e6071411c8243317e0ff4a428d3484f3083443d825b04f20a0413d8fab04f90a06106887b04b609e4138827d92724f6213cc0011b06353c40f83b9220109d6000827504f21cac13d89e113be278c4b189bd128204146908d0f1766346435b85450f8e345c3c88a250db2) (q (ReplayFast.packedGroup 6 0xac000801507d600f463188351ad100f6000801507d60594211893700fe4ddca448179295200f203fc937127e4ddc9fd930113b100f6000829b18e500ae43980158032005404f802b002a00f404a402b802a00ac02b807588120282015c01500022a0453e802b2fa22f142038423127e4fec98097ed0136364a015c00100ea005601e8019002a5f6c062401d800229d200ac001007a027400e803101b20064202802b049e0054c2885e51b2900ae00e8001007a033c1f48d4901b20f0403f80871b2a068c3b589210056360c21b8d770e6217ac29d86570496262a043c03d013a007401884050f5d00c60008d20803b027403f8031003a0fa404380011a1a102450290f108421eec9ba9651076235042f583e50346041469d408781fe0274000881f080e031cb18960d0bca17ac0438d18803b00c404e801d00fe00046888409140a43c421087bb26ea58c41d88d610bd6349c0d18d5d020b2424bb34031813a00c407fc409091100c60008030813b00f4bed80cf07d203640008d49089e2f1c000809d1b062a0c5428177038a085c301876b1b2a17949809851132a0ff44a084272ae60ec41c08d3481b35f6c01e8001181e31ca067c01d007a5f6c0008d68803b033c00e807f007a006406c80011a4203fc4c2824f002a365207fc001078234844c28d9503461dac0158d83281635dc29d81e681b3007430183c1019e0f1c03f803d07ee00045418a8528fe2f1c1ff8ae51b2a1dac6c1818f07620ccc69a40d38a76136a067c4030911007601e801d0002614c639401d904a033cc23840300022e6cb188b9f0bca17ac2a1801d18d5033ea73833500fd031e4eb848513c103160008d9a815b000468d40a1940a108a04ac0011b4101fe00c803d110d01d641a8c7080cf0064443403d812a00f400c809e807b21e403a8001012a00f40338019039a045c68d4075807a01d400080950fe600646b18c6d29ee105c4cc40758002025401e8067003207346b1872d0766000400c87f314e618ac6c393d50eae29d40678d710a6201d2033c0191ac60fa46a1403d90f200f404a800100322bc468d403d807a0254000801918da07341ff807f1a5e0ec400c8a7514e65f445e083c10fe618ac20c80671b0e14e4968407f8fe6180c0568001003229d453997d117820ffc1e093cf08461eec49e984f103626f46b886d90dde152c3c794170eae20ea01ec3c7012a0fdc00c81cd104a000401e8d2f0776260449c893b1f5650ecb0d8d7d0142363c425871f0bd20eec000801914ea29cc0e781bb03b607745e0807f01e235c42b484f90896106406340a18032627c6018179018a35c201ec7f307fe0efc000801903760ecc21089391f564f443dd845f1ae200f41988bc0812b21e405080ff0002034c1fb80951a3e018c2028423127e26b49fd85e50cb2364c2a0809b8ed6360204ac3c10c061fcc00087032f5e1d5c3bd8775000a025404d8a77011e4f5c202881b0de261442f58d7281371fccbd7877b000a1dd43ab8703000210140df812d14ae34fc9eb809a812b000468e8119012a345a069c001014203fc1f480d31a3e359c0318001130a502c6c9934d0ed626246138d8081a70fa400080d31a2235942028803020a614430789390bca3eac6b0884b0ed61cac6af40d38212000468e83ff0f6e0c9c5d940a190f2034c06c83f701fe1fcc00080a118de5e5c68e40a1878e0284bd787570ef604f2050c00118b6045c050413d8bda195c4c789bd2f2e04660008d0d2efa345a06cc0ff064e0fa406c80011a225e5c63140ff8fe603fc0e2811907ee105c9ea831f2a55046607f887907d200046d181191aca096cbe783b1064a349a08cc3ff1b461fcc0e2819d000261442f289a11b2103fe07f83f71d2a0464069c00118e2018c2f681bb0766109c5fa893f02f24fec980965901a5046e22b8c6682331fcc9ea8757042e20f420b986d1d2a0f1c00080191486023c31585cd015a303c0508c6f18d231743968535076201d207fc00105c20fa419380ff04b6028400083b310f25f3c6b240ff864e21e406cd85300022e6c5068c6e81a7364cc4f8d808137206c29a89c12809023e3f980d30faa0362033cda30aee10644a587f30782180c0e280190afa019c40d838b06ee623ca7886bd013615e2033c7f30c9a124c04786f10b16019a067c5ff0fe64f5410b8417107a1c0c3ba93d701b21bc440d836b06260f9a063c32704a6071a050cc5f07d2318a04fc0011b310276bf6888d2fda150c4c5895d2b0d021e07f8d1480eb21dc213407187660eac63040659056391a031c0011b39015e0008d1e807b01ec2f78056805f1b7c8664019910a0064000802f11023672017c019000221ec13a401d98ca300c6334019910221ec00c802f007a007403180010456368468f85c90852362c6c080651126359a032c52b0ebe0004201882b1532218c4f6893712d24d1c6ba80a11a660eec2124063807a00740318893085200040328c731b0635a4b0d816513c60ecca3e406588521724000881f1642319c6bc80011abe100c14081191a5202846b54063805e00046908001005e00f4018d85f18b50066018887b11020fd4017803d003a018c00080191b42027468f4019800208dcbed8a8515062f1c6ad95cf04fa365408d80191b05018e000803d010e31c2018c88110f60004017803d003a) (ReplayFast.packedGroup 6 0x30c42a68f4e811f3dc40c585431ea1010e021955c805f023c0f5802f00025e9c43c8a82814b17b41dc95f6812f080c5ff40538bca5eca017c1eb00a600bc0008a7714be025c50f85ed0919025e000826104c6025c52880d5089e622c15b8a83020229ac0cf89d2812f00041d5807b080a06fc541942d04060984131822e805f0f1c017809e811f00bc0008a7c805f00bc43981eb0002014c5418a5100f7102450297bc805f00041308263005e297c10b86e4805f07ac4398065005d01e615090e680a7082c43d802f00a6082a034c3250035014e0f580012f4e220453e402f80022a0a013c3ed0035008e0008d56803f11d408e806c803b00046aa4017849e0d42004c327003500160048005003a15643458017004e014a00ec023003a00bc0008a6910e6007c0008a790a8221144c396b1131e26f44c4937700122a142a08001000a005c21a80270d1610cc05e85230eae591400d83ed302e2982029c0bd012d00be011801f110e051c00440239356002200fc5630013007c00e88850011007e004802300f2007c017806913fd007e01185ed00f2195c017899511920024029808f00d2001421a84332daa04043288017003e029c2188251152a01ec2a481091c4a04fc86d8a970f461354870407980f200240298023000a10d42198b3d143a1524b41899511925b54080976080f321e40044053800a10c407e402f8bda1024bc8861313de219c3ab888300a6149408085bb0ca9008e04780228013023c004802380022882004c02f001200040bc8a7900463f64093406f910e1fecbdf4023805e023c218858f0bea25ac49885ab130e008c53487bb13161cacb71402f800227ea004c08f000a10c400b80270cfe19dc00f8009014a000453c8a55077601e40ea943b131a008c4b585f90352298c37e802e80474bec00e4009811e001400b801f001201bc05385ff0df6072c292855b191a0072004c001011e00142188017004e008c00f8a790012094c4b585f903522274531807b0a960ecc0dd90cb015e15545344009811e00142188017004e008c00f800912d617ec61985f90352227453494fb14c5002653c801d0bda0024afd4127802a2972047c169011e00044fd8a810756006400e97cf2f4e29e443c8a84811f05a40978603000a00045408a5d011e30cc4428a6914f221ec5908a84811f009c000801f002e008c2188921113a1a2c33b801d2602049c4c48a53210e2614542808f14c105a6000888102d2007442289fb14a6261c20295cb150a21d43db8a7882d3220400e8845000a252c0008169150904be002812f1296090c00e8001150a049c0b4c9870bca52bc15b8a60824f005c011801f004e00044a58a85080e10c4b1897a70bca049c490889c825f093c32e8097063e220a093c00114b9042600285570ee2220a03ec4052f55011650292fe8037000400d84071a9221cc062401b803600646a1401b808a006c03e812f02d234e40848d0d042221fc09386d30439042609781091a8a08a4c28412f9a7e068429a8d45025e58c410ec8791a9104be43f812680fb006c03e8127025e352410f9631034317942f6821d0342317a10fc12f1a92006c03e8127043e58c4114c0450bda17ac62f85c71a75087e02281699a8a15042a38d3d17c234ea097c01b0fe604bcbdf8d3e825f14d4097407d912e14940228a5914ae14d42a08547021234fc69e8d3b1a1a18f425e85ff2b165f1cb19807d0eae087455784490b5a1dcc6a44109808a14d42a085471a7e34f47158d3a8037005400d8d36808b05a46a1821f176a011468681091a92421c4c497ed0cf6196469e8d3b0a9a4c6c6a24109808a34340b48d43043e1fccbdf81091a7104be43c8d44808b087c09780451a9104be10f812f02d208ac4c49377295208a469c422b82d2350c10f8bb52fda19ec69e95ed1a7505a6336865b103e05a4c238c5e843f087c69f8bb5110a21ec6a28d4902d21d0c62f421f976a34fc6a18537123e00544088426834334fc52b85370a5e06845da98151a7508760008d40841f0734397820e84330824107852b0002361a107c0011af9082629a8541000235e20fac00114ed07ae0008a5a83cf098416c41dd864e02820edc1630cba291a0cccc0104d9063e0c7919e82fb0d748ee40f18a6a1962064c0f10c720322091c639032902f609180bc828f1a2c0cc40cf819e05f46148147189d06360008d5a819f06340678f430a7e3d720e5c4330862129a048c091151504f62ff813c8287050cc4141a38346365a0e3c5430a9a35fa0dbc5411b0506b633a834c8347362468e94511785067e29a854d177906660028123033104662a08118822f17b408b4115a3b60d5c8ee40c9888e505406485690fa604520cec81f0bda23720ccc6770359063e1b1919682cf161c3eb95410922206a0a1c80128d904f63fa94d8825b161c1a24119ab0a08f208bc7bb11b9041600a87e280e3000403840ff853207d206cc14b0411033e09981ca819317fc10f40c78fc219ca062c01507f5028600a83f0813f00541fa40698d1601a204ec8330191026e00a8398812b00543564087802a312203fc015271500f61209506805716343164015802a21cc00a8019005600041f58d630ec2366a015c01500561f8400083eb10e600f46b085e502ca614201ec02b002a21cc3f0800107d6059403f84228057))) (q (ReplayFast.packedGroup 6 0x314327802f0032105c3f9958f011607fca0a80c900aa1f4c56581eb027a08d40b4408b802a000403a800f013e085c3f985a11aa2105cac787570116622c0808140811701d4007809f018a00540008d5900a2008c3f984172b1e1d5c10b85a11aa207ac06a833b0ada1cac29a801918c2290c88380710366580c08f898913165f3ca68945d049622b41d2406b802a0144011800100ea089c0078103013e085c327865313121c440358d5b04e6105c3f9958f0eae034c6a7808b0b423542069c5870c7204b4318970d1aa101ae00a8051004600040078d590a8e17ac40f84da80a300540008075001e356404f8e95031a207c0288d4f00d635342f580d280d701d400a800100d64e846a8406b802a00040078d5900ea027c74a818d045a07645db4051800200540078d5900ea027c74a818d103e089c0818217018a00bc123819100a201aca0a811718c1014600a80011aa2003c6ac881f1a9a17ac29784da801f01d41138015005e003c081863b29121f5caa0805103da07140cd810c83db005403a8227020617d400c82c50392290a007c075002a00046a58873031a100c43f80230f6e2edc0f68001002a22dc0078d2480eb005400081f500ea352c04f840f10e6356a03ac015000208f46ad807503e908f600a81f500021fcc43980c52f5e5efc3ab8d5128a200245db422d842e000400a829103db20d46304103820600540f6818d10e6027a0f6c0150002352c3858d52820707d40008015045a179408180271ab207b4491818c83db002400a84170fe621e4011958f0eae000400c8bb715965f3c08080711cfa07140f64103845a179400a80c510e6040c0c6422d800200546a941eda602263c4de89951192250400c81332f9e153412983a90f1e180c36c81ed2d1107d600a80011a1d071e0008d62837b091410b81bc838321cc06240a5814a361c2988d70814b151c29a8d6c812f366c3af8d8680c7071c0fa800100ce07040318407012e02946b2822d18de17b4a57422d800208b42078d1c814b071c203809707d6154c0314097838e018c11e8023000210845028d1d012e0294637409780ce008c0e381c10482025a11ec3ab0045019e0e380630ca2221c000883518de08f44c4908700cd05de1708176859b0b8424e41df85c2077a09fc2e1027d006e1709660800b001400d40c98192006a076c0ed003503ce17080f285970b84ba4412585c20492063c2e1018d0b1e170953281f70b8407d42c385c21c32010c2e100410afe170838285730b84aef4107820e006a159c6a300350aae170879c81970b8406542a585c2166a14dc2e1319d0a66170838883e30b840f8428f85c217ca05fc2e1017d0a3617094e085170b8440c428985c25642143c2e12cb90a16170838c84df0b84137428385c24d62140c2e125ed09f617f801a84f70bec00d427585fa006a138c301003509b6177801a84d70bcc00d426985e2006a131c2e10509097e170828284ab0ccc00d42498652006a123c7450035091617082de818b0b8406240a185c20282121c331003508ee3a5801a80c7073411d81e30002367c440985f00c508ee00a807a838f00046cf4177aa6602543cb8639018101ee03d888110f600046cf80632f4e008a03dc11300f621cc0008053839a018c01180531b2210140df83ab2f6601f421085eb0f7624fc6b993fb282a19646bf81c70a522f0cae48d8880a70734029802280f7044c0e68023000201ec6cf41138002019c6cf8d1d002a368c0e08023038a0eac000887b0fe6365c213893f27f65fd433d93011b1235cc4e88d9080cf044c0008a771a3a019c5e1822d0046025e00094250522025c6b2406790c2019c00088811b2e08f44c49377284a52a46b2411390c2000468e8243110e044c00d83ed000234741218d97048235940e094470479044e0008d1d0486365c12081c1047a26544a081131aca100c21141138002090c6cb8241038208f44ca89410c06071441b823b10ba008c0bb8381022508f600093012fda19ec6c88d7f2f8e35ca11dc2410299077e0aa81de846f000c8f3412f825e4964930835924b508be14e873e83cf1c6410e4005800a079a064c005019103b600280ec80ab001402a41bd800a06f2035c00500d503de00280f6801b00140064113800a044a086c005021908b600297d0807b001401e4191800a0642115c0051f3508a600295ac843f0014a2d421d800a1a32014c005005107fe0008d4e81df17142e981fe812700140aa80ef0125084e27e815b09e908460d381ab00a222ea105c01910ae221a0d4c857035107ae16b801a83ab000468a41cb8fe6563a0c7c18f03960d8441841cba4560d9c8ee411583961d3408a41cba33a467c1aa9196831f063c8d641bb882a027a0d4c3030189068620a8066831705ec81f909906ba41da0bdc17b0e4a413a0bdc35506c6420a0bcc603103505a6b17834d01a9051e0a3916306ba45420a3c35506c645520a2c197028904be09792b506aa4aa2097c36306ba4a92093c127025e4b041af92e6827f0054145412f824e0d941ab92cc824f47548e08359239504761b18367239503f607e91ae8213036c93040fda36e0b9c88b40dba51a0b9c8a140bda08a411c31840afa4ce4a141ac9274814f5c9406d817a811f029c04780af0a5a14dc7ae40af8426029e61f80a70a6a14e461a40a7987e) (q (ReplayFast.packedGroup 6 0x6431e81a9014205348a383e307aa0f841868313052a25f40d8925124da525411c80c9006a039202fc0d302c6476a023c15b058e63443cb82b509d2048a016c02506220ea40a8802d0f720a22016c1a9228d00961d4802504e20242012c0d3035249ac1d48269025e011c934802524da1e0407581a924d649bc1d4802d0f5a02ba016c0b50d32134c8599363135100963cd80d324de011c93481a924d61a64012802d063e460a016c08906324942012c0d3008e49a41d48269025e02d40d4926b00321e1c05780250992135406b926523065a8c48a88a5005a076c8ed402d88f2126487482a92ff9009600c80d3035209a41d4812f008e49a49358787015e00b405a870524de1a64486802500bd00b6935802d007243a4932816106321264928857d053e1b0c28a81a52305017e05a80e6808f06a413483a9025e034c935926f003224340bd80ed01f21dfc02380ab24da04dc02f40ab8efe02d43828feb122a246c448894913624e0c93286a9092e204c7139251045e43a416480ab0285017e05a805f24ca00e4073c0e702660c7c8c181350225017e3548497272a090c164857d21d214540169183026a039a023c0f90efe0ea406981a924d603b4134812f016a034448680af00be04dc073802d007243a493282c90d52011a09bc3a901a606a493580ed04d204bc05a870524de1a64012c8ab11664dac4d882d3004a1cda08ac7150439017e099813b026e43a48ed91830592017c2c240f98752034c0d4926b04d204bc05a870501f20b42076c90d0992135407640f9a4de1a644868915123625244d88735270603e2089d1db02fa43a207cc4c901db134c93281ef015d03ae00e83b90226078a06ec3a9012206a4538835506c6006448680eb21f603b48c580f902c24b2c06e8783052e4b3c18c929481f305f490e40ed86aa0d8c07c8297062e4a52075c1a901da29c2069c3a901a60244066826901d604ba012c3c7004903b615180f881d706a453883ad01f1034e13880cd86c60d541d4890d01a61ee40f8918b02f603140508837035229c417292a910b2030c1f080cd062602fc0ef863109ba4b3c96490fb01d64b2a070c63b0041034e1aa83630752024417481a92599028e051836306aa4212051d05106b240f2048c147032101be84d835d208100c600a81b704aa00c41e1806f2d220decb9340318f76005401781cd0fae027c0708019000200740568c5b0062067468f406f84f606dc00a802f003201bc0e087d7037e027a037c00f036e04544038015005e0064301809101460cac06986cf0afe15f4037864b097a025407684eb02de18c41398851110d028ec3a80a303864ef4807406f836e003c08a81a900323ebc15984f9013e01bc2be41cd801e0064000801d1a36316c99782788383003c00a81ab022906fe44380e18fe603820dbc019036b090c12741b38d0a093a0cdc3c302f1064689d8359228506369368359251d05f60f4825281a7006400e80d3015905060008130827b083426291ac82630074685412d832e062a08fd22b02fa484208cd24524460d8c8f14117802a0f740ba8348821b04348da928506ca49d2086c10d23a60d8c8e4410d86c20d9c970410ba5da49f41ae92c480cb01946cd41038c4e5e841f34101803a345a079c21f2f5d034e069854d0a9237ba069cbd10a8e2f6a039c01d00e6153429a8bd480e701cc29c80c8806b003c9d28034814b006400e80a5039a37bc2978e02814b006405280730a6237b2052c5470a6a37a2039c019003a3802026c00301860c4c03e807f001e05343bf8311061a028406298d101ea077c1f083e307b618f402680a501a618c4079810104ce01cc1ad9199235645b40da91a4820347a48f0916f21a203ac8f1407384ce000c1868311029a1dfc8ba921b23de1c0403982cd2429034e8048ff506b64052064c019003a2f62052d00b1fee0d6c80b408b8396221a03ec32b011609c4001820500fa0ea413880c529120064000801d1a363e4c68c408b84e20284112827080fb09c40078003022a01d61ed80a080d701ac92f82e9229901ae17282e72281015695892e305ce4572029c79f0415014601f8262808b4c049bd8926804b211404f402390fe018a00ec00f0756008c02280510002009400e8bc6804b003c1d58023008a01442028001004a019cbde8937127e4d34bdd93fb0cf65d146c6855d1aed007600e80088047008c028c00f075606fc2028001003221cc0288d992db2014c43c813080a700040288019001e10141d5801d037e21cc6cc942d00fa1f1c6c78421126e4d34ba28203002a09cc0968d87021600245e04051880a003c1d581bf10e6108449f93fb285a080c32c8051002a003cbd988790bd6027c13980010032014cafd85410a6a0154052812d1ad5015600a801d000200bc00c97c1177a032410c4051880a003c1d58421126e5ecc2f5893f27f619649cf8873269a5d140808001002a00646b7887900a6150429a81832646361200ec1c1001e0eac00e8045080a000406297b308424e7c2f5893f1b2a35dc9fd887f2f8e19640db80628047618c00080191b3500760629863000200644398d9a801f003c00c80150039003e000801500ea089c0078d5902060144011806b1a9a01540c6808b0232353a045ca3f28290156000801500d6353403a8227001e040c2c3809f042e) (ReplayFast.packedGroup 6 0xd5401a8415110e204c42c802701b60084049c157012503fe03b87a90d521a9c00c85f7117606ec44340778d521a9c3558675002a205403b80ed0356047407f40ed801e0054515813680ef003c1d58015102a048c35486a70d4a1aac33a800f003203b406280a1027e24340d58077117504fe050801507b624941de814905560d32076c015102a048c3d486a70d5619d4007801904d203fc0d5890d027e24940138887116a03b209fc6a70d5619d40078015026f0d2c48640ff82461aa407f82690f521aa43538675002a0064013888701aa4e8c46941238d4e1aac33a800f002a00641268815031e02ac9d1811e823b550406240ffaa82027a07dc3a910860d941ac91be81eb00040d140f3935e4abc94c9275231e03fc96f40ef80020482072c36306b204ea06fc0df22aa0d5c8b140df86ca0d7c8a84055862a037c1748054807f120c01f40e3a29e0b948b540dfa27e459c172914a80f302dc15d80c5014220dc007801500320f0c40b8253000608dc03c924d06ce06ac8d440d9865603d40344037806e2f1a068c0a1018a02ee41b800f002a425c84a927710aa2164973811d06ba4b041ed817107ba0ef405f805f2cb6048c9e240b781020532059c26105ba03ca055c3ab001d02a60008164813749d410d92de81070514065407980060d4481780fa80d722c488e406181a20ef493c927524ee0c343b2925280b3018402c806b05ce01e49274081849221fc062407f806e00045e34061a4aa4a1c15090ee80b3450489c82a10441015692e82e7227d01061de80550082021c111404180c201fc1de80330906020404d82e700824a444a782ad1152003c15291bb062e462409a805902fe0614041409ba28a45241568015001e0a64152826304be458c88d867500260d7c478831722a2251418c910f069e4dac8b083c70175020603084a300ff0ef403f82e702ee4ab203fc3bd02ee4562030c3bd2566457c12c800f010e05dc11192db09061a5403092e711e60a1414a82ad23964a7402d8257120e02dc4a3818101c501860bb92db0d2a003c00a87bb00c20a9407c812680c3120c14a82ad253a00fe36186e70906268c4d28947114e0cdc06f81b880771a54349869125dd00de01b8001007620d45cd403b8002003c07280370076007411c8001001e218420383ab056e2ef4210891f0a6a008a01dc76104b500de00c80011781002e0a3803700160af40aa982f0401002e01b804b02a2002c0ab8019002a00ec129400b806e025401f832f001500fe01b80610b0e051c9b686250b9e18542e2803f09ea197c03f800b2cde0364812407f812a00da01fc15101de00dc2c3858d02b65cc4005c151006e09d40258061001603bc2c3813f093604da01bc0190b0e051c9b6800b00c20204312861509fa060c03f861d0b9e17442e985c50afe15d401b8523007e1b241a1403f8ba617142e785d10c3a051c2c3936d00c2002c312861509fa060c03f8151010215fc01b8163030e03bc2ba852304ba162c01f881b0452221c3ec813f03565b1c80f84d51f7502062c386250c2a13f40c187ad00ff02047e88fdb099e3f52005c00b00c3005413e85d10b8a0544145809b1035002e005858b0b1a00541a6400b82a2002c84a907f001e09ec0598359050a42d2005c07f00c20c3400582ad001e09ec15288f305ce05a2030c5870b1a01840278015035d018604386250c2a161c0a3936d00fe13f413d81510156161c0a3936d002a003c145806121163f247d28fff211e1354241818919a501861d7806101523f12030c35700c102a62c3814726da41ec7d1907d09aa120c669407f84ea267c0a885d10b8a01fc142881a80ff09d40258587028e4db403f829b015101fe0a8801900fe021c03e80ab0ccd05460a882bb00fd054615d8587028e4db431486250b16174c30a801502f613f4007827b11e60b2c0be816103220b9c005966907aa0c440a8823f09aa00740ea4191801e162c2c6834d02d105862c5858d069a05820bec2cb001e162c2c6834f05ea05840b482e7001505ee143827c82ef00540bb4147802a051c0bbc28d04f5051e00a814682d33edc7f0835f1f89058680290b506be41fa0a8d0a920060d7c83d41478b9e171404384ad051609ea09fc00118d502460488147227904ee931903d00490486090819f0a72361a09bc0032d8d04860cf8bc082271b8c89a40f984be098c00981ac81db105c0b440eb802a0f12044c2610111023609f826c803f023400f40e78242003a072d7a71789038606082b881af4e1400d828709f1032611d84f881771c2405d82d4816741fc1ab90048157171410340a7842e0282044c6c903cd017e07082be808f05dcc684035849e47aa016c35300e100960698025005a05748ed402d804a034c1d4890d23b600640be4025806a0ea4069802d015e43a4012890d06a603140508837008e06a40bb926b228e0244188830d0626460c928876524d9011e00c83a931a2024409d800117822eec2a084d317861e94935403581a6009401a81a9228e055c8ed40358752034c01680af21d20cbc1958313035200d40e9926d0f0649aa01ac29d061a4942016c0d321d200b48c183a906a624340128047012204d402f8035035249ac3d680a700021cbc5dd403580be0d4c1d4890d004a011c01680d30f5a031426490e923060ea404881350166)))) (q (q (ReplayFast.packedGroup 6 0x1442b8859109e21cc04e8063045601a40508011014e0f841eb802d077a017c0234011802a00bc00c863101ee1c6c261814b0aea0afc02a40058dde006404f80c5110e001406a81b500ee003a006c8151026201c055800f002a003404f885910e6012400885d902da01b41628043069200acb1c80e5004a0d5493f40118156201c40a800d00e6012404f80a11002204c010800f002a006400880370136004c02981430dfa4cdc004824e806f00440558807102a00340398049013e213c42c80a10352008400a8037001200e60078019049e40d48058363203500de39d867d0dfa1a0c40a88011026050c0b3849109261e5c3d380b9021500460558807102a003403980490042204c400809f10b2213c439801100c6211405081a9001e005400c864f0002004c02986fd02ce39c43cb8037028602c4a658491092603bc4d780390e7602e4341810b046204e404b86592f9e26241db93771a4e34ac54c8d34807306a400a802f2afa087437f803904d612fc9784039801e02bc0d4809104d204bc06e80b525b200e496f4073801e00540964053801e005433e96070e76062a009c2110356004c2c6954102ce0a9a024c0210156201c4098801102a003404f8859109e21cc00880630142003c00a8019291224340cb804900a6193c00081432c0e07f437e94cb0922124c0868121020e082408d8d8f012e06241dc91cc80a702ac4038815001a012400a800f121a065c04f948910e6018c05088130042006403793bb03fa093cb4381530286057c37c80c90c96052c0864049801e243400fc01503e5004600780150d9200444868197003e01240f980f28093003c48680150d060d2a00fc00f022e2432008d3950d92027c00a80110c52188c0b782c5022e007c0218167016208cc3d34043838a106a00fc00f003e078403b401f82de188c314809f0142003c00a801902ce124424994cb01621e9cb2d80c904820004047816507564b42008c01526e60054017800f031655f404d8114801b20544008813100e02ac010801900e6014c4438859109e009c00686c900220f741e9801f0086193c1ee83db001e006452185d3267e0eac27786670779010e18f81d6803f00441ee83db0d92009c00f85d90c3a0664079868300863e9c0374043802a4e8a00fc01107a60f741ed8015020600441ee93950d92009c0318015001e0064082933f01e618c444f851302e660dc05b801f021a007402140118d92009c00a802f001e24340c5957d0136022410e8715014e0f5c016805f016d003600c8073110e009c427885900c6014c40a88011026201c0558021002a00bc00780110c9e029c1d580bb009224340c5957d00da581c2f086fd001a03dc236849307aa0afc107820900a901b60e481c50589012600a83db07a65e841de9837064602da008c00f0756004201ec015012a02e405f9540806b0d8c1729074802302ac4038813102a01cc0298019110e00d4013884f10b2008400780bb0022410401e82e507b64172008c02700220f6c1de80b702ae1f42008d57d001e00440c5890d004e005401780b700be0c3418883e105b60f2c00686cd2c0e05b4a6682c500da00a402480ff0121017e01783e7077a05bc02f8093058900d6013884f10b2003c51583d307aa00b41de80bb016e055c001402d801e04bc04d818b002a00bc00c802d01ca033406d80350126017a039c8012f5e21cc4378073018a0442002c00507b61fda088c01901eb00241ca40738eae21cc0628801001e006436c80092f7e03d4039878f02d6270a021c0ad0a82075200fd68b08da157c0178043034e007c01440ab815609ea085c4f9063a1754236961481e71df432581110c6103a600e8238807300e434d84d501d1037e96e91c706be4af2055c015051502a606f88048137028c01e4077823e03948f5835501460092037c00f003209340c7403d80de41e2015c41b2c720042010c03d0f521aa435386ab0cea1bc4010809f10e6027c0508271001e005400c834b03ba0acc52380cf0152042a010c6f10de62054409803d00ee1ea435386ab0cea005407980b700424e8c1a6817301d9008635486ab0d4a1a9c3d4803d1026200440a86f30de203cc0628859016e00842d1864b109e0054007818b121a60dc02f80910056039401280cd072249fa015c0c50232003a010c077007a1bcc35586a50d4e1aa43d48813102a1bc407980b73122031445d884f10b219d400780150032029401585d90c3e03b410993a3004215d4051809a805719c43d486ab0d4a1a9c3548077007a204c40088150de61bc407980c51176213c42c80150cea003c015834d03162434c1b8021012202ac08cc3cb0176004407fc2e9073e04ea079c00f0032009c44381cb00120c7c3bd81b1014a15f4127811881db07f40ae93ba807b03fc03b87a90d521a9c35286ab0cea19c400a802f001e006440a80ed0ff20474050809f04e209a442c812310261bcc378803d052642c4bbc83ab0636291c06780f28247027c439841a823b2054209801501fe19d435586a701da1e5c00783d507a604bc03b81cf0d521a9408e8123004e02ec1de82e503be0b1c3dc81f102b6461493990eb032602ba091c7a90341008600a8797005e09c40108093058d047607f80150cea1aac35380ed001e0f541e9812f07b201dc3d486a5005e006407280a3004a) (q (ReplayFast.packedGroup 5 0x5400d804b01b1004e00f8855001e004c010800301860b1c15c813c8043004c014801f109e2164003c015000600ac1ed800720160a0c0a24013803e213c42c8855000a004c05b82bb010e000c01081f7002a006418880a107aa06c4074807103f5008600180b7055a0aec0058087002a0a04188802101960c3cb5f4021802a0a04027800300560a34017800f07aa00840de80e903f600d41ac90e523fa4924251923e806b449c86b813522e9004e05b8029003e213c42c8855001e000c804900b002601dc15880a107aa0fca009c015002500ce001801e80570f6c046402990aa215c00f82e9005600a413280e7014100a617280290066030c163804c80670b94132800f00f204ba015c0a1001e099cc40832b028100a605083db0f410096007885710aa412c05080bb01a60394946401f803e215c427885910aa003c00a924d205e40b48f3836706ba46a490c807506a2030405c802504de02842ce9742804b005405c8195278d007e42b884f10b221540028015051a007c14a9247205e40b491d803b004a489c16082af21c247e4014804b005604cca2984c9114500ae02d8483006663740424029a1c200fc8994025a49a0054146800f06ca0d648d49219009e05c40e84021856a031c3cb401f90ae0014010801f248d008609980b6803f005407c801500360b0c152828d10ae2154007806b003e0084456885723f20c341528857001e215400a828d004221140148001004900a615288570251009692689f32431008697791d106be4b1a00fd10d219e0d7c87c4017802e1e1c3c2928a802f4a043c0928280270f6c14180828023042407182e305d24ae2006c27f016500163d488151026201c0558015001a0014008801310ae2164427801f004e0f6c01081c500da01c400b80bb077a055c03e4021803e0f741ed802702e6006401080250592043c0fb40258bb200f40f0835080430054108806e8027004c0064011801a0044009c0c500d10046002800d102a200440988070156008400a885710b2213c0088027004a4dcc0094025804e00549b9802700e6193c2f086fb0dde005401780252b0207f445b8477013200ac0ba8215005100ae00780190c62227c28880cf021900961218017801e0064129818e80231bec377801901420f4c008930d2a56005c16481fd1169005e05083d32a56193c1ed8015005e05c4108831f03ca0adc09595a6802302841ee83db001e005400981710022084430f864b033200e405298d302b202f48468035215d004e00c806f03664eea008c0a107ba0f6c00c803d0656005a002c00d0df61bbc40a8813100e02ac0108015005e003c486818b0136) (ReplayFast.packedGroup 4 0x1041ed8163001e005414682a501ae037c05481270102050426a820f008a060a00dc017001a000c00c824f02ba055c126800710ae2154002801b003e0a9430181790bbe03b200fc00f002a00441b180e506ca03f40b881af02825f8c02c401b801a000c00c824f029e05740b1824d0142001c42a800507b6006c0078015051a0a94255956901f6020418985210149006e05083db0006053c0ab81630266001c42a800f004a024407280a3019a0c4c1869187250a063402e9256802f000c00c824f029e055c0b1824d0142001c42b884f10b22154002800f002a04942d485f7002621fc03d81790bae1fc49d180e5005a034c9448313002d004e007804101a20f6c04882e9230a0c4c030400d800600640874007800e0f0c0038003003209da003c003016e001c12080ea800f21540018019214209342d480010262007400c80ad008a09e2001c0a10026620443f887300c600cc0098029003e0014001832b054a4794189878123d1000e43f887300c600cc1ed8003002604cc00f885710aa0014007813d010e0c34195831302261b840a080070f021b7c871837123f5001e924835f242d000e0508859109e007c01480070006215c42a8015005e001400783e100364794804900b027a0afc05f862f0d72478c3c3800d0045006e00f80030186))) (q (ReplayFast.packedGroup 3 0x215c427885910aa001400a800d0026002c0208011048201c2008c00510aa215c0018007001a004c42c884f0016004404380a70142006412980b7018e104c0e2801507ce5d44ab140118082029c050800f002a0064008836301ca0d941e980fd02e21c8c00b814f048208fc2e68210802f02dc0fc81b08017193c050800f002a00640ab80b7008e002c51581b1051e07e2005c00b01c1004e00680a70142001c42c8855002a00641ea8013062206c411f832b0b9a177c028401387aa0f6c0078015121a0c4411f85cd00d9003605080070006215c42a80050032093c0b18157029e003400b801b0026028400c824f02ae) (q (ReplayFast.packedGroup 2 0x40018005001e006400e809f018a002c02b8d1b2f4e348443c87f31a3a001c0988927127e5efc9fd80f10201002e001809f0826031400c808101ea022a003c0310335000e439800300fe002c003400380060022005c0010006009c0b287b710fe019a003c0010006009c007801900ca071a001c0070006) (ReplayFast.packedGroup 1 0xc00080eb001a01a2001c00d00d2003413d800b0002000c00280190102002444382510fe6001cbd7831907920502006c0030189001e001809e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40286 : (runProg 6 (evenMask 217) (s40286,get4 s40286 0) p40286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h46 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3083 124) 128),Z6204,(R u1 Z3 1)⟩,⟨Z617,Z3992,(R Z7322 u16 16),Z617⟩,⟨(R u32 Z1575 32),Z4808,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u107 Z2277 107),Z5293,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z162,(R u128 (R u124 Z3302 124) 128),Z6520,Z162⟩,⟨Z929,(R Z4184 u78 78),Z7475,Z929⟩,⟨Z1851,Z4930,Z1851,Z1851⟩,⟨(R u113 Z2514 113),Z5463,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3495,Z6857,Z300⟩,⟨(R u94 (R u88 Z1135 88) 94),Z4464,(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z1996,Z5049,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z5726,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z469,Z3735,(R Z7066 u16 16),Z469⟩,⟨(R u94 Z1346 94),Z4702,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2102,(R Z5170 u78 78),Z2102,Z2102⟩,⟨Z2841,Z5858,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3111 45),(R Z6268 u16 16),(R u65 Z28 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),(R Z4052 u78 78),(R Z7355 u16 16),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),Z4857,(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,⟨(R u109 Z2320 109),Z5318,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z186,Z3351,Z6624,Z186⟩,⟨Z999,Z4236,Z7540,Z999⟩,⟨Z1880,Z4955,Z1880,Z1880⟩,⟨(R u49 Z2531 49),Z5493,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z335,Z3557,(R Z6917 u16 16),Z335⟩,⟨(R u87 Z1194 87),Z4548,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,(R Z5072 u78 78),Z2047,Z2047⟩,⟨Z2736,Z5748,Z2736,Z2736⟩⟩,⟨⟨Z500,Z3793,(R Z7180 u16 16),Z500⟩,⟨(R u27 Z1374 27),Z4738,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2200,(R Z5192 u78 78),Z2200,Z2200⟩,⟨(R u88 Z2879 88),Z5980,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3151 109),Z6312,(R u65 Z62 65)⟩,⟨Z808,Z4106,(R Z7383 u16 16),Z808⟩,⟨Z1754,Z4885,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5369,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3393,Z6725,(R u65 Z225 65)⟩,⟨Z1029,Z4306,Z7693,Z1029⟩,⟨(R u109 Z1925 109),Z4990,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2578 49),Z5617,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3619,Z6941,(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1267 27),Z4626,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2063,(R Z5096 u78 78),Z2063,Z2063⟩,⟨Z2772,Z5806,Z2772,Z2772⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z3831,Z7244,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u124 Z1455 124),(R Z4763 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u43 Z2224 43),Z5215,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2956,Z6050,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3211,Z6420,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4148 u78 78),Z7421,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,(R Z4908 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z5410,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z265,Z3451,(R Z6775 u16 16),Z265⟩,⟨Z1095,Z4352,Z7757,Z1095⟩,⟨Z1976,Z5029,Z1976,Z1976⟩,⟨(R Z2649 u60 60),Z5638,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u88 Z398 88),Z3677,Z6998,(R u88 Z398 88)⟩,⟨Z1321,Z4675,Z1321,Z1321⟩,⟨Z2084,(R Z5142 u78 78),Z2084,Z2084⟩,⟨Z2801,Z5831,Z2801,Z2801⟩⟩,⟨⟨Z592,Z3878,(R Z7300 u16 16),Z592⟩,⟨(R u94 Z1500 94),Z4784,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2241 107),Z5263,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2991,Z6094,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3090 124) 128),(R Z6234 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z627 45),Z4008,(R Z7327 u16 16),(R u45 Z627 45)⟩,⟨(R u32 Z1582 32),Z4827,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2307 45),Z5298,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z166,Z3317,Z6540,Z166⟩,⟨Z933,Z4194,Z7481,Z933⟩,⟨Z1859,Z4935,Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z5477,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z307,Z3501,Z6871,Z307⟩,⟨(R u94 Z1139 94),Z4468,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2018,Z5056,Z2018,Z2018⟩,⟨(R u49 Z2694 49),Z5732,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,Z3758,Z7097,Z475⟩,⟨(R u94 Z1351 94),Z4707,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5174 u78 78),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2861 u64 64),Z5865,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z3119 45),(R Z6274 u16 16),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z4071,(R Z7359 u16 16),(R Z746 u16 16)⟩,⟨Z1678,Z4871,Z1678,Z1678⟩,⟨(R u109 Z2324 109),Z5322,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3359,Z6646,Z190⟩,⟨Z1009,Z4248,Z7586,Z1009⟩,⟨Z1885,Z4960,Z1885,Z1885⟩,⟨(R u113 Z2551 113),Z5498,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3570,(R Z6922 u16 16),(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4552,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2051,(R Z5080 u78 78),Z2051,Z2051⟩,⟨Z2746,Z5790,Z2746,Z2746⟩⟩,⟨⟨(R Z507 u78 78),Z3810,(R Z7184 u16 16),(R Z507 u78 78)⟩,⟨Z1413,Z4745,Z1413,Z1413⟩,⟨Z2204,Z5199,Z2204,Z2204⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6000,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3181 u30 30) u46 46) u64 64),Z6332,(R u65 Z66 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4117,(R Z7390 u16 16),(R (R Z824 u78 78) u96 96)⟩,⟨Z1769,Z4890,Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5388,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3399,(R Z6748 u16 16),(R u65 Z233 65)⟩,⟨(R u88 Z1034 88),Z4311,Z7716,(R u88 Z1034 88)⟩,⟨Z1943,Z5006,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z5623,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3635,Z6961,(R u88 Z382 88)⟩,⟨(R Z1301 u91 91),Z4632,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2067,(R Z5101 u78 78),Z2067,Z2067⟩,⟨Z2779,Z5813,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z3847,Z7251,(R u107 Z551 107)⟩,⟨Z1477,Z4768,Z1477,Z1477⟩,⟨(R u107 Z2228 107),Z5220,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2968 u60 60),Z6062,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3236 u64 64),Z6430,(R u65 Z128 65)⟩,⟨Z895,(R Z4160 u78 78),Z7439,Z895⟩,⟨(R u43 Z1802 43),(R Z4914 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2495 49),Z5417,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z272,Z3456,Z6782,Z272⟩,⟨Z1114,Z4366,Z7803,Z1114⟩,⟨Z1982,Z5034,Z1982,Z1982⟩,⟨(R Z2653 u60 60),Z5643,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3684,Z7024,(R u1 Z414 1)⟩,⟨(R Z1330 u30 30),Z4679,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2088,(R Z5147 u78 78),Z2088,Z2088⟩,⟨(R u87 Z2817 87),Z5838,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z602,Z3882,(R Z7304 u16 16),Z602⟩,⟨(R u94 Z1550 94),Z4792,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u43 Z2246 43),Z5278,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 (R u27 Z3015 27) 43),Z6112,(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3094 124),(R Z6242 u16 16),(R u65 Z20 65)⟩,⟨(R u45 Z634 45),Z4036,(R Z7343 u16 16),(R u45 Z634 45)⟩,⟨(R u27 Z1591 27),Z4833,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5303,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z175,Z3322,Z6551,Z175⟩,⟨(R Z959 u23 23),Z4204,Z7491,(R Z959 u23 23)⟩,⟨Z1866,Z4941,Z1866,Z1866⟩,⟨(R u49 Z2523 49),Z5482,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3517,Z6897,(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z4530,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2023,(R Z5062 u78 78),Z2023,Z2023⟩,⟨(R u113 Z2713 113),Z5737,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,Z3762,Z7132,Z480⟩,⟨(R u27 Z1361 27),Z4718,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2171,(R Z5179 u78 78),Z2171,Z2171⟩,⟨(R (R Z2866 u24 24) u64 64),Z5956,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u109 Z3134 109),(R Z6282 u16 16),(R u1 Z38 1)⟩,⟨Z752,Z4088,(R Z7372 u16 16),Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4876,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2328 109),Z5344,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z194,Z3378,Z6676,Z194⟩,⟨(R u88 Z1020 88),Z4270,Z7592,(R u88 Z1020 88)⟩,⟨Z1889,Z4965,Z1889,Z1889⟩,⟨(R u113 Z2555 113),Z5504,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z348,Z3595,(R Z6927 u16 16),Z348⟩,⟨(R u88 Z1239 88),Z4604,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2055,(R Z5084 u78 78),Z2055,Z2055⟩,⟨Z2754,Z5795,Z2754,Z2754⟩⟩,⟨⟨(R Z511 u78 78),Z3817,Z7191,(R Z511 u78 78)⟩,⟨(R u32 (R u27 Z1418 27) 32),Z4750,(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,⟨(R u43 Z2212 43),Z5203,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),Z6016,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u94 Z3191 94),Z6344,(R u65 Z70 65)⟩,⟨(R Z828 u96 96),(R Z4122 u78 78),Z7400,(R Z828 u96 96)⟩,⟨Z1774,Z4896,Z1774,Z1774⟩,⟨Z2435,Z5396,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3417,(R Z6764 u16 16),Z247⟩,⟨(R Z1065 u23 23),Z4334,Z7742,(R Z1065 u23 23)⟩,⟨Z1956,Z5011,Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z5627,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3653,Z6982,(R u88 Z389 88)⟩,⟨(R Z1306 u91 91),Z4648,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2072,(R Z5120 u78 78),Z2072,Z2072⟩,⟨Z2784,Z5819,Z2784,Z2784⟩⟩,⟨⟨Z568,Z3861,Z7274,Z568⟩,⟨Z1492,Z4775,Z1492,Z1492⟩,⟨(R u107 Z2233 107),Z5240,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2973 124),Z6074,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨Z146,Z3263,Z6440,Z146⟩,⟨Z904,(R Z4168 u78 78),Z7445,Z904⟩,⟨(R u107 Z1819 107),(R Z4919 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),Z5441,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z289,Z3463,Z6800,Z289⟩,⟨(R u94 (R u88 Z1123 88) 94),Z4444,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z1988,Z5038,Z1988,Z1988⟩,⟨(R u124 Z2668 124),Z5649,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R Z7054 u16 16),(R u65 Z440 65)⟩,⟨Z1337,Z4689,Z1337,Z1337⟩,⟨Z2093,(R Z5160 u78 78),Z2093,Z2093⟩,⟨(R u87 Z2823 87),Z5843,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z607,Z3886,(R Z7310 u16 16),Z607⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z4797,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u107 Z2269 107),Z5283,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6132,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3098 124),(R Z6254 u16 16),(R u65 Z24 65)⟩,⟨(R u109 Z663 109),Z4046,(R Z7349 u16 16),(R u109 Z663 109)⟩,⟨(R u87 Z1618 87),Z4851,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),Z5309,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z181,Z3327,Z6562,Z181⟩,⟨Z992,Z4228,Z7525,Z992⟩,⟨Z1876,Z4948,Z1876,Z1876⟩,⟨(R u49 Z2527 49),Z5487,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z331,Z3524,Z6906,Z331⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4538,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2038,(R Z5067 u78 78),Z2038,Z2038⟩,⟨(R u113 Z2720 113),Z5742,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z3767,(R Z7174 u16 16),Z488⟩,⟨(R u27 Z1365 27),Z4732,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2178 u46 46),(R Z5185 u78 78),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u128 Z2874 128),(R Z5967 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3143 109),Z6300,(R u1 Z42 1)⟩,⟨Z773,Z4102,(R Z7378 u16 16),Z773⟩,⟨Z1742,Z4881,Z1742,Z1742⟩,⟨(R u109 Z2360 109),Z5350,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z205 1),Z3385,(R Z6715 u16 16),(R u1 Z205 1)⟩,⟨Z1025,Z4294,Z7628,Z1025⟩,⟨(R u45 Z1905 45),Z4985,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2574,Z5603,Z2574,Z2574⟩⟩,⟨⟨Z360,Z3615,Z6932,Z360⟩,⟨(R (R u88 Z1253 88) u96 96),Z4618,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2059,(R Z5091 u78 78),Z2059,Z2059⟩,⟨Z2763,Z5801,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z521 43),Z3826,Z7200,(R u43 Z521 43)⟩,⟨(R u32 Z1425 32),(R Z4757 u78 78),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u43 Z2218 43),Z5209,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2942,Z6036,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R u94 Z3200 94) 128),Z6406,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4132 u78 78),Z7412,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z4903,Z1779,Z1779⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5404,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z258,Z3433,(R Z6769 u16 16),Z258⟩,⟨Z1077,Z4346,Z7748,Z1077⟩,⟨(R Z1965 u46 46),Z5024,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2628,Z5632,Z2628,Z2628⟩⟩,⟨⟨Z394,Z3670,Z6994,Z394⟩,⟨Z1311,Z4668,Z1311,Z1311⟩,⟨Z2079,(R Z5125 u78 78),Z2079,Z2079⟩,⟨Z2789,Z5826,Z2789,Z2789⟩⟩,⟨⟨(R Z588 u16 16),Z3874,(R Z7294 u16 16),(R Z588 u16 16)⟩,⟨(R u94 Z1496 94),Z4779,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u107 Z2237 107),Z5245,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2985 124),Z6084,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨Z158,(R u128 (R u124 Z3295 124) 128),Z6496,Z158⟩,⟨Z908,(R Z4176 u78 78),Z7450,Z908⟩,⟨Z1837,Z4924,Z1837,Z1837⟩,⟨(R u113 Z2510 113),Z5458,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z296,Z3488,Z6835,Z296⟩,⟨(R u94 Z1129 94),Z4452,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1992,Z5043,Z1992,Z1992⟩,⟨Z2673,Z5720,Z2673,Z2673⟩⟩,⟨⟨Z459,Z3718,(R Z7061 u16 16),Z459⟩,⟨Z1342,Z4694,Z1342,Z1342⟩,⟨Z2098,(R Z5165 u78 78),Z2098,Z2098⟩,⟨(R u87 Z2831 87),Z5852,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z613,(R Z3979 u78 78),(R Z7316 u16 16),Z613⟩,⟨(R u94 (R Z1570 u78 78) 94),Z4804,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u107 Z2273 107),Z5288,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),Z6174,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3085 124) 128),Z6206,(R u1 Z5 1)⟩,⟨Z618,Z3998,(R Z7324 u16 16),Z618⟩,⟨(R u32 Z1576 32),Z4809,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5294,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z163,(R u128 Z3304 128),Z6526,Z163⟩,⟨Z930,(R Z4186 u78 78),Z7476,Z930⟩,⟨Z1853,Z4931,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z5473,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z302,Z3496,Z6863,Z302⟩,⟨(R u94 (R u88 Z1136 88) 94),Z4465,(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨Z2006,Z5050,Z2006,Z2006⟩,⟨(R u49 Z2687 49),Z5727,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z470,Z3739,Z7071,Z470⟩,⟨Z1347,Z4703,Z1347,Z1347⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5171 u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,Z5859,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 Z3113 45),(R Z6269 u16 16),(R u65 Z30 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4056,(R Z7356 u16 16),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),Z4858,(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2321 109),Z5319,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3352,Z6630,Z187⟩,⟨Z1003,Z4238,Z7543,Z1003⟩,⟨Z1882,Z4957,Z1882,Z1882⟩,⟨(R u49 Z2532 49),Z5494,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3559,(R Z6918 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),Z4549,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2048,(R Z5073 u78 78),Z2048,Z2048⟩,⟨Z2738,Z5749,Z2738,Z2738⟩⟩,⟨⟨Z501,Z3794,(R Z7181 u16 16),Z501⟩,⟨(R u27 Z1383 27),Z4740,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2201,Z5193,Z2201,Z2201⟩,⟨(R u128 Z2880 128),Z5986,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3153,Z6320,(R u65 Z63 65)⟩,⟨Z810,Z4107,(R Z7384 u16 16),Z810⟩,⟨Z1755,Z4887,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5371,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3394,Z6727,(R u65 Z226 65)⟩,⟨Z1031,Z4307,Z7695,Z1031⟩,⟨(R u109 Z1930 109),Z5003,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),Z5618,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3620,Z6944,(R (R Z378 u16 16) u24 24)⟩,⟨Z1279,Z4628,Z1279,Z1279⟩,⟨Z2064,(R Z5097 u78 78),Z2064,Z2064⟩,⟨Z2774,Z5807,Z2774,Z2774⟩⟩,⟨⟨(R u107 Z542 107),Z3832,Z7246,(R u107 Z542 107)⟩,⟨(R u124 Z1459 124),(R Z4764 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2225 43),Z5216,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,Z6052,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3232 u64 64),Z6422,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4156 u78 78),Z7434,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),(R Z4910 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z5411,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3452,(R Z6776 u16 16),Z267⟩,⟨Z1101,Z4356,Z7759,Z1101⟩,⟨Z1979,Z5030,Z1979,Z1979⟩,⟨(R Z2650 u60 60),Z5639,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u88 Z399 88),Z3680,Z6999,(R u88 Z399 88)⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨Z2085,(R Z5143 u78 78),Z2085,Z2085⟩,⟨Z2804,Z5833,Z2804,Z2804⟩⟩,⟨⟨Z593,Z3879,(R Z7301 u16 16),Z593⟩,⟨(R u94 Z1501 94),Z4786,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨Z2242,Z5264,Z2242,Z2242⟩,⟨Z2997,Z6096,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u124 Z3091 124) 128),(R Z6236 u16 16),(R u1 Z16 1)⟩,⟨(R u45 Z628 45),Z4020,(R Z7328 u16 16),(R u45 Z628 45)⟩,⟨(R u27 Z1584 27),Z4829,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2309 45),Z5299,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z167,Z3318,Z6542,Z167⟩,⟨Z934,Z4196,Z7483,Z934⟩,⟨Z1860,Z4936,Z1860,Z1860⟩,⟨(R u113 Z2520 113),Z5479,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z309,Z3505,Z6872,Z309⟩,⟨Z1140,Z4520,Z1140,Z1140⟩,⟨Z2020,(R Z5057 u78 78),Z2020,Z2020⟩,⟨(R u49 Z2700 49),Z5733,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z476,Z3759,Z7126,Z476⟩,⟨(R u94 Z1352 94),Z4708,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5176 u78 78),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z5868,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3121 45),(R Z6276 u16 16),Z35⟩,⟨(R Z747 u16 16),Z4072,(R Z7360 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2325 109),Z5323,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3372,Z6648,Z191⟩,⟨(R Z1010 u24 24),Z4249,Z7589,(R Z1010 u24 24)⟩,⟨Z1886,Z4961,Z1886,Z1886⟩,⟨(R u113 Z2552 113),Z5499,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3572,(R Z6924 u16 16),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4592,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2052,(R Z5081 u78 78),Z2052,Z2052⟩,⟨Z2748,Z5791,Z2748,Z2748⟩⟩,⟨⟨(R Z508 u78 78),Z3811,(R Z7185 u16 16),(R Z508 u78 78)⟩,⟨(R u32 (R u27 Z1414 27) 32),Z4746,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨Z2205,Z5200,Z2205,Z2205⟩,⟨(R u88 Z2885 88),Z6006,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3182 u30 30) u46 46) u64 64),Z6336,(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4118,(R Z7392 u16 16),(R Z825 u78 78)⟩,⟨Z1770,Z4892,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5391,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3401,Z6758,(R u65 Z237 65)⟩,⟨Z1039,Z4312,Z7721,Z1039⟩,⟨Z1947,Z5007,Z1947,Z1947⟩,⟨(R u113 Z2603 113),Z5624,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z384,Z3637,Z6965,Z384⟩,⟨(R Z1302 u91 91),Z4636,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2068,(R Z5116 u78 78),Z2068,Z2068⟩,⟨Z2780,Z5816,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z556 107),Z3848,Z7253,(R u107 Z556 107)⟩,⟨Z1483,Z4769,Z1483,Z1483⟩,⟨(R u107 Z2229 107),Z5221,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2970 u60 60),Z6064,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3237,Z6434,(R u65 Z130 65)⟩,⟨Z896,(R Z4162 u78 78),Z7440,Z896⟩,⟨(R u43 Z1804 43),(R Z4915 u78 78),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2496 49),Z5436,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z277,Z3458,Z6783,Z277⟩,⟨(R (R Z1119 u24 24) u30 30),Z4368,Z7805,(R (R Z1119 u24 24) u30 30)⟩,⟨Z1984,Z5035,Z1984,Z1984⟩,⟨(R Z2654 u60 60),Z5645,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z429,Z3686,Z7032,Z429⟩,⟨(R u94 Z1334 94),Z4680,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2090,(R Z5157 u78 78),Z2090,Z2090⟩,⟨Z2819,Z5839,Z2819,Z2819⟩⟩,⟨⟨Z603,Z3883,(R Z7305 u16 16),Z603⟩,⟨(R u94 Z1552 94),Z4793,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u43 Z2247 43),Z5279,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),Z6116,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u124 Z3095 124) 128),(R Z6244 u16 16),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),Z4042,(R Z7346 u16 16),(R u109 Z657 109)⟩,⟨(R u87 Z1612 87),Z4834,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2313 109),Z5305,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z176,Z3324,Z6552,Z176⟩,⟨(R Z986 u91 91),Z4212,Z7512,(R Z986 u91 91)⟩,⟨Z1869,Z4944,Z1869,Z1869⟩,⟨(R u49 Z2524 49),Z5483,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3519,Z6898,Z328⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4532,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2025,(R Z5064 u78 78),Z2025,Z2025⟩,⟨(R u113 Z2714 113),Z5738,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z483,Z3763,Z7159,Z483⟩,⟨(R u27 Z1362 27),Z4719,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2175,(R Z5181 u78 78),Z2175,Z2175⟩,⟨(R u88 Z2870 88),Z5960,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3137 109),(R Z6284 u16 16),(R u1 Z39 1)⟩,⟨Z753,Z4092,(R Z7374 u16 16),Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),Z4877,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),Z5346,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3380,Z6692,(R u1 Z195 1)⟩,⟨(R u88 Z1021 88),Z4272,Z7593,(R u88 Z1021 88)⟩,⟨Z1890,Z4982,Z1890,Z1890⟩,⟨(R u113 Z2556 113),Z5505,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z3596,(R Z6928 u16 16),Z353⟩,⟨(R u88 Z1240 88),Z4608,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2056,(R Z5086 u78 78),Z2056,Z2056⟩,⟨Z2755,Z5796,Z2755,Z2755⟩⟩,⟨⟨Z512,Z3818,Z7192,Z512⟩,⟨(R u32 (R u27 Z1419 27) 32),(R Z4751 u78 78),(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,⟨(R u43 Z2213 43),Z5204,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),Z6018,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z3193 94),Z6350,(R u65 Z71 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4124 u78 78),Z7401,(R (R Z829 u78 78) u96 96)⟩,⟨Z1775,Z4897,Z1775,Z1775⟩,⟨(R (R Z2456 u46 46) u64 64),Z5401,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z249,Z3418,(R Z6765 u16 16),Z249⟩,⟨Z1067,Z4336,Z7744,Z1067⟩,⟨Z1959,Z5021,Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z5628,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z390,Z3654,Z6988,Z390⟩,⟨Z1307,Z4650,Z1307,Z1307⟩,⟨Z2076,(R Z5121 u78 78),Z2076,Z2076⟩,⟨Z2785,Z5822,Z2785,Z2785⟩⟩,⟨⟨Z579,Z3866,Z7281,Z579⟩,⟨(R u94 Z1493 94),Z4776,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2234 107),Z5241,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2975 124),Z6076,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z147,(R u128 (R u124 Z3291 124) 128),Z6442,Z147⟩,⟨Z905,(R Z4170 u78 78),Z7446,Z905⟩,⟨(R u107 Z1827 107),(R Z4920 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z5442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3464,Z6808,Z292⟩,⟨(R u88 Z1124 88),Z4446,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1989,Z5040,Z1989,Z1989⟩,⟨(R u124 Z2669 124),Z5652,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R Z7055 u16 16),(R u65 Z446 65)⟩,⟨(R u94 Z1338 94),Z4690,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2094,(R Z5161 u78 78),Z2094,Z2094⟩,⟨Z2827,Z5845,Z2827,Z2827⟩⟩,⟨⟨Z608,Z3966,(R Z7313 u16 16),Z608⟩,⟨(R (R u94 Z1567 94) u96 96),Z4798,(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u107 Z2270 107),Z5284,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6140,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3102 124),(R Z6256 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z664 109),Z4047,(R Z7350 u16 16),(R u109 Z664 109)⟩,⟨(R (R Z1621 u91 91) u96 96),Z4853,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2317 109),Z5312,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3328,Z6564,Z182⟩,⟨Z993,Z4230,Z7526,Z993⟩,⟨Z1877,Z4950,Z1877,Z1877⟩,⟨(R u49 Z2528 49),Z5488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3525,Z6907,(R u87 Z332 87)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4540,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2043,(R Z5068 u78 78),Z2043,Z2043⟩,⟨(R u113 Z2726 113),Z5743,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z3769,(R Z7175 u16 16),Z489⟩,⟨(R u27 Z1366 27),(R Z4733 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2195,(R Z5186 u78 78),Z2195,Z2195⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z5968 u16 16),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3145 109),Z6306,(R u1 Z43 1)⟩,⟨Z774,Z4103,(R Z7379 u16 16),Z774⟩,⟨Z1743,Z4882,Z1743,Z1743⟩,⟨(R u109 Z2361 109),Z5351,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3388,Z6716,(R u1 Z206 1)⟩,⟨(R u88 Z1026 88),Z4295,Z7689,(R u88 Z1026 88)⟩,⟨Z1913,Z4986,Z1913,Z1913⟩,⟨Z2575,Z5604,Z2575,Z2575⟩⟩,⟨⟨Z366,Z3616,Z6935,Z366⟩,⟨Z1254,Z4619,Z1254,Z1254⟩,⟨Z2060,(R Z5093 u78 78),Z2060,Z2060⟩,⟨Z2764,Z5802,Z2764,Z2764⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z3827,Z7217,(R u43 (R u27 Z522 27) 43)⟩,⟨(R u32 Z1430 32),(R Z4760 u78 78),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u43 Z2221 43),Z5211,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R Z6038 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z3202 94),Z6410,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4138 u78 78),Z7413,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z4904 u78 78),Z1780,Z1780⟩,⟨(R u128 Z2475 128),Z5406,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z261,Z3434,(R Z6772 u16 16),Z261⟩,⟨(R u87 Z1082 87),Z4348,Z7750,(R u87 Z1082 87)⟩,⟨(R Z1967 u46 46),Z5025,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2635,Z5633,Z2635,Z2635⟩⟩,⟨⟨(R u88 Z395 88),Z3671,Z6995,(R u88 Z395 88)⟩,⟨Z1315,Z4672,Z1315,Z1315⟩,⟨Z2080,(R Z5126 u78 78),Z2080,Z2080⟩,⟨Z2792,Z5827,Z2792,Z2792⟩⟩,⟨⟨Z589,Z3875,(R Z7296 u16 16),Z589⟩,⟨(R u94 Z1497 94),Z4780,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2238 107),Z5246,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2986 124),Z6086,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z159,(R u128 (R u124 Z3296 124) 128),Z6506,Z159⟩,⟨Z920,(R Z4181 u78 78),Z7451,Z920⟩,⟨Z1840,Z4926,Z1840,Z1840⟩,⟨(R u113 Z2511 113),Z5459,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3489,Z6837,(R Z297 u78 78)⟩,⟨(R u94 (R u88 Z1132 88) 94),Z4461,(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z1993,Z5045,Z1993,Z1993⟩,⟨(R u124 Z2674 124),Z5721,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z460,Z3719,(R Z7062 u16 16),Z460⟩,⟨Z1343,Z4695,Z1343,Z1343⟩,⟨Z2099,(R Z5166 u78 78),Z2099,Z2099⟩,⟨(R u87 Z2833 87),Z5853,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z614,(R Z3980 u78 78),(R Z7317 u16 16),Z614⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z4805,(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5290,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6178,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3087 124),Z6218,(R u1 Z7 1)⟩,⟨(R u45 Z622 45),Z4000,(R Z7325 u16 16),(R u45 Z622 45)⟩,⟨(R u32 (R u27 Z1578 27) 32),Z4811,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u45 Z2304 45),Z5296,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z164,(R u128 (R u124 Z3307 124) 128),Z6528,Z164⟩,⟨Z931,(R Z4188 u78 78),Z7477,Z931⟩,⟨Z1856,Z4932,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z5474,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z304,Z3498,Z6869,Z304⟩,⟨(R u88 Z1137 88),Z4466,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2015,Z5052,Z2015,Z2015⟩,⟨(R u49 Z2688 49),Z5730,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z471,Z3741,Z7072,Z471⟩,⟨Z1349,Z4704,Z1349,Z1349⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5172 u78 78),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,Z5862,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3115 45),(R Z6270 u16 16),(R u65 Z31 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z4064,(R Z7357 u16 16),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),Z4868,(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,⟨(R u109 Z2322 109),Z5320,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z188,Z3353,Z6638,Z188⟩,⟨Z1004,Z4240,Z7578,Z1004⟩,⟨Z1883,Z4958,Z1883,Z1883⟩,⟨(R u113 Z2549 113),Z5495,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3563,(R Z6919 u16 16),(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4550,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2049,(R Z5075 u78 78),Z2049,Z2049⟩,⟨Z2743,Z5752,Z2743,Z2743⟩⟩,⟨⟨Z505,Z3799,(R Z7182 u16 16),Z505⟩,⟨(R u27 Z1384 27),Z4743,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2202,Z5195,Z2202,Z2202⟩,⟨(R u128 (R u88 Z2881 88) 128),Z5990,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3158,Z6326,(R u65 Z64 65)⟩,⟨Z812,Z4108,(R Z7386 u16 16),Z812⟩,⟨Z1756,Z4888,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5372,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3395,(R Z6732 u16 16),(R u65 Z227 65)⟩,⟨(R u88 Z1032 88),Z4308,Z7706,(R u88 Z1032 88)⟩,⟨(R u109 Z1931 109),Z5004,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),Z5619,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3632,Z6949,(R (R Z379 u16 16) u24 24)⟩,⟨Z1286,Z4629,Z1286,Z1286⟩,⟨Z2065,(R Z5098 u78 78),Z2065,Z2065⟩,⟨Z2776,Z5809,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z545 107),Z3842,Z7249,(R u107 Z545 107)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z4766 u78 78),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u107 Z2226 107),Z5217,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2964,Z6058,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3234 u64 64),Z6426,(R u65 Z118 65)⟩,⟨Z883,(R Z4157 u78 78),Z7437,Z883⟩,⟨(R u43 Z1792 43),(R Z4912 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),Z5413,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z269,Z3454,(R Z6777 u16 16),Z269⟩,⟨Z1102,Z4362,Z7761,Z1102⟩,⟨Z1980,Z5031,Z1980,Z1980⟩,⟨Z2651,Z5641,Z2651,Z2651⟩⟩,⟨⟨Z401,Z3682,Z7010,Z401⟩,⟨Z1323,Z4677,Z1323,Z1323⟩,⟨Z2086,(R Z5144 u78 78),Z2086,Z2086⟩,⟨(R Z2810 u23 23),Z5834,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z594,Z3880,(R Z7302 u16 16),Z594⟩,⟨Z1503,Z4788,Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z5266,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z6105 u16 16),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3092 124),(R Z6238 u16 16),(R u1 Z18 1)⟩,⟨(R u45 Z631 45),Z4030,(R Z7329 u16 16),(R u45 Z631 45)⟩,⟨(R u27 Z1585 27),Z4831,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2310 45),Z5301,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z172,Z3319,Z6548,Z172⟩,⟨Z936,Z4201,Z7484,Z936⟩,⟨Z1862,Z4937,Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z5480,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z318,Z3506,Z6879,Z318⟩,⟨(R u88 (R u87 Z1175 87) 88),Z4524,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2021,(R Z5058 u78 78),Z2021,Z2021⟩,⟨(R u113 Z2708 113),Z5734,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3760,Z7129,Z477⟩,⟨Z1353,Z4716,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5177 u78 78),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z5871,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 Z3124 45),(R Z6278 u16 16),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4078,(R Z7370 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4874,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2326 109),Z5325,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3373,Z6658,Z192⟩,⟨(R u88 Z1016 88),Z4251,Z7590,(R u88 Z1016 88)⟩,⟨Z1887,Z4962,Z1887,Z1887⟩,⟨(R u113 Z2553 113),Z5501,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3589,(R Z6925 u16 16),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4596,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2053,(R Z5082 u78 78),Z2053,Z2053⟩,⟨Z2749,Z5792,Z2749,Z2749⟩⟩,⟨⟨Z509,Z3813,(R Z7186 u16 16),Z509⟩,⟨(R u27 Z1415 27),Z4747,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨Z2206,Z5201,Z2206,Z2206⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6008,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3184 u30 30) u46 46) u64 64),Z6338,(R u65 Z68 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4119,(R Z7393 u16 16),(R (R Z826 u78 78) u96 96)⟩,⟨Z1771,Z4893,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5392,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3413,Z6759,(R u65 Z239 65)⟩,⟨(R Z1063 u23 23),Z4326,Z7728,(R Z1063 u23 23)⟩,⟨Z1953,Z5008,Z1953,Z1953⟩,⟨(R u113 Z2604 113),Z5625,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3639,Z6966,(R u88 Z385 88)⟩,⟨(R Z1304 u91 91),Z4644,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2069,(R Z5118 u78 78),Z2069,Z2069⟩,⟨Z2781,Z5817,Z2781,Z2781⟩⟩,⟨⟨(R Z559 u91 91),Z3849,Z7254,(R Z559 u91 91)⟩,⟨(R Z1489 u30 30),Z4771,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2230 107),Z5238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2971,Z6070,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3238 128),Z6436,Z139⟩,⟨Z898,(R Z4164 u78 78),Z7441,Z898⟩,⟨(R u107 Z1815 107),(R Z4916 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2502 49),Z5437,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z283,Z3460,Z6787,Z283⟩,⟨(R (R Z1121 u24 24) u30 30),Z4428,Z7806,(R (R Z1121 u24 24) u30 30)⟩,⟨Z1986,Z5036,Z1986,Z1986⟩,⟨(R u124 Z2662 124),Z5646,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3691,(R Z7037 u16 16),(R u65 Z434 65)⟩,⟨Z1335,Z4686,Z1335,Z1335⟩,⟨Z2091,(R Z5158 u78 78),Z2091,Z2091⟩,⟨(R u87 Z2820 87),Z5841,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z605,Z3884,(R Z7307 u16 16),Z605⟩,⟨(R u94 Z1554 94),Z4794,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u43 Z2249 43),Z5280,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z6118,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u124 Z3096 124) 128),(R Z6250 u16 16),(R u65 Z22 65)⟩,⟨(R u109 Z659 109),Z4044,(R Z7347 u16 16),(R u109 Z659 109)⟩,⟨(R u87 Z1613 87),Z4836,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2314 109),Z5306,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z178,Z3325,Z6554,Z178⟩,⟨Z989,Z4220,Z7520,Z989⟩,⟨Z1873,Z4946,Z1873,Z1873⟩,⟨(R u49 Z2525 49),Z5484,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3521,(R Z6901 u16 16),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4534,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2032,(R Z5065 u78 78),Z2032,Z2032⟩,⟨(R u113 Z2718 113),Z5739,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z484,Z3764,Z7160,Z484⟩,⟨(R u27 Z1363 27),Z4720,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2176 u46 46),(R Z5182 u78 78),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u128 Z2871 128),(R Z5965 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3139 109),(R Z6288 u16 16),(R u1 Z40 1)⟩,⟨Z755,Z4096,(R Z7375 u16 16),Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4878,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),Z5347,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3382,Z6694,(R u1 Z200 1)⟩,⟨(R u88 Z1022 88),Z4284,Z7595,(R u88 Z1022 88)⟩,⟨(R u45 Z1892 45),Z4983,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2557 113),Z5508,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3613,(R Z6929 u16 16),Z354⟩,⟨(R u88 Z1243 88),Z4616,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2057,(R Z5087 u78 78),Z2057,Z2057⟩,⟨Z2757,Z5797,Z2757,Z2757⟩⟩,⟨⟨(R u43 Z516 43),Z3823,Z7196,(R u43 Z516 43)⟩,⟨(R u27 Z1421 27),(R Z4753 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u43 Z2214 43),Z5206,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z6032,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R u94 Z3197 94) 128),Z6352,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4128 u78 78),Z7407,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1776,Z4899,Z1776,Z1776⟩,⟨(R (R Z2457 u16 16) u46 46),Z5402,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z251,Z3420,(R Z6766 u16 16),Z251⟩,⟨(R Z1068 u23 23),Z4340,Z7745,(R Z1068 u23 23)⟩,⟨Z1962,Z5022,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z5630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3660,Z6990,(R u88 Z391 88)⟩,⟨Z1309,Z4652,Z1309,Z1309⟩,⟨Z2077,(R Z5122 u78 78),Z2077,Z2077⟩,⟨Z2786,Z5823,Z2786,Z2786⟩⟩,⟨⟨(R Z586 u16 16),Z3868,Z7288,(R Z586 u16 16)⟩,⟨(R u94 Z1494 94),Z4777,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2235 107),Z5242,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2976 124),Z6078,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z149,(R u128 Z3292 128),Z6444,Z149⟩,⟨Z906,(R Z4172 u78 78),Z7447,Z906⟩,⟨(R u107 Z1828 107),Z4921,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),Z5455,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3465,Z6812,(R Z294 u78 78)⟩,⟨(R u94 Z1126 94),Z4448,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1990,Z5041,Z1990,Z1990⟩,⟨(R u124 Z2671 124),Z5718,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3715,(R Z7057 u16 16),(R u65 Z449 65)⟩,⟨(R u94 Z1339 94),Z4691,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2096,(R Z5163 u78 78),Z2096,Z2096⟩,⟨(R u87 Z2828 87),Z5846,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z611,Z3976,(R Z7314 u16 16),Z611⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z4800,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5286,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6170 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3105,(R Z6264 u16 16),(R u65 Z26 65)⟩,⟨(R Z665 u78 78),Z4048,(R Z7351 u16 16),(R Z665 u78 78)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),Z4854,(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,⟨(R u109 Z2318 109),Z5314,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z184,Z3337,Z6605,Z184⟩,⟨Z997,Z4232,Z7527,Z997⟩,⟨Z1878,Z4951,Z1878,Z1878⟩,⟨(R u49 Z2529 49),Z5489,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z333,Z3531,Z6913,Z333⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4545,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2044,(R Z5069 u78 78),Z2044,Z2044⟩,⟨Z2731,Z5745,Z2731,Z2731⟩⟩,⟨⟨Z495,Z3773,(R Z7177 u16 16),Z495⟩,⟨(R u27 Z1367 27),Z4734,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2196,(R Z5188 u78 78),Z2196,Z2196⟩,⟨(R u88 Z2876 88),Z5972,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3147 109),Z6308,(R u1 Z44 1)⟩,⟨Z775,Z4104,(R Z7380 u16 16),Z775⟩,⟨Z1748,Z4883,Z1748,Z1748⟩,⟨(R u109 Z2363 109),Z5367,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3390,Z6718,(R u1 Z207 1)⟩,⟨(R u88 Z1027 88),Z4300,Z7690,(R u88 Z1027 88)⟩,⟨(R u109 Z1918 109),Z4987,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z5606,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3617,Z6936,(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1255 27),Z4620,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2061,(R Z5094 u78 78),Z2061,Z2061⟩,⟨Z2769,Z5803,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z525 43),Z3829,Z7238,(R u43 Z525 43)⟩,⟨Z1453,(R Z4761 u78 78),Z1453,Z1453⟩,⟨(R u43 Z2222 43),Z5213,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2952,(R Z6040 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z3203 94),Z6412,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4140 u78 78),Z7417,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R Z4905 u78 78),Z1781,Z1781⟩,⟨(R u128 Z2481 128),Z5407,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z262,Z3437,(R Z6773 u16 16),Z262⟩,⟨(R u87 Z1083 87),Z4350,Z7752,(R u87 Z1083 87)⟩,⟨Z1973,Z5027,Z1973,Z1973⟩,⟨Z2640,Z5636,Z2640,Z2640⟩⟩,⟨⟨(R u88 Z396 88),Z3672,Z6996,(R u88 Z396 88)⟩,⟨Z1316,Z4673,Z1316,Z1316⟩,⟨Z2081,(R Z5139 u78 78),Z2081,Z2081⟩,⟨Z2793,Z5828,Z2793,Z2793⟩⟩,⟨⟨(R Z590 u16 16),Z3876,(R Z7297 u16 16),(R Z590 u16 16)⟩,⟨(R u94 Z1498 94),Z4782,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2239 107),Z5260,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2987 124),Z6088,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z160,(R u128 Z3298 128),Z6514,Z160⟩,⟨Z926,(R Z4182 u78 78),Z7462,Z926⟩,⟨Z1849,Z4928,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z5460,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3491,Z6842,(R Z298 u78 78)⟩,⟨(R u88 Z1133 88),Z4462,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1994,Z5046,Z1994,Z1994⟩,⟨Z2677,Z5723,Z2677,Z2677⟩⟩,⟨⟨Z465,Z3722,(R Z7063 u16 16),Z465⟩,⟨(R u94 Z1344 94),Z4696,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2100,(R Z5167 u78 78),Z2100,Z2100⟩,⟨Z2834,Z5855,Z2834,Z2834⟩⟩,⟨⟨Z615,Z3982,(R Z7318 u16 16),Z615⟩,⟨Z1572,Z4806,Z1572,Z1572⟩,⟨(R u107 Z2275 107),Z5291,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3080 124),Z6182,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u124 Z3089 124) 128),Z6220,(R u1 Z8 1)⟩,⟨(R u45 Z625 45),Z4006,(R Z7326 u16 16),(R u45 Z625 45)⟩,⟨(R u32 (R u27 Z1579 27) 32),Z4812,(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u45 Z2306 45),Z5297,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,(R u128 (R Z3314 u96 96) 128),Z6538,Z165⟩,⟨Z932,Z4192,Z7479,Z932⟩,⟨Z1858,Z4933,Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z5475,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z305,Z3500,Z6870,Z305⟩,⟨(R u94 Z1138 94),Z4467,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2017,Z5053,Z2017,Z2017⟩,⟨(R u49 Z2693 49),Z5731,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z472,Z3756,Z7080,Z472⟩,⟨(R u94 Z1350 94),Z4706,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5173 u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2852,Z5864,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3117 45),(R Z6272 u16 16),(R u65 Z32 65)⟩,⟨Z724,Z4069,(R Z7358 u16 16),Z724⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),Z4870,(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2323 109),Z5321,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3357,Z6640,Z189⟩,⟨Z1005,Z4246,Z7584,Z1005⟩,⟨Z1884,Z4959,Z1884,Z1884⟩,⟨(R u113 Z2550 113),Z5497,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z341,Z3566,(R Z6921 u16 16),Z341⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4551,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2050,(R Z5077 u78 78),Z2050,Z2050⟩,⟨Z2745,Z5789,Z2745,Z2745⟩⟩,⟨⟨(R Z506 u78 78),Z3800,(R Z7183 u16 16),(R Z506 u78 78)⟩,⟨(R u27 Z1385 27),Z4744,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2203,Z5197,Z2203,Z2203⟩,⟨(R u88 Z2882 88),Z5992,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3163,Z6328,(R u65 Z65 65)⟩,⟨Z821,Z4116,(R Z7388 u16 16),Z821⟩,⟨Z1768,Z4889,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5384,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3397,Z6742,(R u65 Z231 65)⟩,⟨(R u88 Z1033 88),Z4309,Z7714,(R u88 Z1033 88)⟩,⟨Z1939,Z5005,Z1939,Z1939⟩,⟨(R u49 Z2591 49),Z5620,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z3633,Z6960,Z380⟩,⟨Z1287,Z4631,Z1287,Z1287⟩,⟨Z2066,(R Z5100 u78 78),Z2066,Z2066⟩,⟨Z2778,Z5810,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z547 107),Z3843,Z7250,(R u107 Z547 107)⟩,⟨Z1466,(R Z4767 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2227 107),Z5218,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2965,Z6060,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3235 u64 64),Z6428,(R u65 Z127 65)⟩,⟨Z894,(R Z4159 u78 78),Z7438,Z894⟩,⟨(R u43 Z1801 43),(R Z4913 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2493 49),Z5414,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z270,Z3455,Z6780,Z270⟩,⟨Z1105,Z4364,Z7764,Z1105⟩,⟨Z1981,Z5032,Z1981,Z1981⟩,⟨(R Z2652 u60 60),Z5642,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z406,Z3683,Z7023,Z406⟩,⟨Z1327,Z4678,Z1327,Z1327⟩,⟨Z2087,(R Z5146 u78 78),Z2087,Z2087⟩,⟨Z2816,Z5837,Z2816,Z2816⟩⟩,⟨⟨Z599,Z3881,(R Z7303 u16 16),Z599⟩,⟨Z1518,Z4791,Z1518,Z1518⟩,⟨(R u43 Z2244 43),Z5267,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),(R Z6108 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3093 124),(R Z6240 u16 16),(R u65 Z19 65)⟩,⟨(R u45 Z633 45),Z4032,(R Z7330 u16 16),(R u45 Z633 45)⟩,⟨Z1588,Z4832,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z5302,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z174,Z3321,Z6550,Z174⟩,⟨(R u27 Z945 27),Z4202,Z7486,(R u27 Z945 27)⟩,⟨Z1863,Z4939,Z1863,Z1863⟩,⟨Z2522,Z5481,Z2522,Z2522⟩⟩,⟨⟨(R Z321 u23 23),Z3510,Z6891,(R Z321 u23 23)⟩,⟨(R u88 (R u87 Z1176 87) 88),Z4528,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2022,(R Z5060 u78 78),Z2022,Z2022⟩,⟨(R u113 Z2712 113),Z5736,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z3761,Z7131,Z478⟩,⟨Z1357,Z4717,Z1357,Z1357⟩,⟨Z2155,(R Z5178 u78 78),Z2155,Z2155⟩,⟨(R (R Z2865 u24 24) u64 64),Z5903,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3125 45),(R Z6280 u16 16),(R u1 Z37 1)⟩,⟨(R Z749 u16 16),Z4080,(R Z7371 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z4875,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2327 109),Z5326,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z193,Z3375,Z6660,Z193⟩,⟨Z1017,Z4252,Z7591,Z1017⟩,⟨Z1888,Z4964,Z1888,Z1888⟩,⟨(R u113 Z2554 113),Z5502,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3591,(R Z6926 u16 16),(R u87 Z346 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4600,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2054,(R Z5083 u78 78),Z2054,Z2054⟩,⟨Z2750,Z5794,Z2750,Z2750⟩⟩,⟨⟨(R Z510 u78 78),Z3816,Z7189,(R Z510 u78 78)⟩,⟨(R u27 Z1416 27),Z4749,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u43 Z2210 43),Z5202,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2893,Z6012,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R u94 Z3188 94) 128),Z6342,(R u65 Z69 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4120,Z7398,(R (R Z827 u78 78) u96 96)⟩,⟨Z1772,Z4894,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5395,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3415,Z6760,Z244⟩,⟨(R Z1064 u23 23),Z4328,Z7730,(R Z1064 u23 23)⟩,⟨Z1955,Z5010,Z1955,Z1955⟩,⟨(R u113 Z2605 113),Z5626,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 Z387 88),Z3641,Z6969,(R u88 Z387 88)⟩,⟨Z1305,Z4646,Z1305,Z1305⟩,⟨Z2070,(R Z5119 u78 78),Z2070,Z2070⟩,⟨Z2782,Z5818,Z2782,Z2782⟩⟩,⟨⟨Z565,Z3854,Z7255,Z565⟩,⟨(R Z1490 u30 30),Z4773,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2232 107),Z5239,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2972 u60 60),Z6072,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3246 128),Z6438,Z141⟩,⟨Z899,(R Z4166 u78 78),Z7442,Z899⟩,⟨(R u107 Z1818 107),(R Z4917 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),Z5438,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z286,Z3462,Z6789,Z286⟩,⟨(R u88 Z1122 88),Z4438,Z7828,(R u88 Z1122 88)⟩,⟨Z1987,Z5037,Z1987,Z1987⟩,⟨(R u124 Z2663 124),Z5648,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3708,(R Z7053 u16 16),(R u65 Z437 65)⟩,⟨Z1336,Z4688,Z1336,Z1336⟩,⟨Z2092,(R Z5159 u78 78),Z2092,Z2092⟩,⟨(R u87 Z2822 87),Z5842,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z606,Z3885,(R Z7309 u16 16),Z606⟩,⟨(R u94 Z1563 94),Z4795,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u43 Z2251 43),Z5281,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 (R u27 Z3019 27) 43),Z6120,(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u124 Z3097 124) 128),(R Z6252 u16 16),(R u65 Z23 65)⟩,⟨(R u109 Z660 109),Z4045,(R Z7348 u16 16),(R u109 Z660 109)⟩,⟨Z1614,Z4837,Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z5308,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3326,Z6556,Z180⟩,⟨Z991,Z4224,Z7523,Z991⟩,⟨Z1875,Z4947,Z1875,Z1875⟩,⟨(R u49 Z2526 49),Z5486,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z330,Z3522,Z6902,Z330⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4536,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2034,(R Z5066 u78 78),Z2034,Z2034⟩,⟨(R u113 Z2719 113),Z5741,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z485,Z3765,(R Z7173 u16 16),Z485⟩,⟨(R u27 Z1364 27),Z4730,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2177 u46 46),(R Z5183 u78 78),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u88 Z2873 88),(R Z5966 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3141 109),Z6298,(R u1 Z41 1)⟩,⟨Z772,Z4100,(R Z7377 u16 16),Z772⟩,⟨Z1731,Z4879,Z1731,Z1731⟩,⟨(R u109 Z2358 109),Z5348,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3384,Z6696,(R u1 Z201 1)⟩,⟨Z1023,Z4292,Z7619,Z1023⟩,⟨(R u45 Z1904 45),Z4984,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),Z5602,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z357,Z3614,(R Z6930 u16 16),Z357⟩,⟨(R u88 Z1246 88),Z4617,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2058,(R Z5089 u78 78),Z2058,Z2058⟩,⟨Z2759,Z5798,Z2759,Z2759⟩⟩,⟨⟨(R u43 Z519 43),Z3825,Z7198,(R u43 Z519 43)⟩,⟨(R u32 Z1424 32),(R Z4755 u78 78),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u43 Z2216 43),Z5207,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),Z6034,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u94 Z3199 94) 128),Z6372,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4130 u78 78),Z7409,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z4900,Z1778,Z1778⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5403,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z256,Z3432,(R Z6768 u16 16),Z256⟩,⟨(R u87 Z1070 87),Z4344,Z7746,(R u87 Z1070 87)⟩,⟨(R Z1964 u46 46),Z5023,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2626,Z5631,Z2626,Z2626⟩⟩,⟨⟨(R u88 Z393 88),Z3665,Z6993,(R u88 Z393 88)⟩,⟨Z1310,Z4656,Z1310,Z1310⟩,⟨Z2078,(R Z5123 u78 78),Z2078,Z2078⟩,⟨Z2787,Z5824,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z3873,(R Z7293 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1495 94),Z4778,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2236 107),Z5243,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2984 124),Z6080,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z152,(R u128 Z3293 128),Z6494,Z152⟩,⟨Z907,(R Z4174 u78 78),Z7449,Z907⟩,⟨Z1833,Z4922,Z1833,Z1833⟩,⟨(R u113 Z2509 113),Z5456,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3467,Z6833,(R Z295 u78 78)⟩,⟨Z1127,Z4451,Z1127,Z1127⟩,⟨Z1991,Z5042,Z1991,Z1991⟩,⟨(R u124 Z2672 124),Z5719,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z455,Z3716,(R Z7058 u16 16),Z455⟩,⟨(R u94 Z1340 94),Z4692,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2097,(R Z5164 u78 78),Z2097,Z2097⟩,⟨Z2830,Z5848,Z2830,Z2830⟩⟩,⟨⟨Z612,(R Z3977 u78 78),(R Z7315 u16 16),Z612⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),Z4802,(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u107 Z2272 107),Z5287,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3037 107),(R Z6172 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u45 Z3108 45),(R Z6266 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4050 u78 78),(R Z7354 u16 16),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),Z4855,(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64)⟩,⟨(R u109 Z2319 109),Z5316,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z185,Z3339,Z6616,Z185⟩,⟨Z998,Z4234,Z7529,Z998⟩,⟨Z1879,Z4953,Z1879,Z1879⟩,⟨(R u49 Z2530 49),Z5492,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3553,Z6915,(R u87 Z334 87)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4547,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2046,(R Z5071 u78 78),Z2046,Z2046⟩,⟨Z2734,Z5746,Z2734,Z2734⟩⟩,⟨⟨Z499,Z3774,(R Z7178 u16 16),Z499⟩,⟨(R u27 Z1371 27),Z4736,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2199,(R Z5189 u78 78),Z2199,Z2199⟩,⟨(R u128 Z2877 128),Z5978,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3150 109),Z6310,(R u1 Z45 1)⟩,⟨Z776,Z4105,(R Z7381 u16 16),Z776⟩,⟨Z1749,Z4884,Z1749,Z1749⟩,⟨(R Z2381 u78 78),Z5368,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z221 65),Z3392,Z6721,(R u65 Z221 65)⟩,⟨(R u88 Z1028 88),Z4305,Z7692,(R u88 Z1028 88)⟩,⟨(R u109 Z1924 109),Z4989,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2577 49),Z5607,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3618,Z6940,(R Z375 u16 16)⟩,⟨(R u27 Z1266 27),Z4624,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2062,(R Z5095 u78 78),Z2062,Z2062⟩,⟨Z2770,Z5805,Z2770,Z2770⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3830,Z7242,(R u43 (R u27 Z531 27) 43)⟩,⟨(R u124 Z1454 124),(R Z4762 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u43 Z2223 43),Z5214,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2953,Z6044,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z3204 94),Z6418,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4146 u78 78),Z7418,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z4906 u78 78),Z1782,Z1782⟩,⟨Z2483,Z5408,Z2483,Z2483⟩⟩,⟨⟨Z263,Z3439,(R Z6774 u16 16),Z263⟩,⟨Z1093,Z4351,Z7755,Z1093⟩,⟨Z1975,Z5028,Z1975,Z1975⟩,⟨Z2647,Z5637,Z2647,Z2647⟩⟩,⟨⟨Z397,Z3675,Z6997,Z397⟩,⟨Z1317,Z4674,Z1317,Z1317⟩,⟨Z2082,(R Z5140 u78 78),Z2082,Z2082⟩,⟨Z2795,Z5830,Z2795,Z2795⟩⟩,⟨⟨(R Z591 u16 16),Z3877,(R Z7299 u16 16),(R Z591 u16 16)⟩,⟨(R u94 Z1499 94),Z4783,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2240 107),Z5262,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2988 124),Z6092,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z161,(R u128 (R u124 Z3301 124) 128),Z6518,Z161⟩,⟨Z927,(R Z4183 u78 78),Z7466,Z927⟩,⟨Z1850,Z4929,Z1850,Z1850⟩,⟨(R u113 Z2513 113),Z5462,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3493,Z6844,(R Z299 u78 78)⟩,⟨(R u88 Z1134 88),Z4463,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1995,Z5047,Z1995,Z1995⟩,⟨Z2681,Z5724,Z2681,Z2681⟩⟩,⟨⟨Z466,Z3733,(R Z7065 u16 16),Z466⟩,⟨(R u94 Z1345 94),Z4701,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2101,(R Z5168 u78 78),Z2101,Z2101⟩,⟨Z2840,Z5856,Z2840,Z2840⟩⟩,⟨⟨Z616,Z3984,(R Z7321 u16 16),Z616⟩,⟨(R u32 (R u27 Z1573 27) 32),Z4807,(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5292,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3082 124),Z6194,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40286 ok40286)
