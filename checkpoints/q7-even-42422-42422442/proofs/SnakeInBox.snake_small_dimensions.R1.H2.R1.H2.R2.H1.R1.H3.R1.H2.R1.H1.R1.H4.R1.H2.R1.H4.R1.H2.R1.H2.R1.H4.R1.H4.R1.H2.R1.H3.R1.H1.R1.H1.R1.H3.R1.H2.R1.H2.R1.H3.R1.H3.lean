import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 918828887084204060) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 1098981672299167752) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 9002866882067200196644) (lf 778271) (lf 778271))) (node (node (lf 11342520455) (lf 3309875) (lf 11342520455) (lf 11342520455)) (node (lf 128104984289445) (lf 8265042159511796252716) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162635) (lf 104463000387596) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257863) (lf 1071960077219250224) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3211625) (lf 113809185431687) (lf 113809185431687)) (node (lf 2886000655) (lf 103363488931852) (lf 2886000655) (lf 2886000655)) (node (lf 123709085573325) (lf 1098966279941685268) (lf 123709085573325) (lf 123709085573325)) (lf 9298226494919463764140)) (node (node (lf 14295408787) (lf 12080930868) (lf 14295408787) (lf 14295408787)) (node (lf 12819292327) (lf 15571083368) (lf 12819292327) (lf 12819292327)) (node (lf 2023575) (lf 855781796473192498) (lf 2023575) (lf 2023575)) (lf 139104664330421))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 14227767324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 6124958620587021942796) (lf 13490512007) (lf 13490512007)) (node (lf 1013431976714698912) (lf 8560081975002093977638) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885804043) (lf 3227973) (lf 2885804043) (lf 2885804043)) (node (lf 1053936882281627786) (lf 112162400469046) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121510062301381) (lf 792721504877281294) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 936852088532107314) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3252619) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879686313) (lf 14161182740) (lf 11879686313) (lf 11879686313)) (node (lf 123709085524113) (lf 7010564470111323176980) (lf 123709085524113) (lf 123709085524113)) (lf 16040927441)) (node (node (lf 10805764245) (lf 16643981347) (lf 10805764245) (lf 10805764245)) (node (lf 136351657132200) (lf 8781289765007005958152) (lf 136351657132200) (lf 136351657132200)) (node (lf 16711885001) (lf 1062957274937262148) (lf 16711885001) (lf 16711885001)) (lf 16712130791))) (node (node (node (lf 13221568645) (lf 3457297) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 123155906297886) (lf 6912663591) (lf 6912663591)) (node (lf 99135754527527676485877768) (lf 1044923083876270092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 9003056034351061729318) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3408207) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511147) (lf 123158993305676) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 846770197963816974) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 936856487249707076) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 950356289404665892) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 103365100175396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 237595) (lf 1117015863829921888) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 6493992579054663139336) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 16712130793))) (node (node (node (lf 13355835527) (lf 3473695) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 846773496364531724) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 12617859114) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3359067) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 138555109113976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 8560172033800502018062) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944442740780) (lf 8781695118660283990078) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7674638256168252850316) (lf 116559171977244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16443154597) (lf 1044957720908464176) (lf 16443154597) (lf 16443154597)) (node (lf 974919) (lf 792727003643379754) (lf 974919) (lf 974919)) (lf 112434528969722038816768052)) (node (node (lf 10551960982613777399822) (lf 138548129792016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 8781415865796572561416) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 96768029491236) (lf 6510321693) (lf 6510321693)) (lf 1144052860663513322)))) (node (node (node (node (lf 1138821) (lf 14093884496544902398014) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 12080021532) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 8707718961494147710984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 127554355527716) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3408183) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 100067638165556) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 8560226075896518934540) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 104465416306736) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 3195245) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449436175) (lf 14161117196) (lf 7449436175) (lf 7449436175)) (node (lf 14027448521) (lf 846766899831537684) (lf 14027448521) (lf 14027448521)) (lf 69826438291535)) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841255) (lf 16376291444) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 11946688562) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618382004))) (node (node (node (lf 1409359877) (lf 3293443) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 17046683676) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 8559928838321111941132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876647) (lf 97867675353126) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3375433) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 1071944681774759950) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 8560145031993947045938) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 3449251) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 122606553661476) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 7674701299961603538964) (lf 696403) (lf 696403)) (lf 15906709681)) (node (node (lf 1237129) (lf 16912449571) (lf 1237129) (lf 1237129)) (node (lf 1414197357364789290) (lf 81372987424776) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1007709) (lf 1098992669026058320) (lf 1007709) (lf 1007709)) (lf 17114783975))) (node (node (node (lf 11074183301) (lf 3277077) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981128999074) (lf 94569274638376) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 6272631652368769122316) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 846773498377797674) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3539279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 116562057658446) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 8560081961807954444302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 1044949475376562256) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316510998665) (lf 3473791) (lf 97316510998665) (lf 97316510998665)) (node (lf 1387172460461703188) (lf 14161313828) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8117540287063797563540) (lf 1062939682751217700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9224480056519836713138)) (node (node (lf 86871821664394) (lf 1008885487810871312) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228309023) (lf 90169080578056) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 6494019616045590200356) (lf 1826971) (lf 1826971)) (lf 2056315))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 98967589650476) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 8781442889593360089100) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 8560226092389193351210) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 3318163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 9372081013107238862932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 8781695092272004923406) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 134153170223166) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403094675) (lf 136350381572124) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 1062965522482430002) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 882798996190953514) (lf 1777875) (lf 1777875)) (lf 136905641320629)) (node (node (lf 88521357615247) (lf 900806791724777500) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 7231916385199915925512) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 97867541135396) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756252)))) (node (node (node (node (lf 1138823) (lf 140204578889967) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 1116991671687872540) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 7674728314962298044424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 6494019617145101828134) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490069641) (lf 3359035) (lf 13490069641) (lf 13490069641)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344237589254090412032012) (lf 8781695091172493295628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 8560226095687728234544) (lf 1908841) (lf 1908841))) (node (node (lf 927828394321764486) (lf 3162479) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600015) (lf 116011094360078) (lf 7449600015) (lf 7449600015)) (node (lf 14027448465) (lf 6494001592850987663380) (lf 14027448465) (lf 14027448465)) (lf 16040943823)) (node (node (lf 3691175943) (lf 13690830915) (lf 3691175943) (lf 3691175943)) (node (lf 16711606453) (lf 846753704886501384) (lf 16711606453) (lf 16711606453)) (node (lf 8120901705) (lf 129754989854828) (lf 8120901705) (lf 8120901705)) (lf 2023543))) (node (node (node (lf 2483134469) (lf 3178761) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 92369580261406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 738678309214519308) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 8560145025396877279270) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3162443) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 113263120072776) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 846766899428884494) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016073) (lf 127555295051826) (lf 16712016073) (lf 16712016073))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031301390908245950482) (lf 14966816928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 107762072190996) (lf 1745107) (lf 1745107)) (lf 130857723297968)) (node (node (lf 1777813) (lf 17046683683) (lf 1777813) (lf 1777813)) (node (lf 139100905971885) (lf 103364831543304) (lf 139100905971885) (lf 139100905971885)) (node (lf 679963) (lf 15839002732) (lf 679963) (lf 679963)) (lf 2039929))) (node (node (node (lf 1105927) (lf 3391773) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 8707601870102859120652) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258181) (lf 846774597889441834) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3424597) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 139651802185806) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 882808890587643918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 1071984267280367720) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559501) (lf 10939924496) (lf 114910844559501) (lf 114910844559501)) (node (lf 16443154611) (lf 11140751398) (lf 16443154611) (lf 16443154611)) (node (lf 729159) (lf 765703206855852070) (lf 729159) (lf 729159)) (lf 68727329415253)) (node (node (lf 1279072873654468628) (lf 98965710602256) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200551833759) (lf 846767998537875464) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056395) (lf 93469494558756) (lf 2056395) (lf 2056395)) (lf 1040507))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879653543) (lf 113261241024556) (lf 11879653543) (lf 11879653543)) (node (lf 99740291179273090748661770) (lf 855787292689154060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 7010564485504485965872) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080514063) (lf 3473761) (lf 2080514063) (lf 2080514063)) (node (lf 3288686607) (lf 1004399483054063624) (lf 3288686607) (lf 3288686607)) (node (lf 44535523123217) (lf 134149948997646) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 130855037943876) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 139651063988252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 129757338894444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777815) (lf 1098971778305130538) (lf 1777815) (lf 1777815)) (lf 139104933028069)) (node (node (lf 105014166282383) (lf 1116979577059786780) (lf 105014166282383) (lf 105014166282383)) (node (lf 42336097181701) (lf 846774595607740424) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305037) (lf 1071960076413943844) (lf 15101305037) (lf 15101305037)) (lf 139105067245757)))) (node (node (node (node (lf 1204363) (lf 1148555360443547838) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1144014369366392860) (lf 1351717) (lf 1351717)) (node (lf 5302181895) (lf 129751499767816) (lf 5302181895) (lf 5302181895)) (node (lf 123709622460577) (lf 846773498109362214) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 876587) (lf 139650057355316) (lf 876587) (lf 876587)) (node (lf 114912724082885) (lf 846758103335731214) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 127555160834096) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 14161133582) (lf 3288702993) (lf 3288702993)) (node (lf 15101206733) (lf 7010555462912068419604) (lf 15101206733) (lf 15101206733)) (lf 1144045712696983758)) (node (node (lf 1499287) (lf 14228414548) (lf 1499287) (lf 1499287)) (node (lf 1482921) (lf 6493893499862860808200) (lf 1482921) (lf 1482921)) (node (lf 1777877) (lf 936853186835775550) (lf 1777877) (lf 1777877)) (lf 8523800631))) (node (node (node (lf 4630814725) (lf 3244301) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 109961766567966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 103364831576076) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925351) (lf 107763280150566) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3457357) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403915789) (lf 138551887888456) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 90169483231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 936853188714823742) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015053) (lf 3416479) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 134154579869812) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 747687708834709540) (lf 1744981) (lf 1744981)) (lf 129757943038128)) (node (node (lf 1777801) (lf 1008916278633300040) (lf 1777801) (lf 1777801)) (node (lf 138551150149804) (lf 1098966279136378888) (lf 138551150149804) (lf 138551150149804)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543863466164312))) (node (node (node (lf 11208302727) (lf 3522845) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 6494019602851450667020) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 936852087995236394) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812916909) (lf 139652204838996) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 12617629710) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 16376103028) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114910844690577) (lf 1335324) (lf 114910844690577) (lf 114910844690577)) (node (lf 12685058213) (lf 14161362986) (lf 12685058213) (lf 12685058213)) (node (lf 974931) (lf 855775199403425830) (lf 974931) (lf 974931)) (lf 66528306045013)) (node (node (lf 1302559) (lf 113259361976336) (lf 1302559) (lf 1302559)) (node (lf 17047216286) (lf 7010528434717234380808) (lf 17047216286) (lf 17047216286)) (node (lf 1810525) (lf 8560081973902582349860) (lf 1810525) (lf 1810525)) (lf 16980599027))) (node (node (node (lf 9740205152083120300036) (lf 3457327) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15637749927) (lf 138550008840236) (lf 15637749927) (lf 15637749927)) (node (lf 15772278987) (lf 1098981672567603212) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 882808892869345328) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301854223) (lf 3162467) (lf 5301854223) (lf 5301854223)) (node (lf 4228259855) (lf 14966390792) (lf 4228259855) (lf 4228259855)) (node (lf 53331750395921) (lf 801728704534691860) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 129757942218856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292339) (lf 14161526846) (lf 12819292339) (lf 12819292339)) (node (lf 1827015) (lf 1044931881311469616) (lf 1827015) (lf 1827015)) (lf 136905641205941)) (node (node (lf 8191210140627843104910) (lf 954855485616750620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 882808890184990728) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 7674701308757696561188) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836))))) (node (node (node (node (node (lf 90117) (lf 1139544861982818492) (lf 90117) (lf 90117)) (node (lf 123705863954577) (lf 1008900880973791260) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377247941) (lf 12617580552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 104464611000356) (lf 1843423) (lf 1843423))) (node (node (lf 13490004103) (lf 3424565) (lf 13490004103) (lf 13490004103)) (node (lf 11342749833) (lf 7600977387255553949740) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710789) (lf 7674728317161321299980) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 12617908272) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436199) (lf 882782498349154316) (lf 7449436199) (lf 7449436199)) (node (lf 14027448525) (lf 10738630676) (lf 14027448525) (lf 14027448525)) (lf 1957999)) (node (node (lf 12147925125) (lf 13087703092) (lf 12147925125) (lf 12147925125)) (node (lf 16577454263) (lf 1099008065611399276) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002143725928598) (lf 1044932980823097394) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 134705544077493))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 15033171996) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 6493893502061884063756) (lf 15503843527) (lf 15503843527)) (node (lf 1013431976446263456) (lf 9002803832771928522790) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033517067) (lf 3260741) (lf 5033517067) (lf 5033517067)) (node (lf 128654337392778) (lf 113261912113206) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323589) (lf 103364831592462) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 1071960077353467954) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175837705) (lf 3375481) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 14966489108) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 97866467393556) (lf 14027399313) (lf 14027399313)) (lf 16040927409)) (node (node (lf 1237141) (lf 16644333688) (lf 1237141) (lf 1237141)) (node (lf 4228276267) (lf 78074452492296) (lf 4228276267) (lf 4228276267)) (node (lf 1777865) (lf 1098986071956291652) (lf 1777865) (lf 1777865)) (lf 16712130743))) (node (node (node (lf 10000375941) (lf 3522833) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 136350046027806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 1062937482385784844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925315) (lf 127554489745446) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3440975) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 136353133035596) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139655) (lf 93468018163726) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 1044942878306795588) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773263) (lf 3383707) (lf 97317584773263) (lf 97317584773263)) (node (lf 64324987412517) (lf 1004399484933111844) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 855774099891798052) (lf 134704738771141) (lf 134704738771141)) (lf 16846348531)) (node (node (lf 253979) (lf 1135030264486920288) (lf 253979) (lf 253979)) (node (lf 516127) (lf 846766899026231304) (lf 516127) (lf 516127)) (node (lf 1810587) (lf 8781397866791225835556) (lf 1810587) (lf 1810587)) (lf 16712114409))) (node (node (node (lf 11208417415) (lf 3490079) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 136350717116456) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 7674638245168773726220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 7674728333653995716650) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 8781532962685419290638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484331) (lf 9003056047545201262654) (lf 16980484331) (lf 16980484331))) (node (node (lf 7674638256168252850312) (lf 116561319460892) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443154581) (lf 14161412144) (lf 16443154581) (lf 16443154581)) (node (lf 581655) (lf 801734202898137130) (lf 581655) (lf 581655)) (lf 112434676543674628493180980)) (node (node (lf 10551960982613777367054) (lf 139647641436176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 614467) (lf 93467615510536) (lf 614467) (lf 614467)) (node (lf 6241820749) (lf 846774597486788644) (lf 6241820749) (lf 6241820749)) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 900818886352863260) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 8781505937789120135176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297))) (node (node (lf 11342520453) (lf 3424567) (lf 11342520453) (lf 11342520453)) (node (lf 15637815465) (lf 109963242962996) (lf 15637815465) (lf 15637815465)) (node (lf 59928820162573) (lf 8781587004781436207116) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781927) (lf 7674728336952530599984) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228177935) (lf 14966423564) (lf 4228177935) (lf 4228177935)) (node (lf 114912858284177) (lf 7010501419716539875348) (lf 114912858284177) (lf 114912858284177)) (lf 8523735119)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 5239505895649074839560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 104466222415934) (lf 8120901717) (lf 8120901717)) (lf 9150688575524852891828))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 918844280247222300) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 78074720927756) (lf 1646665) (lf 1646665)) (node (lf 942147) (lf 1044938478783889446) (lf 942147) (lf 942147))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416811) (lf 138550679928886) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1098966279539032078) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 9002866889763781591090) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035244958226898321416) (lf 3473785) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3691421747) (lf 96767761342512) (lf 3691421747) (lf 3691421747)) (node (lf 680003) (lf 8560145015501272629268) (lf 680003) (lf 680003)) (lf 15906513073)) (node (node (lf 10805747849) (lf 16912769148) (lf 10805747849) (lf 10805747849)) (node (lf 1414197357364789274) (lf 738678308946083848) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 761883) (lf 13959954512) (lf 761883) (lf 761883)) (lf 17114783927))) (node (node (node (lf 13221666949) (lf 3293461) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 98967321215016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 6493992581253686394892) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 7674638261661448142890) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098442) (lf 3244369) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 123159127523406) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 96766553096206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1071971073140834384) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3506559) (lf 114908697043081) (lf 114908697043081)) (node (lf 1387172460461588500) (lf 14966620196) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834406036) (lf 1071946882005975076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007157)) (node (node (lf 15944730714125) (lf 86871082516496) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341879) (lf 6272640657369000624136) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 846770199440212004) (lf 1728715) (lf 1728715)) (lf 8523849851))) (node (node (node (lf 40133315338247) (lf 3260709) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342766245) (lf 100067101294636) (lf 11342766245) (lf 11342766245)) (node (lf 7181279307) (lf 96766418878476) (lf 7181279307) (lf 7181279307)) (node (lf 15906676901) (lf 114360618450986) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 14966587475) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 127552879132686) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 114362363281476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 136352529055772) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 14161428530) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 1044928582776586282) (lf 1827033) (lf 1827033)) (lf 139104664576213)) (node (node (lf 105014166282395) (lf 918821190502694940) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 7674638242969750470664) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 936852087592583204) (lf 6241755165) (lf 6241755165)) (lf 1711436586065690716)))) (node (node (node (node (lf 1204359) (lf 140204578824383) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1144013269854748700) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 7231889380094826070054) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261177481) (lf 3391803) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 127552744914956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500754985) (lf 8781587024572645507120) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 927828394254614662) (lf 3211631) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11142328850567661961230) (lf 1004407180038225934) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085556937) (lf 8560036929110215540756) (lf 123709085556937) (lf 123709085556937)) (lf 17114718439)) (node (node (lf 1237139) (lf 13691805772) (lf 1237139) (lf 1237139)) (node (lf 1499305) (lf 76974940848136) (lf 1499305) (lf 1499305)) (node (lf 15101272277) (lf 130854501482606) (lf 15101272277) (lf 15101272277)) (lf 8523817079))) (node (node (node (lf 4630618117) (lf 3211529) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 94568603549726) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 747685508469276684) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 8707718977986822127654) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 116561655005256) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 7010501416418004992014) (lf 130306960629901) (lf 130306960629901)) (node (lf 16712016041) (lf 129754318340146) (lf 16712016041) (lf 16712016041))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602810945683) (lf 104464342736958) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 114359142055956) (lf 1728707) (lf 1728707)) (lf 1071986469257216176)) (node (node (lf 1319049) (lf 17046986878) (lf 1319049) (lf 1319049)) (node (lf 12685050028) (lf 855771899257929736) (lf 12685050028) (lf 12685050028)) (node (lf 1007691) (lf 15973220462) (lf 1007691) (lf 1007691)) (lf 13872496543863466164312))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 7379517376979811090472) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 90169349013516) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258149) (lf 8560090984400371990570) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787531) (lf 3473749) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 936852086116188174) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 15570796648) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97317584773257) (lf 13087408144) (lf 97317584773257) (lf 97317584773257)) (node (lf 103915996995749) (lf 14161330214) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 792724804620124198) (lf 974937) (lf 974937)) (lf 68727597867109)) (node (node (lf 1279072873654468620) (lf 100065222246416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819284126) (lf 7010510420318724866056) (lf 12819284126) (lf 12819284126)) (node (lf 1663131) (lf 6567833613938326896676) (lf 1663131) (lf 1663131)) (lf 1007731))) (node (node (node (lf 79791760605864921497911300) (lf 3457321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 116559775957036) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 936852085981970444) (lf 13893214411) (lf 13893214411)) (node (lf 9003074085041038983332) (lf 9002812845468741419056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 3490145) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485355) (lf 116011094310920) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412305) (lf 738678309751390228) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484301) (lf 129756331606096) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1540179) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728711) (lf 11409817642) (lf 1728711) (lf 1728711)) (lf 139104933028053)) (node (node (lf 105014032031887) (lf 1134993975837704220) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 7010564463514253410312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980386013) (lf 1098981674178215972) (lf 16980386013) (lf 16980386013)) (lf 139104664527069)))) (node (node (node (node (lf 1335435) (lf 1148555359906676926) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 13422362652) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912794631) (lf 130851011411976) (lf 6912794631) (lf 6912794631)) (node (lf 1013431976714764496) (lf 7010555472807673069606) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 94569476931722) (lf 7527172400960118521908) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871749) (lf 81373390077966) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757367775272) (lf 129754184122416) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 44531361898509) (lf 3228021) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 116009215361044) (lf 3288670225) (lf 3288670225)) (node (lf 123709085556881) (lf 9002803822876323872788) (lf 123709085556881) (lf 123709085556881)) (lf 16040960233)) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 16711590057) (lf 846754804398145544) (lf 16711590057) (lf 16711590057)) (node (lf 15101272265) (lf 1098982773421408318) (lf 15101272265) (lf 15101272265)) (lf 7986798647))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 855771899526365196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990887) (lf 8560226090190170095654) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559941) (lf 3490125) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068262641749675245580) (lf 139651399532616) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 846767998940528654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1044939579771912254) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 3441021) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089970077883973778) (lf 134155385176180) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 765702107344224292) (lf 64327135043605) (lf 64327135043605)) (lf 7852679219)) (node (node (lf 972865490509791368) (lf 1008918477656555596) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1564735) (lf 10738532360) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 6567788577942053109796) (lf 1827037) (lf 1827037)) (lf 1693419988264484952))) (node (node (node (lf 13355786375) (lf 3359007) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 846770197829599244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564549) (lf 1062952877561839658) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 136354475212896) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532684431) (lf 7674701296663068655630) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429720636300764741676) (lf 7674728344649111994430) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6493974569610265067656) (lf 1597468) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12685058197) (lf 116011094638640) (lf 12685058197) (lf 12685058197)) (node (lf 679959) (lf 1044926383753330726) (lf 679959) (lf 679959)) (lf 66528305913909)) (node (node (lf 34636696870935) (lf 116557896908816) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796011678) (lf 7231889363602151653384) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321749) (lf 8707655926492527198244) (lf 6510321749) (lf 6510321749)) (lf 16980599019))) (node (node (node (lf 9731907719) (lf 3506479) (lf 9731907719) (lf 9731907719)) (node (lf 128104447402121) (lf 139649520484396) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893197963) (lf 12617613324) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 936852088397889584) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600049) (lf 950340894631034892) (lf 7449600049) (lf 7449600049)) (node (lf 53331750363153) (lf 103364831641620) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 130857453863016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981046450943836164) (lf 13087604776) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388647) (lf 14966833214) (lf 12282388647) (lf 12282388647)) (node (lf 1826967) (lf 1062946279820984368) (lf 1826967) (lf 1826967)) (lf 136905641074869)) (node (node (lf 8191210140627843072142) (lf 1116985074618007580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 936852085713534984) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 8560145024297365651492) (lf 794719) (lf 794719)) (lf 1139548161054703804))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1116987273641295900) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 7231979435594699227144) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827023) (lf 114360215797796) (lf 1827023) (lf 1827023))) (node (node (lf 110512261111943) (lf 3522869) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749925) (lf 8265060173910305767468) (lf 15637749925) (lf 15637749925)) (node (lf 59928551710733) (lf 8781532961585907662860) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577847527) (lf 7674701315354766327856) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3342697) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228210703) (lf 950373879980359692) (lf 4228210703) (lf 4228210703)) (node (lf 114912858316945) (lf 6125057704176870785044) (lf 114912858316945) (lf 114912858316945)) (lf 69826438324303)) (node (node (lf 14295408773) (lf 12215148598) (lf 14295408773) (lf 14295408773)) (node (lf 12282290327) (lf 15839518828) (lf 12282290327) (lf 12282290327)) (node (lf 1777753) (lf 1062947379332612146) (lf 1777753) (lf 1777753)) (lf 9298276040563618513108))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 16643981340) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893165191) (lf 846754804666581004) (lf 13893165191) (lf 13893165191)) (node (lf 843877) (lf 96768163708966) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 855771899660582926) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 1098981675117740082) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879653521) (lf 90170691575844) (lf 11879653521) (lf 11879653521)) (node (lf 15101206673) (lf 1098981673104474132) (lf 15101206673) (lf 15101206673)) (lf 16040730801)) (node (node (lf 10805764233) (lf 16643981379) (lf 10805764233) (lf 10805764233)) (node (lf 8254808107) (lf 6272559592575707807752) (lf 8254808107) (lf 8254808107)) (node (lf 2040025) (lf 13154648132) (lf 2040025) (lf 2040025)) (lf 17114783987))) (node (node (node (lf 11074117765) (lf 3178773) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 138549069316126) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 1098966279404814348) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 129753513033766) (lf 1925283) (lf 1925283))) (node (node (lf 80999653353768227677749252) (lf 3457359) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 138552156323916) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028331806735) (lf 846773496498749454) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 1062957276816310340) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 3408255) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412501) (lf 122608164306980) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 882795697656070180) (lf 134704470204565) (lf 134704470204565)) (lf 16577880243)) (node (node (lf 10671579283) (lf 711647907975233552) (lf 10671579283) (lf 10671579283)) (node (lf 1040447) (lf 7010501413119470108680) (lf 1040447) (lf 1040447)) (node (lf 1827019) (lf 9002758795676143108132) (lf 1827019) (lf 1827019)) (lf 16712016089))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128457) (lf 138549740404776) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 8560081960708442816524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 8560172049193664806954) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 3490139) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707655931444491223180) (lf 139654889193596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 114358739402766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726093) (lf 127556100358206) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638256168252833928) (lf 123156241842204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996881045) (lf 14966718512) (lf 103915996881045) (lf 103915996881045)) (node (lf 974871) (lf 103365502828586) (lf 974871) (lf 974871)) (lf 139104933028083)) (node (node (lf 86441664369572064459407374) (lf 7527172381168909221904) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 846773496096096264) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 7010564478907416199204) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1335429) (lf 14093884494345342271550) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 918833285130780700) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 9002866866674037407752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 130852890460196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13490004101) (lf 3506487) (lf 13490004101) (lf 13490004101)) (node (lf 128104984289417) (lf 112162266251316) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 9002947933666353479692) (lf 59928551661581) (lf 59928551661581)) (node (lf 15503777959) (lf 8560172052492199690288) (lf 15503777959) (lf 15503777959))) (node (node (lf 927820697673220230) (lf 3309933) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600039) (lf 122606285078542) (lf 7449600039) (lf 7449600039)) (node (lf 15101206735) (lf 8560027921910960783380) (lf 15101206735) (lf 15101206735)) (lf 13503584176538450182222)) (node (node (lf 2080563207) (lf 13690830883) (lf 2080563207) (lf 2080563207)) (node (lf 12282405033) (lf 720652915320127496) (lf 12282405033) (lf 12282405033)) (node (lf 6510288969) (lf 114361827065936) (lf 6510288969) (lf 6510288969)) (lf 9298262528114529304756))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 927851479636181020) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 7010429357724455305228) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 1071960076548161574) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3424585) (lf 10403045515) (lf 10403045515)) (node (lf 24741897609229) (lf 139650191573046) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 10738581518) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899593) (lf 104465550524466) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389073414974177288) (lf 3506553) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691405331) (lf 116010423418930) (lf 3691405331) (lf 3691405331)) (node (lf 942163) (lf 9002866873271107174420) (lf 942163) (lf 942163)) (lf 15638077617)) (node (node (lf 1319061) (lf 16912449603) (lf 1319061) (lf 1319061)) (node (lf 1414197357364723738) (lf 765699906710355976) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 680011) (lf 1062977066146562152) (lf 680011) (lf 680011)) (lf 16577781943))) (node (node (node (lf 13221798021) (lf 3326229) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 7527082322370501181480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013061) (lf 846766899294666764) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315726437) (lf 8707655929791062081578) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3375445) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 136353267253326) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 846774596010393614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 13960183888) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773261) (lf 3539327) (lf 97317584773261) (lf 97317584773261)) (node (lf 12685058227) (lf 950356289538883622) (lf 12685058227) (lf 12685058227)) (node (lf 9002984002601856041108) (lf 1098968479770247204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867123)) (node (node (lf 1279038238836817932) (lf 92368640737296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216672799) (lf 6494001586253917896712) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 8560054952304818077732) (lf 2056403) (lf 2056403)) (lf 8389615723))) (node (node (node (lf 40134926016521) (lf 3309861) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 109962706092076) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167996939) (lf 7010564465713276665868) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 129753781469226) (lf 16443547845) (lf 16443547845))) (node (node (lf 43431850270731) (lf 3408225) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288686631) (lf 1004392885984198664) (lf 3288686631) (lf 3288686631)) (node (lf 44535523155985) (lf 129751902421006) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484325) (lf 8781695121958818873412) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 138551552344092) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 14966734898) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777863) (lf 1062942981286101034) (lf 1777863) (lf 1777863)) (lf 139104664576181)) (node (node (lf 88521357582479) (lf 927828389891653660) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734412161093) (lf 8560081958509419560968) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 1044938478649671716) (lf 8389369885) (lf 8389369885)) (lf 1711436585663037532)))) (node (node (node (node (lf 1335431) (lf 140204310388927) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 114358336749576) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457315920) (lf 8560054953404329705510) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13490266249) (lf 3440955) (lf 13490266249) (lf 13490266249)) (node (lf 368683) (lf 136351522422836) (lf 368683) (lf 368683)) (node (lf 100344827939107644646129676) (lf 129751768203276) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500509225) (lf 114361021104176) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 11142328850567661928462) (lf 1004417075643023374) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027432137) (lf 93468420816916) (lf 14027432137) (lf 14027432137)) (lf 16040911055)) (node (node (lf 1302679) (lf 13825761358) (lf 1302679) (lf 1302679)) (node (lf 16711606441) (lf 720654014831771656) (lf 16711606441) (lf 16711606441)) (node (lf 14564368585) (lf 134153036365940) (lf 14564368585) (lf 14564368585)) (lf 8121147447))) (node (node (node (lf 2483200005) (lf 3293449) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 98966650126366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 765699906978791436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 104464745218086) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 123158724870216) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 8560027918612425900046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638012073) (lf 134152364916786) (lf 15638012073) (lf 15638012073))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 819754100241744018) (lf 116011228725310) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1990867) (lf 127553281785876) (lf 1990867) (lf 1990867)) (lf 130857723101360)) (node (node (lf 14563942537) (lf 17046683715) (lf 14563942537) (lf 14563942537)) (node (lf 16912982196) (lf 1044923083607834632) (lf 16912982196) (lf 16912982196)) (node (lf 614427) (lf 16375873652) (lf 614427) (lf 614427)) (lf 1693419988264583272))) (node (node (node (lf 2617319431) (lf 3473693) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 7527091329569755938856) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 846767998806310924) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852630117) (lf 97867943788586) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3490133) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 136353669906516) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1044938477173276686) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 15839232108) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817673) (lf 100066497314844) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702859460787) (lf 14966636582) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 801732003874881574) (lf 729111) (lf 729111)) (lf 68727597867093)) (node (node (lf 10478164980977407000588) (lf 109960827043856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17047216310) (lf 8560036922513145774088) (lf 17047216310) (lf 17047216310)) (node (lf 2056347) (lf 846773497975144484) (lf 2056347) (lf 2056347)) (lf 1007723))) (node (node (node (lf 9740205152082650513412) (lf 3457325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104984289447) (lf 123156845821996) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 1044938477039058956) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 97868346441776) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 3288653839) (lf 1044957718224109576) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 747685509006147604) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 130855843250256) (lf 16980484269) (lf 16980484269))) (node (node (lf 46731190509587) (lf 13087522846) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 1728700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023635) (lf 103365905481776) (lf 2023635) (lf 2023635)) (lf 139104933028021)) (node (node (lf 8191075032088930599054) (lf 810740295393411100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 8560090965708674318344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 12617809956) (lf 14832804045) (lf 14832804045)) (lf 139104664527037)))) (node (node (node (node (lf 1597579) (lf 1148553160883421374) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 13690830876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893181639) (lf 134149546344456) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 7231916401692590342182) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885787659) (lf 3178821) (lf 2885787659) (lf 2885787659)) (node (lf 128654404575394) (lf 7822320306140008218676) (lf 128654404575394) (lf 128654404575394)) (node (lf 112713566560397) (lf 738678309348737038) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196222757233557544) (lf 134152230699056) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 26939175854089) (lf 3277173) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 950367283447365652) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027432081) (lf 96766955749396) (lf 14027432081) (lf 14027432081)) (lf 16040960209)) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 2039989) (lf 7010402333927667777544) (lf 2039989) (lf 2039989)) (node (lf 16711950553) (lf 12751994942) (lf 16711950553) (lf 16711950553)) (lf 16712130803))) (node (node (node (lf 10000343173) (lf 3326221) (lf 10000343173) (lf 10000343173)) (node (lf 3691323431) (lf 113260301500446) (lf 3691323431) (lf 3691323431)) (node (lf 99135164195684672269221896) (lf 882793497290637324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892547) (lf 114360350015526) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 3539277) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 113263388508236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854107422429315212) (lf 8560036925811680657422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 1062953978281427006) (lf 7315742795) (lf 7315742795))) (node (node (lf 88520417992841) (lf 3506557) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089971177395601554) (lf 1728672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 792723705108496420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 6125057697579801018376) (lf 516151) (lf 516151)) (node (lf 1810643) (lf 846768000416923684) (lf 1810643) (lf 1810643)) (lf 1693419988130267224))) (node (node (node (lf 10134610055) (lf 3408159) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 113260972589096) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 8707628891700623392780) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1071960076816597034) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3424599) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 138553498501216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 9002866869972572291086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845393964) (lf 9002893917958615629886) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7674566190327676371080) (lf 109962102112284) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443220149) (lf 950363986791481392) (lf 16443220149) (lf 16443220149)) (node (lf 778311) (lf 1062940782262845478) (lf 778311) (lf 778311)) (lf 68727329300565)) (node (node (lf 10551960965571011592206) (lf 123154966773776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139650796011678) (lf 7674611221371986198536) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510321741) (lf 8781442902787499622436) (lf 6510321741) (lf 6510321741)) (lf 17114816755))) (node (node (node (lf 92918464454791) (lf 3522863) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653541) (lf 7527172396562072010796) (lf 11879653541) (lf 11879653541)) (node (lf 8634004080183119200394) (lf 7674701295563557027852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 1044938479454978096) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431691) (lf 3260771) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449485327) (lf 87970326142988) (lf 7449485327) (lf 7449485327)) (node (lf 12396576851988690042896) (lf 855771900063236116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 130307497500845) (lf 130857722298476) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645083369476) (lf 11544059948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388631) (lf 1098994320709419076) (lf 12282388631) (lf 12282388631)) (node (lf 2023623) (lf 11812470832) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 8191210140077751713934) (lf 810742494416699420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1044938476770623496) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 8707718976887310499876) (lf 778319) (lf 778319)) (lf 1139548161054572732))))) (node (node (node (node (node (lf 1106053) (lf 14093884496544902529118) (lf 1106053) (lf 1106053)) (node (lf 123156108132496) (lf 1144008871808172060) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182341) (lf 8560145008904202862600) (lf 125908377182341) (lf 125908377182341)) (node (lf 2089183) (lf 9003056033251550101540) (lf 2089183) (lf 2089183))) (node (node (lf 9731907717) (lf 3359031) (lf 9731907717) (lf 9731907717)) (node (lf 128104447385737) (lf 8265069181109560524844) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 107761535320076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 9002866888664269963312) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600043) (lf 1098994316951322636) (lf 7449600043) (lf 7449600043)) (node (lf 123709085573321) (lf 6493992585651732906004) (lf 123709085573321) (lf 123709085573321)) (lf 7449960527)) (node (node (lf 14295670933) (lf 13087719478) (lf 14295670933) (lf 14295670933)) (node (lf 16577388711) (lf 15973736558) (lf 16577388711) (lf 16577388711)) (node (lf 6510288981) (lf 1098976176351641650) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513076))) (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 16912449564) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503777927) (lf 7674485122781442850828) (lf 15503777927) (lf 15503777927)) (node (lf 876645) (lf 8560090982201348735014) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960662733) (lf 936836692953399310) (lf 130306960662733) (lf 130306960662733)) (node (lf 16712016101) (lf 12617924658) (lf 16712016101) (lf 16712016101))) (node (node (lf 44533509398541) (lf 3424633) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318323159184) (lf 116009483894820) (lf 97318323159184) (lf 97318323159184)) (node (lf 8265082710607389065360) (lf 12617678868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 15906709713)) (node (node (lf 1319063) (lf 16644595832) (lf 1319063) (lf 1319063)) (node (lf 1414164371210584090) (lf 7010429355525432049672) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 761931) (lf 1062963872007028816) (lf 761931) (lf 761931)) (lf 16577880247))) (node (node (node (lf 13221601413) (lf 3195157) (lf 13221601413) (lf 13221601413)) (node (lf 819747502366670982) (lf 139648580960286) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 10738565132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990851) (lf 134151559610406) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 3490127) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 139651667968076) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 7674638246268285353998) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 13154877508) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417976457) (lf 3441023) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987297813) (lf 1044957720103157796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1044925284241702948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315699)) (node (node (lf 10671579275) (lf 9663905808) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 8560027915313891016712) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415)) (lf 1121531563521933528))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 139649252048936) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1663051) (lf 8707655913298387664908) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 107763548586026) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3539291) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 8265096221399022469198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 8707908115977032499214) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 130854635290686) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 123158389325852) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 950367285460631602) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038938879508502) (lf 855777398426681386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641320661)) (node (node (lf 88521357615255) (lf 10603446300) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630403) (lf 7010555456314998652936) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 8560090981101837107236) (lf 6241820701) (lf 6241820701)) (lf 1711436586065756268)))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 1008905279020367900) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 104462731952136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 134151425392676) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11342585993) (lf 3522871) (lf 11342585993) (lf 11342585993)) (node (lf 15637749897) (lf 113261777895476) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947140) (lf 114358605185036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 107763951239216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764490) (lf 3342701) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449403407) (lf 103363623149582) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573265) (lf 90169885884436) (lf 123709085573265) (lf 123709085573265)) (lf 17114718443)) (node (node (lf 3691241495) (lf 13691543628) (lf 3691241495) (lf 3691241495)) (node (lf 1499317) (lf 6493884492663606050824) (lf 1499317) (lf 1499317)) (node (lf 8120967257) (lf 127555966599272) (lf 8120967257) (lf 8120967257)) (lf 9298276040562678857908))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 927853678659469340) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 81373255860236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 12617826342) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 112163608428616) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 6125057700878335901710) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108474212521) (lf 114361155321906) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389090457605750796) (lf 3539321) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7717969971) (lf 14161510560) (lf 7717969971) (lf 7717969971)) (node (lf 679955) (lf 104463537258516) (lf 679955) (lf 679955)) (lf 130857723298000)) (node (node (lf 1220745) (lf 16913031292) (lf 1220745) (lf 1220745)) (node (lf 11585104751532353863706) (lf 792721504474628104) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1007699) (lf 15570567272) (lf 1007699) (lf 1007699)) (lf 9372063017957968363702))) (node (node (node (lf 7231862348606289805445) (lf 3375389) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 7822230227550390878248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 7010501415318493364236) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852597349) (lf 96768432144426) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3391829) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 97866064740366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1062977068025610344) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817677) (lf 1597475) (lf 114909770817677) (lf 114909770817677)) (node (lf 12148170917) (lf 855775194236043302) (lf 12148170917) (lf 12148170917)) (node (lf 9003002017000365523092) (lf 11007164452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528306159701)) (node (node (lf 10478164980977407000588) (lf 94567664025616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341855) (lf 6567788562548890320904) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 8707628904894762926116) (lf 1728667) (lf 1728667)) (lf 1024123))) (node (node (node (lf 9740061023700435124228) (lf 3326245) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 112161729380396) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 97865930522636) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 134151828045866) (lf 16443547813) (lf 16443547813))) (node (node (lf 43431850270727) (lf 3440993) (lf 43431850270727) (lf 43431850270727)) (node (lf 4228259883) (lf 950356287525617672) (lf 4228259883) (lf 4228259883)) (node (lf 53331750412361) (lf 130851414065166) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 129755526299716) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 139648916504604) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 122608298721342) (lf 1499191) (lf 1499191)) (node (lf 2023641) (lf 1071950180540858410) (lf 2023641) (lf 2023641)) (lf 134706483601589)) (node (node (lf 105014166282391) (lf 954849988058529820) (lf 105014166282391) (lf 105014166282391)) (node (lf 55530505183301) (lf 96766150443016) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 1062952877159186468) (lf 15101305045) (lf 15101305045)) (lf 139105067245805)))) (node (node (node (node (lf 1597575) (lf 1148555360443678942) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 918834384642424860) (lf 1466531) (lf 1466531)) (node (lf 6912811079) (lf 127552476479496) (lf 6912811079) (lf 6912811079)) (node (lf 123709890896033) (lf 93469628776486) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454313395251101828) (lf 3506491) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 352267) (lf 138550545711156) (lf 352267) (lf 352267)) (node (lf 100344827939109294114897932) (lf 134149814779916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757368004648) (lf 8781695110963702595632) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 1044951121556996110) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 6567833605142233874452) (lf 114912724066449) (lf 114912724066449)) (lf 17114718415)) (node (node (lf 1237127) (lf 13826023502) (lf 1237127) (lf 1237127)) (node (lf 2039991) (lf 6272532570977943535624) (lf 2039991) (lf 2039991)) (node (lf 16711885013) (lf 1540256) (lf 16711885013) (lf 16711885013)) (lf 8523800679))) (node (node (node (lf 4630683653) (lf 3326217) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 100066161770526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 792721504743063564) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876131) (lf 8560172046994641551398) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 136352864600136) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 8781388847497343172622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 882809993186279486) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520417992845) (lf 3391869) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089971177462849698) (lf 114359947386960) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728659) (lf 134150351650836) (lf 1728659) (lf 1728659)) (lf 130857454665904)) (node (node (lf 1777825) (lf 17047249022) (lf 1777825) (lf 1777825)) (node (lf 16912982188) (lf 1062937482117349384) (lf 16912982188) (lf 16912982188)) (node (lf 1007643) (lf 6272640672762163413028) (lf 1007643) (lf 1007643)) (lf 1693419988264583256))) (node (node (node (lf 9597689991) (lf 3490077) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 7600878305864728363048) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 91268860657676) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 855787294702420010) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 138552693194836) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1071960074937548814) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 15973449838) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559497) (lf 107214597963804) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702322573477) (lf 122608164356138) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 103365234393126) (lf 680007) (lf 680007)) (lf 68727597867061)) (node (node (lf 1279072873654419468) (lf 112159850332176) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 139650796011678) (lf 91268592222216) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956932425629850) (lf 7010555471708161441828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114833147))) (node (node (node (lf 9740205152083120300038) (lf 3359023) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11342766217) (lf 136350985551916) (lf 11342766217) (lf 11342766217)) (node (lf 13758980235) (lf 1062952875548573708) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 855787295105073200) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723143) (lf 3539297) (lf 5301723143) (lf 5301723143)) (node (lf 7449485351) (lf 14161084424) (lf 7449485351) (lf 7449485351)) (node (lf 44535388905489) (lf 765699907515662356) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906480301) (lf 8781713156148537688168) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190509573) (lf 11274616867) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 1827004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728663) (lf 855780696961564720) (lf 1728663) (lf 1728663)) (lf 136905641205973)) (node (node (lf 8191210140627843104918) (lf 11274616860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 97865662087176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 7231979450987862016036) (lf 16980353237) (lf 16980353237)) (lf 139104664395965)))) (node (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 13825064988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 720654015100207116) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976714764448) (lf 7674638259462424887334) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033271307) (lf 3195205) (lf 5033271307) (lf 5033271307)) (node (lf 1053936882281627786) (lf 109963377180726) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 765699907113009166) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 855787295239290930) (lf 16712016103) (lf 16712016103))) (node (node (lf 44531361898505) (lf 3309941) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318390276241) (lf 1062965520469164052) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206729) (lf 846774596413046804) (lf 15101206729) (lf 15101206729)) (lf 16040960177)) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 2039977) (lf 7231763262812585050120) (lf 2039977) (lf 2039977)) (node (lf 1843417) (lf 936856485370658884) (lf 1843417) (lf 1843417)) (lf 17114800375))) (node (node (node (lf 11074084997) (lf 3375377) (lf 11074084997) (lf 11074084997)) (node (lf 3691307015) (lf 116558836432926) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527523827993837576) (lf 936836692819181580) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892515) (lf 8781695105466144456742) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3359055) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 116561923440716) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 91268994875406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 12752224318) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015049) (lf 3539325) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 1826976) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 801730904363253796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846332147)) (node (node (lf 2080612379) (lf 1008922877850550356) (lf 2080612379) (lf 2080612379)) (node (lf 4228309023) (lf 6272631650169745866760) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 7010510435711887654948) (lf 1810635) (lf 1810635)) (lf 16712130805))) (node (node (node (lf 11208351879) (lf 3440927) (lf 11208351879) (lf 11208351879)) (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 93467883945996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 1098981674580869162) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3490135) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 139653010145376) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 104463134605326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 9002947961154144174142) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7674638247921714299016) (lf 112161125400604) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12148056213) (lf 1044951123838697520) (lf 12148056213) (lf 12148056213)) (node (lf 778263) (lf 11141382182) (lf 778263) (lf 778263)) (lf 68727329169461)) (node (node (lf 10551960982613777399830) (lf 136349106503696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 8560054936911655288840) (lf 1597507) (lf 1597507)) (node (lf 8389402717) (lf 9002803831672416895012) (lf 8389402717) (lf 8389402717)) (lf 17114816747))) (node (node (node (lf 110510650499207) (lf 3162419) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121808009) (lf 7600959372857044434988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 9002866868873060663308) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1062952877964492848) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210727) (lf 950357387305697292) (lf 4228210727) (lf 4228210727)) (node (lf 114912858317001) (lf 1062937482922655764) (lf 114912858317001) (lf 114912858317001)) (lf 139104127393965)) (node (node (lf 12147925139) (lf 13087637548) (lf 12147925139) (lf 12147925139)) (node (lf 16577388723) (lf 15570985064) (lf 16577388723) (lf 16577388723)) (node (lf 1630359) (lf 103366039699506) (lf 1630359) (lf 1630359)) (lf 139104664461493)) (node (node (lf 10805829777) (lf 11543085084) (lf 10805829777) (lf 10805829777)) (node (lf 125908377215173) (lf 1071960074534895624) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 8781505953182282924068) (lf 1040479) (lf 1040479)) (lf 1139548160517701820))))))
set_option maxRecDepth 524288 in
private def p37597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42261e48f049e1f1e5478750878b1e178430850858c06149431150838bf61e543e883c12103202480f8610a0ff1494310507d8a4a3d7a83dc32b1e3141e60c3854a9ff30f1c0e18ff8a0ef3c0401150758a22138a839c561088141c63e59018a0df17c428c861aa0db1a9c835864aa0c317fc3cc9060a0d71b8c3ed87f8a0d319941194fd1837e1f2c1e381d11fa23fe282cc7cb20b23c12833c58d09f6183a832c5f70a95418e0bf80229f6b14c47da48659136219228dc5f10a361872830c3cb1011417e1ba905d9252222a82dc7a10f3a192a82ccf1d2031246e490891aa0af1c5c26e502ba056216a82ac7df0fba192a829c5350fba1d22828c3091d01413e08184dea09b14c42fa854aa09714c42a5504987f2151a823c0b703a5411607581d3016e056a821c5310a8d410647a88f2a07f05ac19a503d8382074281dc4210b053fbe3538feea073180407881e2a06f0cac75347698ed21de4325502f8f3e181c3b287710fae40ba81ac6010786077a7fac5291fe9218e782832b10c63c6447a8896a06723b449c893720631f3c3f4502f902e40b638787130c95409e2ff9026a057250c4754ff98bfe3fe2814c19f03ed409e30888eb12863fe642d89411ff1405e3019016a04b071c07d81f4911f226c44750239ff6233a810c7cb1e0e406480fc8eb203b250c4a0501b8bf21bcc3ff4fff82f23ffa80cc5ff0f320f3440450178b2e17bc30f501583861f3c300818f06560efc1d58893127221740ef5013877a3ab2808c6031fed403e20e8462a01b3cd43f4500b927224da804c93b11a21502803c8ed1e0d40164679003927222aa800c32b0755234649488d09fff179c29485870a821a747834ffd8bfe1f2c7eb8809126e3fee49c89449ff3077c2b288089fef16747f04ff58a822344494885303a13fce33e88169fe31fa43088f359e6a24da7f7c79f0c0e1a7c32587df0e1e205a7f6c5310eee3d0c3254feb8e961fa27f4c7650ee2192a7f3c8f510c53f9679b81d09fc724e44284fe18be6187a7efc7b71fbb23cc47a892c9fb7181c7ecc79f10313f5e3e587e89fab07447e9c85b1fa3250c4274f5f8c063d7a7e7c1c703ed3f362fa83f90a913cae23d8f2a9f9702a47b0468b8d1a1a2c2c14fb38f5620627cbc2130d1a3e5a7cac2131f2a0e1c2c1868d1f653e56109824907421e847ca4fc98c8a18e402c824a9f8f010c0734fc58152037a7e1c66d0a8a1e3a7e0c66308a61ada150c21501520b341504fbf8d8e02a416782a081d302c42eb40e581ca00240744fbd8d8e0a727ddc66d0f0d3ee634182751f0d3ede02e85829eaf15b42b78f5690d7212448b886a9f6b17bc2a54fb380ca092a7d8c0af053d3ebe1f0848d07ed3eb600381089f57085c1a887410671229647488a49f5321c44334fa7883e118a7d2c4af0bad3e8e35f86de9f4319fc3254f9f85860a827cec42100453e6e1f0853b07e93e662ca85829f2f01941264f958d1a160a7a2c04b1e893e4e4a18922904320840024f918d9e175a7c7c921121510461f284b108213e361f0865b0a760fda48fc21100920d9411c449b895a126c2eb487f926221fa415c5d10975200e415891e8ff71fec2e088029f170f94208491d80ca160a451c8a3122e24727c4c211008a0b741184f8780be092a7c2c2470492004431c82a2921f004c0c4482d905a243a438c93110e13e0e108804d0ce208da7c0c9070db53dfe1f3806109b61a1c2144f7d842219bc3a0823900160ce27bdc7410f0d12fe13482111ef608d43178631097d3dee0038009049618e414f4f798d8e0a7a7bbc3e5009a19c42064f7587ca0134338840e909705f4415c82b109512fe1258011053d12e625f85bf09713dce23b84ba9ee3168c2314f6f8dbe0336066890d921a20ee474883a9edb20e47b5c92111413da6108804d0ce208d27b3c90b10d324844344f658cb200d41104f638da202cc15048fb8e820cea412c82511f618b27b0c6cd053d3d7e2f785930c393d7641f8f5b9286216a605c6690ff104462b3885f12522372087c10f002204425f0c0b30bad2f6605786c705452e5e5ec8b9717420c145f04b9786220c1c5cb4bd997b22e741848c0a9eb31a2436187189eaf180c30c88170ba213727aac92b115f246445745218c06166c290861c9ea7005c003866d081d2f1e12d8253178d3d46301859d0c3d3d3e3028f2c9e9b02a416180de88a7114c22385829e971b3c14f4f499e2207f47a3c1c70045119620f8421049d117e232856d08bd3d161f285450cda10427a1c6cb0d92175a34ec8ed0d3724e446746258d3a189434d4f41838e02d279fc5e70a7e3cf60e78f3b91a224a44294f398bc2073c3078f3790a23cd649c88ec9e6711a424848c788f61392417c82f118d3cc62cd86030a0e3cac2df861a8abf15942af88089e5f181420e847309fe137a796c41d09c53cae20e86030a0e137a794c6030a2617c430d4f2788e612d2792c6cd05453c8e3d583d89e4318040e187d103c23c7e4048f1d90c623d44a54f1b8f5a192a78cc1c107553c5e36885d69e2b02c41504f138d7e1b62788c19b038a07f2374c6e90df2192a37dc6eb0df6192a787c32b06e93c362be856f1e1702542304f098376023c1d04f078bf6161c2ed86109e0b063c0ef4f038bba13e42484f01814e02ac2eb421f8412087a77fc04301c1) (ReplayFast.packedGroup 6 0x450e2f99096950b13a454251418eda1dfc816513f8f76248c4a0c9430bfe250440451398c063f8288dcfdd0f7541964a189411ff5418637987fa9ff71f4483048938f3244348668ffb1125409e2f087d11fef07041e3897da04e15542a98f1e888311042d2897d12fe292488d906514ea180c2f98ff70c364414897c205146644bc4e7511b8b4a181c3eb879f205e205c3e3871b073a0ecc3fd5065888229ec2f085a503820e74534906503a2213c4a18891221a0e5c535510d8fa20f0483d506582e605e48328a72a183446c4e7507f8c06080c83f4441888228cc53b8a49218229d430185f30b3e187c30d820521a744344e750c183821784519906314f6163c3eb8a330c0241e453890c110b6250c475860f09d629bc2fc86f320361fe41ae83b2a1831f5c3038601211229ac3d58819077603e40f050798c0e1c5c40b881b0f560f4a831c58f0fa20f1c81344418882441453a504f8c121074285904e9e5b1e543dd444194ee434c53d87d71c7629ac3ca8a490b1e17842fd8609038225f44bf8441139e418c83c8a6d1e5a29c4279860f11da23cc49c88f510a224b489a8a6f0de6406c3fc83b30e961db43bf87b9205a1a4428a872e9e5b273c71d8a6b0c1225f452487170a123cb440d8107064e07c4123831b047a354a83cc58f0bf61f5c4be897f0d2a419c47988ef11ea24a449688ad0f7243c43a58a7120d61fe438b86ed2136205a831c9cf0b1e17842fd81c10bf229bc05f84f90c1e22fe47688a9927221440e944438d2a01b41f6844288831f5c71d819503fe418c22085a3012206ec1d0836306b61ff2220c7d7227a29c483181ff14ee38ec53587951492163c2fd81950c1225f44bf8a6d0d2a44e420a84410a3a29bc23488a9128622fc26584c901d61c0c0fa8817038a071c2b7857d0f52092485381bb00ce43041d048a9924622a43dc843b0e960fb43fe8a7307663ece2cc907888831f5c89e8a7114ee38ec5358795227e110271dc60907a23eca220c7d7227a29c4536841514ee292434a8e3b0e06132445f8943124622a445a87b908821d2c03487f90daa1bcc38f8a6f02ca02dc249513f92fe119c2348a6f0de612ec25a901b0ff203641d987810efe103a71dca77149229b434a87d70c1225f440b87ab0f5229ac124823d1c760e8435b86ed0efe1fe289ec6090e2e040c40b857d20e9418e0ff81950c1229dc4be897f1492170c2fc85f703ee07d45378a7307a203ac07f810301f629c489e8a6d0b4602440dd83a10306418a89ec46909d6163c2fd869507da105421d84cb2277442c45450cd8fa217fc866513989ce18244be897f09ea13bc5378a710de6040c23981f509be12ec0e281c7084a44de06c80228a7f14a429f50d3a20a434c53a5095a12a249a89ac0bf03a5434e53b858f0bc21e4c3e885ff21a544ce2e58582a26315943dd488b90be24a444590e2a25f139c30090970a1a14645368a7114de01b4079841508d202fc09684cb225b442c41f50cb8bd6432a886c4e70c02425c2868519225a29b45388a6f115203cc20a846912864432896d0970a1a29b48788a708a430814290512b8b2e41927fac1791fe944a61f6843aa24f05e40e85125868a0742891d05d06ed44864408829800a23a441450798f0241e27b0c2151ec1426629885f72131447e048852302c5447630083cd1e09446e53780e5017e13e461f5119837606641d05117816e073a844c6012111445620e9056a227168c048816502c6029407380470086444622e910f8afe06ea46ac8f511a9210e44d8842a21b22fc265510b928622fa884c03b01bd3de610a8f78a20f0f2c87151058be642be3018201215d440e3cf902f22031f1c8298feea1ff16dc2d481d0a1fb145425c50658a62419287dc4f30bc217ec23490f5107e21044a18919117e23c426585510c1d43e62aa855306ed43de294858b02f21d6c2f38540a09314c482450f5817e13b409750f38a623f32878c6950b2201b420a84f1088143be2fc86f30ff143b63d0869f0f8d43ae7438dd7068639c2874c5830f8e1ac421450e78bf21fe22a3c3ff0a8d41963b99064a0f314c42fb9078a1cb17e43ff487d913621f2871c23d06ed43862848f4ea1bf0c5486ec94910f3246443c50db8a6241e286cc7b7217742ec49b50d7878e3c7e2ff8f1ea1ab42a43db50d38c2223ac4a18941219943463e590cf8eae3fc2866c3c51011432e05f81cea19311cc2eb50c78ba612f2862c1810045430e3b5864a9fbf163c783875b1fbd43060c18022a10317ec2ef87cb210142fe42781d2a17b05e42f3875b1fe942ee49c8924a173215c47a893ca16f1f3c3ab87e8a0e741cc3d94f1f9e3e077a847c607211d3fe63e88ff8a16b05cc0e850b38a521d542a050b18c0642ba26bc4d7021d42be2cf861ea15b05cc81e50298b8616ec8144fe58bf63f9484350ab8c0641fa854c69b1249429e043807b004542963c98ffc9fe317ec2c785df1fe1428e1d588899112428649c8892a13f14a41f6853c910f250c4434f938f6e3e4c443509da03a248a46cc94311b2159a84dc7a50f52192a80cc5b7203142662cc854aa12b24a484a50978c06147c2cd861aa12b23bc30850939292231648c88c4a1231bcc28e84baa11f1f5c40c508d8f0217dc3fe508b837e180484550598c020f3482c508b8bc21844475894310b6)) (q (ReplayFast.packedGroup 6 0x239649889108c5b23f431648e391f218b2470c8ff0c5916e647385b891bf23942dc48dd91c216e246dc8e30b71159e46e85669167237c2b348b191b6159a238c8b108e1209e4598470800b209c002482390460012121c7930fa2070c86b420b8416090a8bfc18f03bf18040ef460f8bf6183a8bec3510e8205b41be8338a09316542fa9048a2f706540fb480d8bfe20322a3c5f70a8d3f663038fd88a37180c28d51458b4645127e7c6091f9d40fe10b903e9fc3181c7f04f8d806e3e327d8c2151f613e1e1098f869f9708547e54bd9842a2f6247dc21711f53df61ab8f7c88cb084c2324f4b842a3d2a463c605118d3c9610a8f248473084411c4237842208da204c3e50811103e1f2840e8e9314d43a44f15842a3c520b8c53702e108ce1088232846b084411a4231842208c2126c2130499093e109824e8537085414d46218c06188230fc6030c3d1876301861c8c37180c30d424b8426092a124c2130491091e10982468a9f14c42a745498a6215222a6c5310a9911f61f4847c88170f94205440d87ca103226fc60509bd188e301862288530f9c21442a3842a0a8a14ec21505390a7e10a829e89c3181427044dd8c0a1372271c60509c5139630284e4903f181c40f48178c0e205a40dc60710350cee10b833a867b085c19e4339842e0ce219ac21706690cde10b833683f718240fd41f58c1207d20fbc60903ed07e630481f89033181c40c481d8c0e207249bc59b126d45e63eb8fdaa0a71e948294fbf842a3efa7dcc2131f713d8e10a8f62897f0afc25f4f298b363ca2788c6091e2145de0c981ba888713dc22151758012042a0fec60903f945ce20f8582a2e307742da84caa2df10742858462a2db11cc25d516b8b42458635887c6a25f3224011502589ce1454284916114dd3fce1e890288a8f14c43be85469fb31ea47f94fcd8efa1dac8164f8f8fae38ea371c6e32135152e30b88630a9629242f786030b2e187c30d8201225d3116302841d0b05218e220854b073a29a41dc86170b2e14c443187bf1b2e3b640d6854d1a4e3da41a38df490c711042a5839d0772218c0d38d9690c7110453c854b073a29a41cb8a6b14ea17ec622886314653116220854b073a0ee41cb8c450c2e165c2988a490c12365c2c181ad036607fc7cb8fcd139e039453780bf0d622e4462a825d18e93c161e59080988b29b478281a7088229e42a5839d072e29ac1dc86170b2e3e3c51981bf20b229ec3038c449f1f06cc52481ff139e01b46014f058882152c1ce83b91b2d218e0df87cf077e218a644c6092049185e220854b19123c1430b4c838ebe320a782ca79212e17042d0905714de233c30185ed072e08041028a6b1466273c0df80bf1e0a216e42d8943217d3c16300911d1e0a29ec1dd8fd8926f180c2f885130c39233e30185a10a3e188a450c939126e21462f690308c2317b42fd88510c21185e53a844114f2152c30b8a728f733e3c45046178c2e161c2f685fb0c2223b449c88cf0a521ee42a04c898a961694644485191da24e442891698bda40f2804c75f22d132265398a490882152c6448a6d14f2402453950d3837e416245dc8f51175320e29485ed190541be46a893ca013162429485ed201208041028a33139e06fc82b8a6f07da02fc30b8f3ea0af180c83750098c0616247a886230be2139c292850d14de273c53883ed00da02fc801c4151e6610f480188b6991329d42fd8a6d0b12152c2208a790bda1844476893910a207040e8861782f2185a641c7e902f24022622cb7514920e5c7ca8a6b12ff08f471747b98ebe185e1ce8a688c1b42a43dc458581f603fc011454b8a9629dc22086170ada16142cf85990b4629d45398a6d14f21d5429485fb0c0e17b40e087cf0fd224dc49a8939128623b4470860d0b72139c277846720ae29c2479c94310b6422230bca77088229e44798a490a96434c2f78a730eaa17c453785bf0c0e311410082050c2e28cc4e780e5017e25fc88a8a7109da03cc0878c2692ff29bc539897f14da1a541f684f71912320c3318408a2d317b47fa4c4594de29cc52486230a4a147c4e780e514da01b405f83ed171a311461e80411ea6025a479c8f314e9459e2fd861091e729242208a7914ee4254539858f0bf617b430888eb11da23cc4a1893911ea216c4288937125a07047f590b703a2074c3a58a6902e60e3c8268a6b14de3cb405f86910d2a273c536915903fe28cc8b2c1bf211145867998a70a2b3148c04881bb0afe118a84ac7551fd53fe63ca87b69fd71f3c7f84fd1878a42022a5ca7714f61e4c2208a790bfe17b4524854b0b0a167c2cc85a314ea29cc53687550d2a42543d9454b888229e453b8a7b0f9617b48ac8a75076e458453985310bde45941008a331ff23f444a18173126a3fac2a551658c0618742928519139e29bc07280bf1871458e23985f10a0212d28afc7930f9617b43ab915ea1a7180c30f861b040208148698a32a2c31e4c3e585ed0b161d548afc7b7124a457649c89370fd1456e49287b2a2b3110453b858f14f229ec3e585ed219e420c534838f14d541a61089068a2af05cc82551558d2a1eea8a9c7db0fb2192a8a8c5050969453e2e185d5100122b649488aca29b0e5c1e9514b8c963fa43ce87c6a28f1bb48a3514991ee40f442cc89b10b1451e371864aa28b06540ff80910375) (q (ReplayFast.packedGroup 6 0x8045198205139e167c539914314da415c30d8a6f01ca143405f83ed14e2321c079840b1856001c8ba4a7590c629d42f789ff14f217b41008a33037e08144e7859f220e415c84b84e70a1a29bc5368a71017e22a623480f3082a132c45488c08a970e7c2a550258bde167c0d6904a94eb29d453c4a7b8cda102253bc93b10a129d643189ff0c2e29cc1008a33037e0e7c1cc8a7714d2162c8044a6b8fae17dc2cc904b1f9a205c2c086e303760a3c144873090c729d44ff85e110c60e7c53b858f14d61d2c92a4a6ba42648cc431839f14ee0e4c5359257030a409453a858f0bee3ecc2cc904324b227fc2f0916711d640749268a7aa04b29d4431839f14ee163c4ff85e122ce23bc473924f14ea27fc2f092132466218c1cf8a770b1e496c812916711da05cc2fb85992092410c53790c107d6139c29191db139d409653a89ff0bc2218c35a921324660e7c53b858f0bee496c2cc8549209643cc49983eb0e9629bc86089cf245602fc49288b72049499692392639e6e459a930c92d2082459a92fc73f0f0d497659f8582a4b706b492b52598de61bb4206525794ea27fc2f092330882484c2fb85992256412c53b874b0b1e49568b388ef11ce48aa929c0a501bd48ce53c886314ea177c9198a770b1e459c47788e7073229a43ab922aa4a315f4231524f8e9648aa926c7d707662002925c41d09b949260408197037548ae3db87952455491e0df81d0a48b410430946e38dda1b8a921c46911b949062b78581037548fe023840aa47b174c25d523b808e19b4207523981e6078291bc41520cd46762ed858709ea0fb48ce5235881e19a425d5233873e218a918c05f049d48be34a8f2c94f73fec53d522d81ea132a793c5031e4d3e064718f808d7b1af446e507380da1a54839522b872629aa431c86313fd48a6815860ea44f1f5c912c79f102d488e304857d0ae6207c0f585d6a32b1e648ca522183160772860c9ff236a430290fc6711f1548763ca8fdea437231447852198ac6132a90bc4eb20cd48561f58460a42729d453985db0b0e27fc30b839f14ee459c476869b21ee0e645345211877e070c8bf520f8d221eca906c5b503b9482e2c9861ea413166c28f8622a40f0fac3a59042a3b702fc8ed520587a207da901c6f30a2a12d42e88800a4030fac24851ff81e624828fed0d50a8147ee023840ca39b47344a451f98992424c40351f7814a038a8fac509238147ce456843ca3e31d2c29e51ef8ba212f28f6c5950eee0ffc82151eb8f560f4440f51e9917221528c6c1c32319479e40c881707761c0c0f184cd20772314430405d80ba40ea8f2d1530bad478e3e58806a3c315943db51df808200ec25c51dd8be6186a8edc5eb1fc622dc0e791d98b6a12428ebd0f70eb643528eac5b3100d474e7ad901d2033406488e51d18c96473e23c871109b922864508944a39b231426651cb8f961e4c403442f885e1eca8e4c0f1079e078c78e8808916314a4231845f08260fac458869b0a794016802853c9e7f02bc7b048c390be230c79f51c78fa247163c98808a3871c2c40651578e96455a8e0c41d09bd46fe87691530ff946f61f691aca37711dc25b50818f2642028dcc415099546de020840aa36b0c9404986b502ca058c22f8047014a039a8d9c59d0c3546c67ad88eb22cd46be3e587e4a35b176c3aa8f0723571a7429e51a98bc2459c0df88eb1eb607728d3c8ed22cd469684984c8a34722e446951a18bb61d6c8c2519f899e424c405519d8a7e1a6c8cdc8ed0c1d46660cd8022a32f1e4c8cac7cb1011464e1ea81faa32319b420650a9a15214f23c7c47309b91e263c786330f11463e2ce8622a31b1f441df8f1ea31711a426551898b6a132a8c3c0eb03b94616307869d0a81460e0cd8170a3031a2412748e18fae206a414c82911c145c63d58818a2b3198c206513d8d6a117a88ac0a901cd441e2f785930c35435e02686710471421e21d90838ac21eea83cc71720eb1f5c40b506d9f9a205a833c4690991418e025840c9feb17c430d4fed8cc610227dec41d08b53e7e2cb8f9e8c3f17bc30f4faf807a01042a4405b80b6160a7cfc5ef0c353e1688588b49ecb1a7c8364f498ece3fb279fc5fd22e13ce689e90789e43179c7fa4bc78c123d224a1c5291e7d24e62fd8f389267168c8ac49318386418a221c589088524a63cc9106924f163c8414921878e3c8248cc5092229245e3029074922317ec83349098bf6421a482c2151f0923fe10a8fbc91fb08547cf48f98cae3eba47ac259178d08261048f64913708044f341e18c02078230ac5fb0c290cc6107833087e70f841f943f587c20fd21fbc3e107ed0876104821c8443082411044cb8bfa132a2a0c5290a8114f6294853c8c2717ec30948098bfe20220f2c60103c9077630081dc83c718040f1480b8bfe202a403c5ff100d203e2ff880e89a317f426844cf8bfa133a264c5fd099113362fe84cc910b226c44248df91ea237a459c8f51165215e47a885690472484411489f9266227a423c933108d23a649989089173246445c4875923221d2420c919108121ce48c88728acf24a42b348e79252249a441c9291105236e49c88da916f24e445b48dd92862372448c943112121de4a188769133226448248a79132229a41ac8e91069212648b884891c724c44714471926211c2410c9311041) (ReplayFast.packedGroup 6 0x302e2fb877d1816410a9cccfe303994e5e0e08f20a3373f8c8cd4885a1ee05e446b8885069534de1a18d36a72b378462982b71c154e4e7b186cd1e2b3c542eb52b7a56e1eea9c8c6cd05394e3e12e8db8a237446c8b3538d84fe08c27eac5e11fa94e2e00c8188a7133c0499d80dea70f162c85e53858cd608ca9c1c04303114e06006800f213548c62f580c303a9075e3449230839b07342d581d6a6ff19fc3d7537d8b1e459a832d06522cd4dee14a8e60a6f317dc376877d0ff14dde26685a70c1d4dd640d881d0f5241529b9c6b5254d4dc62ee860e8b5b16b42b3536f820e0414011536d808e4da29b5c11d19594da605280e0a6cf02a407053658426084414853638092153a9b0c049009a15229afc24f0f521a2440f535d8e2e144439b535b87f24b62957c18f0f2a163c1e69065255e459a832d06511d549e693c9166a6733f3499c8734a6b31ffc99c87fca6af1bcc39c53558bbe183a9a9c861118a217c30080f3082a159c2d684caa6a31bec3ff534f8f0e19b42a45269879a49a4534534d8a461ad4231509d8f961edc84e8806a697454c92f5349800e03829a3c68b049d4d16788934303fa2f1c2e9842509bd4d0e2bf819d09be4d0623d8022a1e71654879533f87923afa99ec59508c54cee02180470a914696385841508d246944075335a6224cd299cc7d70dc641b299bc29f1ec63e4299ac58526674c440fd81f9033a3d1a998d09b10390226044807d00454afe02292be9cbf0a5472f532f814a0432996c633066d4cae0498162a65322644375327837e23cc78353258d6a1cda991c7d112814c862e884b4a63f02bc792531d9eb6459298dc5710afe118298cc51708bd49b6936917e8203109408084dea62f19043c552d981264b6298ac79323f94c4e6bf8cfb06823502954c18f111f3fec44792a8a62307140cd81f6a61f148c0b25183838a460a977c1c30f9e4bba986c3bf031e3c3c0e1888d1fce079229fc5870bc221747ad8fe30d3623ac0e7853f0912183a985c5f926131bfc3ff4349a1ee05e41958348a60f1a640399305906a240a981c1c50bad4c0605492ff8076038297ec4eb25f711a426652f985c64bde17592f581520a8a979c5e1124d475e2c591d6a5e31bd43ff52e99e1e4ba490851358bd644d28ccc19d23314bbe19583bf21463c3a50cc7950f262862976c75521a94aae2f892aaa1ab435429e4f0f831e3c3a975c47d0bad4ba67f3888ca5cf1d7c69652e58eae3faa787c3bf1e1d4b8e2ef905ea5c30a6c969483990d220e296fc8d1127640c296ec6d70fd54b6e1708bd905d54b6635a852308bd417e3ab905ea5a74b4c96d92d91c914b6e15382b318b54b661568c60a5a737549698dcaa5af0a9c15a8e5aa5ab0abc73f52d385523132968c63b0f154b3e02492cd8cde08e2965c04b1f154b262d49166a58f203480f860e88b3178c2a0444b88b2112c2c152c58d0219fc2c152838cc24a0a961ced91d4e0d0c6fa52b1a5623652960c7991283250430752bf8cd60b7c11c43dd8c12181c1ee51fd8bb647f295ec75b0bc647f295dc3ed0a7d4ae63db92b79fba183a95ac009053d29d61f68a74a5634ac46bf52b38a1a1882958c3431a814abe2d585a91e3d223e447894ca55b162c3aa85e523f924be442892ea557146431052a987823c3a82fd0d9216d32863cc905f128d222619583c10f3244344448374983f07042f681d2972b307c5ca812319414a9e20e850908c5498e2c79262a48f1784923528d8bc24a3448452a58efe1fea951c0bf07da321a950c6f31e4d1e3e38b878ea4af063c92b4941928223aa94fc857112d1a7634e90f6a53b40ac93950079fc6401a94dc5f90de612d28a4c5e722923c1a1a4c8d7110a0d2249cc4f9017e24e294cc7550f6d4a5e4759295a03a4332949c5a10d62116a948c5e7251f3c1c946c8ed1fc6491a945c51d02bd4a263c980f11241496e92d884ea50f011406f5285815e008a413c825104d4a0e32f87fa9fab06fc7ea9210a5031f2c64148f391e623aa93fc5bf0c3549f6054829ea4f73c1c93cd1d311d549de28184e0a4eb0fa42eb5039879e40e2939c5db0c1d49c638b84dca4df3d6c4758910a4db40ac783526b8f262482934cf1d1019499e3cc8f04a4b73d6c9085257879240e292ad055102d493e0e1924d8786078280cc88d20ba3f9c4a39018a467070c1e387d112f948ae0228238a41b1e4c3db51db8f2643328d1cf6d07e54636079920d099904b6079812ca23b03cc0ee4a79846a001c1254a739d1e14ec68e4a33a096410c3fc8185115319a4206486387da05e44a1461f902e206438183bb1466133a2a5c8630b3e22a430f854a94d306fc88e49ff837e077a30bc4290b05152e45488630b3e29cc89c8a7913fe185c53483b90ebe3b642a58788a2eb063c8c650c181e646e253ac5e31e66468c29e460d8c1a14f230bc9ff0732185a538c3ed187929be46e88b494db1f3c46e4a33919221940f049cf8ebe05e469248a990c6081410089cf146627fc0df90c1220e139c8ba8a6f0bd602fc53a8a6d0a1a22a45384a7590c608144e789ff22ea29bc05f85eb2182441c2738a750be6080451981bf0b3e141c53880f308d2476c0b981cf2433213c7ad910b242748640ee51db8bd615241f58491117a21640e95175a182218c28c9106a183218c53a85f313fe)))) (q (q (ReplayFast.packedGroup 6 0x52ae0038009021152a62cd8507201d529e19d838aa94b3d6c80e81e10b6e4712a51c6a30d564152a50c7950f262ab2a4fd49f0eae1d54548549f952e1d6c56b549d87ce14cc2c1549b8c0e14c42fb87d71e01526606880d7004545de2cc818122ed3e4e2c58f92a92f3a643938e9a9a573aa469583451dc5525631886390d6d524e0c98170a923065c033548f981e3b941318e02a21f15b488754698842019aa30c09128d25182a46c46308ba522e3318f8aa00b015c01d809692c7168c0dd8095074125864a290a10755255e29485e311b525564b08963004501e64ab8955004501de802843a800301dc00080788f6b1ed42a987bca9132034854d09325f53e4e85487bc94db070c5364f0f8f2a3e4c7875487832e020c0dd50d58b22178c1f6875b21a9470628591c0a90b1eac3d28338a907166c283861ca90317a41f692eca657148c995547f8b5e4712a3ec50f0c3a15b42b884df28f7174c0fa52bb8bc64aea9ffc21327fd4f6e15c93daa8f3178493c509d8f26427298ac58f262946f62c691bca40717e490151a18b1e46828c2c5db23094b5615392d4a35b161c8d6447187c611c2a36c60728d90ea633683a8a74717c49d153b181524ec29c6c03f271951de057829aa40b067c90249198c0e246247cc03311f150fe2c9943ea59f0dac96751b38be646ca2a3c5950a8d51d62c59470a52305e4948545f8756225c8508fe7128a517a9a0c4e309c210949a054738f521e9482a902d10353e662988f98899313bc20a84c8a8ab156c46e50d98f2643647eb449789f2125ca2a9272a8e340242db8c82a8df11a49e8546d8a660f9c2d2879f0b0551ae3ba87faa8d318f431a8bd50d6d519e4a2900b0fc951962c985ef2085514e28b9452a8c70f9432386350b32152482181870f0d376613f82349b8317543ff4bd58a46514a47acbbd1bb223d46e0825f17a951861f283e70b4611826f5cdeb1cb1517e0e18809878e2024a2ec56503bd516e28e929a9e17168c1f283e70d6a3c2aa2cc6070a660f9ca21c7ab288548e61e39238a8af140c94dc3e507d24a6aa2ac8b911e1514e1f283e70122168c22e54518a225132a27c3e507d217e437984bca89b0fa41f392709c431bd41d887fa9bb32ef45f68dd904aa3882949c3e507ce4a4aa25c5db117e49caa24c281285d511e2cb8548a88b169429983e70f46510e0cc8582a53b4a740ef4cf999f20d0c679544193260fb44cd48fd815223f207ec0fd08f6137a7dec5091f7950fe2f785488753151420743a7875216dc1d347ed8cfa1b2432547e78fce16a43f64fe18b3e3f82a1ec18f03b925f60df897ca877184c81581e0a38721944a691c295db50a45764411808e19a4208543994c6297c3aa8a64a86f001c004811294f31a0c134866514f12dc6571870b15992d5e5ab82af16e12bc6369864a95db2bb45785435a6521a5aa19c00d01cd4ea602293a8a86302a414d542f8cca50b60228234a857050c08754298d0609225a1c0311685509e341942587020922a11c2b917092d863328287168f00fc11a406f90da20d40374af580e620d44364aed95da2bd412f8b4695db09845764b43a8060882578cb4315e2098c5b054218c0e18244db83c712e9507e51f83ed14712c360798b0ca83b0efc523541b8e76059c1984aed84ca2bb2a0ccae50e162b3aa0bc6070c124fd2a0ac6890491504e02f8246a8231aec36d53ff8d064ffaa07c0590495503602c8246a8170164341824aa813171c2dd92f0a80f3c7440751758f3245d2a02c58d1565500e41c80c4a803180c3048206a7ff092c00b864aa7fb1f2c4be53fba04e27da9fcc5db24654fde07c81e09fef17b43e78ff6a7eb0f0c1e28a4684e709cc02c93f38d12092a9f8c05504154fbe21c8698a7db045408753eb8cee1a629f4c11501c14f8636693e0a7cf06fc2f081cea7cb23ac939c58724e54f8e80e880aa7c31a2438c53df8d123e1a973c0af00be044a1b9c17925cd0dc61b9856506e1031e01983f31eda031a9eec02b043d0b1636382c51f614f6e32c93d727b33d9c36d53d78062087a9eac4511eed146e2cf82050a354f4e385880aa7a3105427784caa79f1d0419c5369807604d49b453cd8b2e17dc3b99042a7971c5421184dca3cb17e48f253c988ae198c020840e825b13b409645418a823cec86553c78cbe199c3e353c58b1a13bc30740ad82d202b401153c385fa0c3c70f53558b1a4d529e0c58d0c294efe28883230e654ef602f935ea77715442b1860f2056077a9dcc9491296231482084c90aa2183a9dbc599010e06140dd53b598c2375415c8e7ea5ef4bdc14e53b38082198c22b840ca7630b2402280e6a75f17dc2fc8f8a978319a433687fa977b2f04130825b04ca2ef25e0cbc104c6095c5e6538fa75e3a0a5e0d38f17814ebe6fa82b318f53eb60548fad01c14eb633783610f154eae00580e09b071c5c29387389ab72ed46ad82551a8d2fd66f48bcf97ea098c12b8bce97eb389c12a8bf49aab34fc6aa82571b054e869d08df49bd737ac1568c72a7374eac9cd8c5b055e31329cdc2b127354eae63b8def055a396a9c0c66b270208d29d4c66b04694bd636692f4a30b161c8c253a7874639829d2c84311ed4a762c3929c826702fc09953a38a02186a9d0cc7b055a39829cfc66f04654e7610d88858eb622129cdc2b91b95) (q (ReplayFast.packedGroup 6 0x353a976ca6722be292a3dec7bd0f761d5c976558f9576457c54552218b320e4c0cc85310c0e1eac2c184130b32163cac988ef115a239c476900b1fc617b48b48173166e06ec91080692b1e1a5485b8a4aab1f1ef4aee843ea44342dc545488b831e0f244459088966f23b47f188eb1eb617b40df80912bbe06ec0759220965757ac0df860107320e3c5958ac114c22a9c3e7921110ba217c59b88e70a4648bc55a4b2b837e163cac988eb1eb642242c7959311de22b447388ed20163f8c4758f5b0bda06fc3008aa114a2572c19187cf2b1e307c59b87eb0aae156459584e70a4612343dd8265087a5732af5ca230b1e564c47688ef2016239c2ef858f2bd242dc50455e987320e3c0c389f7142a3cb491786911266286a1f8c3f11051579e3819236a17317b485c55398afa15bc35a9538a1731b5cade90b90fd557968448aaaabc7148c23155e189d603e497d55df8a46411c0ae55dd87d61d2c2a6558f91da3f8c0df86010f9e563c60f520188d24802ad5ca21237a286a976c79315314ab6075815d02b61cac19195ab0a9544462d185df0b1e4ab497692b902e60fac2739110abb314a43ab85df0b1e1804aec55d3811e574aaedd5750a9557663ca818f1ff24ae49768923085a2362aebd0b70d2a52b2aeac4f51565574e1928164aba341049e255cf8a2e0fe425b4fb780c23edaae6d211153d572ea64854aab93015c01152998b164a62ae3c58b0bca1d547fc90bb206148be2c8922eab8b14740b255c38b161d547fc4943817e0fb44a155c1a592471291ad235096d56fe34887b4ab7b17ac06181d29ebb3d740f0545f8386517aaddc51d0971212e0b3884aab7318d40114b378bda3f8c80581d30fd612142458b3711b556de3c195b58806153aad9c76f0e9114162398505097556c63298220ab1f23ac476900b2b1d56be2cf9084ab5b17c428c861c9f270fac7c955ab8dae030c621484b9096220291cc1c3247156a60878cacab4f02f40e955a581260592a9bc3ed2a6e48daad1d33b01c1013e2008faf26764d840274f579eae1c5c28685bf0b821374ad0c57d102d48de2749236ab3f163cac955058bca5412acec6950f694c661fc80912631566e1fc845e893312642eb559981b60592946c173251956561418f88a3e747cc477525f8f1217442e0925f08065652acbc5d10b8241241fc925f2b2b199c25a55938bbe459a95cc58f2571564647387b4a3c315548f0558f8bd2237424287ea9f7715247dd904aab1b42e40e9555d87d65572ac5c5230e7156266be8bbb04be353aac3d30f00ba526290cc0f308d248640e9521588264852464c8591191120624087ea9e43162c3ad81bf1e41560e275918aaa6f54dcac1558587da560aab2c4692ac9560e2c585e30a7956066358bef022e332aabfc09526e555f63d6917281c70b24071557b8cd21022abcc7d72aef0f4c40c557586464c3aab9c3d71d5b3ab469783411c0555c63bf876d0c9555be28691068c1b162c306556d81f2187aab5c59b0a0e186aab4c6d108f9559e2768f32a9eb1d54a7a556589da132aaa9d5530929430627b846921813ed62c98fb4aac7166c20e850708b93e761f38f9caac35234023845caabf13dc248555d82e650faa9dd1532a75556e03494a8a40f239c45687bd240e10ea7aecf5d025d3d5e38b850d25663d5c30d5559a05a205aaabc7ab102d555646d885caaa70fac3a59464aaa31ad4399554f8a1e3d7aaa6c2431531552e2348956a99317a4a6455498eaa1fa2aa3c3cf232d55163be904aaa871584466910b09a155069748aa68a17142c7a7553f8fae4bc2a9ec29305c154ee3ff87fd0ed61beaa9cc09308c554de46288d2aa6b11a488588dd0aae419aa99c3c715bd54c638b94daaa5f18dca96c6490f0d54ae31886f105460b92a94c11302b5549e02294deaa4b1a2c12655238c02070c3e78482a61f0244987552196962c8c1a08b6ca43f013490f551f8d2a01b460b551d8e3a205aa8dc6952a2d54665e08408aa2f1e4c3e883c7227d54561af9019809208da1bad019079a0dd2a89c0eb1e9d0ebe106820f075d54460528108aa1f05ac19d550d8c5e1ebaa85c2470492018c34555098b263ed48c8943eaa0f02cc1515159889e4562a82c58b2165540e3358236aa031b1c151536b97764dac6be54ff8e7e1f82a7ec6310c821e1aa7dc0f3099553d63e594f4a85b19bc169942ca9f319b40238f8aa9ef1eac40e54f5a8ce465a2b5c56b0bad53ce3a087e494db180453654f188d213ac38593b9101953be38580f525f553b62108462a9d716549b954e989d64dc2a73c69b21655396335823881c702a407148839106538203fc07f02c5220e10d893b11060d2aa71c10900ae4a9aa70c6d70fcd537e3378236a9bb120c4a254db8a221382a6cc7d70ffd535e17187db25ed5356302841d1f31534e336845aa9a3163c2ee875b2355533e38c8736a99b107c34754cb878a2502a64c7cf25b9531e11582eaa98b1b9c3254d839b061cc2a61c3c7238d53060788319025d46be3aa86d7235d52fe38b87d7102e1b8c3ff4483a0161a6c2f4858b0eaa14f42418956a35713d41f691ab0c1d1f9633787868907120c3f254bd80b2093aa5dc4f5128152e627c9370a62f18c498b54b78d22118aa5ac295075952ce1e39322a96316dc0f054af9f5e06eaa56d0bb0f69) (ReplayFast.packedGroup 6 0x1240c4421d8cb208721d4c04b075122363c9888d20ba22cc4a3947eab57147499c90eea903248ca40892cab3319c4207559183320f5aac7c5492322412a898c8eb11de3d6c473913103bd49863c9913f0f7616a4930513f8f2644fa282c5f901b61bfc2825539809208c2a96c86b04414dce5dd8d4f04aa357a02ec05d0a464b6435a832502ca104439c404f8b460614027405d8a4614c430385a3012242cca9c93732ba60174a4d8112a9cf42d48255481a03a4104ae04fdf8f263f7a995c21704260e2a993c15b02ca03ac27384caa5df0b5c1d952dfa05624228c3c5232af254e41d050ab8be642aa888c74b1f6942ce192932aa0fb2f047c550458702206281ac5172b313e4e877835d20352cde3eb90ee91630e64532442d885a22c4ad78adc91071e54441922e916310b459b8aab11622b5c9938a26966f56bc21688b115ae2b745138f0711da1a6c87b838f152d22c683e88b094ef05cc05b93e6916310b456e8a270bc2163c8b388eb1eb606fcaf2842d144e17842c7916711de239c4768fe311d63d6c0df859903320e4c532878f15721a543dd856520691e3e2f081bf012242d40dd442f816e576a216c42d085e146c59b858b0eaa14a428e88b1222229dc7c98aa70f2a1e3c4918ff88f1f063c300901d11b241c420984150f1e2b7a7c9c42f166e10b453b851b0b160e3ca388a9294ef14740df87550bca411478348b1885e1474216851b166e162c3aa85e50c0202442d18a7721662a9c0c7879511621a443d98f93124a05cca7350b38a7257347834a778b4602442168b370b161d542f28199037605cc53b90b2a22310bc28d8b370eaa3fac55a442d885e146c5118b372222286c2168a092bb228548c38695072627da216c7550bca18041c78a15031e1e54216869524430e644fb442d8b1614a43d9860d124624b446c9041085a183a8c3c58b0eaa17948ae885d124a23b43d993c5143e11cc2b291870f2654c451451878386461a8aec7cf0bca4572888c42f0a36288c59b858b0eaa179404885a3222228540cc81bb02e64b7c85951118eaa4442822d1ad11da0fac7f1900b208e12e436a87e6966f10bc28d9045144206fc56985df0b1e564c4768fe3208e23bc47388eb1eb6147459b8ab324422a940c7922f03ba297c075808f02b94886822842f0a362b4c510858f2b262cdc55988ef11ce0e3ca4f959d22bf0e4c52f4b3791da3f8c2d18b2b166d4116217851b0f62180428e922129024bbc2f6952d0b224114ac78a93154e1d5c8af818f0f2a3fe456f8923124a402c3f485af11b2104c20a878f8f1e2b2aac7d045085e146c91087b10a3a5204977952d0b2217b40df959311da0e847f1808f064a411c0b25045885e146c91087b10a3a5204977952d0b2217d42cc8399030e412cac78a61154e41143ca8882ab1f1d2c2c881bf2b2623ac4778f5b2b221a548448a50aa5b06fc54f8ab50b1e23ccac952ef885e488428d8a23142a54b49778a08aa5b28543ca858f073257a444189f6a90343cc0c281872a594886217851d0f62166428d838f03320e4c9db95ab0bda54b4ac785912902488454995d714c14886217851b0b320e3c1c995ab0f6214740cc93b72a5a563c2c894810bda564c47688ef2016239c91087b50d2a3f5c5335221871e4884ad554818e961d5c8268a9302e65202acbc6f706460baaa96d0492632565c330952cab1f56ac1c7842f0a362ad42c792212b1d56ae0cc93b707260e3c217851d0f62146c5118959141227dc2ef87572b2e575c50d55978b3217d429890f307f20244acb818108ba15e47ce8f0108ee573aac3c3cf03c15206ac988ed1fc6491a7c9d10f1f261172956c39914bd445e3ca8f2d1107248c44390e2885f56bc21747bd882a13a421e442f8f7a10bc569858b0eaa14a451185ed158218044418aa7031e1e5488b85230122168c45886910f66183449183eb11b2104c22e51178f2a2b4c2c58ac129022ad2441c58b0eaa288c2f681bf03324ab455a80910b460e4c0dd838f14c205cc54988832166152c46b957510b2445a956c58b0eaa288c2f683ed0a7a29de4688a76885f163c3de8601255a561c50e8aa1157e063c3ca85290eaa46b4ac988eb11de573446c88e7085e2abaac3c58f2b0e564cad595cd91da1a6c7f188eb1eb606fc2ef858f0122168caef8b3701d605cc0ee90b3031e2a92ad5c58f2b2623bc47385df2b561d548d595cb9ff22a7aad5c58f2b2623ac7ad81bf21122a92ac3ca212b5628543aa809122231e5488852ad8f7a1ec41c78789293e36d28e0d177004546d60f2846708d203ac8e08acaa1c7063c1e490e2a08b48bc7968ab50d2224ca333c6690cce410a595c173248d1ef659595eb0bda06fc29887b10f7a4ab44cf899d154e2a4c2cc818f20b21d5c56f86070742023c1929177208a3fe42c88ab50a464cac8da95392b0d41160df8923124a3d6c7f1904503b94ab62c7959311d623b44778f5b1fc6239cae5808f2b9a17b40df875703a647847fc80b703ba4ab455055cd837e422454455cb8f620e82976ca8b149648bc54450b98eae3fe23decb2b2bd606fc3de8ac103320e4c9db8a6115261d5c2f683b51b2a1f3c85b94df217224ec6a0854b11ce0c8c3da82611ae91ef659595eb0b1e564c47788e7072648843de869125da1a54ac7852301222eec22f82631f06))) (q (ReplayFast.packedGroup 6 0x15dc0cb907688630aec3dd842d086242ac553818f177a223c56f4bbd857610b485587bb154e01742c8842b086216642fb87d714661d2c7874a77a1562b02535c4230b051eee3dd842d00ba16441c982bb21562984a8d8ade8f7710b42cc805d08560aec7f087ab28b226743eb85990bee2ef202ec42d21560172218cfb321562a4a15dc2bb14d610c43dd8aa1243a2afa3ddc43114d60aec305805d09ea1774a688aa50b1e183c4758f5b22ca2882218ca6b0576182c02e842b2106163c3008a8d15222a2427a85dd0a520fb40c787950c1e23ac47788d911ce10549768a8f011e1eec21883250a22304491f816494d70aec305805d210629ac53b8abf143a1a7634e8f0694ef182c841805d057629ac2c7842d09ea1774a68860f11de239c53b8ad90f2645548af4a778b1e53441b7960694d7163c5468a9109ea17741f6860f11de0e4c47388ad14961a5484342bb8c160174215858f085a17dc15d8a6b1326263c5508795143a17848b3906d064a5814a3c8ac694d70aec2ee8a6b2bf2163c5149279142929ae216860b00ba0aec2c785dd09ea183c477911b0fae17dc836808f11ce23b47f188eb221616642158325146636ac3a585111ff22a8c4c38985082a11a45358a77264d446e3eb88e70b3217dc215858f142a3fe43a58a32a0db23bc47388ed1fc616642c7906d0e96412c0b9924727ee2852836d59d1ff2294215dc42d0c1601742c7839320da0aec5638a5b143a1e4c34a91138bc2446a15dc5dd0b1e182c02e842d0bee0e4c83682bb0f2613d4a5942bb8b1e177427a860f11de239c53386950f76158415d506d8bee16640cc85310b1e181c3d594590b06104c83682bb131e28740df85e122ce44c41dd95e88577163c27a85dd0c1e0aec477506d8fae16642fb842b0d2a25e45ded06d14650aee2cc920680bb420c02e93e715822b7c5498a230f264af49f3805d15be420c54982bb25522a9a15dd3e7156a01748418a9315822ef42aa80910b4606640dd81730726298451181bf15be1e4c15d911f01d654ccafd8f1d03c90aee0df83170646152c061821b079e48c442788551eb6407443a81e5101a0c2415d4bbda7ce2ad404885a3033206ec0b9842d0a8e420c2fb804f072608dc53091771446017456f8ac1133a267c2919543261e447c889949900be2ef4a8b5543837e1e4c191854b079e48c44278853203a239c40687bb0e161a449538acaa7cf01749f39542aa2728845148a090eb64c529f3c58f27ce57d4a898ac6abeb4f9cafc95f4a7cf168c2c7819927ce2874aedc5e122ce23b47f1878ea7cf177404885a3033206ec0b9858f2bea459c4768fe327ce02dc06195daabeb02442d195f5145153c62ee94f0abeb1e4c2ee858f296657d4a8b5543a30e2aea975d4791435461e8138a1a80bb01748c38ab4a57b2b4c932c58b02f24af28c3c1d9085a420c93287b1230d49962d18091033206ec0b987ab1446420c5498ac1085a1f5c0ec92eb102e57ac5698703159603e42c592bd21ee11a4aa1405da1061ec402e808f074201740488aaf0b1e10b43d587d72c0101762c7908300ba2abc93283931542422c50e52658b46163c3d8911902e6287422cc5e124c9017684185dd0b1e10b40ec8459064a0e4c02e898b13122a2c54f87952c0a2acc95e8179143558163eb85f70b3228cc3a5933909ce4ae2b00c8172bd61c0cb0444598f6211641b783a088b310b42c787b12c02581c1d0842d0b1e1f5c3d881990f56205caf587032c12168c88c817308b217742c7960488b3168c2c78a8f0eb6116446b88590f1e287ab04c5dd2c0a2ac2b03c5dd0fae2a943d588172bd61c0c564960581f213ac97d9603a436183ab00c42d0f6207641d092eba2ee16642fb85310fae181c3d59459102e2064af5870f06f257fc00d81c925d557fe3eb93791f9a57f6829902cabf72b7ca9991c6aa272a84a3c8a1ca36b0e3c5525083a36a420c89494b7910657da894c38f154d420e8da8591296e06fc2f0916711d63d6c84494b70bc246d42c8916711de22b4473842b085a3ecc1c78aa109ea0e645288695210644a2a5bd1b50b220e649658a1d09ea4dc447788e727ef48bc4fb52cb871e28528dac42d1f664b2c9fb9513071e46d2446c929110e22344918413296e3cb28dac1bf0c0257e4560953315a62b7c55387d11ff6063c4a2894b12ae3f9c8da55f98b1e17848b388eb1eb648448138aacaa274fdc9658ab5204e2aea9fbd51327ed438e87195f787322982871c79521c555e60c9817f0375544e048838f085a3ecc0ec85232af2168c2be9241030652329fbcab5085a4b2c0df8fb315663c1c4758f5b2bd62ac41e193f6a59710b4af9858b259628a43c98a1d1446286c04885a30a460e3c50a818f2a26248c47587bb26e257d634884eb254e287aa89c3cf0f263d6c80e880d238a1c0c38585b7143e544c0f252cb885a07647d995f50ade15f450d80910a46118c22e92410d524b2aafac38f2af157ce7d98a20abe31f5c80d51418fae2cdc8a08816abdf02dc99355ed81f22b2aaf5c7d71e7157a63eb937928e5577e3a5920cabbb412c2a785951eed51cea39881890fb21f447b55d9a1420eb2ad5c7d7064a56aaaebc7032aad573e3348f8aa2532a7c8948aa4ab9b13ac56855c1855e3592ad7cd4f04a6357aa3fc5992492152420280229167) (q (ReplayFast.packedGroup 6 0x41ce2c89072946717dc519535389e24d4a8d2c4e923494d0e0cd9342a3fb162c8fe48638b12218a801c4e9200554ae2ef8910aa371cdc2518730aa2711d436950338bbe40ccac954b191d6157e1e7855e9013070c80e8f5b0fa2202278fc18f1e3d157e7ad94b10abd520607984f3290218542d585a70aa2078481d94faa96303c4a5854b789e64c9aa59c4fb278152062798613264e23aaa2ec6f70a2a12eaa2cc41f08b540e67ad901d101620342db945c8abf40747ad83cf0abe40e2626c2b718994fde4758612a7cf4b34ada8238a73b1f2c3f54c27984e048c6634f1f8f323c7a9ccc59720994916922894aa6ef0f3c9e95365802e00741f3810909bd4c9e8858f5b01e646260f181e10ac64622986c64f10514bae7ad843ea57b163ca4052a98d0a1eba93cc6a924f1038e02280e2a537045c607528f8bba46c421f4131863604c293cc6a10c9549de23b80b4a4eb1bdc25d84b908ea541c17482e706423e0a932c53324e9493638b9082a44327542798ab0a4271f5c40b87170e26181c29885991f9a160c00a8428a3e7374470582b118a5463627d84ef13b143f637990fca30f1bcc28a84b4a2bf14d43c5513193c23ecc4ed511b88e61382889c6ff100143263e785df2b263cd679a87eaa167176c29e509181e62a8a845c4730a0612ea843c6b508b5420e2399276a0ef1814864506da2163d6c2db85b32425101620285489fc303cc7c9d18d0ac6133a21fc1c3087d3c6e23984ff24950c4e0f0831310f221826add2e9102e1eac4e9488f8b56183a446c46901e6484a444c8611eb6231447593768f1f11cc2819270887f03c4926442d88e624621fec51124e102b60a7814d0e710176216805d0a3617e4056888d07fa01a4047888915261e3c0d7851b14c21a54511843f15a6220e3ad8882887f146c53086950bf2166482685490e960fac21f8415159611cc5de478f811e146c5308695133a267c03480db01a6052c09a8a230a96429c10d888515a616640c0904d0a921d2c1f5849d087e104c20a878e9113222444783fd111a02b4215842d00ba023c04385f90a3a1bcc5de84b90ba211dc7c1840f0cda20041d983232a55223e1fe808f111a1ec41d083fd035e10b402e80ad07fa023c2cc80690bf241342a4874b111e22245dec5f92121223e1f5859108e6223c21f869513ee29742f0893389de47cc9e2443f8b221ed47aa843e911f11d423985c507ca14c42098415132a2ef2444c3fd011e02b42c880b7111e24ca441d0f70d3624943da43fd80ba146c44683fd152602b42c8888315a61d6c4448ff92b3a1eec553488980ba146c569888d1526249434d90f71445220e02e851b111a0ff4549899d133e10b45118d5b154e063c44195ab11122b7a441c05d0a360ff455380ad110629826adc05d0a360ff44ce899f0b3210b4379851d111a02b42fc8199072606ec53081731ab606649db91770a62057425d84b90b8a11dc23a802300c22ef26adca230b2202dc06d8f0f15be1e4c8aa9399124923ce479860e87fb02b42c8805d0a3a0ff4ae980b7111e0ff402e851d064a058c075888d072628549868a0887fb22343d883a1085a0174379851d015a16442fc8d5b037e17848b388eb11de3d6c88588e707fa057425d80eb08ce11cc0ee93d10aca455452e43fd9ab61784056859107f9356e216805d0a3a4a6c379888d015a10ac2fc81d91266057425c84bb1f06172c2e2847308ee11d40898007002a018402f8bbd081e198c4fb86951ab52ef60cc85990806160c3d38f1a926710b402e888d015a164406d8f0f13ee546c514488f837e178445f9166911b017428d888d071e2a9ca5b80ac911b0e3c216805d14ee57e4216805d14ee28a405685910732546c4fb478f89be2b2a1fed16711da3f8c0df9046857757644a240ad80ba10b43d8851d2536223c3c780910b460aec1d0832525b242cc35a934d2ba64d941fe83fb093a24cc2b98579083e108405691e485771e3c2d18091111e10b402e851d0576146c3008bbd14ee57e456f8aa715a60f340c7858b111a57da5dec78f0b460244216805d111e147430095f3142a162c0c783c914ee28a4446922094ef1f5c7c9478f8f1e223e15d805d0a3610b40cc888f0122168c1c9838f037605cc53b8bbd0a963c3c7f0906d14c24e74569506d8b46163caed4fe1aa26288a787c3b32be12ef606d957494ef168c0cc8091037605cc1c7805d0a362a4c54885db251e2822447c2bb1566017428d8ab5071e2a2c34e8a1a8f1f017428d8ab5153e163c8458a1a857710b47d9805d0f620aec3c7935b07411e3e3d8842d00ba0aec3c7851b156a2aec54f858f25d51e3e28e929b086256ac9ad898888633ecc1d042bb80ba10b42fc851d0de606649db81d9057610c428d878f0d224c648c38ab48f1f017421685f90a3a1bcc0cc93b70b32146c447809120920fe48bb874b08ba12d43da8477124a3e747f1899d0f1e2562447c05d085a17e428e86f303324edc0ec82bb08621e4c28d8ab50b1e444c50d44318b3226cc55d809107f245dc22e84b508ee3e7215dc51d25361f5c3d58817166e57ac7e680150036262408993190e46447a02ec42d057629dc21690ab00ba0aec21890831526288c5538ad30f2a499202ec2bb00ba10c421690ab21062a4c5118ad30eb643dc34d89252b3a1eee1c98a608aef) (ReplayFast.packedGroup 6 0x31e21b80c6a887181ca21405b832e016a6e4c2b11b9154f6a4f8ae115aa1d7c54a52d7833206541e94577832615da96ad6112722205a6f7c14d027207d26e5cdcb25ae4b547244dcb9baa37bc1558dcaaa0b1d54428906f2a0952d60e381f4a8d70a0483452a58dda4a92a15c711249506a603d80910352185a893c5e7224d502e2d2879f032a182410090b10b7a17042e18583244a3dfc0fa52e384020a2a8fcc1f1285547360db81a70b053ea601593f11f52087a896c2d127193e567ca950aa103196415c93d69fa31c2c07a91cd100d2e5e2f98b969b53442c80e90670ac2201a6d1c1c1183e0eb405b953c9b17163c3c98fd09adf1a5427792b69acf1f441e08961865625847fd4d57838252d25bccb792a1638d26a6c7cf2969352e3e78f189a8b1bd4a354cf38b1e4202655c85d10c2327646d88c50aae13425cbcb97236530c61d8953e977301941254b978fae1e7ca8e902f0ff12cf67f787dd24492cee3ca92e296733b546fa8b29855e3982578d09b20e924ce38591f89197410448446ef8dde192a451c58d082a24ca33fcfaf2b1d18ae06a80dd004513f62759371225a23aa262c79f10390fde3418f86866314cc29a85cb0b9a2bc2188c487086a0fca14bc44f08110a2e2cf8622841f14ec7cd88a30ec10286681828b0cfe35f46ab8d5f0d06599c05082490d061c8c7dc836f07020fdc125805100b22e5c01484c5041e327c6b383111add083e1a08167041e5974433887f06620a5c3158820898b32746a183051a750fde6c586830e463ee4396824b00b22eec341824b00220e1433086b7085636ac59480290cae121c1f98f6b11960fdc64e8d4b023e131427e43f7914a21b41a0888104110286b338d8b1f721a0c0b3820f24ba0fdc59c8d4d19562cecb348fc1006a19646d183e10e5a36a4243940b1772014c21a83f3113a2294410886d013202841048d7111030a9414d43f7a4ba599c6c58fb90d06059c32a82490496509c1b78385000e004402c873b110221fc45288672cd60fdc01a8209054a0a7ca4a842b1f362ca659f8b3d1f8236921fbcb29164e2eac7e0802919e635141fb88f908fe30c416180e6acd749746b9965d193a0c146a156698ae20e14b314d8b8f8a1a0c124824b070a01946c5525d86820d146a64d8b967a49721d1cd8b07463592b33c7291b613e561c28f949aaf1994b3496671aad59a616883590465599e53c82d11b2d599637b84b8acc73e5c12680630b0519fe145867f1abe0e1c1245661868e0822b2fcf6704410a2e14582791aa5597615782089be7163455b4de38022002404b4d1f9a8235d41298d569a13347c6848df3068a378a68fd65d1a3e0d0c692565d868e0d047524d319afa32b408c8c46807300d401c8d30acb7059c0be473b8e760cc2b2cd36d26d21172b2bc19f2c0a17540fe56558e2e426c92a56538cc61adab28c2052161593e2d18f9d0046020c22e564d809612dab13c1030a22589ab25c057265d51f60e281f4911b442c7ad81bf111946ee287947c9f47065c0ff80ff03e9145e04885a30bea0fe48798517009e11740c08f9d01a646ea1bac79906e9200e1578fa28ec7059c29d873b02fa200c3b1564986f20cd2b23c25504be3892b22cd0306823622b21cdf51a4e0d047535641980610dc763563f88f21392b1ec01300320432b1dc00700260624a435639866a40fc0b681baaaeb035caba5637837e49b2b1ac795111558ce34892b78b1e4adab18d50b29212bb6576950aa353163c8d4543b837e50ea189c1bf079e0c4a9d2d3a5025d56e610895b9046d58be7448e3504b609641298ee5181e380cb16c03f2c57199411b54af8b320614a5756298e820cdab13c195191207d40b181c5214d50f60e1943cac4b17a405f919b183d430e2fb937921861fe280cc36b20314fbe326867927dd588e05782a2ac4343dc0bc88d710b207329dac009021931369da8c4ca77b13dc60a535f840648220ced35f277a06740fe50db8b32436a750c32b1d41587e2c78614ac3b442c80e9600a22317b47f1900b22d24444818561b909e24d48b48851222305cc888534f8b3217d49a7904c862b08f418a56198e2e489ab0bc4dd09c2109408454478f1a511c3c3561586c2537a9dad615276a0acc63b561585720ad46304c4d9bde31349da4cf39a9a33cc29d8d44ac271a2c30b56118d9e0a72a35c3b128d5583e2ee84f90c2544b62fe85dd2485133623484ed01ea133489690f4ac1b17dc3eb87f8ac1714c429a878cac130f54afc560789f248a492b44c78aae131c46d56058f56207ab00c4cf099a15848ea547d820651f410185bf0b86137cafdc57f03e952de406909309a115960f181e10ac615942da85b709a2424c407488f89e652dc44488eb111d57e60ca820103f557ce1c095f2abef009c326848d2beb10dc1f954e585965392af9c26b048d576e19a8337002618ec12755d98a4a463a7fec5531ff93ec63638fb0a5c7163c971502ba42240acacf55b58bc2459aad5c39713091ab68178b368d4b1ab43529054911f078c0f08555111d3f868858f5b1fc122264308889118a15442674f9381e63d6c8859327077620743818f92aa8713cca40d32711d65202a3ec20328f942ce2c390b2a577162495d5005826a4012a43c5a3290d541e3689506a1d343b487445418bce15029c4c5312711))))) (q (q (q (ReplayFast.packedGroup 6 0x4f32aecc6b30e612a062cb8a80ab3302dc5de532da65a08da83bc5f920ed25863e88960aaab17747fd894b208213ac30954bb83ea174c827546b8bba52eaa2fc949118a48daa0dc7730ff94fc62cf9138a6a74d4c90853e78fa2517a9b1c5f32ca14d6678e9688a607174c25a52eba43e0a42950d2eb109d358e6b1960ea4cb061c2a651fda5d623aa8dfc75b0f2a47f28d2c2fd207104b6276812ca30b1d2c86d511d832a0f540fb510d8be2140431050a38f322032801c7cb1f371e641e591a48b634d4c2b385b122393e360df968321953df61e894f69e93070caaa943c9b5b143cb464da1a6c24b326c2c91d2c2501de2c483ed09d2105403b4d7b82f246126b8c1bf248e3f4c0ef4d698a6e4c0a6b2c7a30b05358e79b91349ac317e49504cff86ce4e7a1a4c75b069133de2ee960691e717840df88f299c700b46714c418e1e1b4a61ec1dd11d630de2aa860e986b160c7bf81fc98673d243e34bb787da400a5d6c607282a542c2e69224953b0e04a0a4a9b8096102a542c2052bb12a069e687730bee2f048df4a7da1460dc2527c249282a1ea483a4a4d9fce484248fc2492826091c31e80072665229e00e802103924992452c5092495227688681c1112e215c893487f89164f6a438c5eb243120c62fb87d726b10f8628f910686cb1d9c816435386a613bc5424353950213ac53e43398e161332188c34d066d0836b0b810e80e3014c0168657086a0c4408f807084170a546b288311ad2195c19c83e11a761b541528359041a082c141827d050a2eb46bd8d6b06a630dc1b28bb6841735c41ac8657085608c47c48233000e002c024803f186a18bc319866519ee2eb42468d6b0a7620dc44e887110fe082c6b888a504ba3544126836f06f6506c6b148a5949a41245274365920233dc0228364906f00dc7cd483187c234ec02682a50ce2247c11c433987c234ec452827d06710fd62fa90da86cb227c1fa4339914a0f8469d86d5054a0ce46b5946b285e20da19cc3e11a760a9419c804904620d946b2433990622eb41f08d3b054a3da46b484370daa33dc61996b7186a1234afb889d10e2229c0058359273e08cc6b886330a762a6c105c3451ac60ce41b7837b1aa2015433c825d04152a6e54e8a9b0bea4d8a619c0450462247e1ac8d64914b0f8469d86d5054a35ec61b80451aca229c15283e11a761b546bd8c37008a3594b588d710caa20c45d68c33123e0d9433286711ad635a445283f5805a10dc1fa8ce30a7211fc0c480191f8d30ce15283e11a761b546bd8c37008a35944188bad19ee0d4c6b48f772b3212bc1ac93e686a70a941f08d3b0daa35ec61b80451aca5ac46b8865506a622964528903176f094413582851aa235ac33c84370d310d4e01482a507c234ec36a8d7b186e01146b296b11ae219547cd8f8d086e1b5c6b5866504720cfc1a987631ac520c61f08d3b0daa0a9401f88311af6358461b8d65176e09b46a882f5193e04d49294bb7854a00fc453c359046120c61f08d3b054a00fc36a938d04fe20c441bc3592d6d20c60a48de301bd0f861578d72841b0a949cf92cf0cde4b349158251004a013401f8c331af62edca358269106e35b467f8da12d7636b46ae820d013a0f8433c805500ea20c4438882127e2059c1b78f7d1b0920de1588d691ad6354421b95f700aa229c41b8074986709441528c37188630f45c6946b04d2195c6208c33086e19e402a8075106e226434c56b7ad6e30e2ae0d5c11b212ede5db82b11759376601f8dd8ad7b15f43e349e5891204944f243a3874635fab5dcdad086e3682b5cc59920855ade6c882b11ac95ad66238d7d055235cab59c2a501c95ac61b392cc9af735ec15b82b11ac135ee6b682a91af530de61b8c43055630d2b57c20500b95ab6100920aad57061c7da48bf8bc2070405e88bf0c25141e2cd850724fe492a8c4c8c110ba4622b4ed69d25754d8e0269362ad5348142ea91eaad4f46642c155ef882a11a4af78f32ad4b105427884cea33f1c2c8cf56a38e164f463e8880aa207169488151018f3e44022d3c58f09de169c9e8910b118a23ac4a4860f0b5247122d3c58f0f2616cc2d38940ad431e4c8ea52dd8bda4b728ead3c50e1623ac885901d23aa132294bd29726f95a7e1e28d56ad3b23348859236aaa7215442c88b9127e1fac3f385b32aa504b605f888d107e04b2b4dc01101c1203e385880ead3317ac05f9566ad2f070446e5695838244d2b49c5f70bad40963b99024ad231c2c6d9568f840a4042499c469082a24cab46c20505155a2e21583ed09ee30fc91f8d9e94eb16443aa8a74ad1303c4ac350b5a16a44aab43c7d1219a0f144a290a11aad5a169d28612a43306fc05f84ed24315a0e446884ead0302fcb3fc43f1fa6307ab3ec8e7253157d6365847ca033198c3e34efb8b42118a778c4a526d90c4e078831299d319bc80c4ce38ca257d25d0cce919c610dc5d04e6398363bec21b8ef097bb398c21b8bdcacf71a543c992b6acf317d41fc84b4967b2cf439756779dae39841818e2eaceb17943aa90a4a04b409490545ad90c2231442f8601082a03e42d684d0862b0c6c18a5673a5a60b842a55671a8da26da78acf630d8e3c52b37c0a701c159b600a801b021959ae29a833aacd33fe45504f559eaa43c2b33c19503e9597661b8117175d01c6453883700e1) (ReplayFast.packedGroup 6 0x48d60df81e0a4670f343cc940714d148b6b0e93f6a453486c93945db8b1a48dc88585da9b53177423493b91b52201c47585530c1d485e38e8c8f02323a528adc0f92b0d3f861e79038987b149488348898bc206fc27980f311123f8461e504782e61d2c82350bb89de48a24a0c7d107822502843c5a32885411e2f691691e17216449f90309c6f382c64a82ad1cd92c0e2cf91dc95d7398474182ab1da929be28e80db2cc9265e2fa9462899713a42348415245910c629983e70b32510a1f8c5990bee1522085c4e908d2105491b8b03099503b6218810b134e265c537899f01da0fc44db497b8a2a1bdcb3c43f192a613ccb0f88eb203a0fc2076c43112a603b44bd89970216269c537899f0b1e13cc919860f11de22b4878898b11ce23b41f2853307ce168ca2189871e5a3fe4348845b0a2a264c4ad874b116e3f8c1f281c121965a640b9853b15d538463aa929921762142537c43112a629bc08589a7132e003c323801d0c6a08042cf95ad2272256c4c980e1135e5b1427680bf13361e149f287550a3e3232537c43112a603b44bd810b134e265c4ba80f314de267c708926b136d38462cf89a70a660f9ca219047130e26bcb628795287a266cb3e885e94df14cc1f384f30b1e520453783c7077e23bc4db8987115a510c87885a3131510c6218852d133d10c60858997086238dc9198e109c6f269c27784eb1316264ca2d89af1fd642543a59049133538464d389b70a5f1e4c3e8858f299510c608580ed132e269c1f2843112ea51844c584ef0a5e26bc2ef935511da402c85b8feb212a49144c1452f882a163ca2d87d7132653a44758f5b2216484490b95d7130d10c62189461131510c64bd89a709de10c44d785df26aa23b4477900b11ce42dc9178983071e261a218c6350c7a10ac35b897b134e1a541f2801728b63e3c4c3824d047a38dc218944081db042c4d3899701da254c296852f133d2c0e18782fd06123842297c3e525b2262c277858f0a5e29be919860e8a5f0f9496c898b07260c9431e801711d623b4885900b0a5e26bc1278a6e8a5f177c2974a6f882a516c4c9921728de0c3c17e8e24929f23ac7ad870581f2493a297d0b70732260a296c5252d190fc63e887930e16201a1f7d43f259e51921efc3d12cad03be3f4900b22b503b608589971e16269c4db87930fa2256c076899f09e6163c2f094ca81db256c0e087d1210e262c20a895b022a253c2fe83e507be003c00e92351326038423484ed017e17ac537943f02e6432c427910b2a6a237426587090e0a14b42978b0301da03bc1f783f094df264c2f584690bfa266ca20852914de5a62843c3e507ce421a785c1150216265c1f283e71e16267c823923527ca421e2cd851f210d4f964ad8993017e13b44d789a7131629d4b62899aa46b0f9400783e9003a17c482b8f290a32164c91a84b50dee037a823c6070fae17cc88288a69e17042c4d3899709e6163c9198f0b13164f944d7895b0382183c47588ed22163f8c07a946f1326411ca2753e5934e4d54476900b216e260c4ad83e510a24254922c74b24ca266a919c5e112b504c607a8130a357161c8d54aeb8a9a266a2edc8eb29d1155e2c684ef11e5042e4cb85570216176c4a98aeb12ea0654b38899f09e6259c586d2451ff52bae4cf84f3077e5202085c5db0b4a155c4cb801d002e254c4c39445293a25d40858207161926fe91489fe92cf2bac4b385ed0bce26fa575c5df2d99176e2ab89972da2267c1f28aeb135e4f344cd85db27ca3d6c80e9421246625d2a10c5a5293a06544c38ffb2ce14f964cf84ef27ca266a960c5d50ff148ce9089233130e0664b384aeb933e2bac4c994531316163427792c112ea177c9149420a583177c3e785a5258150869088397130d2bae4cf85df08d2256cb698aeb03fe53a44ba88eb1eb629b4908855b130e27fca109444ada7267c2c696d197aa262a575c4eb0bbe1f3c2d28aeb12ea4b06a4e8195130e59c41e092c095d711a42ef94e911d63d6c536921115d651144c34557932e155c542895295fb260c44989b68aaf003c00e855712ea0654100895b2ce207043e8929315fa264a2abc603288a261c2fe83e503b2070c079943d10ca155c4d793cd0be6256c453899b0f9214a42f385b908d24a4c4c945578c0651144c380f3287a2184462885d03861f3c949899308d213b42f48556ad9f1e7cabb4afd822a17f423f84690bd644d405f80e1109e2bf446e56cd8bc2176cb6554fb832a51b22abc5fd11b6155ca7d52938b3a415a4e1c523252526fe1f289c3279a26fab65c3e5001e008400e801712aa4f344b6515da5321d548ae8924ad931dec93256c78b321522b62c5ef28c54a5e3c99296a4cb1664932562d8f264a527f2c1c10bc23f92ae0c2872c593506ae08d40a93b1e8c304819f29395b0e2c49008ad8317342e38582ad7f16ec2de92c4ad7735f412d8d5e9ecf1aec32c86d91ece4f729d2d3a50c1d37062e18dc099ff0b4467f54c58bee410a41bc6f12989193e3278437106d5ade2ce87c6ad630a0cb0a568382323362413c18721e5105e20a8417104d585e4279134971b04645c65613ac2a1f1a9a4c0a526924cbaa86c73d2a1a1e129dac189000e4ed289dc41507da11a43de913b0995581e45c84909143465c3aa88a0abef1f448e2901fa03e4df2540ca8107ca)) (q (ReplayFast.packedGroup 6 0x1d2cb6c92b09e171a9446487d70bda07042e087dd1f7605cc78581d09d4b0cdc85e953d0f123a948c48feb152647f61958aa6a3132a541958aa8a17b0cdc0e085ed1f7605cc0e88fe311da404c81b8aa7219e2aa2809ca952b3e2a4a751d53d2da920463eb83b5119220443524b0fa8aa213a408cf570bda17042cf90af2ca2415c4088a8d151e274490c8a34902317042cf861b09ce415c8589651215e3d5c84b81c10fba1f5c5878a392d86204451f4b0f838217b43e48601202a3a8cb4089d908d2043c1e180f9161e236c8c44ea38fba1f5c2e08aaf15425b0cb4e8abe9aff165c6bf4e51883e47326bfce9f0eee1f1a17fc2ff1abd34968fe959e9193282435288c9144a1d5c3eb83b50fba1704692950f1f765b52692c7d70d4a0ed44648d25141228943ab85992da9349650487d71a4a0cac50a81990f560ed42e6860707263e541c583bb2cf934961da8ea6919323243ee8d7e919328243eb83b5072e2322526c1ad1a11232681b8a14912b0cac80946a58fae289cb6e87d7076a232435287dd0fbe1f247be833715560cac7518a4d07763c64728889520ba0dc2526d6dd0fae1a9446487dd032a17542e081f7098a3492464c6a52dba42f452687d70f9213141cb83bb11922aaa526c7d7149a5b7456e85c121621f7469250bd8fae2912526c7d7149a291274fc6630cc2410a6bdcf5b186b23acada4a4d8fae1f24b6e8a4d15561f742e0929115ae0e5c570928d1f7529361df88c9949a41ea408c1ad1f751a96b6f881110261c0cb6e87dd0fae17542e685c10c0e2b740e085e11d3e29140ca917b03fa07fc07589e10d4a2b842c790bd15ae16647dd8c350b0605cc567841303a213cc46484ce8d4b1f5c4d789ab10221f743ef85cd0b82181c2d285830d0e3dfc26d864b0d4a47b456787c715ae13cc3a58d7a9d3f5b743eb96df15ba0ed440987dd1d3e0e5c3eb87dd03821704570858f217a2b5c7dd81ad1b2d5b7e40996dd0fba1f5c2e083b5215e42c45228e9f072e34960d68fbb15ae05e46924e9f866e2aac19583bf1d3d30d62ea85cd29aa30d2692c789076a54f469256dd8fae2a5ab6dd1fd12215ac600580969223178448843dd8b3e415a0f7c5cd0c0e3afcb5881ef03e20f72b6cc3931f05212e0b3802f10961cea1eec3dd2daf3b5c66c830f1c5d0f7634583dcadab1e2476c56d3a24a2142b38d6711c555b4685381baad9b1a1c21456c589a610a27ddc5991f755ade0ca820103ed455e2f687c90b823f8c80581d122ae1fa2a23cf830cde511ab12c7c3258a34241089624ad63204c75f569d836e06b41cb8fba9aff0e5c19b4cfb9afe33ec1a28d949867165c3cf85d50b82181c3438c329ca30c3c1818ccd2c463942526ca4d112d59f63ef8ebf0702204c7178ed72cee0c3c15180af19b159c61318dbcacd714dcb35565f8cb2597c36d566583e2051410342978cc60a5ab2bc26b15394e461529390ac4b199432555db8a6215cc2b495cf2af6010423155d784da503aae4c2852c5522ce29885371165556e02095cea3f30e04a064e7f8a6a14c433087c30f15373e01d85330a6e0294ae4456b8ad215aa62ec5f50975314673f8c6105623922624cc4905660adc1548dce9893312462882a718b9312615582b5189140667bb8ce92085135e0f88f2303e20f4c0f8814323f24064103859f09aa135c0cc96c12995427e2c4909e8257556c0955019aa6a07c40a191f90c0a081c80c859f0c3616fc2e09597102e136c8e655ad88663b32acbc57d102a1372ac2c5bf09b93baeac28c871dd6122c77749e5886a2792ac2d5851de6122464a5585890e12346475569815e0422608c4f7182154d60f883d8a9970f4caab83d8a9672ae41f68ad6a93b2c0c1035481a5ca2b1280cc5cd0aea16f40a181f1040e167c40b84d70c353c8e79183d29f431e9c7d043898712576a53dc40914f640622aec7552b09131e2ae84c6a8ff13e4b1252618b1e49828a0d457228134de1638d3680ef178c03b542b8fbe310296ac7ab25a91ab6a2b86ac90071964401488f81e6223a8d5c5dd23553bc63cf96b686230de4188413b82763bc223cc4792855509e13c9426a56717cc959536587d24d92a37c03f2d6151261699448a7530b7c9d440b3816655a2a26d44d01d95146a2880eca8af515c07652078b22481a874c0ed21d1518e2fa947ea35f17a48d744978bba125a519c599146545562c8915486eb063c1ba546181b6565a8c3c5f9230d4d969b280eca69b024c9a652f18be64bc2a2dc1b3052124767e9913487bb0f741278063123926fe2f089bea8a706fcad3544f832a4edc99a5441831e35c2929c03b24a550f601d80a90296037aa1dc2852c29382e77c8e0b04c6306299ec047082212c499e88a8a843196410f4839a84220e484054218062122c08d80c89c1f0d540b788fa9b4f0d041a28e0e880b17d42024a7394e63a7269bc3591b4d083e32d820e9a1f34dc6874da7846608c431892b49b3f369c2468d9ea80f19649ee53f7a92a1cc29f2c5a3011a06ea0e3c1c705354ee66478ef3057238129aac2f705ea33ba967ca45147e1d5452152738bc250ea935d0412965073e42791268177179c05d8177039d49162b79074a13b1d5484e436ba0860dac2a44c2f8a7630ba4abc70b2395072e91b88c1116e17ac23485fd07da5a744ab81cb0921) (q (ReplayFast.packedGroup 6 0xb84524495f89ea4f02478cc031bea098c76942b198f63b541588e6083f33fa43fd4101833e07d2043c1f90206551428881ff032a51ec0fa81fb0ba64e9c04393430a22174c9d3808702021c5c1ea83932b720e5c47881af042e2576b21898091e3085c2e993a70b8614440ae8163221e0c8c38f8fc71b8223c47e192c31301021e04393b702ba4e0c88741f9820607fc288954512be07e49a1895d02c600ec0b04089aa8a0c94044816292d350547cb891692cb144439a495fabd60ed20fcc1ff020614440fc815d25de058a0fcc1030a2207e40b0895d86460eca0fcc10312ba15fc0cf93a70ba60f540fc495d816e51ec3818103237607d40fd85c3037a174c1d983d50776413c06d8397137225a44b2896f12be25743c9858f0fa251aa4dcc98113664ac44dd89b913821e4c86a867f13794ac63e892b127c6213aa3dc1030a22138448b85d32bf54d0e0818023268651ec08054a7a94e4e0ab38c795256d2bc6afe8af08cff16640d7867e902b20543d7c73d0f5d06a60dc81a89ce70d1c73956259b6a0d1c6815307a82650340ad4e5d80aa19e4983456b88fa15aa660ccd905e2397417e8cc0aa8b0fa4aa25621ad7636ba154ce8305523982ad7d5af1c9e332c1808e24ab5f33641788e60ab1b0f9c1f484dd01d9552e142942ea13f427c26e52b58ada5af284fcf3f1ec6137a77ad2b504692a1e2f1909e95071cd433e873894ff39ac77a83031c790d4e1a98a87150613d453f554587ce4e9c0765433803650caa6dc5fd2a9526fe27a89be9cb7057c63bd31f0e690aa61548c7a98b717449e5915298a3314462d8e5b055231da72dce5b18b70adc1558c5aa94f006400580e690b7216c0f054558c5e18c438c54478a625a4a9dac63b0f5a529a9d5d5af1af94e9e28884dea747003400f8188a72f004c00381889e7b05e42f38f3d21ed35b61058d6c9893040ca6d48bb989222ea6e4c1c11b914cc614d947724c702c40fa4dc98f2636863e88295078a0aec8664c598b3217dc86b8da12989153e2fb854e8567178493142a7854e0acc62f4c4ba662378245dc8bb18960ae46e44c4b98960abc62c538ba58a1ada99fd5bd1e6e53a2998ce4f055a31aa993ce9b057231aa989c809109d498e93181d2a61300249c54c5398a637841548dd0a48b59ac92252b18bc2074a946c69f1fd14a2e337922a8b7716ec2e387f8a48b383c2eb5229817a588290cc317025204746134c95862e4e5415a82b3192947b61b0939e9fbb3f74b0f51d9a48a44e28cfc74b21cd4626345940ea2df00649d551618baa170c98451138bf2444a8a8c79f03de2062817c0f5233d3e0632a8f809e1b242c36d491d923a29a2426c6db105a2132726c1ef2d9d376e206854c98cf168c8b74c5d8dee29bc06d851d28c20b9c7ba950718b930deb1e93b491e311cc8a847cda05e424235ec7cd0d7a1faa0eec83f10823d6c4788c3703b922ee6248ddb1c9a0ab463347b9817e215c45d91d922690fce32b83f30f721b7a41cc2b910711abe3578f0ca25f0ef41e18a3693fb11044fe50bd8bee5512848c5a10f3e4582821c741062140dea3290631f69404e286918ea0133cec95d43f38cae00cc1f94fbb815e04327c9d28b02ca07c40894f198e461c942314f0b8ca6098c10f47658eca1d226cfc5f90975352609c932e8a7f05e429f4c438416310c6b682ad1a9135fe2cb8582987f367c61f4cfb84de4f7a3c1c783209530ce0e085ed2b1a214253ecebf274e3a9a464c7dd0fbe40b499848119d06336417a8e2e8d4b0ef411e8a7c8d031bdc06d84ba89b706bc47a44d3a95a2142262c2f31b6507be26281ef102216943cf87d7076a232435281c10fba1f7c2e685c10c0e136cad58397066e2a9c4c38fbb154a35fc32586812d820e7c8e681a319f6134c98946818f3e1a0420f87c7153e1d2c2c6903289b73c2c0f744d399d2511a262c1ef10221f5c1da88c90d4a136c352881103de3c642d285c10c36139c7a890af0f3e1f5c1da88c903821f743ef85cd0c0e0eec1cb84c5066e0ef4ad58a37130e47340d681a72c4a134c6198aa3154a3e4c0e744db89b63c662e09651215e272c80a839713a5136e0e087dd09b6217480488971122215c49a9169226a40dc78c836f066e3a9a78cc5c1215e169478c50098b4a170430d84e7215e07043e4907b2b56404c42783970f3e17342e08607130e28dc0ef93270316155455185832012108c5528d7f20a940de1a28850a0271f2483d85c1215e16940e091351e330e5c51b8aa1246a4e8c84844db838217b43e48fe32142402cb698f1883df204446481c10b8207bc8579651072e28d44e88a89242221747f1913525262a320f7c8110fae0ed46cb901309b60f4c1dd85a50f3e07ba5e8d67117a1136e40887d7076a2a4c6cb8981130616943cf85d50b9a170430384c50e0640dc0ff819503fa27442c180eb09b6104c3438f7f151e41548f684f3152248a426750378fae0ed48098a89267e28d2809c39710213eee2c390089e171f741b783370fae0ed481b4d85833236141c54ea59f4644ba408c7c90fae1a9446488111e161f742e08fbb0b32543c7524f0baa7a3c2c54a8feb15253c2e78593970b0e162c56d4f0b95a6433c56a4ea58b821f243eb87dd0d4a23241da88111d4a07042f68fbb02e607447f188ed20263c2c3a590432d3a) (ReplayFast.packedGroup 6 0x59e2b85d1832da13dce28e8f7286a316640c390db2da20d448c14a6b8c0a1eb4535559988ce56640e9570989e61c2c916521b8e16486ab83d33b26c20b92b27c47721e60fe428a81812c9d46e623491b8986b3d6c2c68c34ae0b1634ac956d1832a07fc64496d0adf31bc4b7c5703871e5b7a784c19503fe3c22aacc293074d440688093998f3e1ddc3bd87672ab1376e1ce85a5066e58a4b1c903f0c6602449cc8ddaaab31e7c0f79558aa9f0814aa757019b36350c1a18d80adff1dcc2cb879f244e583438d87c6adfb5bf44ed43658f3e4b4c848877706c95bf66b18760adf703b4288958c8eef165c3bb86a70f8d1a0628e8680a37313a48dc56e78d625b9a202c1850809413e19a90528aab491c6b88fe30aaa413ab7cc22d05c93c46b1e8f10ad3b1c2cb4e56f78e964132acdc7172449539e07a90faa5fb1454acd521b89d6486c97e40fd8b8606f4a73408781fa021ab7ad04d06be5182a2fc70b28be4f4a624c7031891486e90d8612ade70604a4956f186023982b77c4df01d9411e87990472091566e358959aa2771624274913aaddb54641f68ec694af023c192934d25b21ad452b52438bfa490ab75d47d010d3a1627a8e84add3142423c93cb2ae11c263848806aaff168cabf56e78122148c77d53058f421e7441b5009817e4022312c5bd0b9612f2000c625260a0002804d0090399209603492a690471ac42d08fbc8acf208c41281910836159a934c79924d14a060cf81f69773160c3458bb89ffb179c3af8ffd250129a63cc85ff14d2063c08856e582f24522b71c6a92135462e20a84e92216462ab70c6b52b155b7e0f78e3aa5434a8489a50e18e2e4382b6ec3b12615250e2c48942adb308046cb505189f202fca2547df90361f7cb114e49998a414472456d3873a07bc3cf83972aed5af601d8de301c1498e792931f24c54d9e9b38deead770e5c07685a50f3e181c35887c31fde440429a861706695a7607a83148c2f004c0c98616a5d70b8ca9382e694af11949754a5587a62322529ca5714a6176c52a569b86521a92806d00d2b2530de61b896ead27415491255f98b9e07d28f3c5c303e9439e37f90e68c3f11a407c861f0ac6479a902d0af0b865ada854c70b09da42a28cfc6f3233d42a685491ca8a4308042cf83d120524814b5495f90a42173c7bf9442ac1f03d4b525367838a4e0a487c0ff00cd00f601e890f012d48e69b382e2a077430481d9238a6274c4c60f54b1a962583ab3ec4ed19b557ee86a89da991f31ac6158121191d574637886a90e7156f6003969aaaa32024b0b4c9d8bfe11a438593d3128a32744a4547b81ca31eaa39c1c12b7951ae38b947aa52b44d494a884ea6a7063c3ca9352a79303cc20a84f10c3d4a362818d611782316a86ac1bf206b5a2478e95469f270f1c7a9d4c3101245d44a2884f126a428442548c9919251ca787c0912069114e3d586070fae2cdc83c8f0f08a62062791cb750b052ba686a920492370f1481647619ea61d8448d8f8f072e4a3248dcad9078a17841cb8f228b5f147419180db03fe05940d78ae8883316bc3ea88290322106446c4761957e1d840e08aa51f262b5c2a583bd1a9a51ac44b8ad92082246c426c90915a91d8655f8761054a3e4c55281c10bc22b5c3e7891b15aa2cec4848feb11d623b43a988911fc6402c8b481d30fd600bc1de83ad07561afc426965a95d31bdc28e832314de07fc8a293c8923716941cf839d175a297c1da897e8ec32afc7c98aa515d2554415281c10bc22b5c56c88931ff62514850900b1a960eb47eb87eb065e1afc32a86db1216246c49387609f272a940e08f930a962664a358ad92be2071c1d94f93954a17847c98ad50b1e249c4848ad911de2cdc47394c78e963fe27c9c9990d5a351456c889315213d4e55f95d11f263d4c1cb8f0f251b0e3c5488ad725ca2b52787cb372be20d747874f539f260e5c7a9838f25194f269e494c6a51b182c1da8789251a081ca9e8d94a51b1bdc28e832301b64a3462e82e7011e44dc98f815e9ea757447c987ab0332181c59b87d720f241d440c870308a63d4c4ed4f93aba22a947c995fb14ee28fc56b902b15a93e4e3cf9577073a07ba7a9ca3f11122b22229c6f70a3a0c8c06d8a6f1b3e4f8c39c85cb08ee3e4c2298f52abf728fc54892e915a9574651f95a7a04e2b629e4c16502c24f2498f8732aaa30f0456c54c79eea0b92a35c7991b414f8e28e86f714de4f069e487389adb0a546b653a78382569a8a0c3c3205b23ac47688911fc6402c4254ae98fa21f3c5744f2395b257dc56a41c7abe20ec459b876d0efe1f5c30394570de617e48a09473205a15d484d8f2308ea544c0e385d6a71f040c9265343877a355a98ec5a90c254bbe44390f8a5a707bc912526fa4de5a22377c6e50ddd4ac606e94c6977b14745de528d94de3e0ca305215a71e3efc9bd4fc79f8e242289bc5152aa143562ea8e3aa09f23b4ada4bbd8de62ef439c90ef08ea4a3280cc0d3226d3fce25282ea9f8f4c744754961878e070c4b04f9787a23b3e1c891509b473a3c21b8bee98eb1f3c6d14c678122319a428c2011fe642ba425c1c11a9617b44289169183e449442549c1aba2252a4ddd565242a3cca4dcc9bb137126f67678ded057231d24ddcf7706d526e69b0901929be57724b7c59f040206540dd42e1a5a6)))) (q (q (ReplayFast.packedGroup 6 0x31ea3f4d025054a0ee43f49017054a08144e580bd252651ea3f4c5ef04023d421d5c3ab039d1eee54683ed15150eae3dd83ab27e208041028a351486272c9148a3e8f770eac15283b92a7a1e243dd8d948fcf02f406189d68f77080451a8a43148a51d451f43aba4160a941008205139602f41d591b728f6146615283b28757290c51a97171489090e0e7824315be06fc1d587e70a3240948d9968f15b2139c4f185e703a6215442094c08a331f9c1d58a99037e2b942f6851915b205e43af81d510b224fca7087ba8a332b942f785191ea11f9e05e80c313c6146c5634519840a278c05e8b950a321eee9498ac68a331b5ca2643ab95c6496c0df8a992d5e278c9c38ad90bde02f42cf89b71366180c1528ae5077217b43ab8b9510b224fc3f487e729c21f2436a8ac72712101428c908b18e659e456884f11575090e54c8adf148e08041219011127a4812121ca47220a235457141cf87561eec5498adf0486247456981bf039d247648e912b02e62b7cace81bf1e3e474c42790fe84871eec1d58adb15be1e4c2a5891d152640a4a99892127ce090c2f58ac10a0a57b2814c7bb15be27749448ada923b2a4c56e891d15b62b7c869959c923b5cdc56f43ab8f760eac48e4f1f879a3c7a1d5d057072e40a48ff83ab224b2a54b5789d0875746dc1d5936313bd0eae0df96af13ae530c3e883c70bd6251485083ab0487530c4a388e7128a3f8c0df8243224a47828ffd1b71606553443891ff0f262b0aaa6c1bf2aa22af2950c5312e31415e8149057254245d454452a1837e40944498aa5039f20240e75057a0ae2a2454a818f2a99415e2cf902920ae224cb9c5057a0ae2c0c4499740a05340a41cb925b95c606fcb5789e3236e4a845635029953206fc5569029204a2b6492d9126a0532ab454c92e915c524763dd891d152e2a6481490d32be70e5c544502995322a5c0df8a952d5e40d44e8491d923a0e5c48e90292be6167c57096af13c206fc9c38ad7220e415c2868ac510e22b3aaf9d61b2a7a57cab9ec87115995cee56a96af13b540a61cb859f15ca2b8cb5789e328ea2b6488390570a1a2b1c4388ad092c31a54269491dae7a2474b9e89612051586e404961a92c30f1cb9d896115515cf65729015155924760df973f252616740df973d24121ac40d992a72e8224748698ac4ae832a844388aa2ae7f5cfc82c8a8513c15cfe54289d2ae7b06fcb9e8aab123a2b12b9ec1bf21a62a8454f88712d862a8cab78aa4ae732aa4b5789d2ae6f0f3cb9d56e191262a9aa2fc74b1865447e07a95649ffb0f14a2f47bb8f763ff4b70911f2b3b0e5c553511f95be224c54947bb9ffa5b842a58a9314822b6c0e087bb270e2b4a3ddc7bb15253d567aa959c8f772b7c4498aa70fa2070456d8793078a43344a289471fc6239c2fb85990a621e4c0ca8609133e2674b9b94af0f762ad42a3957d2e1a2b042f591d11596522464e89dd01d60c8c88f51d18a124744a6a47bb8f261eeab9bc793133e26740ff89dd226a2b04202970d156a1eee8aa87baa9131c2c27680f529115b86b709105072e5ce2b70d105146a291c5218793219a25144a4869b118a43dc51f9143187a55bcb9b51d78f26475a814ca9711262aaa7fed73d1ffa2b745498adf078a5cec1cb8ada9ffb3ff451a8a9715320f141008397152a4294905953c9ffb3ff45228a47078a5cec1cb8a429ffb080449e83971ffa2b843e883c5238a251434d90f724162b5a7fec397127a40a410083c51ffa482c56a502984025cec1dd9029215d24f646a839715c5235657282012dc224f446a90f724162b62b9ed20515262a9c4498adeae771d5c8525205a40a5ce651b8a47112628d2902c3d524095cde4e58a392c1e28f2852c5ed21495cd605f8a5aae67094c6fa573184460c84148572f861e386a4b4d41312d15cb673a83411bc1578e04895e28b5b16442d6572b81da040caa251c1a76e4702b94cfe3274d4e2607285f527115c9e8a281811f395c961a691829c5338a41768e548fab1f5414c83acadc317b485b565d847e5972b45c48d1da9571619180db2b8959760c88376a6b34d648e255718bce17ac55f4b038a1a2c0a8dbc51916052a6e8db8a9b12dd451eab891470ff158be5d38d29024a30b287ac0f521e957ce3c483b51db11bbe37784b4a27b147c89e544f82e601a44b751e7a3ce42ba900d201287d3e360ff944e9b5313ac6d4420f89da3e3201bc037041d3ea612a8fa88cb700dc32d5341ab1a4d027b9c0d31ee553ce19296e0902b1a1440a54118c9a504241cc09b10714fbe12e93ee911b13b44464f0b80563c2a3b2c79d0ec9494e09a925286af0d5ca7955ef80be57ca202c599080911e62848478aaa71c4c387871701da192a7f4d2270e1e1c4cb0c80ed1fd1514e27495ee882f0f8c20b544d8bd2554a5bdc5392d152de65bd8b78a42f1c7c90b4b3dab1a2cf22bbc57b0aed1d8e128962e8cb7196c3b15339a89a4ce20e5c4e90395247e109891e94eb13a453a4b958bda514a5c6cb952cba04745c6572386ba436ab90c5ef0b260bac171971f8152568ab8ec7ad23a15c6e7ce8462ae333c04ad14369a1e60da482457178eae30ca8e8c57d0f4e4742b8ac11917455c4e86b83eeae230d6c1ae8fb4a223444442e570f8f021feab07c70b2c1d2c3627d8b0cae1b1bcc28a9679ac9e) (q (ReplayFast.packedGroup 6 0x291c4388b0315a1248651483dd158e248456c91072416080452388710a1a2b42490cae50eaa28a41ee8ac7017e2ca451447b998f224843dc4f91817e213c45a81cd2aba5a62490cfb30b3e44e43c981150c16073c44d8921160640a23dccc790f723e427ebcabf151a3c8451d4f918b3e44e42f98793022a0f7430581cf143a2884504889b0eb624844049029119a55ac5438a1a8f7331e41ee83b10a96167c8ee84e7220a3f5cab88f912286585cab88d910f72252c8e3838f28393e467c88ffd2ea93f5e1c78f9298f30f7463c910724164a5430581cf143a289c504889b0bd21d5c7eb89352216147c50d90c10a1a287a94ad71118f121ae435965a98f30f74bad975d253202fc94a8c7907ba46cc100896f26d2311a94ccac525322afabaeca2714424a663e89298aeb7182c0e78a271e162882bacd243116a5a6294ac793252a289a461cc0b206d0446300818f0f2a044490845b1882a1644300818f0f2a16c44614ef186ba3bc2babd197232a2aa2baacac7238e2b0aba5c5e52e955d4e5638ffb15415d3e3e883acae5305fca49529583824a5294cd5491276239c1c794a12531497655490d315c53ff6b9489449f27279c8ba8a149b0f406425c4d7994c601745184d77871e274a69fcf932a9134f63e88ffc987749746c383471a7d2ebe5d78d7904c634f25d9cd771876048c5d942bb8fa20aeaa0ed74f283a2ab2ba8c3c713955d3e1e383c1146d5d361ff91d087731f2c1dc4bb78bc62eda1dcc3b92a915d2e2f48abe971704840938b8a9847049461156178abe06fcb0b496f86b625baaa4c5e52a915d16ba284e2ae93277c55b84f715855d1e50f89c709da2872ba2c4e10ada16fc30e50d9947a1c2c5234f0b8bca1d542c590d895eb10e457a8f0aa45310ac35b5045a4523362760c7ab20892ff65fe8ec0a9c30e14a704ef58d8e0b2c3358ef4ae775cec27a84eb15615d0e3dd8a90a78f15b42be93c6ae8313b427c8aca9d9314d43ee8ec91031592e09a964a9d93181c409973682db05b419a4ec19d922fec21b8ec0ae7f00fc11b547d833651f2b77c3e707d25bbaacbc00b0669326664c8be518c2049473d525589ba565c2119254ae772ad42748acaad1f1b8c83a4e49857231ea3f2c73d0fc9330616494309873330472440cb81965a3c5f246e1878a2b7a36ecc3917610fc6b0a804d19d20fc214fc2a5053d189e36e86270dc15ce605482c9250d26fe2c689beae6f175c0588f24ae330fb44ea5717902e544c84d568fad1e39ea9f7c7d726154ca6a03932927dd01be015806f280d30e661c811719455c4e01f94de9c5719d471556e18eda554a06fc2a501bd53de4f0806d15714c0e2e1930280e701540394d8d976230e40928d8c9057170441551ef8b8247ba91ec5c32479504680d85d11b3d4f5e0ca81fc9f4b09546014ec3893a3e92066c0cd282137b602f8d4897fb2ff4761843917f12ff6219843517f91a5e33c86530d2e4ca49eb4bd19bda2f42a1ad125244937b66f6825704ba2f0a715c65304c650d47854ded9bda2ff412a8e2a9aff14c46bf481da75a181ca7b881d0ade542ab57d0050a12592a3f6c7d925061fb2b53c593137159060079640818f026c08b80c6ad1f047c6625641803a515c070506f869e1d22059c0b320dd326664c9640ad1727dc18d89c6acf34024513429d854a0a7275ec6092d4d334e8cc81fc999b1a1438c4c998252048c6394b9b8cfa199435b40cf996233341a08c988197334c5fd81211735000e0658003019d0aae1558ebca75b15d42e6881680e7009c03951b3840246ca1f8c3f1275959065c881271829586e32c93d9280d1036215840c99a704a408e8cd2abdb0afc3668ef491fb1b3447e559d85923f2a0a0c05702814a4e9498ed6aaa3017c7dd554d8982507aa99c6c30e6d53861c38582a98719ac16a8dd8a34700cc09384892346033aa60c3850d1505060a08096818f193424680c6a95b19a48fd54a784ae3b4aa3dc74526fd51d604d811701895136553823d14c1507e2158526a7e32b0456983ed15694f9e19080e4a5270bdc717525b94520f0450a5229861e3b5a902c0f5143d47fe1de8a14a3cf590476951d38be653628e1cec72d1631ea8d9c19523cd44963679622a1ff43fc07880f913b143fe4e580f51479437e4f589e907da27ba837c0e90545415e1e28a28a053271c0798a1ea04b45348bc5009944a1d545104f938eaa52b27c8cac7078e28ea78fd5071f210a867b184b50976011c207863105413a8e2f585ed15893656570805d14893646a0f8a3a98f3307c6198c79109e1d544048a4298f32b547c98a3e965330cc57249cf939602fc51d493f8416364248ecf4b2735235612c8dc68697086c1a543ab879e470c8ad4243a1be20320e7c3ab1526090c0e788d5072e5b8246acdc915b50ee6837855c8757090c0e783ab077223542f99651054a039448e493d90e22b2248ec7e7076631ea46ad1b707730a941dc891d054a0ee446a81152d5e146c102912515c22b0c90580c32a7a1e24b9d8c79294e273a46ac2a50772235415283b91d46167c7fa82a507725c4c20287e91bea02f463d84ab01be3b540548b288fd3586c4f043ab839e0eac3f4893d20225a3c10089cb146a28fc0bc9143252628e48048a3a923b2a1448e493d950a0a941dc891d854a4a4c46ac0e50fce) (ReplayFast.packedGroup 6 0x162ef81c11fc6074c2fd80050ec25bf424281ff077a2ccc7c9400586de17ec2ef852b1fc645a40e081d3005e22443e7859922ae03f40ce83bd0faa0ebc6a583ad065a596c04e8849000a18b411f819108362d3c46c45b1849e2d4446c452b87c614ac7c945898b320d7482643e1ab3e23b48058fe311d63d6c2c785df0f9e40c4aa4874b0a3248444f383e1139e307a28cca1513a62a94a3f81870b32413455044e9a26a413456044cd8bba03049d243f58a52179446d43e18e960fd496740e5830e03921dbc0b709ce466c0ea41d7878635320e6d59f212a4502088cf352b3d03ce17c83051c9d03962fa95b681672a3c07a89d080ef01dc3dc811103de03947ab83dd0c06152c2cf852d18f203cc0e683b703ae14c488385ef07c24a8427486ed0f3e4b4c1cf951d0e1e1c94b5380b305c90ede490852d1eae0edc3769151077643fc0df91271fa648d21dbc52d1eae290c51e89cb25a60e7c3818a31063613320e6c0f302221ee47ab80ed07ba263c1db40f3822231e43dc852d00ee07bc7ab80ed07ba0734079892103ae0f8427483b51466146443889511f9a356a28cc0ed132a4ba47e69557154513a61f08f57147a272c51c8f91221643fc8dc40f383de3d5c55e89d714763f5c07981bf220e0f842738aaf279216c43d58aa0839b044463c87b90a5a01dc1ee85391fae24840bc90f711ae216479089cf03990ede5618b970769044607287b91eae01dc1ee854b0762044477897110efe1a44358898f135626244ca8999082a0fb4274858903821f3ca6d88ab087504461ee80770f723d5c0888ac30a32230c1db411187ba01dc3dc8f5701da22f40ec859f0a5a0444469893d0bde061c1f087832a120e3c0068a5491a71ee403b88bd01ca152c1d883dd0222234c29681bf1d463d5c4b789c515622764785855c938b14a4234887113aa29b4466855c92df1ee403b88bd01ca152c1d8811111a61d5429c852d0b3e07647ab851f212e170487f810f071e55dc89783d30afa1e9466e87850d52534a088c7b90a5a3d5c1ee8abd13ae044455f83e1155e0e3c2c89353154104461ee87b91eae2af429689d70b160444557935309870e3c55041118b1614a403b83dd0f723d5c55e852d13ae03cc072854b07622b143e7860103b23a8c28f810f071e0f0c55083d302223d242618cda917b0f7403b80e50a960ec475187b91eae25bc2968519148a28f44e789cb09da271451f8187117927160e084690bfa14a47c990be917b50fc1f58f33117a216460f496f87ba28ec28cc52d25c6147c4b740e581ca1462490cf57124214b44e848c38a5a1bb6b9e89de876f25cc3bf8a4281cb1bb415287b91eae01dc1ee83b70fae450c46180e5220a14b40ebc93d147d03961ee82a500ee0edc3dc87d72286230c37680c30bd63d5c4e281bf0b3e14b48ee80e509ce075c0e9884f10aa3d6c45c89e910e25c6479949e9a4222a8a4e2d143018617ac7ab91050a5a28f46c889cb2ace47a49d348d39eae2b3c438852d13c11bb637687e3115f0a941db477f8f723d5c0768fef1de11bb63dc8f5701da0f744c78ac5157a2e5c3eb91431586230c5578591157e105429486ed0efe1db4aa99557154204448828a3a8ddb0f743dc8f5701da263c3eb85f30ff241ac376834d15e11ef6a6588e08bc7326c667834119710d9e31792d080ef14b43dc807706ce178c88287bd06de393451247bd86ce4a6451245e380ee0ed21b3c9c700ee0ed43dc83dd0f6207bc7ab91430bc644144f38a1f1436070c1b387ab2791178e8a18f5703de28345178a2b220a27ac0e192e927921eac50b45718eb62882247cc6b1f0a3a6a03bc52d00ed075e1d887b90fae1eac96a81d72aad0d9e8148a25138e285450d8a1f145a16c203bc7b91eae01dc0ec810f071e0f4c897902919bd01de44d80770be61884292889b00ee44e42b487b90fae0ec430185f323b24e4c2b7862107ba03940ebc3b10a961ee43eb85f32a3a1c941b387f880ef01dc3dc889b231e3bc43cf8f510b821c8440b40779136482caae87b907ba3d5c90481d713de27cc4f889ed13d2437c2f1858b0eaa11a4274855d14ea01dca9b88cd11a61a44381910b115e22e48dc87bd091e045c36a89c50a4a1cba0ebc7b915d20edc6f1907f210a0c8c2e085c30ade15c440b81f524c6075cb03cd732ad7357c1768d7c9bc748244b7c7b91eae46cc4b78057021a0e646f148c38b261e04461555d87ba28721b3c36711753fbe7f7835d069a414a8c5d18b116940060e190009f271f3cb4b4f3b91a616d4b034f0b9e7644d2490ca8f10e228d23dcc7b90c1624840e7493d927a276a5dbc589176d1ee651487b91e1644141cb8f92a5330e5c50a52958a1a404c2ce86b10366403a516c4f709da28b2860d71517253ff66098b93091a30627c2c48d1d1d3c2e1da8921873a1ee649087b91b9314b44ef493389d2490c45a8f3292431ee449985f3124259444f149218c1624840e78933076237242a549338a5a1ee44f189e11e16276c88384e70f961e4c1ee89d70a1a147c4ec893313a93c2e78589e098f344141da49218f7214b44e347b987ba1ee45128ac31242441c905820114862ca6438850d159924865718a2515862b5449096171485248651292e3236603ac28f850d156e2b341f691b91f0a5a623dcc3dd0f722b1c5148921220a))) (q (ReplayFast.packedGroup 6 0x2b92197c8eb05332244105c7d12d3d02861ce806b071e289c55592f315c101ae050800500ee01ac56f40a180d601dc511807700d60e740508a4100ee0cba050c07700d6288c03b806b073a02844ee807715b61e4c0e083c5219a082c85289450b32061c3a58fe309d10286035839d00ee00141e280a1041503f60a18734814713bc56640a183fe0a62035c005073a01ac19f89b513622b8c2c78a2901fa028c523836f0786028207ec00500d628a40e0839d15c626dc4d987cf06b616640c380fd13c6358c7f896f7158d0d6e571909515b1027e0e090510b0e184481981750ea2156a035c06b000a0e741ad406b9fee01ac1ce8d8b148501ae0e088af073a0eb41fa96fd00d6027c2c7858d13be2adc6b183691585027eac9903311d61d2c80e8ffb0a3101ae0e083f52dfa01ac1b4809f0b1e277c20bcd6315850fd60e087cf0bbe17ec29485871e0e425481988eb11da26944d089df0ea21d7480e8f931fc6402ca3f81d3273a1af436d8f810172241c3cb870908e101ae035809f0b1e37ca04fc53906de246cac9406b8382177c2fd96fd083614a478390952066184447588ed11de26944d089df156e1d443ae853b02ea05dc7c98fe3201622b4a3f84fb03a64e7435e86db013e105c483843d00d620821d6c005073a22bc2a581ff005e0e3c14c85af0836564c475901d1ff65d4c5548aa5237a2a7a1aecf050a310d6e512905719e50d662c78ad4869b0a9415388ff192a4c9c9ca42a798960a9c62942b998be0ae46e8418d854a0632197c3c704162b6c29c8f52865b170c8634299871e5c8c1ea85c322f5082e5118ad311422b6a0e5c793078a36842d595f6831b4cc410540a395c62ab48158a46806f163c3e783af212a1d2c28c4005800a01dc01b8484814307043e785fb0aaa56d481988eb11da40b47ad889107ea05dc0ba89ff075a352c051873b031a448201bc38f073a0014512800515c22aa41cc8a63006e290c90883bf10be3d6c82e88eb047a43e4ac9403786ba00141cc8a6306b60d640e08ae10f9e177c457854b155226944d08607067e065411e83bd0d4a0cb419780370142277c18d81cb05820b642958ac3053215bc2d842999552298c11e83bd13be14ac3148589069a34e467a8d511aba00d414c965e8b1308f41de852b0f9e0704352832f065a26944d085990b1118a65548a63047a0ef44ef852b15861f3c0e086a5065e0cb44d289a1036e16c6826858995aa156e2c38529077a07043e785df0bf6459c81988eb11da23bc0eb875d11223e4c7f1900b0c521e6c1d680a301761fac2b38f0c8a57070489a947f25de213a1a6c607282a4eb45dc41cb8396354ca068bae839706dc0d988f52a1609245af8aef1c562d02050c34d06b6460c0ca839914c60d644d389a303fe0c8ca358c89005e03f456690a7156e2b542d788f50a522b0c98383ed016e24ca01bc00515520e645318ae10f9e0704457835906b60d741a690530d4a0cbc11e81950a96269c4d194290396277c18d80a1036e06cc01b87a9106e14ac16082d70e461cb42ad8ad520a22b0c25c882b0cc65c5a2adc54d2096594c2df942b24f114ae6dc9647179900de002839914c60d741ad81c1115e152c303833f006e0b5c16c87230e5a205c41585c11586436c8288ad4806f34445a68e23179a4b140368fc1006e38720e5c195134e268c0ff832328d6322401780fd159a2adca4a8ad50b5e0a8c5618fed07da072c70e82f31c2512161ce8ada8837161ca0243e1842a4a145e343af8bbe4032133d5d50ec1090629885971771075e1de81c10f9e23ac47688912016352c3ea90310fd60cbc7c0419d8386075a0c8d6e30e5d001603b800515ba06444ee838f00ee288c5538795077a0e64a268a6106364574569823f033a2ad211fd22f0d2a01b4495887304cd06760e087cf0bda01dc1b48ac1226a02fc4278c33110e1d2c1bb90db0ab616fc921891915950646002807715ba01dc0c891291482484442f905d21c5064603b899f133a0e3c07e8aa72b8e2b4a017c35b228900160028a27005e29147e38110805f00140178111871e2aaa017c005022227841de8795144e07042f089a9135a163c8b38d6311d623b44778ac5110e22447f188e70faa07440e98173005e02e42c48ad702ea0e645328ff91e5a59743a787590d2620a2088c005144e07042f0858f22ce23b44778fe311ce07440b9914507322ae49178a64800b001408889e72b3e23ac7ad92112595044600288af0a96567c0889095205a0e3c8974111ab3e23b47f188eb1122177c2fd87b1067e0dbc89787cf038240ac7f590950a5645a460f83e11a960ebc1d68111147e25cc4ba874b0e9a1d4c05b802f0652596c14986bf0daa436c82988450b7e238ca1583232df219d432540058f6200143e7959f1fe223ac477874b2012221c88588e70322271c86d85bf0bea4b2c50e8795077a0e644fb823d245e0ddc50d85631232447c50f41918f6200143e78ff12012256c4ac80fd8b32061cb9296d0800b163cacf8feb212a23ac476874b11223f8c805800510960eec8da8fe30bbe166407e917b03fe0e3c28c40058bf6177cacf88eb0a5623b47f191690382074c01788911fd61d4c3a6874b0f9e044484a858f067e0dbc3ca800507760ebc6a583ad065a596c35f809d108a238c41086750482106c02881910b61) (q (ReplayFast.packedGroup 6 0x467454f8ab91126440c55d470795422b144499103158d19de0ff87a92da111be4c4919d131d10ee0ff817302f21ea44cc96d0852b16940ff808701da0654304847f0a3a16bc3b083b302f2349c9d180f70f3e4b4c42b8f2281ef4e8c0ff884907aa170c2e981c5266a4e0cb2640a383fe026c04380a1032a18242f08a95130626045448a8b0b4a0e7c5478a4b278a23ac80e8ffb15321e7c9698bad10ae08f45a985828137026c051839d156e2b548ce8ac2814700141ce80a281370014050841b03fe07042f0839d1342269455b8ad5155214a40bb817501462b0c27a937123560fb447588ed11de442c80e88b7115a3fec571946b159a105491b84fd23723ccc21d86770e0e1f4c04d80f72619028e55b81ff032a14742d7854b266201ac14a8ae31cb251ac05140a188360e5c55b8ad5071e2a540bc9471233a2b845618f8f0b5e02845714419910e106446e846f077a597441448e393a20d244e948e19fc642b487948df951e0d2455148d791da23bc34d88e721ee4bb2469c7b910b1230e0e085e110ea5bf42c38179114122f60e085e108362284455d6e52df9228654c90651511225e91c82ea90eb17840e890072df921ce4f18ffb13a521660118f9d121d215e0ca81ff19121a1c7bf81f5038a429cb689383272e5b140ae484d873a2602424c1ff2239211608194ba90832bf44c3482180420f949e68188901f4a7c10541d78d26075a3dec58720c91e6e0ca879a8f731824a0995f92a151ea60ca8609038a460c0fa8337020618ec3a284068f3707d4a488f468f2f541c2eb477f8f4245ca38ac7150e2207e23b2c41d0eca47d23bdc6f50646147406d882b1779066e358958a810f14443bd857f0336021a3bdc10319125baa3b2c5a122651d763cc83cb101d165e37a80db2821130e2cb877b09851d4e29789e28ea3476c572474d800a18c4116873b8de24be2384c23d079638d2099c4f902651a5e12b86968ddb052cb57448587d21212229d45708a510f621e901a8dc75bbc9a246bd8bde5a9a352c005039d1a7e01394748cb719349f5462d8b46578a314c3450cb5072e3be81ca8c2f3ecc62c4611800a4a922d8c07725e11626002908c86db00141b643b3800a0eca1dac0050769156e25894ac8ab31f643b24555800a44b22a7c0051f1114ae0028b76883317f420c451989da26ea274c69f2d7513361c98a5689870014b7a4485880a593a238c5dd2435114e202970c887b515c94644078a6e185a1fac25d1cb90d561aa924487e70c8c62e43b183fe589a1d6c47f16f50da61e5969c857b03d485442a186464f8a14dc48d07e5071e03b8e828323001437f94d72db906360028d96805f01dc511400580ee06445118191000a0ec403b854b1f6600bc4ee81c715822b4c2f393a710aa22e443a8841109e22447ad80bd03820a5418c843f06d20af45208adf032a3e3c0c68aa7268616cc14d82a121ea2b2a150c71721c207c4470429b95822ad49f8955e838f00141d8854b032201dc7d98ad30bce00bc4ee93a7109e22440e0899d052a0da40e3402f800a0ec42a5819100ee0a6c560947310aa22e442788911eb6030c7d98ad30bce070414a836915be57ac56582a1005e1c1452042a195962b049f882a086d30f14ba7429b800a17e43798f7307620a6c00286f3032201dc7d98ad30bce14a41d8854b133a0a546b681ff148218041e18369038f071c56f436983821f44ba7889710ae566446f43598b024b5c40c42a1ae763cca0e5c4070a9d064600281911f6628842c382a1138e25644ad83b10a960c640e587d7038e287427c84cd01d603d450f90790e2e15f43d487a509ca58fc2df9146854300140c889591f6628840e595eb143e0a844f381c306b228541df818f253a13ac0e38a1c86b3070caf58a1f0fae06643d58453143a0cbe275861e854300140c881cb2bd6287c4ac895b0762152c0ca802f03fe071c9988a1b1ada28742ed87032d1d072e002819114520ec42a5839d039628920c8c5e1000a0ec42a581c1075a3ecc150839d07ea1f9c1b481d31fc623b4197835903210fd653b8004854300147d983ad03820a842f083b10a965bf478388ed1fc64e9c4e5902713c50eb615080050762152c1fa8fb3087a409c1d695eb073a11c4a398fe311da3c1c426447195862af44a78908875b2b641d68ac6887b28ec1d68a3e87eb07042f0800508fe1bcc28e8fb30ec2161c78388ed1fc61a6c0e980b72b7620ac1f5919f0a790eb6803947286b352e48288358832307042f081d310aa21d43b08993131e512c14a831909ce13cc15e8abd0daa41e438b847903210da60028fb30bc20ec42a587e703a63f8c476832f0fc644c44a8895313ae161ca25933f09ce276483c871708f21e9437192790e5d0cbe2f0841b065e183ca5c84f513a90cbe4eb8911155d0a8615081c1000a3ecc2f083b10a965bf478388ed1fc64e9ca39895113ae0cbc0e389e2865f0a8400283b10a9607047d996fd065e3c1a150c0051f6600bc20d81ff038217841d8854b22ce23b44778fe311ce51cc0e980b7073a0e641508ac3155e296c34a8f2d09850a862fc86f30a3a56ec1508f6918850d6e3eb87bc8143152c035c5e10bf60a543e883c503825a1cba785590f26225c8508ab72082237c4a293c508ce202c6248acc800b01dc002806b15b90016050806b000a) (ReplayFast.packedGroup 6 0xebcb7b8ac2817700042f0841b03aa0d2c1c7838322ce23bc47383c501762acc552922f255902eea3f85e122ce23b47f193a70a9623bc473869b038202ec710874b150e572a05dc9390bc2459c4768fe315722aac3ca80ba878b178420d916711de239c5578aa1076f48bc1cc8a5a870700144ea89db13ae5bb41c143a78ec24254562438393aa276c4eb91bd13c102ee05f85e122ce23bc45688ed116e17ec29480bb07da46ac22181751e06125c3a7875907c611ac23686d90732242c52889770acd0d462f089d513c6274c4eb84f512810d2e0ea80010382082c1ce8ad520a22b0a133c001072e277a0eac41b000a178423f876122ce23bc47381d52be20e3c133909515722aac91788b084cf0e3c00295f10bc2459c4768fe30002082c9d3839d155226844d2809f15c1082e1ce89de83ab106c000838f073a01ac00085e122ce23ac80e8873021613eca50852f01ed060e55592f315c9042e55d92f3153d03de1cc92b70d2a299a050c0052561021e8c6922080d717844ef8ab715c62c345544001838206542f081ff0002163c0358087228a21140b9809b132a02844c794e911da3f8c0ea9231085d02868a28187013626040b9809103fe4d6c98c90492b8a25e4348874b0a961ed4497834a813745140c0809117aa06540ff93b70b323224105408780d6166429880010b1e07fc0ca86090136021c05080f7002a18fc10982151312263c4ca842929d2160c47588ef0f22442c473915512f20c9408540f783fe026c04380ed00d61664000858f0f62065464481c10bc23e3407b83d107423c24047832502e606048e080ff01120edc0ad40f780d607fc04d808701da3e3405080010bc20f540768f8d077607fc0ca8c890b3214c42c786090c160e4c1bc83832e16160c0d7841323823e8c2e186772e76183c47588ef203a471c55d8a670d2a481a050c1ff0136021c03585990a6200040ca86090bc214740508015042e18fc4c08989132a10a49e284ef0b0623bc3c888e722aa25e404783932b8a26141d98ea0814314740ff809b010e03b403580010f6206546448f8d01420f441d0808f064a470407f8162814301ac0ff809b010e03b47c683bb0a3a065464485990002163c0e085e107aa0de4b858173035e470407f815d016e07544278fe3203a23b48e3860f157613bc568409b832a07fc03593b70b3214c4000858f191218242f0860b000a0e641c78fb3030e06ec03d95250136563c2e1884922f607d4a28946b077604fc09a80a12e76183c475889101ee460c853817f84220854b3940f7800a0ca41a78d4b1a3e299204dc1871f660e642cc87b10bea265c82683510e9626244bc8961135501ae00087b103fe065403585a3228a21140b9809b01ee13341d096df0bc205fc3b08ac903062b620bfc5e102fe099c3ad91a1262a5732133ca8f1532060e275852e82ff2a348eb8ac681ef01ac04d80010f6207fc0ca85af0a960ecc998843b03fe148c8a281950b5e4cc41d9854b17aa063407b86f3072654e41e293671b95026e035819503fe211404891450b46148c0008c890bc20e3cabc8183013652347ce8637132a26144c78f8b0f2a13acb19845e813701ac8a28363071e00140b9800108fe1d84a82804b13561bccaf8914f1091012e5ea804a80d701ac0ff817f010e00042c785e101365b7c2378aa504ce2acc3b08ac915220cac30783bd11d6221c448910b06e20e9c181923688df07fc043858f0bc2237c23794e911d623b446b910b116e1a6c04790f715161eec192945288df2a841a48a8c813705fc000809b03fe021c00085e108de19de5578abd2d422b1a237c58f0bc2182cb9d860f11da1a6c87b8a8b151e34f454c418d876a0632035c1ff02fe00043d881950b5e152c1d9933100d610eeaf8949f0f12397a035c1ff032a16bc99883b30a9611fc3b0851d02fe00040e0818d00d63cf405b95d3078901ae00087b100d62a621e2c6f320c24e7c9cd418d8f62527cb6a417f83fe0632050caaf1542296c55e87951add026e2f082670a5e2b62000c19503fe322404d8bd50b4645140488001276e02840c0817f1346082e7c6972710b24d341c087b882ff06540ff93b7012245142918c892dce1ac497e972708be3d14ad589812122224c4d940018136168c5ea800113462b542c3804b152a51c4570817f1f1e0e84a7986f3099905fe04d8001032a07fc4228acd15c62dc43e883c527a236a44a28ac3214216bc105854a809702448a285a3032a07fc6448399030605fc1c788d2800302448a2852317aa10ac0ff8115073e0e5c1ce86b12746117c0258f83266a0f543e683b518063b4c4788000813706540ff85e101364edc050808701da10ec4d18ab7152a2b3499a93c5077623ac4438891221640742378aa9065641ec1b883a70b660c0c264446f87760f44b518ae2887707fc04d80a1010e03b40ca93b70b3218241cb8ddb01464cd488083d4852b224c55d40a3802a18fcad589810852224c6bf879f136502862cc81c107320e3c1ce8fb3030e298c4d189a715522b84b6887cf2d36460a04dc41b0142026c0518295156e2b54554817928e2224c8ce8ae115c62b0caf885af07650a560ff808701da106c2f085a5052a10ec2378267154a2acc3b08ac90c1e224c4758ad92216579c969446f8b4a07fc04380ed28e211bc33b903f0e0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e647189da8167027c043806b006e10ac00081c10bc211fc28a818d0ec21f8c37988e312120a5446188eb11da2a2459b842d11223f8c34d874b11be4e9c0e983bd0faa42cc279829b1de5027e043806b000206347c78909052a23acb168a98810f01ac2c785e1010e0e3c059890911da23bc7f188e7274e152c05c809f1c4218443a5876d06b9027e035890911d6407401b85a32ea60e6405f94a1121223dc42188ef11ce23ac80e858f0bc203dc9798a670636027c796813315a21a4441240b981661784035890911da3f8c9d3854b0d360e3c04380050b1e00dc23f8761017202dc1cc95f12942178448488ed1fc64e9c2a588ef11ce23ac80e80f725e6299caf894570a2a163c7fc874b013e480c8898ad107f6316a07bd0cd155902e628a86f521fa20ac1f591f1222502ce1c7808700d6163c00085e113a602cc4eb890911da23bc7f188e728e6152ca638e208167274c00295f1124e278a043c38f010d027e279831b01ea5a12043c0870bc201ac48488ed1fc623bc47388eb0b1e00dc00081c10bf6358c43a96fd03a60e9c0ba81770a52425405c839903062aac4d489ad14ca10b43ca8ff91e5a2b3c3a787590d261062043c06b0002276c84a89e080d700dc0e0806b010e027c4d195ab073a26044498d631366263cb7f90471355027e043806b006e168c0e081950c12027c05985f708a6013c20b85470bee14c4358912b0ee61dfc410906b229502ce07b809f010e01ac01b81c1032a18246b180a3016614c42d1877f03aa51b41b241d5908207545508893158d075628a85f507f2412424287670ddd03de043806b006e070407b8453072e105a07bc08700d600dc0e08d63072e02ce57090471585028e54b90471519027e043806b006e061c879839d0382105a043c08713462664b72884c810f00040358087013e230c0e088752dfa05e4783887d0165027e043806b006e1784002809f073a269c56a8aa90b0e3c1c83288ed15c63f8caf893a71586152c61883991c4216fc53196e90636539c566409f810e01ac2f0839d1342269456a8ae115523c1c4768fe3274e027a043c38f072e2a54b728ad480d700040ca860913be01ac4ed8397073a0d2a035c0012dca082c4e84037800207040ca86090bc200dc0358211042a25444c089892dca13ec4888d63133222fc47688ef131e152c7f188ad0bea1bdc0e980b721160b9405189950642268c878897880d700dc2f0806b0b1e0754043890911da23bc7f188e7274e152c133859901ee07bc1a885f70dea302c3fc874b0ed60d76aa990750f221eda1a8c90911de239c4768fe30b1e07042f08d6303a205cc1c192e515562b14b7b8ff881ef099c2f0806b121223b47f188ef11ce07542c7803729422284972903d030605cc07b909884cf021c035890911de239c0ea858f006e00040e088bd052a2a4454490950f2a2a5c07b8b37017503de3a587b6810f07540358037000206542f0895313a2274c07b889316761e542cc89e313c207bc4188c0b07661bd4b06874b24264ae42be909b09ce473c04341d5806e5b7c1a885e100d624244768fe311de22b447388eb03aa0d7427d826725ca40f40b983b721321d2c839852f0726299a1dbd01d0ea1099e1a8835d09f61784035803704cd0e0e0e08a971ac63facb7b8a8c86bb01ac48488eb203a476c55d435180d600dc00089d112124b9447589e1203a3e3c8ed89e283ab01ac01b8001052a2a440ea90951f1e2a5a14ac90911da1a6c0e090f72df9075603580370bc2000407b81d509f6099e2978a9883ab2accb728a8a81ef163c0e089d113aa276c79e94d128e205e405b89d713c246842fc86f32116021a035c037000207040ca86090bc203dc2cc826706960a544d38ab7152a2aa403584fb12220cac0f788bf11d623b46b1854b11223f8c561903d0dee05cc0ea904d217a57a47e683bb2ab25c5a14ac609032a000401b80f704ce0d2c2cc829525a61e7ca3687770e261c5caa99399080e413a14ac5e1052a163448888eb11da40747f1903d02e644ac2f088a10382358cba9904d0e9640cc555889315c90a5654f829515150d2e4e889df13a6224c4f1839f2dfe1e7c12089cd076a25fa133c0f70b3207042f08267072e2adc27d8911117e23b46b1854b1fc62b0c37b81d3207a17d405b81732116152456683eb114601b41c98a6281ef00dc00081c10bc2106c07b88bd0696459c4758877115602ce54a8a89073e4b4c52587030e2e0ef405983148697106c4e889df13aa276ca38817913c2467435689d681ef00040e096fd006e5b94072c397152902ee6b18a8c806f000401b89511312244447788e7073a268c1c78399130a48bc4bc4037838202ec7d980e501ee00dc6b18ac4806f03dc00080bb0b323ecc0c3839d03aa242447788e701ca0e3c2c7947f006e0edc55740f781ca02ec1c780010b323ecc0c3839d03aa163c2f089d513a6275c27a860f11de0e64473922f1399039605d80f7071e00042cc8fb3030e0e740ea858f0a7200142f080e50bea41342a4874b0ede554c08589091fd623b44778ab915563f8c4738795274e1ecc917854b0d22299437b822306423fcc399410b9fd644c207bc0010b323ecc0c3839d03aa163c29c85e1071e52841a5874b209a0d44085818309f60d7407b434b9fd6060a0eacab713be2b842c687cf28fe) (ReplayFast.packedGroup 6 0x50242c18427012e1a1c96286f50bee0a947d984850fc623c46018df51dae3d9c76a417d87263ecc2cc804f05c244ac33a80250bee563c2a484970f5a066492c87ff2d8205f44154675829a052488c42e1892e2ddc24b81810cea17dc31e863f10621bcc7d981990a6216643d68583084e1a2c0c093b507b219fc17046758c7a18fc4188025033216647d985f70a621ffc6e085c701761a2c1ec93b4892f013c19183b2880b034c23b8d9e86a72d2c5c0826315f105f60ab8159221d013e2cc853103321eb431785f702fa55f496285830d0e013c84c96b92a36418a027c1990a6216643d6817d0b061a1c962804f0fea1cc2170c63f0c7a07fc64491c0839723d40d993aa82fb3ecc2fb8393090a013c33a836f02fa1fd40e582e10cfa2d945aa82f7170d0b865c28b6516962d545c0864d056a3ea457c81b3167d072e34486830e6105f684c81ad167d013e0cc85990a62013c3458381282e2dba027cb77009e14c42cc8199258a1eb42c186870e61013e012804f072614c42cc81992afa4b143d68583084e05f431f863d0bee1fbc0e5855b1e0243142a441cb804a013c1c985310b320664abe92c50f5a160c213817d0fde185c2fb85311e2a59ca0bec6170c5e17dc84c96b9030206bc83188f5149205f425888ff05c105f631f863d189a40642b3404f8dea18e497c8fb30bee0e4c2424025809e00940c290990ed6072c2fb800f001a125c2cc85f726764d84012804f00121bd431c82a305d1030e1308bc4809f00942fb859926c24cec004804f0a96441c970872b123a1ffa027c00d080a06140e59099004a05f489585f7009e14c40cc859907260d4c9c5936126763ebc0058fb311f6030a0bec76b0fae1eacaa988168187590c4fe80c313ea283c5098a0d1422282c2ee84f52cf5030e4788c7b0186296a012c3b3030a42643fa87f1039644ac2fb804f0a6206642cc839306a61dac7d79361295e1014012800f001600340048fb311f605f4b8581c9288e1ab432586d106465c1a0bec0770a624e2c1038e3b02fa19de1d389f682fb0a9429c8e0b0cee382469a817d1d6119de15285310a7219dc5d48bf717920d0443595b08cef098c12e8f951b8d0d4e0c290990e9617dc1c9912b0b324d8499d804f080a00940058fb30a722ddc3fa8353054a23ec5a58b23170a2db40bec1670cb20d04a96817c86a719dc1a944418b8e17dc3ff43538c0a181c301844106a628045028a07140617743c992b88d5b18e4535847c8d2728a41e789e68cef2d2ca118b0a8c231f2c6d445fb815e4cda2d7d0d70a3a56ec39c86ab2455159e6268fc51b9514ee2fa96b889fb17844be44e981e203d44f644e58bee54ea261c5cd0b8e4b148a941f98dea1fec6a287352dde2a0c39c81f90d661b349754497a2a64d42242c5991f064d84a6f96b889031e4c2c792b70b5244fa237c3cb291111b6ac090c1023a048c615446b9e3e0a8a042c08529d905c60c08170887710ec2bf8425178d10ee46384e50ba6334a217cf5b079e4694ac3441b8f2a384220ccf2b25fd105e2e691530d0e3af21fdce6b1d2a0bb471e43e38bba4ae21e6c5dd2bed0f1631882270e7508fe18d823e876f565c99643a78002073a0c1cbaf03062eac1328d4684cf0d7caee420b84ce082cb2388d48707163c90688cb12590d962c5909c86bb166ca464351849250a4a85862f0f42582c3e3434b9d12303c0918c80852b3074609853b1751099e1058bc904a62f5a105cbef2c8e37820ebc4a31fe507560c783cd194241c20cdc1bf111645942a98d7a831b50345764183975e098412f8bb482ef147400294610dee29bc26182230e722a0c1fc965282eb30d4908413380265ac2098d6c1103d042eb598c6a820b05e48ce40f78d22498205dc19503fe3a92059c827016502e62d286b1254e02340418023020a11ec8fa40a380da04c204fc0f52e11021e2d28fe90f3e586427487c680d70c8c0cd403786d243743ae400183821784000803700d6021c04f89511212358c47688e1131d027e04f808700d6163c3d880370002070430485e1016602e448488eb11da23bc80e8fe311ce4e9c2a580a30dea02ec07b960d0e96358cb3440f78382358cba940bb810e00dc035809f0c1200043d880b30172028c48488ef11ce23b47f1858f038217847c78d63158e40f40b995df2131028e0e08d632902028a05cc609000200dc03587b1010e027c05985a30bc2254c4e889d70172274c59d879511260cac4f089e30bee07bc41892a107661bd4b06874b2c524ae4637848b1d6502e60008609006e01ac3d88087013e02cc4eb89530a62168c0ca85e12afa02e44f085471f1e47444ec84eb0ea502e6000809f13a24b9403540b38b46114c28a85f507f2412424284b724be25ec9c4409f810e00dc0c390f307323ecc03581c10bc2027c48488ed1fc64e9c1c78d63121223bc473858f0bc22b144c689911542296c0eb8f2c813f021c01b818721e63ecc002853900d6163c00081c10bc227844eb87cf071e042c4e9874b0f2a436c2df809f123227645b984fc813f274c4f087cf0bf6278c4398b7307822514991900b0902236a043c06b00021784043801b001a084410a8951133242544848295135623b44c08fe3000a4e9c2a5838f0dea0ba44c280e125e657c44d9408780d600040e08087013e02cc05c82950175)) (q (ReplayFast.packedGroup 6 0x27821c1cc97185e321a0d0c2ff1b39066e21c864d07e902d66fa8e491da9003605a89a3073e25e4ad5800d12b200040cd897282271bd42a540b5801a02d44b981a1135600342c7898112b21a74484899911da23bc7f188e7078e1d2c7fc811307050f1e5959098870700344d9838312b106864c0800d034243444d941a192b21a7459d89990227044c4c240cf9ae6353c1568c4680f306641c540159a9e36241a18db4801b068432482110c6e085c4ce898100ee0f9c4ac8079001a25cc52680150be6033c4c295ab02261e2a067c1bf077e45fc974885d13463f8c1e391271331006e8b0854a802b25644b981bf12a226043248211003618dc10b801513561e1c2f691512b560eec8bf885d1fc60744084817301e2033a1f3c99d1302081400643e58e560ba203cc9810402003690580770422007c0068217031201e468442e39b4e343a0d0c1cf12b103b61718dcb0a9501e632486370f1a40443c540218f3211ba00ec5c12641005e00782152509003e22080790bee191c076860507ca0fa429983e72ade003c1fe96fb133e1c0c2c780170bba007402e91670b3223ac2a4901d0342160c3c880210b6e06fc4038970804303b4220956f001e267c323858f002e177400e916711d63d6caa280eb07ce0fa41fe9587136d0076007972b12e9005e2338078801f003c03c80170fe203b4220956f0bee18144cf8497114d005e22080790bee0f94b5c400f801e190c00e82a2801f003c00e807928ae03842208021002e18d437a82e905ce0c84b8795b88c6b003c00e807928ae03842a586350c7a0aa231ac00f003a01e4a2b80e10882185c1744079935e191c31a899f0b1e19cc4a98079132651fc4ad4673aa8a03acb7d870307ce03b41f483fd2e56191c4d789b712ea472c1e7894b1fce48d44ad407980f2265c220463d8e3e18f231ac4412ade03b2220c44101da36b422080ed0a1a4b8c9b245b9a396408c2ae44418b7201e407683e9133e18d44d789a71336264c3aa91ab13162464220464780f2269a31ac47f0c6a191c4cf85b900f21d844d78755134d191e2dc8079001e008400e801712da25ac3aa89548c6b01e42dc86470c6a1e141da8ed88c7b1cacac645b980f2269c4ad86730c7a16e44cf8975136e24240df88eb1eb6157cac3895301d65512339cb0301d918f624b9105133d18061dd88190f5644ba2dcc95b133603b41f283e907ce515c1fe8919132659044a992a3131515960c789be8933123c5398abe888326dc4ad89af00023fdc4ba407980f22a1403c9451136e267c22080ed00f25cac302944512ea256c4c383cf1fee063c4d789bf08cf515c4c9444180f2270c4c544319a8a152a03cc44100f210c40768605288a26bc809895b130e0cfc076899f000225d40df9059136e07bcacd444180f210c40768605288a0f941f38953130e256c4c189af2d92266c220899f0b0e00044ba9021136e119c3c7899288cf000467b89748883404c0764079886240441f293cd01da1814a22899f00f225d44c3899b088258640764079886240444cf89670fc603b43029445001e008400e801729f6000403c846712e110c62188201133e125e000895a88cf1ef4b6544318862081a220d27b136d10c6076850d26c90b9e62882e70a95100e6e98ddf068a341a167c2cf22290ba6174939b0a950f1e3eb941a874b59146a74313a3c2077a15dc3c70576471a170c31b0625091666c81f11d7d07269bb8f1d0ac9044e027821704220e5c1c7952f13020ed4961404f8f5606640128245072e4cac1c983bb07a2013c4ac83b300ee181c3eb801f00360724a23846712f23ecc4c082110426085c4b9899d038218042f0811305c2100c2188d55164a34e41d285b906022194927443180ee06cc103832311e9100e2018d5503662f3a201c5e10c0207041a083a5248e2c3c6b842e192e6181c3eb801f00360724a2386370bee166429886b71f820d6c83c85490e0657d43918995035a3c3c4478950822725cc4bc8fb313020854108801b0426085c00a85f70c0e166429882e10862100c7e090790a92265408981ad01f2327a218c26304ae35440d98bca8807394c6b58e15068206b40d9825517490b862cc85311a7636dc0d681b30a922efc7e0825d1b99013e027824485b30f0c5204245886200943eb8f8f06b620c438783b30dea430a0bec5f70efa3a7c201867282e3267405ac00112b1013e1c989790bee3ecc242804f035e06b41099372809f17dc1c982171f6612144ae4025804a107c31d863d0c7218fc93c862d0a6216640cc957d14d6181c30483d9021e505c87f8b12804b166431d80251f6617dc0be8393009e02d4a87833b2b1e04cc8bb91b7040d02d60cc85310b3205f40278fb314d618ec19d83791e21013e1c9817d009e1664298819914d61eb431f863d004a0b646c2838b0c1217142e48245021e05c4193802305c20b5c16080b485c30e4c0be804f03321eb416c83270dea14c42cc8a6b0882361216cc39302fa013c193804f03321eb431f863d0c7218bc17082d705b20b0424b83d90b3214c40cc8a6b07263ecc2fb8485070201dc30492c50f5a160c343817d004a109c04b872f0a4e11fc33a86090b3217dc29881ad03d642642a487f1093119d66a78d731b664dcc6d88c470d824f6a24bd21315e10b8601281990a6216643d6839302fa) (q (ReplayFast.packedGroup 6 0x2baa03ec0d901a603ec28e82110c1219ac259854b093e01f438995530ece18d429a89770bae004c0f5808880fb08442a5873b0a3a08a403e86d10e6d01f607d851d042225dc009807d00ce488c04442298a3a09bc39b413981f614740af81390452228cadd884501263dd2114c8430bea228c25d41398a3a03ec457815f007e0b9c2a5826d115e56ba07dc0fb02721bdc47b82290bf208cc457814309660aa2119c0fb02721bdc47b8229096619ac28e8233064a059401f8239000a0aa2220c68f057108ce1148139095a12cc37286f70cd617c42e081030a3a08cc4a9800502ca1ca438f85ae827308a42fa84410bf222bc09c8137028656ec17388451eea21dc89b4139888208a42fa851d027212bc4228f75064a569209cc51d045217e422088af097204e439a8877127d1a060008adc888308a42fa88d51eea53cc07d80ff04222354026802306be3e0a114c2290882002c2a5877706461a0446a80db08ea3e0c002962305cd1dde11484410016152c28e8845046a12e433281390e71152e33582350ded1106114810301f603fc28e821100461ddc4b8804d007e25d423a88d5097223dc42c80050a961104394814320fe16be2d78873102d16be22f85af143e286c514870b1cc516be0008ec71b1e56b455a44418a3a08a410880ff0eee03ec011804d11aa110425c454b8e3e0aa2220c859000a03ec47b82a8845303ec07f851d042225ec1148023009a1102114c97b064a14742d787330cca08a4143800b047207fc49e422981fe03ec4bd82230452084401181c50c1214dc2a58325044600141738137127d16be07d80ff042216bc114835f004516be28e897b064a2a0c2d745a79446289450d8a1f0b4e28a22d7c97b0a3a25f42d78227064a040c10887190e721d9cae081f1127916be19285ae92fb03ec07f86cb0d9225da4bdc0fb0dee23dc379832507324afc4bd4467944a289c2338a2892f722bc15449778c1235a44b8c21100461ddc4b849758ba217040228971809a12da1afc35f069e460a4b7c651086e0fd2333c6670e0125b6047815e90430e5c81f42a5854a20824b5c2a523d917ee152927c87d30a941f4454b854a17ea272c4e50a9516be15285ae83f307e42a54567854a159a4b3d45d0a950f161e2854a92c34b6c2a5462b8c56152a050c0a10a951a06340854a82ef05dc2a54897912e152a0ebc1d70a9501ae035854a92bb55d42a5495b854a47da3a6c74d0a9506460c8854a8b2f165c2a5477b8ef6152a4aac2a52211254e1528b4692a34fbc2a54617854a185a4a0d7310a9524f6ae2854a92735c842a54933ae0e152a3bfc77f0a9524be975854a925757442a54927a1ce152a490d30b0a95247e1529432923b0a94aa542a18542152a48dc2a5213d0fbe15283ee92230a94945490f854a4a1a483c2a524a51416282854a87e70fcc2a548ff854a50c247bc2a51ef1238e152943c8ea31d442a548e192f6152a46fc2a520d1235e1528fb091ab29bc2a548d3854a3762465c2a521ad2326152922a918f31d42a548c3854a584245fd4610a9522f615292cc915749d42a545b18b62152a453d53f0a95228e15288fe8d831b042a548a19c42152a449c2a514f1223e1528b6091170a94a17487da812152a43bc2a51e7d21d69df854a90e70a949c0486b854a4e3242cc2a52709215e1529476909b0a947e54845854a3da2421c2a51ec521061528f4a88df11bc2a546eb8dd6152a16fc2df0a950b5616a854a844b08942a5422b8456152a11cc2a504710b46168854a85bb0b742a542c98592152a166c2cd0a950b4e169854a85af0b5c2a542db85b6152a06ec0dd0a950b2e165854a858f0b1c2a542bf857e152a161c2c30a950b06160854a81ab03542a542238446152a119c2a5046508d6152823484630a941184327854a0c9a373c6e70a950c8e191854a86430c842a546f78dee152a380c2a50e01039e15280e685d70bac2a542e585ca152a37ec6fd0a95089e113854a8de31bc42a5422f845e152a116c22d0a950ece15283b2863f0c7c2a540d181a2152a06bc0d70a9520de889854a8dff1bfc2a5483180ee2f043be946490530e740e740db81b6152a413c4ed291215848174825a96a008a410c14922110aee0e182ba8e131b3415c4585923e1c22007c00f0b09130e00784c289cb003c272443b801e10ea20bc00f082d201e007970a8177003c05d462b801e18aa3fac00f26dd1e6e007879a8173003c05c4715801e1c521f0c00f07c11dee007877a8fdf003cba647ed801e1fb23eac00f24a91f4e00797168f9b003c9ba47bd801e334a3d9c00f2d251ea600791c08f23003cb8e478d801e5b423c3c00f27311dfe00793048eef003c80c476f801e57f23b6c00f20b51da600787cc8ecf003c4644759801e3e323a9c00f1f411d4600788368763003c1d8474f801e20c239dc00f233115de00785768e0f003cb2a46fb801e49e237ac00f28c51bbe00795fe8dd3003ca5f46d1801e528a360c00f29311ab600791e48cff003c9a54675801e4cd2339c00f2665192e00791528c8f003c3b44643801e3d9231ec00f213518d600790548a67003c5e34497801e1ba2237c00f0df50ae6007864a8047003c01142af9c6e47cc15782b888cf1794a7a4441801e361a1fec33f039d0fa67b082e887cf003c2c18ebd03da3d021e3c1bf2d86) (ReplayFast.packedGroup 6 0x27b405785bf04190426581850d00ee04241f781d5015e52ac44b871b13e5075628681d513e2137a0eacb0302120fbc03b86bd112e0bac02189390a1a3d5c10a856d0afa107421188d90d9a186c2e082e10d561acc0ea42e1960604241f780770d7a225c00482eb25fe143446c8703083a011c49c8f5706e61d2446e82e1158e2aec56c8a6701e20fb40368b9e85c31434084807716060fbc35e893905d6225c023841d1eae2364381800925fe0dcc3a488dd05260d9451082e114bd237651d8a391b2228c427b831b1d150d967ab810900ee2c0c1f786bd1272107446c87030a1a225c00482eb25fe011c1b9874905260d9450d82e114b10d967ab810900ee2c0c1f786bd1272107446c87030a1a225c00482eb25fe011c1b9874906ca2874b4588dc86cb0d943e581bf24665b0c0728aa9073a2a22072c38f01c91d264f189cb138e27544ed87cb246606fcb6189d30daf0e3c4e8437594360dd455b46b7ae9213dc50d8a3906eb435455d437395722b14a5989e114ca53dc60841d58d220ae435b839907261e241ed874906520dcc36b81d506ea2aaa36bc9e7148628fc4418a3486e72b8c5148ad911062a620eac1d5079e2854544837315491af6286871b09c50fbe4f489ea82132c0c286807701c60424421888f1236109420e8f7707de55a427082290e36275c4f0899b0dae3b12084c10901c614347ab860b042a263c35e803f2b820e744d88f31173526c67a7813326811af60718b030a1a3d5c11489d713c627844e589c70bfe1f2c0df86bd073a277caa389450906441c4ed46bd93c23e0c4e895630d7a2754b6189da931f1ad41438223039e27d2114c229182a26c44c749f5943a286c4e382292779042628680af021201844f749f3841a27c62df89ec93df473cb1149ed8b3e186a4c7c98f1731237607884f7198d236628684e283b716443c987cb0bfe17a4294855d119a407446e88d903b6465a4c6ca4324ba2b82114c229131927ae03b8c4d0ace5acc023916293d31b1c32f8700938b38cc6fe82551811119e2338a2089c7138c270856d24fd270e37f84b8937f00044fb49bb814a017c01149b19362486460a49b7944a000456d49b5988e36c415b8d7c936348645c547098cfa1c223c3c787212126be5538001142926b64ee8001138d26ae46b815e934b19849c547638fc60ed22a8cf5b11d6218446294e90aa2560a34cc3970b4a0e7c3a583b50ee61f0c1e99179283a26944d38699000a523c16887629353097412d8be6934f08ec5bc49a5872e0ed41e99179283a06cc0d78005073e5c4c1cb9629054236046a1834119f91a6615089f70d323ffc52f42ef80aa01ba079c0f319860bbc665478d85de1e324d0c7470fc11a5e70186971dc9267e2d287c68eef06cc3bb41b183623e524cdc9db13aa0fb44eb4999834606c434546979c6a1a5c6404651886619448d14997957e276c27c84ed15cd18465148a27143a288c3088a1e9327044c1da4991a0020a824c7c12102362e3a114c11f0451263661381291845262e1e9912f101d25de1038976930f0e9cb4544038806260e4c18d170686346a4c1c3411ce5203e42c880e93030014b14421fa806087a4bfcdd11a2a0d1c737497da2fa1d04707831103ed25ee6f08d1d068e3a722b2c69913ee28c45288a5b14b20f242b24977987633e4680418383061a644fb8a311faa29424bac1a11ae525c63b08ad2927f374470683031b8d05be002816f066924f6a0e83d71dbe34a41a38df8915f5cb468e46e3a83a55ca171c2e31bd21b8c75a48739d520d0c771485990b238041a28de490b30d1c1a08eaa901f348468583431a591e367748e03068e34ba3bbd6251a9d1cee7028d3306823aba371c3471a451ab62fe8caa8d3301dc530468facd62c9c58d834116591a061d282a08cf328dc4f38349148501c66598df700e22f122d7cdc51a0a0d146dd44b3824630b224fc18100450a86002807705422a4a155c9190ba2566a150c2ab054110160008a08855700141e18a0905562a5420292df2469101600283b5080a2a6407880f913a257ac5474405800a1012155c00505420aac54c8405a04e2822155c2a103b240941da42a1854200040028a088543001451a42398c7a2062119c64d0cf2097434c4229a432309c08b8c62840707fc33a41f5aa2a06ea0b1c681144d0586141895282bb16943c641398e7607d207dc4270271036631c84750d5901f628e80fb00fa0c8c37b80db02be022403e832311aa3e0c06c81771ee904e63b68d7e81b301f406d832311aa03ec28e815f07f20a82044c2870e7101f603e851d0de603ec06c81390422101439d81ff011103662fc86f30a3a0c9442284b9003a50b42a7880080fb147403e8325108a065406c8def27524c0a06cc07d01f60c94422851d2b76530c0ff815c8113147407d8139042202240fa88450a964c0a03ec1610002147407d88af01b201f49c8822927220004ad786892bae058c0af8203016e2b7c4078c1e84532b74ad782030d12575c0b1416181f6058406c93910a3a0844457813900fa415cb2b86e31cae39dc7ac82aa82c303ec45780d9272256ba044c51d02c2034c04440d981f608a406980d88453147407d815f111e1cda09cc045007e057a044d47d011101f607d813901a601f406cc881115e30e203ec13900fa034c387829f115e)))) (q (q (ReplayFast.packedGroup 6 0xa6e4c982a10a6a14dc1da833b0fc61f343ea87e90d7e0a6a411ce7f0b9a16f43fc83b48fdf1ad446f47e995f62c1c1a28afe8fab2c7c5c1834516d11f365be8b1d068a2d9a3d3d53d1711038e2b9856901c65124169886b08c1038e2b9856901c6118433288c90f4d12de3ff960a81c715cc2b495c108b6052c25b96b305ba038c5ac82111b9e2d6c16e82f1162112de28a84b68f7700145ba47a785ba2dd225bc5cb0ae616f42b484b5096e117422d888f05bd1e4600488f686fb0db468480e482db1f142c1837d02d91d960c396c6846b19ac02482348e9302d447f8b388e13002414f43e587ca59ca377c6c70cd61c02074c843118603a444046bd822a037a349c4ab2d65167647b800929c91016396872704190dce41186b10a1216848078041150210f483e40e58b3a2a342028a930d260454150800d1412000451a820701e2039454b95f1153210f41ec83cf021e3292072c405152628240008a3506e63fdc0728a988b3b101454983730d260a84006859d15222a0454b8a09017e000435e459d880a2a4c2c3869306e628240008a3519ee57ca202c3730d260f742ce8a8d141202fc2028a8f0a1a404c8ee8a9704021af6b3f8a34880b0f74546869314120dcc35e88cf10e2101235ec69301ea0f745468a09151646e446088b72d320fac3dd8a91241650fc0b9820f080b080451a437394120dcc51a86930d7a2a3c07a840515260f7454684ed017e2234107812d107e22d40b98069025e5a6418d83eb149650fc548913d0f750dce2028a93220a101454991b3080a2a4c35e8a8f0d260f745468a95152e0af454c81152dbe2a2450480bf09da0a841de81c10f9e4d246388c73160207c428f837324165d0a35ec40515263d5c35e4405952a1bbc2028a348ddf1a4c3778a990b530f3c2d446ef8b1e1bbc5468693054257c46928a968ddf4a3c34946bd839e282235bc3eb23591a4e4e886930a5a2a4a349c9d1080a28d40e183c31412409c54c80e5152a24244758f5b249e422407c8a8f2bd62a5c33fd095205903960f787b10f3e0394abb45ab84c62d222d4c55f11d64df42d585a926b116d608a96b28b2f0f74b5942ebab36174438b8b3d09ba4f1c175454788f214c42ca94d514d61e9c3f786fb1f7915061fc9049230e151c3b584750571069610981a481b318c406c4177864605da1e2c3210789028e27880a28a7b18143b244cd8a3a165a24ad2f701d900b6016896e82fb1be40be4491801a19fa221c2131375108e10a870887ff22ec17243db842e1d0415c43c78fae162400686ef26f21d04aa940878fae3fa4912879f0f8e1c6c3fd8005010d0dd62f78a3e86e717acbac43658f4a3b22175c7d50f990b862d184cc823313b41f68119024604748c58f32839303e438581c8823344ec08c8bb6841b313417541dbacea0eec8bd41d584ae2f4a0d2d63d137504ae0e789c68213143408485f113d904267ab8b0303b606940848a21147e2b64afd8ad682133d5c0d281091452279c94489c682133d5c581860b021229144e781cf28be5aaa084cb031eae04243f489e282132c0c751859f0bde5c7c7ab81a505c21ec4084850d00ee02fc078812b15ca075435b8c7283ab3d5c286810903aa06943d88b0315ca0834298859f0c060854a54957f1f7a0ffc62293010106462453387912ad2308411e8aac825703c405f81bf0f26157cb449035079e20fc42788b510ca432c4a68173238a2034a1f85b30e060fac24a84910daa13dc3988ab9062e04aa170ca3b143a2b1456390d513ad06960ed850d05c206945618f9f157d0b865128f9f1441069608481d503b60694581850d1eae0b848838397147e2b644ed8ab307b60f3c07880bf06c90b8657189df14865d2405f81bf01e20f3c7ae831b14c60e4c4c641a58b3e14347ab821529524a547de81a50356020c56a8fb52ad20ffca6a8f4f0f221cf495441db83aa042417081db06e60dd45618a3b143a2abc0df96c3073a2a321bac1db1eae0dd45238a2913c62b8c55d81bf017e218c1ce8a9886eb076c58183751396271c4ef89d5078e0fbe1ce89d086eb076c29c850d1eae0dd44f38a43139e28e46c884f7072e0f6c51b83cb1db648fc63e43758a72076c1b9974b0a1a3d5c07883cf06ea289450d84f707da0e5c1ed8cdb1db652ac2054375879e03c40df80bf10b50dce581850d1eae29145708a2715ca2b144f09295017e03c41e7839715720f6c1b2c4f719b63eb463e41db83aa2c0c0848f5703b629145138ae5158a27840df80bf1e7a5a2454b885f115a0b8455c844311610b860d994a883b7167c0848f5703b6291c5148ac72d02278a106ca4713c603c45638199034a065c1ed8aad295255a41e486b719b5076e10681db0eaa0b820edc7cb0f261d5429c974b0b16157c81a91c9119a16d40df85630a7a28740ed83eb1f7a286a106c7cb0bfe275c4e589c72a8e06fca6e41d5960614347ab90131ebe07544f189e11396276c4ef83cf2ce907562868f5f16063d5c0ea820d144228fc56c90d515ad08360ea8b031eae0834522928915c908360ea8f57041a28ec50e90d5158d08360ea87550a1a167c30e85bf20263d5c10682e193ce273c619420d8eaa162c1068a290d2659d2106c1bf017e15041d6817306ea521cab491f483ab404c5818ae114862b0cb408a2482131434084872309c6) (q (ReplayFast.packedGroup 6 0xe7c03884b7072e0a8403b8207283a0f5c4118d9b2e0236042a782d1068a2ecc0d78cfc80e3264c2dd8005001a169404390ed073e0e5c150832300d61dec03d86330a6a19042ac879d0fb2598c3b6816f076e208419a816d0ff221240058407275e50741eb85110aca24f439a8f7f00e2375c74383471a3101c61508071036616bc6a14071938a01c412f825317a501ee002800d0ef6264c03583230b4a021c1cf839705420cdc0b287390e621444381824d00f6136c0b99397146617dc4dc85d5109250741eb86d321d6030c4398dfa8187099406144db849a01ec191899302ca1ce41cf8397133e15d42c092b50b7616940dd81452c610936191899302ca1cc439c8511000a00342d2808721da09348358718849b0e7c1cb85a521da0934191899302ca1cc438187390a22001419b800d0ef601ac04382a10b862124a0e83d70c86216440784db0da5190e002800d0b4a021c1cf83970b8621242fb83231326059439c85110a9e190c0d681af261254a2369c07714c227dc518944114a5190e002800d0b4a021c1cf839710920f5ca0e90ed049a0c8c4c981650e72144439883370ef601ac2dd82a11a561c640028631046e159401f89a9116209945e94165872e001419b899300d60c8c2dd800d0b4a021c876839f05421f0432186a70b7a16fc2e085c30bee0ae4424941d07ae259420381a9140243a436081a70346059440787211a6e1b4a500c2a1000a001c9cb962b101d259638889648efb1dac3be82b893070db4006490d82b62e344f445af99fa0d1c6cd440392ce0a8a12dc403130616bc12d890c93e3575c7c3815a9307260c130825313e127fe02483fe888315cc29a844093fb04dc06880d70f792646150807723f90efe90883bf10ba3d6c85088eb263a26424fcd5510521272603b8a411fca290a0dec077135e0a845148d67037a4472313c00500ee288456983a71391000e001862693eb3a1c1a28e708ae30a842b8892093e70a8403b8a211446487450a49d993b228924f8cd131c4e0d14720499b80264cbca3e490d9c0e34341a28de68eb70c8c39c45418b2a15041fc86a128b11b6e3ad89f88caf14c48af44d590b65134000899a838707040e189e6893f1fc43fb8661000a00341b285751e2e18f21b2d0750846541c1b24185830a127a214c657091a1b6c001c90d00050186030844b09aa10a215dca29144a0aec4f349eb942a4ba44f349e989fa0a824c3c00507265aa44c349d9854201dc51089d914512486512892115a9259e780896705c9278e0ca959093c305e456949d99fbe288a4e8c0330cae12347b749cf9392279c51493f91441272615081c1139228fc7838f37224d272615092912b4d26ee521902715c526c63b18a26935b1d8c5704921854201dc4db89211485266e11e8a149333266415b83b31da926661d98c7a931f5cd44e6420f89da083a4c6c0af014a0ffa4b7c02312cf02c45f049438efa1dac01282b892730a8403b8a15136e288c8df8a2092434a4456d47ef8002290c55487ef2881246e5c28b65056a2d2a481c15b171a12da480c0bf0bd6250c95d83ed1e75237e49086ff23dd237679491630a02441c91d48d98776581489748c980ca018c6b2950a86872f0c5f88343180122ee108821501d9218e4cc842683ab075443148b196ba3e5470d44fd93a613f44f08585202a272a27ec5851396274c27e92e913bd13f609589d30ad245e44ee83bb2dfe276c4e3858502f251044e5412b825627744f189c70b0a13f2095c9e3138e16144e588b113c2434c09589d2916322c44f189df0f26271c2c289cb037e2c0c1d589d89163271c30588b113a60e441fe89d0916316144e5917513c504ae305812a83930f3c0e44585935a22ec4f189c7116223241b78399139a08041ea8584919322ec4f189c71aee22c245dc9ad220a26b42b489df116722cc4e989e10f9e22ec4ee90cf0dad22ee45989d3138e27842f688bb2d5a272c1c789d1216e1d5c49a893b1eb6239c1e191e113fd22ee45989d3138e278445d89da82570e3c09548bb8b161f3c64186d6916727843ca88bb116645744ed48bb93ba26b481589ca916727844e3920b0402272c8889210916320141d3420f8bd602fc107888d02e622d490048ad808a256a39fc73f092200943c5489f995a046c6234881ae8e26b4000974115810cf619e837c90e317449e58634884f109ca4847c78b421f1a0eac1d51c62095460341d584c607523e3c7c7299a191a431cdfb1b7e09745e2485b937e298241aca6314ce0aec51844b7896e278a03cc07907411db6006876d133d208e2d29639066a0cdcb1481330f3a45aa039c4371202240c44f883519c6030403947ef94860efc55447e98152039a3eac60703de4a82118c36104611f3603b91d28f771a9424a46c3918a1342352c6cd0d8603b22b4c56928165b4a2b4c51f212e17047ed92e32299149e02b802289fb409c4e544b7896e01dc4d644b7aea2272c3e884b709fa271a25bc077100a1a944e444618a4e1cd214dc91105a508c62e685bd0cde12da071c0e30a62487c5ba800511960b742e585bd12cd038e3dd8461007e038c04a823081c7038c2308569058e2d64a3788b308560a6a2b4c46128de118401f8569012a540a2b4c5cd0b7a20042b484612b8214c42ba87c70f4d11865ba85690ae611843f789931045) (ReplayFast.packedGroup 6 0x54c6a7416f80c20e8209fc0cf02de05b405b801513260b9409f8ced06123bf413983011c8906a64c982e4819f05bc0b680b7002a39b44c982a702a6033a0b7c16d016e005436a83ff055e0c8a019c2a11d3a3a3c4e8875f006505b60b68555007e00141418237036618bca07956a82db00540d98d72818b0a0cb9f40c394e60a5409183828163264c00a82a1110a3cf410c80b705c9005606180b1002a01841d982c7059a0b04150800500ee05b4062820b074206641bd838702de0fdc4818207036e06b40af9521080e0b8c22589a482df030c05883b305820b1c062820b000a01841d0838102da00549fa948e818b06cc00280c300c20ecc1d080b1058e0b04062837b275503160d781b3076603120b6c0c300c20ecc1da82c713260b04002800d054206540b683a1036606bc0dc92630ab205bc1bc8807130e22ba0b7c1950c1207ec8bd931100ae173c0388017011a26920b6c0c3016201841d982c70582001410583a106f60e041c3816d036e06b420384b282db0654061926303f60fdc2ac40c3802a01841d983b513260b341608005001a01dc0b68393018605bc14781a903a212dc424815b07aa588c0388759262d07461ea834a83530ecc0b7828f02da005403b839301860b3416081ff096e11b4a9a834a82df0e4c00a83b302da065416382cd0582156498f926303fe516c25b8689297a11b20b6c16d002a018400281cf137605b40028015039e17841d983b503860b1c15093871212189c4768fe303a205cc84c83932c521b8a0b6c01500c20a4c15d40b1802a01841498835002a001433b401580c20ecc16382c1000a00540d4835901620654b6f854e81630d64058862f093e18cc0d483b3076a00543eb860700c20b1c16082a1000a05b41b288f5074206cc0d787ab211e541c188825b0fee05bcb9b416d86b202c431981a907660ed400a86cd0fae181c1638993058200141c9945b05220cdc0d7808f02da1fdc0b7840286b302c431783b5002a1f5c79280111d82093a058c0151e4a004405893f307264602058c3b50fae0ecc00a83590d9a08e40d48061058e0b04002842301620f4c2a7d26328b60e82058c005076a005479295070fae181c05894472dbe0e4c1b24423884600141d983b5002a3c94a8387d70c0e02c4a239309003206a416382c10542153c12d442387660ed400a8f250fae181c03082c713260b0400287f70cae259a1b2c061054228c44fb81bf14c64e1c52f41a9802a1b3421181a9072615941e982388353108c1da87d70766264c1b287f90b7a005433e849f00c20b1c30382cd058200141d087ab211e3c941bc930902da1c5c39081a91cb5159631983b3002a4c7c16682c1000a0e4c1478337121a0ecc163839308460d9415081ad1315108e1da87d706ca018400a80052dbe0e8479280190a9e414c355842286cb005436683b5000a00343fb86610c7a0d9224fc0150d9a0ed41d98993000a00343be960c802b00141da87d72aae01841d983a10ab20a3c40b87a5066e206c30382c70542532c00a82e3248207ac24f4015876a1f5c40d94cb2a0e0014aab80610742156413c828f102e1e942be85810c0e00340d680150bee511ca57818103e61e6a00ac00507660cdc03082c705424c241519317002915661d9899305821cc2062c2c70d0100ce01988f91eda031210fc031043d153e00294852c92206211cc005001a07bc11c44db854201dc44a8aa686832fdc1a08ba88967067c3048bb8880f0a841e0cb6b16920d045904049809257221dbc6ff0ff50d1631d86330c9620da177c02b15e909562b79250849b228c9d041fd93323a0a0b7c2a1000a1a3a03dc323015a0b92030c06100f60e5c4c0407b80c20e7c1cb824d00f60ed40b7800519fe003403b8fe9074e0f54061968b1d1106f612a82ee80f701841cb83b300f6001400681bd03fa0f520dec0610f860e5c1cf85a5000a01dc3d881bd225e454406141bd934e1a5a0c1c2a107a644bc756407b876601843e18397073e0b5c03d81bd068a05cc0d78182868b01ec34041bd80f60e5c0028345074e06f21a2c061000a00340fe407b87660b5c1268061072e0e7c002800d035a0ed43b98fe900ee081c150807b2d1622ba126c3b500c20e7c2d28005001a0934674880702dd09360308397068a0f543e1839f00ee0edc0d7816f049a030ca4743b78b4a0e5c1a28005001a0a8440386e2868b01843e18397073e1694002800d054201dc9139179153a0f4c4038ce9035e09345fa832b135d093603b885a83fb3fa41da416f80c20ecc34c416d854201dc4bb41659b8e0d1c7234061876a0e5c2d28005001a021c1d983d500c101ee1508077000226bc56f889d15a5018603b8397000a00342d2808700f6030c4c9807122f606b403040c3a4b600044d783c115bd01c62e192c080c30e7c1cb87e3000a00342d2808700e212dc03d80c3032a264c2dd90ed054244ac407833702de1d1cb358335104618cc320879d03fa43bc00c800b03661db48b5858314f60384030962f02ca05b41a38edd18fe279476f416d9bee313c4f28df882cb2f141a38c0c81870654002800d0542153c7c183b705a2030c8c18165036600fc7e785270ce505960b2816d049a048c4fa424d980a30343148bf282db31fc1a28c6c82cb2e9c2598d18818706b40d78bb280f7001400685a5010e))) (q (ReplayFast.packedGroup 6 0x2b4c01780052dbe0ecc06480cf002a00340ff81950b3245dc9db89912c72003c72a8ccf05e205bc18f8e74805f0184017807b13cd00be03d8a25005e00140e180ad144215c44e78f0703de23ac47786011eb6239c18940ad876601ec51282a1136227ac064802f0b1e264c0278a292a2e202434888eb2c3e139c3ad407b8542001403b80ad00f6073c52081bf270e2b4c1da804f2a8101ee056858f00f60a840028763121223b4477869b11ce43dc0588a3f148a17dc4e48173213212143a583931ff228da058c1bf015a0a8448488ed0d3643dc03d80c9000a01dc1da80b112e2189caf592e903de2b2455284eb0f56187a058c3b50b1e11640b981bf121223bc47388eb1eb6001484c85f70e961fc42428ff90726409c55691e10c02077a056c3b300f60b444c98005001a01dc4908a4315b626b48138ae3009e583455483bf09ce4ce203dc3b31326001403b807b1242290c56d89ad204e2b8c027960d0fde58a40b9818280f70ecc4c980c9002a01ec348832307fe02b403b8a41016e070c15940ad81920ecc06d80b706460a84441805d037e053c05682b3132600140068077039e2b4c99c960c815b0a8403b8ea303a6214c7f188e711da1ed4484875715b901ee03d83b313260054064831f07fe03241d980db063e264c03b875b29e602b4398851100ba1c0c51e8a411476176c51c407b876a033c0d4835302de070c03d80b10a62166402780051f2a4fd41ec81d481630ecc0648a3f064602c203dc3b31326032400a807b00b906a60b780c9054201dc5308d7912121a743b1858f035a23bc52f8a652132239c027874b241a299a0d0c53b031104860ac8d6c819300140648077040e04841d38a23076a00140648077040e04841d38061136e2764514858f0f2606b484c874b0f6e415c95e4121834204840648077040e0ecc16880cf035211b42c241a9819201dc10381a107660014b6f800d03e205bc113876683430ecc1da8121132606840648077040e0014b6f8061019e0a840d48001136e26bc4c8834915a65834b1481c509b506a60648077040e0014b6f8061132606840d4960d2c52032403b82a1040e048406789af065622540e2cc6f17ee07c408b81ad043106a603b89f3136d06860e880c9876a048462380151ae6033c5dd83b3019232b408b83011abe001425b81ef1d8227a2064c7e3019e2eec00a8d730242311c0d082d11afa048c25b84c5019e2eec1688d7d0246264c6d887e3004e00546b980c908fe12346d2921f078e5832064c6bf013a032441e882d05da1b7c6af864d19f636ba0d0c9931b62033c5dd80151ae60484623813f1a9e06846d981a908fe200c4858869210209449ef93728353033c5dd8121188e1c946d581250916275a0d0c3031abe3ee46d782631ecd04860678015034204841d983b505ae264c3f18d731776353cac48db1280e1964437882d1e2506861d982dc824301dc1038015000a003415083b305ae264c0d081a9038a07bcb6f81ad02de074411c82790cc21f4cb1488af04b647fc756872103e21cec090821884b7005400089911c5108e60e88077040e00140e296df02de06b41d981a901ba068416b80cf05420a44b148239115e460c00084431322086408e8bf684730ecc16b8077040e00140e296df02de033c14881ad035206844c9940100c200341509629080e460c315806523fe473475688150e61074603b8585040d07160d684b703420ecc16b8077040e033c15081c503e2410c4578219023a0d045e441c58352068403b82072802018400281d10a6e460c0e282390f121fc483b8f1084731d0403080050bea4d3cb6387f1093a0d520e8c1a100ee081c00283a7054223ec82b8eac835301dc1038061000a06a40e883a713b107461d989930342001403081a90f121fdc16b94010fe206b48b788fb080e259c0db94f9262e56f403b8207032a0034b6f816f03a207ac2eb934708fa516c96286610e0d074603b881904721abc3308d82835306840028599035207443ea41a980ee081c0d6859922de56f40d083b305ae12dc0d480a52b4607463fb83b4835300141d3806103a206a451241d18b32264c0ca8015000a003429993d70b8624ca0d4c005074e01dc5118005074e033c0d483930702082c4df41a98b1e1d2c1508005279e286445782190f6e04847ee41a1835a06841d982d700ee081c150800505c625ec0d481b704b6074414a96df052612dc2a6811d26da32e214ac2a105c606848b7800506690a4e03080cf054200141c996df06f60e9c10586db13f5074612d82a107660b5c4bd801512fe01dc103834705e2074464d425b85420ecc16b897b002a25fc03b820705e233c40e8c1f10f1906860d083b48353033c1508bc917520d1c60e41a1876601dc1038005124e07bc1d381ad00c242644ec416f800a05ba0b6c03b014a149a067c00500c206a41d080cf036605b40d78015054235cc1d2837b06f206820d4c1b3002a0a2413b960682930524193416d800a5652067c0cf0366311a09fc015054e06a2067c1af04b6005405b813f132605b4172828903a2033c150800500ee081c6b983a50e820c440308d9d07420dec17f425b835e07440d9897d02da1a0210cc5e3054107ee39e878a83a305b415081af0eed04fe0b68015016e0a9c0678289064d033e067816d016e005409f82a7055a) (q (ReplayFast.packedGroup 6 0x2d4064804303a2080c65d821d1c31080e0018202843b000c17e8e2d04073f2424a40b58006032410180b503a2087418782f51d0108760018cd705ee331205ac003047603240b48df519b202d43928ecd107231ec47e96f08407050410182088433000c10180c90432095c658830f1be108660018cd5061e3b42104c0030431080e00180c90e4641120a0c0032e663a0a064c0c9028208e4402816900e2096c10e84c1000637d476b865904ae1aec10181af1da624544898d2710d223a4b3082090db23b6419f96430fc619843e18f7a84b7000c7d28df4843b000c10e4239800608ec38b81d30e460866a538df483a7000c10c41418006010c0e9814084330834b25820a8283010c10c40c9808603240388141043108ce2e891ea8433000c717941300be3df4a88956905d1050600180c9043206f44028169028208e43968df51dae300c76986bb280e586c433886f08fe239444c82032a9a08ca11cc0c9043205a40018df51dae3b3435d830310fe39841618c7a84071aec10141b180062ffc5fd8b910d7621fa0a0c0031bea000c02b80c9008605a40d886ed1dae0ba463d86bb1f764f6c28491c3008205020d8c00300ae08ec0648043100a05a411c8ecb0d7619ec0d882e918e63eec84084c110ce23943864239819208e410c41b1814a592c0d890048473000c0b48ed70d7621fc63d82c32ced03260018219008605a438b87230e4a4f7c6fa80c91da63b34717932918060876b2580571f760ba210cc0030f76000c1068219021e5444212878f2b790866001898d01da0a8c35c912523d605a4021820d00660684a1a821907420cfc10e847f2691086623c93f6840719ec38641d5800638ba0e9d3df1c5d074600187ba8343000c6fa40b580065b5a021c00303a61eec00181bd016a074c01980ed0152074410c81d50e6608e410183df0546190412d80030342002c021833c834303840d08263873203920d0c003067e0cdc526837d28fa068212dc00303ae011c44b4239ac9627e20eac00303a603b40de80b5006622ec05481d104060a8c35c86410da247ac10c825102d208e423f839901ca0cdc14782790686586c0ea8dd48473000c77f916f06fa0e6419a42198006074caec81bd016a074410c86b5047257c42304239800603b4054839929fa0a8a10ec65927b2087210cc1d30e61080e001810f040e328c6c982fd1ae900ce001803283a702d419088ff00062ce419041d1816a074492693e7000602d40e880ed01521c5c15186cf2b4258fa0e8c00303a20c840768717224a074ca6587de83a7000c0e8832101da588c31c91250e2e041c8f5824f03a507566de82f71be1074e9498e8283a3000c42b8b38816b000c10680b5064106f60de81c580065b620dec0031eae043c87f8cd883633c6c97f41a9808e256a0c1c42b075105be7bb921f04aa3e620b4c0031da905961368575088104fe0018b748207000c76640cf80064dea064c0031672213405a40bb8006363a058c003176102b69dd956c813b000c575407b91fe00b203cc0030ff501de0018d9680e3000c3a4406180062ce2028c0031a8100ce47f80ec805f000c601402d800602d200ac0030561003e00181fc800b166499d85768007033c064802f001e05cc0ff81950376166400182a100ee00044f04003819e032408a83b31326003c0b9802f03fe005416e82d102b6490401995ef032a06ec2cc91451eea00140b7828500c201f40168c89020607cc1da805109321f8c6da80030caa3c4c4858f6b05da2f5c71c864f1c8500161d9801505ba0b4406480cf005e07fc0ad800f02e6490401983bb020603ac8a28061000a01dcb6f83a70b4d014600287f10fee4c5c2b54033800a003416882dd032a07fc0308993076a19d40fb9311044a01c447d83f100f218ec4f84015805e0ecc0648005001a0c8c09f80d70406003c0b98033019200bc1d98323027e001400691830d8203fc10c82a1115e01ec1c0816f04a20bc41d980c9064604fc002800d001e05cc017803323061b040288993022a033c00a8e6d17c601bc6e8407b801e05cc01980c9005e0ecc191813f000a00348c186c101fe086415088af002a0bc417a8e16806703241d98323027e035c0078173005e0054002800d054200cc4bd897f00f619d41c482ed02ca0a8203dc0c903fe00ba019c005001a25f48218e0f13f9003e030807b005e0ecc06480cf000a003cb6f8033062e07fc1c9809d05ba056c0818005062e264c68180492a2a5154398409d819200bc00283b3072607fc18b80cf001a04fc06b86750702082c4fb402d98323bbc77c802d1c89000e1d989930192045400a8e6d18be399c246800280670324017800f0c120ecc4c98115019e00540028393006639b45ac8be31a2a393c0d882d11c2e06f46e8403381920ecc191800f07260324017807b0c120ecc4c98115019e001468e8e9b16c606c435f80ad05ba3e0c6748c6b013a00ca056cbef1c4a0154105806f1bc1003e00780b1005e0ecc0648005132600340b78849063e05a41ea8759015902c601780c903fe340a007c3b3005e01ec06780c9000a07bc1da800f127102b600a8005270627fc0c4400f800a06540ff8c890c12264c00a800d0a6258342cc9177276e1ea478480bb001e218c2e98c410ef901ee01782a1000a01dc1d380012dbe2a9c03089b70692) (ReplayFast.packedGroup 6 0x8ec51c836f0786169c2c08ab88b4f2ad450d85e10ade2adc11d8a3912622aec3d581bf076e1f5c83c8aaf156215c6b9d861e8adf15c42b78a9e8ae30dbc1cb8a9e8adf15bc7ad823b1436459451c456f91d6213c55a823b143628e42f08f07037e2acc1ce856f216a2ae22b7d0151515110e28883230226110c39a448982060ab4244834089070e7404341db8906076c53089f710b628c42b78a510ae2298c48488ed0d360f0c2c08a65009e297c87b838f1495160633f89088ae315bc1cb8a508adf120c4fb81db10b628c40df8a610bc225e484483c924da3d6c52f88eb22ce24242c68a630f0e2962241c1db10b628c453093fb14cd076e24189cd0ade167c1ee8a5b03b629642b88a650be6186c857850d146240ec52e457193ee120c1ee898f0ade15c49898a308ae327dc10081db14b20f7452d856f100a182c1fe8a4b2416297c1dc839d14c5076e2b791430a3e29942b88a630b0218847af85c314be169c0ed8a308b4f15bc24189f721aa27322c0c9f70ade450c532857114c6120c4e6820121aa28c22b8c9f72286299428f856f231e08041cb8a3121a62942241d3630a3627dc2b78a5b0a4a30f4102918f14be29943e585ff14c650e43c981c10b16120c49287b68adf14b40de8a668217045423f83270182042a2b5c3ed076a0d022b4c7270ab10d1e17f83470545159e036802e8acb390c21b8e388247010c09182ac877f23ec1df4559868200bc21a8102838f0ab40e38123005d021e00685a5010e0e5c303839f06a207bc2b496cf09aa07522aad0910e261c3c323454f943a000456042dd829a0b722a6c14d00ed150e10380768a770aa4451800e8a6f084410a80128a4f0874149449f91863efc24f96b2884f0d9c21381848527010c14981a089cb5acc016434591460aa2001c0030689136e0018bfc87cb000c1f24231800608c2266c003117513160018bd0896f000c46f437d80060df2259c0030d491016001840486e7000c1b940cb8006032a00dc0030035127e00190e48933000c8f343f380060fca24bc0031155125600188a68917000c45f43e980060fa20bfc00302fd0916001824488fb000c27241f9800607e2230c0030acd0f1600183c488b3000c4b0444b8006225a0ebc00303ad110e00187148883000c266443d80063262211c0030fd9105e0018d8c880f000c36e42a980060aa2201c003125d0ffe00189bc87ef000c47843f1800653621efc00314f90b9e00182e687a7000c3a743c78006231a1dfc0032c850836001820c876f000caf843b5800654621d9c0030dd10ea60018b568747000c43e438980062f021c3c0031bd50e0e001849486f7000cb394379800631521b2c00316890d8e00187fc86b3000c75d4355800631c21a5c00319a10d0e0018eb68683000c763433d80062fe219bc0031cf10cd600188008657000c3ff431f80063b2a18bc0031da10c4e0018df085d3000c174431180062f0a076c00301d90c060018eb885ff000c69342ef80062cba172c00315e50b8e0018b7285bb000c59842d7800639f2168c0031ba90b360018e7a858f000c5c842c1800632ea15dc0031ae90ad60018c608567000c5f242b180063352157c00318490ab60018c7a854f000c76942a380063b62150c0031d4d0a560018cd885270ad40b4427980063a0cb418c7a84bf000c408425b800630e212bc0030c96125c872423b956a000450d422180022b2a0d2c00316ed004e06780128313000c9d04039842e260a01acfb312860e82009c0030072004c53e82170879004e00185f90dfe1ffc01c801308fe398400187e302d61fec07682e91a4e05a46fa8659100600d44858869060a50841108cd9067e590c6f696291c5e0e5c10492830e7d05ae0018ebe81f7000cb3b40398072000c4a8843d07aa0e3c0064039800617e437f87ff0fb61fec4a882e901ba03540768039199a1c641ec862f0c7e1c9420b801d0a86168c91d4039800625441ea86ff05d203ec252801301ba036c23f87e302d605f4184830300060ba411d8039127e069465c40398072062211dce45034a33b20c4c0030cb2200c485886904420de4b21417d80063b5a0b5c0031cc103ee00185f90dfe1ffc3ec87db01da00745e083210e5e4ffcb3b401380061bfc1748013047605ac001800d0c5603740c4877301f620da0b5c00304761bfc17480ed002603740c4859902fa0c840b583a10e7e406a126c003203508ee1b1816a81f71f6c2e381890b3205f40cb80fb0c9505ae00183b68027000c37f82e9002605ac46e87fa82d706b400186ff05d2036c4cd80130f9a05ac11d401380062544009401f941200045494013800605ac00986ff05d2035406d824d003e04340d6947c803f000c00f843c849b000c103823b87b20e8a11cc0030f861fea10ec0032429086600192150ded080e001824c83fb06f409540c9877a26ba05ac0032b5d01be00181fd2b3a2baa029c043000600bc12c8e2e8087000c7414033800602d4064804302d237d466c8c0300660c9c0298ed700de23c410c8e2f284e2072037c0030d760c9c32c93dd2c3621b423f883b061239841618c7b131e1a7a029c0031806014c6fa87230e4a23c47698ecd023e0bba019c0031bea02d460180c919b2014c0b4820d00663a0c12f811d00dd02d605a80430406000c7178273281a0e0440e42038006))))) (q (q (q (ReplayFast.packedGroup 6 0x574465802700a21284071852b043703a400a419b90261d9a013c05102ba19c4035800f04d20a0446982ad03aa00bc15381690206009c092819a82bb0144016406b80a22114035851d09460c9c106406b80d6211402881db02ba14ac016813f09350576072821b034101ae422805103120144451882a80a312bc258806b02ba3dcc118884505ba05344208050862b15fc5dc42dd908203b2118c4b102ba12bc7b9806b064a210404e415d82ba5ce4258809d02ba09f4422415d8962011c23084b1008e04ce7a6806080d712c4035807101c714c40718f7480d712c424e84af0bae14ac465891b05ba14ac465891b008e0d947a683a8807b0e7c08980790ee210c400683a3007a01ac1918443041a33a411b9713000e002c0ae943702b601e411887bf04724734b668730807b0e7c0ed8431010e04ac01e901122864414581823b07b243fc08793f500da06cc5ce403d88620e7c0ed85a5022601e407283a3070e0c5401e813304720e5cb1483c12a161312099c39f070e044c18a803d03b610c403c8773272e08e41cb8540807b044c03c8773086204cc01e81130862039403c839703663eac1d243158862021c09583150a85150612384c4870f0e7c21880870256044c03c877119d208dcb898239070e3e0c98d8315040e4f921c3c11300f20e7c218971303b6021c095856704750dce1f2838680d7044c0354315872e05c41b985a701ea04543b484ff0e1626bc1e5839f03b600dc18a87c910f60934417854f11024bea28dc9c127a5143e1ce810489ff28a40008ade88e7024411d43c3adc222821dac45f047500e631b82110c921e1401c43398b7e174419541dd9b5e36ac2198da483a7025411d4025804a11f20e4d0e1006504be406880b0aa64b2208cc1c90b6e074a059c5170165041608c89df025e04145218525136d04160828acd01f204bc273811913be289429285230a3a2b6c11d8ac30bc21634b0191b8825f04145668a25025e2b8c5b883b5136e290c0df81d381f207248ad83ab0b6621842b086c2825f03bc4db8a4315b604bc0ee83b7158504be097836f15c204145668a2503a62b6c4db8a4301f20f0c927885d1eb63f8c850900b11d63c1c42541dd820a2b3407c8551249d074e08c8dc8825f2aa40828acd0232277c51289a3025e08140ff81d315b504be5548105159a04644ef8a25134604bc56d89b703a7290c07c83c922ca1544561963715aa145c2ab823a825f2aa4570811913be146c5619209020a2b3411d80ef20062b8a082c11913be041428781dd020504160ee8adb08e6074c5218a250b0e23cc554811913be1444097833904762b0c082838f152911ce0e98a4308e604bc11d447395aa07740e98a430232277c512954f15b617842c6860f11e62aa4239804f22822b82239c11913be553c56d858d03ba28942f0860f11d6074c521880915c507760ee84e7076b0464b4689de83bb077411d84e715b613d42c68ac3067328940e98a430232277cada88eb1eb60ce41d6c0eb249d0ce6239911b2a621c0c7f08ae283bb074c0978a4283a704644ef91bb136d04be0978adb023236b44ef412f88f204644ef89a3025e319c35486a10e0d04be57190271449046651289a302322b6c4db8a43037e0ce409784e709f213ec561823b085a2b8c7fb968915c23d6c2a088eb1e0e2b52097c119136e290c5128adb03a60ce408c89b7022a081c0978ac309fe36aa097ca25023226dc52181bf15b6178407881dd067202fc097831b2afe076a19cc119136e290c0788115040e2b6c5128acd021e13cc4448ca70672145456190fb0aa20bec91a4339944a04644db8a4315b6074eb6d823a8233046408a8a2507ba2b0c05f83391486074ca4e967f15c10ce61008119867204645664339867244345614339944a02fc2868f5f15aa0eb4904823a823304649558ac2823328949058ad50bce482411d80ef02320ce457141d387ba2ca456141c588e6492c11d41bd89de08ea077c52d037900ce0e2858903b65c0c1da823b02c626bc01985df090626dc34a967109f613bc27a85850b4e4e3c2a740338066120c4db4033876a058c51185ed0f9e08ec2c89703135e16240ed86951e5a249480587eb0daa34fc569879501de1d2c2d7819521b6166493285c30bea3ddc5608033299207fca3583230f72074cb3345afae0626bc1da81630b12076c11d801f010e26dc34a8b3b0eae134c5114589ae060ed411d8399003e021c4db859102c626bc3ca8b3b20be17b451143b5a20a0edc1e983b5047616bc1a0800114420fb42a743d38fae162400683d28b770c8c39a45af876e26741e983b527e20d022d3c221143d08fe0ed84d5047d15be03681da845708ac106453f8722021a11dc53f13aa14b411d453f8b4e08ec3058a1b0a7e0ff41ce8a8a8a7f2adc2d38abb0f2615bc5598a1b0a7e384455c453f8a7e28e4882823a8adf08ec2b785bb0476441c2d78ab90b4e2aec2de850d156116f615e8021156e0e4454f45bb847616ec3c085ae8b7720c48838593298a01e425190368b5f14fc51c85a7074e286a2d3c23b022a06f229fc43f143606fc29f823a8adf0f74557453f90ba3f8c1ee9135155d08ee55a8a1b047628e42b78ab70b4e2a7c9578abb037e2624b1a916514b23d6c475959f15720edc1e98aaf156614fc1cc8a8a8b4f15bc55b8ab51436) (q (ReplayFast.packedGroup 6 0x10ac24c80271eed00ae329802b07e90ac61588437069506c60d88310863f0c7c0ea4143828601da18fc72302fa0c3c14a807709ae0c340b5415b82b62e3409542e18d2a04120a4c14905a50b7649b8f5f2ac10b6e19382da859b0b3416b8433066d0b562b48498853f117c14f428b8a4608ea11bd47d1049084e2e6846a83fb0b5425c41bd883a08ea0a0c14103a904ae0fe812b037a084c27e83ee84270e5c0dec9c713ba04140de88b3009e276c34e86d6837b27744e38585121223ac7ad89cb037e42244e941098426001c008805f0f7902b605680ef0212289c5678add02c61c5c2888a4506ba0cbc11d84f512be23b47f1947306460e3c0f788d924e60c7c17e82cc821302b407787ab076e0f4c83c835d15922b2c50f82e10ad608ea056c0ef0f5608dc83a87031f1e1f5c30081c307a60edc05681bd148225cc4f38a3f0b1e53a42ed88ed021208ea0dec2371f1e0edc3eb83d30386180405681bd1446163c2ee82dc837b08dc1db83d31f1e1f5c0e18601015a1eac07c81bd05162674569924f021221720dec4c10ae102b63d58a3b143a2b04ab8828b037a02b211bc2370a42058a11bca27038229141b28ac507ba2b742c785e1046e1c1485d823a86cb29142968a270bd62b742c782dc86bb1eac1ae8abd20f22b121aec3dd076e2b7456782370e2e420c1f98857019d0cf697280fc85170cbc0ec828b0bc2163c19e8abd01f246c4927433d865e06fc2f0858f05ba0b82197c717114a10742e5908685c317842c78995159e0f4c56491a70213148c7f1869b28e643dc191892b0212039216ed4e9053b23ac4768291a21613ac07c95e12b0641b4263428b8f5628741458a270fae41e40e1832f143d0a2e4ac87ab0c0e567c47588ed0332442c14585471f32287c20980f92b050a2ea918a20846f148c3d88607076e08dc4ac8a272b3e23b4477809101661a6c4739679144242cc1f595bf08bd08de303847f0f62182c1c7800d01ca02cc34e8970823700cc9af89af02e2046c511823701ca021c082834901362b4a08dc11b046e021c1d04237a6be05c4025415d8d6242443cf85a1175a15543bc87c70c721eca08dc0010236289409ac39b010d046e9af81710236049e02580e482374d7c4d78b3b02c60edc1e982e08213044c1e1873481fb0e3c072408b807e575c8c4862f0a5608da044cc8f0112046c0938cca8113485c672406b87ba14347ab806b011203f404581fd05160c8c106813502ba051c38190132566041408484df0b7e0d92084c1051ebe46ec20e823b1b2a017451d8a47147e4b3c16e8a868117022c11d811501fa0224035850d07ba04242cd841d2cb21062045c42b022a03f4044806b0a1a0f74148808b2d7a042617492e30211022e045832108950a46044806b0b2e00b207ec35d01fa55bc148808900d614341ee837511fa1c8c19e832306420a74017433d84760fa41ff93b9001210e4219840b06790dd607e806b01121c441c1435d81fa55bc044806b0a1a0f7420e859b2ac6523478c8047041903f6148835d0a1a03f41c3810886bb16fc452823b0a1a55bc03583dd0e5e3fb42ac40fd80d614341ae85bf09c203f41ae85bf114a08ec2f985d9237655bc0358f5707ba404c082805d1b2a28ec52383751b224b3c2ae879311a2183449d8691235e21d21aec06b0a1a0a44044835d108616ea1aec4dd09c215b430e8143026e0832148c50d220e022403582e90a1a0f74148923f008e10741ae429d83fa15bc11d4291aac608ec044806b01da00bc1458323064215bc0fe428b811201ac0384089811214341ee829d0bde487c148823b074a0a2c1d4832103fa159c0ed43a9864e0a0426d4089851607f41d280890a1a01ac1148c7705cd0a2e28683a5011201ac1458e5b05cd0a2e14e85bf074a0a4411d83dd0bde487c286828b02860ea4270428b874a0a4411d83dd053a17bc90f850d05160ea639184da874b0a742df850d0752137c21283a48753015c1d2c03f052201ac28683a50a5a025a1d2c28704fe1ce2148c08907ba0a742f7921f0b7e01ac286841d0b3647d4452845b0e460a42044c3dd053a17bc90f85bf011247d49b4956281130f74286829d0b7e17cc7ab823b074a4da42708703011246ec0a39013020a017451d8a47148a16e41ba40898a1a0f741d2806b2d665af41698088874b14b41ee80450a1a07f4b5980e105a602940654387840218821b2d1bb1ebe520c02e823b1476291c52285b9147d0b7681191ca853f136c11d4291a63e0b9a147c13701c101ae14e806b051e1c6c2868290851f01ac147850d00d61c6c27183dd26d20a2c09e85bf09ba10942838729012e00fc971810906f50a7628689ec8523141c11d83dd220e55ec2ac406b8a1a0f7403594a90476441cabd84da8517188c310856d2b0908c610982110435002ea8a800b046e0d3ca49421b91ea0a440ed415d826a051cba241338d8e0a7c46b800900324d0206fc8a3022501be3c987550bca1f2ca3391e280d714340d9828a80a3014437284b1004e0a741544051804e003c013805101da1294426873480a31294013806f0e69009e01380df008e029c0358051108901ae06f804700d6153409940df80d6009c2e485cf0b86086a035c4b10dca1c7c14e806b108a09a407d406b853a0622028c32501bd009e01380510406232c1cc806a804f) (ReplayFast.packedGroup 6 0x245c8418573158a13d49e18e4b177225b47df8734825b289c0568add02c629140438ae502222aac0cc80690f460f3c0df812d2b6a23ac7ad90392b0e5064075853c825b289c0568add02c629140438ae502222aac0cc80690f4606fc2a98587075608e456b4111944e02b456e8163148a021c57280f1025601a4a3c92690b1a506411d86b118cd03c651380ad02c629140df8add0bc2021c572926f013e52c41e7855f2d1208ec5678ac511d6219478d894d0e0604ba056ca2700d2182c043882880d3021c57281050f2602b456e806b159e01a408e852507ba2b14234806b0b3e08143108d950b865adcb339419077603aca5b8413082a08ec04882dd261d01a60958a27015a2b7404383dd158a01ac56784ed017e3a8c572806907d6077cab34069944e021c57280ad15ba01ac56783dd158a04ac03480f109da50fc0b990cb0222213a078c0ad15ba021c1ee8ac500d62b3c234812b09da2b94082879303c101a60958069015a2b7404383dd158a01ac5678ae5020a1e4c56b80f10476147c09641e18b6e3f42096c3870b865adc1dd948880d3289c0568add010e0f74562806b159e04145728a45111a04b410788b5119a01a456b969921ee14a42c583eb296603942cf851f071e1174555841314d1077e45a8111a21653ba078ca27015a2b741ee8ac500d62b3c27680bf176e513c48040ad810e2b940828793144e00042f08a4526fa06fc47580ad1eb60f3cb44842f0256047474440ada03a3d6c513808715ca000452281bf077620340f0870328320bf407580f10256047428590830a2208ec56284f51d29021e51380ef15ba058c2f08a45037e02b408881df010e04120efc1ef0776289c0888a9701de058c52281bf15ba242434e88eb15ae3d6c84481df03c22aac0c580f90f5608e6a6a8ace83df289c08881ef01de058c52281bf15ba08e4082890911d63d6c8449171155508e604381118222289c0778163148a06fc56e90891eb623ac484823389060412056c23b0b1a459c4758f5b2bca289c0778add0bc208ec2c6916711d63d6c0b18a4504663b3c08280ad087e04aa119ca2701de058c52281bf077607840788483025606a60568104834300cc100920882bb0574019417d840a04aa0b4c3970209057638b82331231037e2109490807b23649fa402b868e068200ac15d01be08e4398802b002a00f43ba839f25ea100a0aec015007a00ac3ba80e50ee6047416182d3002645bc9c183be802b037c015877502ba04740b4802d10d600520b4c911093e01820aec5271222003a06fc02b0eea044c0ae80df0a4e167415440df81be044a0aec11302ba087406fc11d073e0c9a015c07902261bcc06f96b301be01e40898169064e1cac394828904e200aa0b4c0790226149c154839d0b39037e03c8113023a149c0ae82a901be01e20aec39d257d054e2d1823a82a3047438b935d1e72144439a865f10e1050e14193a8824709dc8fc4121810e0574019411d864601cc0a9807681f7169446440e785e20bcc5d040bd85622e8a05dc56517ad02c674584371d21029e15d80b104ca02ea039c0a700e602f4073829f02a206a4b5940e7814e039c1938275063d039e039854d014d01ce00a802d017a01cc0534015817a029c00a80738e561ca414f4015817a005414f80a70e4a05a4073802f00e20c441a082a7055a07540be80730cb5005600a80e7014e199414083272bda07540be830f02860a52073c0a704d212fc19380e70242029c05e8893053d039e05380bd11261cac14f40bd81f6029c0738327017a09f401640fb814e009cb5980e7817a029c0138325108a039c02387e900c1039e0538325108a00b405ec0bd014e1cac01387292bb6039c19b921f0311039e395872900560a9c15681a5020600bc21c8125047604ac12a8595064a0c5423140bd814e02f43958729267902f62ad80a70842107c223841d088a3524015824b052a040c0178325023e04aa053c0bd04ba099c02384b10ab619a42088595123e039c05380ab023a0acc2bc841f088e03eca238122856702f412e826709625acc2ad84110b2a04749a6933d1116087208ec0bd04ba099c2ad84b10a460472133c26704ba02f416a823b0a460acc293426784ba02f4095826701960294487821c84cf097434980bc84bb097409583190085097613380bd04ba01442ac852704760ace14f92d91115099e28e825d817a07b629393b1013902f605e800e824754cc38040fb8b821b143258666817b0aa407d80bd0246148c0f6823b0a4e3ddc16a412382be21dc39b40fb817a235c393815e817b04ac091843d058e03ec05e80c102d228740f6c4a30e4e06a20d8c515047504760958043005e149c08e88ad052906a628a8499047503ee15982b7058d02161b08266805701c4015823b054e00bc21c810280e30a9c017825d03a900ae215829f00e204541918325108a0a9c0d0802f00560752038c071064e04ac153802f03aa040c09282ad05a60b6c0d0932902d101c614f8321004e021411d8f7700e2002402380fb11ee062207dc16927720fa41ff8439036101c67bb88a900e1021614f8321004e04ac19781a9082e135c1a594eb0b2a1004087963d010a07b41f0835d0e3e03ea1aec27d05d10d2e1a58007001255fc086434ba43e573c03843378f22573a197c12b005e040c08f82948623))) (q (ReplayFast.packedGroup 6 0x2de20afc11d0761021e40283d7010e28dc5208799079617842c6815f004e0054089810502c228ec27a92c70e06367410388750d2212020b0c0270a061414095820709f636620afca371482499c0344087900a0f5c0439175154d021e1e781bf0bc2163493780872b6a51e409580270a0a23ac550811d0a2210bc742415b95960884551858d28f228f20abc3dd00d62af40ab812b150a081461e810521562b241dc806882af20141ee806b157a13dc05f81150856055c10096092692482c5648a9b14e1055e1ee806b157a02fc08a8aa307961e640a890ff147a06fc8b2818f24663d7442f82f7224505463e487cb00d2009c2d8413589da53ba090c1350241050e2f692dd0fd6153c36a807d052504663858118825f03ac07a8f2f0b4d044623f811112e20d241cc8a92822343cc0c392e9152503861cf810481bf144c11d40a599024a6c66f4089804e192c2378334809308a4012c15f0255006690f804d0ce24ebc7d9848504fa013433893af006a00642e3832a80330014108804d0ce2038c90f8f77275e3ecc24280252bba00d4024801907e20b9c3b583932256029436692a9011102960268671243e4ebc01295dd006a50ec39840899ca21df200cc019014a0a3a00cc027034e3ecc242826b2bba50ec01a912b042251a4044801908fa16547d3814f01c102267d98595004e008c360966f01565004a238491083e5b04342873080930014026921f1eee19c49d78025006a16547d984850422009ca4391770376008c135827d00760b24a4d89e312e900ee173801702b500d60138112804b06b490f81811e8a3ecc0268671275e12147bb85950422001401a8011009209ac13e80df2e3604ec1b180df004e44940124035a43e3ecc0268671275e12141088005004e061413e803501a24db49b5812a806b009c0ad80af004b044c173400580820014338921f1eee4ebc7d9809509090016020802700763d143369191275e3e2c04a84551f6644ac0068025000a1bac01a4025a2563ecc00687db006900160138fb3001a44ac0419143011200140128962800b14c42bd8005032625bc174408981223ecc00685310106500410392a101a61e5c174403b80f2556c0d79098804f009c01d8089022204ba01dc1511f7e01cc01d8143002504be013853a82230cac3ed85fb013900ee01d96b2819f2f74219843917b5030e7348e65086a2f7a01dc03b0186051c03940b188be08ec067811101622faa088c43308722fa2067c45f019e08ea061c1510185034e0f38110819f3a445f684351d19030e013800f0186009c04e40c38112033c06980c2819f009c0f6403b819e009c01d81610525033e6b6803b82ae00ec06988f700761be4039812f002500ee0ab807300760b3c0674157804e055c4da4163802a04120b0c6170112230c19a896b07320e7c45e93170e11055e01388a32d6905460138344825f023c4a9412d8946573a05bcef9183210dc7774027823a0c9c078811d004e022409688c3016d04b600996b306e504460f481eb0a6502de451832a804f04441ee8111016e08ec08e812b09e213ec04486f3004e3c9c5654111816e08ec08e812b025e02dc11d811d025613c427b806b1579030e420832a816f047405b84e7064e1bcc01386b5230e12e422f847712a902de08e96b3016e1f9c15640c1943a13e451140b7823a450c19396b3025602dc06082ac816f2b04279957f145d0226061811d016e022408884e70e710446088888f00e5030e04485f70bf2044490f80b709ce17cc09596b3025e08ec007832704fe030a044c5f70bf2044490f80b709ce17cc2df87f3025a04acb59812f0476022419394c301870a0422f40898256487c27380890e6e229444786b5046a030c4cb4089855221dc044412f89f613dc560412d822202dc096812f0506047415484e7135504be088812d023a3bd4154412d82224ea41418072822317e40968111025e05440a6821c82a304741a6412fad66080a088c5f902220a4a096c527016e17e4096811d02565acc0c482c5113d04b62fc8111823a139205bc111016e04b40168103025e052e039815704fe0c9a097c111025a02dc007412d8206044405b8073025a19ac0b0412d8e560d32088c2ad0bf25acc039814b020503c613f807280bb021c0ec823b00d20474b8288eb1eb6442c02e80f115a228a407c84ef082a46e42679235158e0bec183830d0a3a331c72592e71c3d03c60348483020a1c14056ca1f22ca073202ec0690476021cb8288eb1eb61444056916500ba041407895ab05d503c611d970511d63d6c8b283971559017605680690476021cb8288eb1eb6459402e833d1559017602e811d01e254c409b817f02a103c638b80ad00d208ecb8288eb1eb607642e880f101d6236491a40f18ba21c5c056806904765c144758f5b22ca245c2be881f07761602056c51100d208ec043970511de239c47588911eb604744ac8a2905d61c5c08280ad143a46f451085310b3203c42df8111142a510ca8384d904b504462cc823b1676063c1e4922f1412078c0ed8765030e1e0c07591fb12d903c61d69530815b01a40ce83f2810f01a42ef83cf03b2070c9fe4069944e021c5728069015a2b740b18a45037e03c409583cf0b4a044455587a3033204b411d858d2b6a23ac08e8f5b085e40e4ac38703283203ac18486050a22) (q (ReplayFast.packedGroup 6 0x3f604a80f782322902077c7cb0e1602540008ff71b5225cc28b80be81732b4c56c80011fee28fa037c00501720e5c03740bf8a9e28ea037c70b023a04142c587550f26255c03789470daa239c907958a8173025427f8adf148e253c783409581de182c00283fd01f9023e013849480970e5c00240379192092a00fc1191475001600f80ef000a130400f852d02560f742cf804b0402582489c934900d23a8c01b8aa1155a0af409a81051182405c05c8aa4806f007c025960904020014260852d02560f740478ac702a21d7401b894903b62314b07823b0a3e02541cc8f5f186d023e00f83dd0b3e012c10091391d460014260852d2c124d240ca812b017e023c9058ad901ee02e446040f789da44e403480f50c06132cab2823b0826147c4678b05020a160c3aa950d191902e627680bf08d222dcab3849307d61b541f6823b0a3e30fa047c151026a424c3ae404b800a130400f852d02560f74087808f146e291c51d804b02a2147c7cd823a811f0014260801f0a5a043c1eb812b07ba023c1e4925710c2231405c8ac70e16054491940b981ea13b42658cdb0123147c11d408f800a007c296812b037e03d41ee8aa1155a17ac234870b02a21ab4ac3404b87ae03d451b8a3b077a59f200fc01f009603da00fc01f000202e404881db031604140bf808e81ef007c0008005098203da048c01f00020014260809101ef43fc04340918172062c00f800112e6178408e804b020a163c047817522ce039447788e7245e3fe4796823b0e961a442d180910a4618b412a8fa700e6119445088f5259e08b41a786352b661dbc3a88732811f02e40c5801f0bc2000400283bd148e407c097404b8172007c00089730bc2062c0028015090601a41de8a47232a1e64aaa91d5129628ec11d90410a2e3c1c51f401f8172062c002899d148203dc56f83cb025e251c4a488e710f2007c0ed83690256012c082839d02c1012e3d8922f0476012c1d0401f81ee02e45208195133a062c00f812b03fe0e7c04791931912041407f87a915a60d24131401f800a02e40c580f715be0f2c0978949118a2904010960f0a9e08ec28a80950d6a117c7b8805107f211945698941003e0e7c1a4810481ef001405c8a41023604ac07a80330b46062c07b854f0bd602fc08580950d6a5a544278855221622e428c410b8172290408d812b031603dc2a780bf000a03d4260944d0222293c08541118172290408d812b289a062c07b854f017e001426080f50066168c24181050c1201a420d8ad30a62542c085c2c126920de207bc99d090604143ca80330c120edc05980691c222b4a05cc005037e03e405c812b01ee063c1e481e510be2194473894d021604bc56f8483020a58d40ed81110e06055c11d859102e6098a0abc1db023a148c9924111837e03dc05c812b021600141e480f9031e0794432894d025e2b7c24181052c6a076c3ca8861118a16b411d85a302224d34560841308d21342097c70b2145042e1e481bf000a03e40c781e50aae46a49368551023208ec08287610122120c97e8ac681ef02e409581bf000a261455385e102322ab42418105121223ac476829115420edc034805d0122145c0398aa50d6e235205cc00501f207642608115010f081cad44005810e08ec0ab815b000a2b2c1108aa315a228f4a3c8ff70b1e058c0344005aafe00140ec81bf07ae02e45538aad0bc23fdc1e78069002a04142d4937d025623ac08e8969294a10bcb97903881730764abf81db2c6a08f41e480b902090016abf81db0c0a168c0c5823d000a29041eb8a47077a02e4082810b01ee319a085c2071ab22cd4a8540b9aafe107428486b12dce3bec103940d1ab10016abf81db047a1074284817109fe057c3cc83cb02560c6c085854f000a02fc08286b11df602e4a06916f18ad042e78d812f0e06090a002c7b12afe05c40af812b09fe065400084790c0a168c2a7810b004e044c00286a10df614d462287af00f100167de8005254d042e05f81db0f620c6c1e5823d00d25d5c1fe96750216251c0728ad311ce4174298818706e224a4a85832923c2315c712874b05a60db20adc157010e08ec2d1860702b60aac284841d085a438448c957f0b7e172c0ed950b0302062c11e819d0236153c0959659017e0de20cec18b020a29044b9858f12120ecc0ba88ef00d2039447395c31ff2461451f418b935e28da0c0d57f03b6246423d85cb21c203ac155810508f2168c0ec81bf2c6a261455391a9031631143d286fb18ce538a0adc157159608845518a3d0906459496f810482af021c11d83dd00d6450c55e8069241214b4100812b2d0228f2043c08702ae056c0358ad082b703bc0abc08702b6055c2c8823282af021c0ad842b02ae06045208aa7159606fc1e484830e2e0414b1a916503b6217442f8fe32142239c0b980e506b601a40ce8b9500e6070e047812a833b1c5c1ad80690642088c1e34173869242e40b98ad28303021c0ad842b02ae06045518a37033a5b6c095419d8e2e0d6c02e41818bc2021c0ad842b02ae459c47588ef1eb6239c8b28483020a48bc0ed817f84c605d60828679167628fc0b9c3d300d1056e215815715be2ab40ba8a4682af00cc27f408782ae021c0ad416187fa007a043c80507aa2014043800107fa039404389af079605c40af812b0732135411f81050b4a) (ReplayFast.packedGroup 6 0x1cc0b08113054a241c0e9810300c202ac27d84f10e3e13845654199815205340cc80450d7906667df807a8323128c206418f8002288a0c6c0011439029e05493e88117029cb108251281a0e1417781b90115062e000842883030474095817f88b200920bcc1bd01ea49c202cc059012d02e6085807880b7016c2c18097017105de09583b482eb19b407f41738096160a08ac15302be06ea04bc115012d05c608a941e821b0454086416b822a081a0b0c115064d04ae145812a8127024c095415f88e604aa06dc0db0255056e28e812a828b0514095414f829e04aa0acc159025505360a6812a826f04dc09541578a4a04aa0aac15502550346068812a81af035c0954147828e04aa0a4c1ff025504f609e812a823b0474095408b84da022a099c2150265050e01381f882433e5c09040c9819244ba09ac53704ad036632280d8825f1bbc1654003804e000a093c027096d046e01389c28233042c6cf411384fe0522088c03500f1006e013801a821f009c1d1410b804e1bfa04bc42b012d0406215840881ff10ac20740fd8856102a07cc463047503de22e823a81eb142411d40ef889e08ea075c451047502fe1fc823a8173112411d40b3888e08ea056c4450475026e35a823a812b1ac411d4093812608ea046c6a10475021e354823a8107115c11d407f889a08ea03ec455047501be041823a80bb023411d404f8b2a08ea025c421047500ce20f823a803f009c0c8400584a20632000c00500d2007c000805d146a0254520804b25ca0412002c005072e007c0008095000a00cc520804f148e178494b81048067007c0008a3f003e000402e8a3502f202548a48a40803f00141c7809500de2a4c00f800503320254037803315be1eac03e94d50476013c034804b020a1d5c1c984d30d2a076a03ec09500de2b4c0df804b020a01749c38a9280670254402806f000a0ff4019406f8bc201f411d858d22ce23bc473806f00d200141c78397072604140ed86950f6a1d5c072407d800a01f43d5806f0332007c2d18c4529aa0e3c1cb87890f4d01f6002839700de01a40828001000a0dbc9fa858080df0004037801f000a1eac83c401f803e012c082401f812a007c565890911d63d6c03e80ad00d101f600f8095159601f48138ad080fb025400f8acb000a013c5648f0711da06fc7f1838f224e2a3a037c3d927ea05aa000c05d0002001442883a680030004002801f1596057402e83a6803f00142608095003e04ac07a806f00fa01fc1dd8087021e59b4304800109fe1c2c3e893d1104e25144a389490a9e428480588e7118a355cb5286f70476026c03481cf07220414059954915a5026e00a85f9066a114c082874b15a6162c9064087803e04ac07a829480ff007c09580f5012a01fc05c807f00de007c09580f5012a00043708cde80ff0254037801f0982043c27f809b010e1c2c000807e81370254037801f0982043c27f870b000200140cf812b01ea4a047e785d30dc204343e893d1104e25144a4854f214223146ab96a5047623841c7963a810f007c260810f00de07a40438f5902124f7c9f0932f05ce09a41744087803e130408781e9012a01bc27f870b000200140cf86092cda58f409580f501361c6432086cb0dc21f449e88827128a25242a790a1201623146ab96a50476238456980870aea1e8c06c81052a9201a204dc19f0c761eb4043c38b071e0cea03ec06f003e04ac07a8095098200142ea807d0d921c646668687010e02fc087819f250206dcb6040878982007c09580f5012a021c1dd807d098201bc36487190d0e333438187c9003e04ac07a8095000a067c27f96c127a6252446296a502a501f62ea806f003e0254260809b077601f408781f12d2213fa03ec06f003e04ac07a809519de01f438584ff040d026e2ea801f025603d404a809b017f4f5c05cc2071959026e037801f012a1304087800109fe1c2c03fc6e11dcd01f6002810100de007c09580f5012a1304654870b21b2550c56f406f803e04ac07a80950982021c00296df00bb0e3c0024033871e2a4a00fc095000a007c02e806900de00cc52080f905b208cc3e7800506de493c42e8fe32142402caa4884a806700144ce853f020a00cc02e806900fa2b4c2c59471024d01f604d803280df001400f805d00d2120c19e810480bb1f8c00a81a8803f007c037800100fa02e402e8a4680fb01bc2f0801f047602549e288eb203a442c2778415023a130438596010992419c07c85b3017e146c28e80ee80df025456f80f7012a2b7c08e806f158203f403e806909161f2c0a18299126901be04a8adf003e34f411d401f812a01bc03480b9003e046452081ff000a007c04a806f00d202e408c8a41033e148c07e8ac10bd604740138113099a257437081c10fa23274075807f046d03f6013848b00fa03da00fc06f00d2005408280b90f26148c08e801f0bc21c2c26084eb29e248b4077c2f9060a0c2c7498e4b27c2387a00fc001003e009c22040b9812a0054082802709fe2b7c52385e10b1e06fcada88eb11da0a442208ac680df02542f6806f017203bc27f8adf1366291c0df8517158e13ac14e861281df025403780b9023a00143e580ef07fa039407e8391020a255c4a2900b02860254002806f017203bc1fe80e5072205dc56084690f9617b42fe810512ae0b8c4a281c111b5)))) (q (q (ReplayFast.packedGroup 6 0x3edc02480cb01b501be30485c502d6036c25d405d8422017406d80d50c5602048c1816a80bb084491e81bf0381016e005839f1f0501561ee802980163e0c070807700163e0c338804d081a074c90f8539003201a407282510f621d5c13581ad05460bfc01781d506ae00a402a82a100ea059c419884701e1008e59d80d88033000c00c4017801619c4062400b80ee005c00582bf05a60734011816b0239008e0a4834f005e0ab408b83df0776091200bc03d002e487a005c03d243e002c00bc5ef0109002e1ce8223002e002c348838f03b604140c780d90172163c88b400b80ee005c01e921f0ce20134206804f044614ac108819d02d602140d385c10b8604ac005816f015615f402581cf00461d4406881be802f0d841ce803d243e088c0ca8671009a1034027852b01c6084486d85bf0b86005c02e80ef01665afc7e0838f069e0d7c02d806f26fe1cd432081b70e3101be82995530e69016e338804d007a10340ca839d243e013c00c82230a56084409786e70c7a076200bc195007a487c0c38671009a103402782230a56038c108838f0376599c0fb811500b601bc1af816d002e0b9c1ea86e70c790176111803d03b601749ea814c80bb00f490f90db0b8216fc338804d081a013c00c82230a56038c02e80710afa06cc07c4071809a073a02ec2110e721cdc16f812f0ea21a1c34283e6807b00f40cd808301d6017416f82d30e71017601e819b0106057c07580710ce2013403c82230a56038c108854b097648f423a847700ba5ca40c9833300b60ae4342872e834705ac03b419b8ce2013407f822300f206a201ec3dd044601342a580710ce201e4108803d038e03fc0d8882b05a6068c39c84230335071e11181a88347013433881a30e690706b79802283371754111804d0a9601c433880790a56038c10886c903362684a7f87e12e52436c3a180ff036205cc315882a807b088c026854b00e219c403c852b01c6084401e81c10e6a071c17380db0aee3b0c0fa816b03d60d3c1ef41c785924c7c02441c1809a19c403c81c7036100f6111804d0a9601c433880790a56084408e82d3057e422c0e095130fa600f41ce819503b21cbc0d1c1b1034603fa0ecc67101c608449628fc103b20ae20e0c071044601342a582d30ce201e429580e30e4a1c8c91e8f430382071e0d480fe8383084407c80ab0afa073c15c40718ce2013403c82230a56038c2df85c1094212bc25685f503b603fc0e381c1057e07340ef872301f215fc2be8bb900e1077e338804d00f214ac07182112a261cbc3e980b3011a137415c803d032a160c0ecc7530e8a0f541ef403da7da00f20e7d61520dd07360d980768383128425784ad0bea4f040e041c78ce2013407f815f023a07061738c77009106fe17380af009106a6b0a95152099068e1b090da819f02a435e40c3876a033c061419786fe51ea060c18d018213b403580de83171aec0c5400180022d0a060c00101810616000821e83070004233417b800248120bac0010ca1058e0008610826b000427440c78002031a066c0010199046e00090568233000444d410f80022562078c00102f5037e0008a1e81b3000450a40bf800228a205cc00113cd023e10b821507bd0226635812517dd00ee01980ad299d00761908227041900563328404802704143ab82a2801b02e408140038216004c00183390231000e00980030216006c5414003802617e4085800d002a000c87780890fb620ac00e867100360e0a00ac3dd01ca004c2fc810b001a00ec00a811b023245b4336818308ea0f6c3be8175009a083439d80b902390056000803b07ba00542fc808f0026042c01380db003602fc39980df0c6212cc3888657017203c406c810f20ae0c04a3781f30195043e0b58daa81e3000430493ed09d22c5206fc10b0026006c05f8733004e037401d85f9011e00343be81751ac21c6205fc00d0cc2073205cc4f101e100ee006803b010e073201dc5f90026009c01d801b092d00ee00993568037009c0df401381721d2c00981db07ba06c40ad8503002a058c08287b51eaa24b49358aca802700ec08580270642083406a85f90026006c126810f042502068bb86f48077056c01380130592049c013822500260b240e080b90cde0afc273810b010200ec07f912b017e51bc0e340bf8e9600040828591072602fc3db83b7143102fe000892d20821854511403b81be01fc05f80ad01d600ec0b58609032a160c1cf81fa807749240dd81930075020605c866f0a8a060c03f81a280f3054c2cc80fe8027042c03c80130102549c7c181268103004c3378081001a0e7c0e740818b32042c03c810b0bf206a42988013004e0034337876b29be1dcc0ec80d5094a0a6c2a481850102065c085800d049a04d42e384c30d16109c39886851f6d0766009810b04fa0b9a0e7c367039b192c12641a3849a00343ec864b0f1600cc3d081a32d8107062fc810b0b96038c25e41638d2a058a0d4d36126760ba202ec05d035106fe16182d3002506e606b822a836f1fd426f41a980de008a0cec16b02bd06662df85d1066905ce0cb8172829b00bc0218265054d044e335895280f7044ca24807b0585044e6778cc306060c1c65f942719bd00f601e94cb014903c627d8aca815700cc07c4061815605342da84ab033205840788060815705342da819907ba) (q (ReplayFast.packedGroup 6 0xc02e807703b6009c8ef8059003d009e262941527e60e040844023801e005c006804900360c84033800302a6076c03b801f04e64fcc0328054803f003c00b800d0092019c00181b30989006e006800f0dee000c3974017801e000c00b800d0dee1ce200bc00d05a6000c006832103b607341fb400d802e01741ee805102c2000c007829f04fe074c00d84b903121c7c099800c8037003c0288003002e01840ee40178006003c0288017039a0ed200bc05d0632003c02882cd000707343488003004604140178027002e1d2c3da892d20820f74034959f031d005e02e801f03b601b40a98087011a0f7400d86090046000c0078103024a047c0948077055a06b4826803900861c8c00b816105860714198807b06fa07c46a48767032e05ca013c01f03b6003c02e86f70e52086418e8e95123a0222011c01f03b6017404a8567035e1ec41ce87c300b65704015401f800601a4348800f00ba007c2f8804d020a0e641c9862101ca1d5c3da89231eb6046492b80d8803f000c034869100ba0e641cf80e5020a1d5c3da892d2082026ca95818e803b0f7400dc1a300b9005e007805d28920a040b080668007003c2fc810b0006006c19c84ba8007009c007810b000602842fc8017007a088c25a96150331005e00f8002801f017400b81db001e0c6c021400f803a003c169801703b6037402e802303620164396806e8047007400782d3002e01740d881db00da1cb457b8af9098a01d402d8105067e16947ca4017802e00a4280802300b900a600e84a92162005e0148069073203941c9839f002e0412014c00f0006088c00e801b003d007602e81b1001e00b437e801d03b601b400a8503006e18bc7c38029045e011c017402985d200a426240378102003c01686fd008a0834018862500ba0f740d88015003a05ac30481db0c5e01fc08285a5006e01ba040c00f005a1bf4018832d00ba140c656966702690116022800f005a089c0ed805d036201b40d9802e808b140c0168637001e08bc01886fd065a089c0ed866501160afc93b813900ba04d4656402d80ee00b41ee805d001e00c42818127008a01a203fc72d036601d2022c16b031e037c27f85df013d00b61ee802d2cca023c3b3402d801e017401681b10906041434a81db064209e2016c05d001e00c40d886f723de0a9c3968fd908da120c9148287051a0832007c00f0e560114016806100ed01160a5800f8102020c02282a90106011403f800e81070a4c255834c8103020c03f805d019e003a03fc07f00ba12ac46b846c80ff149c01f821100fe0204041c2a909560272040c05d0a4e223c1ee816b0106129c08986c70cd61c740b280808107238c00740818c1203a203fc05d00fe140cb5a80291a6101fe02e86bd015212ac6b6407984da02d2038ce991d1e31ac0638bee80bb056c08e805c80bf0b341aa8359060205d41a1405d80be012429382a9001e017446b802480bb070c447805c80931bdc024406f84120752033c00b03f9017e06d8077028e01ca02ec7390226149a02bc15302be03da026c7c51fe9012625c800b0419011e02b8096806300c40488041808201740ed804706420122023c03101ea010401880eb0e56011c0968531006203ac02084a30e56011c02e80ef00fe002c026806707ca02bc086805f0435019e020800b006201fc07580ef00ba128c395804702760136236804d00224fa2026d36b03b6086c0b58609072606549a34047800e0024023804c80bb00c407780eb00161314005803100fe03ac05680ef00a9016e28780e480ab09441a9805516fe16ac57b4055a9c2542a020c12b0063002c03b8031029e0564106805d001254041bd403180ee0104005816b0c120734018805500ba03fc0248663064201d40ed8389020a13142d28397073a0d4202ac00b00ce075c25084a3008e002400381cd008201dc0b581950c12422c2028075021a041402d85a500a9019e0238007006207340058297020218bc378801d00dd00c60e6804100ee05ac0ca8609001614c42cc8031000e011c02ac40500aa086c3459347072601ba02ac32103b601bc34584c480630734020807702d6065402e8049006205c420680710e4a0c84212862f0c6e041c21d942500cd00c602e8049039a01dc020800b094a1284174821508fe14c40b5860900f20204069846b01321c94190872d03b601540368030810305ac304801108d63c942ea81eb1036046c05240798a6205ac30480af03d211aa03ac3212a3e076a037c06f03b501c6206862f22b2017400580490642076c04b806f84961312024c00b03ae012202ec669032100c65c98bc91832306c01880cc80b72c2457b8117163101566498ceb022e305a020c00b07ba01ac0ab805500921bc420680070012011c020804c80ab055c03583dd0c06002c190872d03b601b402a80070012011c020810d098a101c172824704961864a604055881a03f433685ef0b26482c01781ab20950136086846c809308340768047014d00a605780570219008e1008019826a4fb414a40178046063a009c2cb0169002e0058f83073e002c00c81050052004c02a81b10b2201a407281050eae1f3c1d7818e8027002c00b801900b601a400980e4802f00a437b800b00323e0c02d8fc30f121f941ab827d001600a400b85f500aa19c402680791f06038c02e924900de) (ReplayFast.packedGroup 5 0x3ea003c0010d06003c1258065000e0924a07814f034a004c00b801b2452198c2ac401b8a62013ca70401780060004a45855900ad004e0d286830496018c0038249281e025435387a3048203fc2ac400f8006000408e83c5013609ec0098727000a035c0074013823a00041378009002308340a78734801f10342ac40098e360742002c683000a3e1ca078024800b09bc13d817e800304740008005028e0dec10695010022002400781c327e5003e08e8005027a097a004c11d000a055439b40058012000400286410a6a18ec319811d04360e0c0bf813701ae003c14f80030c8218cc99e840d009606f401d91810fba3b02007c003023a0e0c7df821b001e104499e840d009e15fc2be857900962ee41c9824e801f04740bb80b101ce030a004c00100110036001800c8003002c000849902ed00060aa813d0422003c000863b2bae04740098738801f047439c82cb007e01e4a814005800a00260ab8041029e04ac08e82d50419001608e8231053e002c00486e70ea20014b118fbf004900260e88732800b0a7c005821b06f61a3499e4001800204740aa814705ce0dec3a880050e261cda002c00b044600fc01a86d5036a00143bf9612800b000c05f811b00d206342f48105030657dc1b585ef031d000608e874d001e0004366955305721a24792800902aa047400282cb150500160a38155023a1d34001811b0396076c049838d081a0f5402f40018006003c09e814702aa04743a68733006a1d44a80812f00120264002833f023a005c00d865300020ad417e82ae80370b4417e82f705f632cc0918cae802f04743a6833f003600746ee8cb705ea0be400b401d84c2194c0008c688037000c0ed8093081a0c4c3298185190a10cc645401784c2370c0918dfe800b0cfc00d80930066076c002801f1d2e0bd417c8e3f02463b82002c52b067e32d458b8cc9002e094c03e8cbd29c2001200dc003081a005c16b82fd062d005e65a8ce118521974000400f823a003c00d8017003a2f647df802502ae010473180bd003f0bf474c401d8006005c00d811d0e9a06e4399840d029e0514001811d0e66007c7768ef7003a324200fc11d003e525c632818b1d19007e00182fd19c230a4673801d891a063200bc11d002e076c111801d0e66053c106401d803604745ec8fbf004a055c0208e63017a0bf46d140178036005c170401b823a04ac0bb873300163efc0c04017802e09441c88904802f047410d82cb0e61003e08e874d0d9a3c9498f82b901a21a24012812b02ae010438e80bd016e02ec17a8070801b063405f83cd031d000e00e8023001e005c006804900360c8403386f7247a))) (q (ReplayFast.packedGroup 4 0x484082818f0b1e063400080c126e223bc47390b901ca1e54475910b110e05ec06f95830ac60e6426a80c906ed001e001818d00020304002810f024204140c7858f26e223ac88583d1033e1eac0ae817b01be4bec8dc95830e06104c0a98130800b0004002806b003100160d1800180ee04740008073028e0d3408e800100e6051c0aa888f0552228c9c88732800305f40018005000204740078013000e0634087818f0012002c00a80110572005c7758735026e567438187112aa603cc0b18143001a041200bc11d029e05143909355091d0046001811d000200140078013031a043c0c780090016001c3518a8303b6055400b400b800600d43938751025e023427a83fa801304740008013000a001c004800b023a0042009c6310de219941c1400f8002003c1428005023a076c0098052802f005400b8e8f1d36123c243814f1d29005e176825917c633047fe40159c8a38e4243848d1c7a053c62b4013800600040028633000e05540a380131dd60632009c00f1dea04f4002811d0169003e00080050c66001c320811d0706002e005814103b5002e001803500d21c9c36a86b3013604142c890c915820b540a38488800f000c08e803100164ecc0bf820b01ae076c206809a800b0004341800f0496047400380050256005491481a5027e) (q (ReplayFast.packedGroup 3 0x1c01080d8800f000c0c6800901be11a40038103000a02fc000817b0e16587441f8471031e05440488fd101461e4c0ed8395020900260018007020603d40c6806b031e257c475901d0bba001405f8ffb0a5e05a406c4007800603040004005800a06840018005021e04840828001018206340c7800701b21e5400481110e960f8a004c0690006002c00380d9000a043c0908105031e163c0c6800101824dc447788e7217203943038153001203d40de8717039205e41cc89ef0b96542c53f400b8006001c06c8005021e0484082818f0b1e063400080c126e223bc47390b901ca0e6411f40098006001c06c8005021e) (ReplayFast.packedGroup 0 0x1818d000a02fc000800901be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37597 : (runProg 6 (evenMask 217) (s37597,get4 s37597 0) p37597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6369 := (m.poolC false [18, 30] [40] 0 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h32 h64 h76 h78 h87 h92 h93 h96 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z810 76),(R Z5094 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1772,(R Z6854 u30 30),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7466,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3560,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1028,Z5476,Z1028,Z1028⟩,⟨Z1946,(R (R Z7015 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u113 Z2604 113),(R Z7657 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3794,Z333,Z333⟩,⟨(R u23 Z1160 23),(R Z6065 u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2077,(R Z7186 u16 16),Z2077,Z2077⟩,Z2785⟩,⟨⟨(R u76 Z489 76),(R (R Z4430 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u92 Z1391 92),(R (R Z6688 u64 64) u128 128),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2240 107),(R Z7345 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R (R Z5151 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u107 Z1819 107),Z6887,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2485 u128 128),Z7507,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1093 u93 93),(R (R Z5664 u32 32) u96 96),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1980,(R Z7056 u16 16),Z1980,Z1980⟩,⟨(R u120 Z2660 120),(R Z7699 u30 30),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z363,Z3854,Z363,Z363⟩,⟨(R u120 Z1240 120),(R (R Z6230 u64 64) u128 128),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2093,Z7240,Z2093,Z2093⟩,(R u120 Z2872 120)⟩,⟨⟨(R u76 Z592 76),(R (R Z4577 u32 32) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u92 Z1461 92) u96 96),Z6745,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u107 Z2276 107),(R Z7379 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3395,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z954 23),(R (R Z5272 u32 32) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1862,(R Z6927 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2515 113),Z7559,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3682,Z263,Z263⟩,⟨Z1123,(R (R Z5763 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1996,(R Z7098 u30 30),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7776 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨Z1315,Z6302,Z1315,Z1315⟩,⟨Z2178,(R (R Z7298 u16 16) u30 30),Z2178,Z2178⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4698,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1585 29),Z6781,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2316 109),Z7406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1002,(R (R Z5377 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1887,(R Z6973 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2550 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3733,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1142,(R (R Z5786 u32 32) u96 96),Z1142,Z1142⟩,⟨Z2046,Z7153,Z2046,Z2046⟩,⟨(R Z2760 u56 56),Z7809,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z403,(R Z4166 u78 78),Z403,Z403⟩,⟨(R u92 Z1348 92),Z6476,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2222 43),(R Z7320 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2970⟩,⟨⟨(R Z748 u16 16),(R (R Z4866 u32 32) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6815,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2333 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5117 u32 32) u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z6859,Z1778,Z1778⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z179,Z3574,Z179,Z179⟩,⟨(R u92 Z1032 92),(R (R Z5588 u32 32) u96 96),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1956,Z7022,Z1956,Z1956⟩,⟨(R u113 Z2614 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3811,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1164 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u120 Z2081 120),(R Z7193 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2804⟩,⟨⟨(R Z510 u78 78),(R (R Z4554 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1397,(R (R Z6710 u64 64) u128 128),Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R (R (R Z5156 u32 32) u78 78) u96 96),Z923,Z923⟩,⟨Z1833,Z6896,Z1833,Z1833⟩,⟨(R u49 Z2495 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,(R (R Z5669 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1984,(R Z7065 u16 16),Z1984,Z1984⟩,⟨(R u120 Z2666 120),Z7707,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z372,Z3861,Z372,Z372⟩,⟨Z1254,(R Z6236 u16 16),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7266,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u120 Z2879 120)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R Z4581 u32 32) u96 96),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R u29 Z1488 29) u30 30),(R (R Z6763 u64 64) u128 128),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2300 45),(R Z7386 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z984 u87 87),(R (R Z5317 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,Z6933,Z1867,Z1867⟩,⟨(R u113 Z2519 113),(R Z7569 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3688,Z270,Z270⟩,⟨Z1127,(R (R Z5768 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2017,Z7113,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z7782 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z391,Z3884,Z391,Z391⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z6346 u64 64) u128 128),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2203,(R Z7303 u16 16),Z2203,Z2203⟩,Z2942⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4763 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1589 23),(R (R Z6792 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2321 109),Z7411,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3105⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z1016,(R (R Z5433 u32 32) u96 96),Z1016,Z1016⟩,⟨(R u45 Z1892 45),Z6979,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),Z7618,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3756,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1146,Z5862,Z1146,Z1146⟩,⟨Z2050,Z7164,Z2050,Z2050⟩,⟨Z2768,(R (R Z7817 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),(R Z4178 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,Z6518,Z1352,Z1352⟩,⟨(R u107 Z2226 107),(R Z7325 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2976⟩,⟨⟨Z752,(R Z5064 u78 78),Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6822,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2337 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3248,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z6863,Z1782,Z1782⟩,⟨(R (R Z2458 u16 16) u64 64),Z7489,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z185 76),Z3589,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1038,(R (R Z5611 u32 32) u96 96),Z1038,Z1038⟩,⟨Z1965,Z7028,Z1965,Z1965⟩,⟨Z2628,Z7673,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),Z3818,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1168 23),(R Z6134 u30 30),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u120 Z2085 120),Z7203,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u120 Z2816 120)⟩,⟨⟨(R u43 Z532 43),(R (R Z4559 u32 32) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1443 92),(R Z6722 u30 30),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2250 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,(R (R Z5198 u32 32) u96 96),Z930,Z930⟩,⟨Z1847,(R Z6917 u16 16),Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z7541,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3661,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,(R (R Z5754 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1988,(R Z7073 u30 30),Z1988,Z1988⟩,⟨(R u120 Z2671 120),(R (R Z7726 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1278,(R (R Z6260 u16 16) u30 30),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7277 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z4585 u32 32) u96 96),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1563,(R (R Z6770 u16 16) u30 30),Z1563,Z1563⟩,⟨(R u45 Z2308 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3052⟩⟩,⟨⟨⟨Z88,Z3452,Z88,Z88⟩,⟨Z989,(R (R Z5353 u32 32) u96 96),Z989,Z989⟩,⟨Z1876,Z6942,Z1876,Z1876⟩,⟨(R u49 Z2525 49),(R Z7579 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3710,Z276,Z276⟩,⟨Z1132,(R (R Z5773 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2022,(R Z7138 u30 30),Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z7788 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z395,(R (R Z4010 u32 32) u96 96),Z395,Z395⟩,⟨(R u92 Z1337 92),(R (R Z6397 u64 64) u128 128),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2212 43),(R Z7307 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2952⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4828 u32 32) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1617,(R Z6797 u30 30),Z1617,Z1617⟩,⟨(R u109 Z2325 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3498,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u92 Z1020 92),(R (R Z5466 u32 32) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1913,(R Z7001 u30 30),Z1913,Z1913⟩,⟨(R u113 Z2558 113),Z7635,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3761,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1151 23),Z5984,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2056,(R (R Z7172 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u120 Z2773 120),(R (R Z7831 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,(R Z4188 u78 78),Z455,Z455⟩,⟨(R Z1381 u28 28),(R Z6588 u30 30),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2230 107),(R Z7330 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983⟩,⟨⟨Z758,(R Z5070 u78 78),Z758,Z758⟩,⟨Z1744,(R Z6830 u30 30),Z1744,Z1744⟩,⟨(R u109 Z2357 109),(R Z7458 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3260 u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z5137 u78 78),Z883,Z883⟩,⟨(R u43 Z1802 43),(R (R Z6880 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2479,(R Z7503 u30 30),Z2479,Z2479⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R u29 (R u23 Z1057 23) 29),(R (R Z5616 u32 32) u96 96),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1970,(R Z7044 u30 30),Z1970,Z1970⟩,⟨(R Z2651 u56 56),(R (R Z7681 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨(R u23 Z1204 23),(R (R Z6166 u64 64) u128 128),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2089 120),Z7230,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4566 u32 32) u96 96),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z6736,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7371 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,(R (R Z5268 u32 32) u96 96),Z934,Z934⟩,⟨Z1856,(R (R Z6923 u16 16) u30 30),Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3675,Z249,Z249⟩,⟨Z1114,(R (R Z5759 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1992,(R (R Z7081 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2681,(R Z7770 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z382,Z3875,Z382,Z382⟩,⟨Z1304,(R Z6286 u16 16),Z1304,Z1304⟩,⟨Z2155,(R Z7293 u16 16),Z2155,Z2155⟩,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4602,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z6777 u16 16),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2312 45),Z7399,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R (R Z5373 u32 32) u96 96),Z995,Z995⟩,⟨Z1880,Z6959,Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z7599 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,⟨Z1136,(R (R Z5778 u32 32) u96 96),Z1136,Z1136⟩,⟨Z2035,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2035,Z2035⟩,⟨(R Z2756 u56 56),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z399,(R (R (R Z4150 u32 32) u78 78) u96 96),Z399,Z399⟩,⟨(R u92 Z1344 92),(R (R Z6446 u64 64) u128 128),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2217 43),(R Z7312 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2960⟩,⟨⟨Z724,(R (R Z4861 u32 32) u96 96),Z724,Z724⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z6810,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨Z2329,Z7429,Z2329,Z2329⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3540,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 Z1024 92),(R (R Z5471 u32 32) u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u109 Z1930 109),(R Z7007 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),(R Z7653 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3765,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1156 23),(R (R Z6028 u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2064,(R Z7177 u16 16),Z2064,Z2064⟩,⟨Z2777,(R (R Z7845 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z478,(R (R Z4274 u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1387 92),(R (R Z6626 u64 64) u128 128),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2235 107),(R Z7338 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2987⟩,⟨⟨Z774,(R Z5082 u78 78),Z774,Z774⟩,⟨Z1768,(R Z6849 u30 30),Z1768,Z1768⟩,⟨(R u109 Z2363 109),Z7462,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3210 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z812,(R Z5097 u78 78),Z812,Z812⟩,⟨Z1774,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3566,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u92 Z1029 92),Z5481,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1949,Z7016,Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,⟨(R u23 Z1161 23),Z6073,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 Z2078 120),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2787⟩,⟨⟨(R u76 Z499 76),(R (R Z4432 u32 32) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u92 Z1393 92),Z6694,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2241 107),(R Z7348 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R (R (R Z5152 u32 32) u78 78) u96 96),Z920,Z920⟩,⟨(R u107 Z1827 107),Z6889,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2486 u128 128),Z7510,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5665 u32 32) u96 96),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1981,(R (R Z7059 u16 16) u30 30),Z1981,Z1981⟩,⟨(R u120 Z2661 120),(R Z7702 u30 30),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z365,Z3858,Z365,Z365⟩,⟨(R u120 Z1243 120),(R (R Z6232 u64 64) u128 128),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2094 120),(R (R Z7247 u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u120 Z2873 120)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R Z4578 u32 32) u96 96),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u29 Z1477 29),(R (R Z6747 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7381 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R Z5274 u32 32) u96 96),Z960,Z960⟩,⟨Z1863,(R Z6928 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2516 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3683,Z267,Z267⟩,⟨Z1124,(R (R Z5765 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1997,(R (R Z7106 u64 64) u128 128),Z1997,Z1997⟩,⟨(R u113 Z2708 113),(R Z7777 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨Z1316,Z6304,Z1316,Z1316⟩,⟨Z2195,(R Z7299 u16 16),Z2195,Z2195⟩,(R u113 Z2930 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4704,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6784 u30 30),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2317 109),Z7408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z5379 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1888,Z6976,Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z7612,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3735,Z296,Z296⟩,⟨Z1143,(R (R Z5787 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2047,Z7155,Z2047,Z2047⟩,⟨(R u120 Z2762 120),Z7810,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z404,(R Z4168 u78 78),Z404,Z404⟩,⟨(R u92 Z1349 92),(R (R Z6490 u64 64) u128 128),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2223 43),(R Z7321 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2971⟩,⟨⟨(R Z749 u16 16),(R (R Z4867 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6817 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2334 45),(R Z7435 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z6860,Z1779,Z1779⟩,⟨Z2435,(R (R Z7485 u64 64) u128 128),Z2435,Z2435⟩⟩,⟨⟨(R u76 Z181 76),Z3575,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u92 Z1033 92),(R (R Z5608 u32 32) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1959,Z7024,Z1959,Z1959⟩,⟨(R u113 Z2616 113),Z7667,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,Z3813,Z348,Z348⟩,⟨(R u23 Z1165 23),(R (R Z6100 u64 64) u128 128),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2082,Z7194,Z2082,Z2082⟩,(R u23 Z2807 23)⟩,⟨⟨Z512,(R (R Z4556 u32 32) u96 96),Z512,Z512⟩,⟨Z1412,Z6713,Z1412,Z1412⟩,⟨(R u43 Z2245 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R Z5157 u78 78),Z926,Z926⟩,⟨Z1837,(R (R Z6900 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2502 49),(R Z7534 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1099,(R (R Z5670 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1985,(R Z7066 u16 16),Z1985,Z1985⟩,⟨(R u120 Z2667 120),Z7710,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z374 u16 16),Z3862,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1255 29),(R Z6245 u16 16),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7267,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u120 Z2882 120)⟩,⟨⟨(R u76 Z602 76),(R (R Z4582 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z6764 u16 16),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2301 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3418,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z985 u87 87),(R (R Z5342 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,Z6934,Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z7572,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z271,Z3691,Z271,Z271⟩,⟨Z1128,(R (R Z5769 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2018,(R (R Z7117 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z7784 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3885,Z392,Z392⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z6348 u64 64) u128 128),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2204,(R Z7304 u16 16),Z2204,Z2204⟩,Z2946⟩,⟨⟨Z676,(R (R Z4774 u32 32) u96 96),Z676,Z676⟩,⟨(R u23 Z1590 23),Z6793,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2322 109),(R Z7414 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z148,Z3493,Z148,Z148⟩,⟨(R u92 Z1017 92),(R (R Z5444 u32 32) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 Z1898 45),(R (R Z6981 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2555 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1147,(R Z5890 u16 16),Z1147,Z1147⟩,⟨Z2051,(R (R Z7166 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2769,(R (R Z7822 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R Z4180 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z6530 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R Z7327 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2978⟩,⟨⟨Z753,(R Z5065 u78 78),Z753,Z753⟩,⟨Z1731,Z6823,Z1731,Z1731⟩,⟨(R u45 Z2338 45),(R Z7455 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3252,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1784,(R (R Z6868 u64 64) u128 128),Z1784,Z1784⟩,⟨(R (R Z2459 u16 16) u64 64),Z7494,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3591,Z186,Z186⟩,⟨Z1042,(R (R Z5612 u32 32) u96 96),Z1042,Z1042⟩,⟨Z1967,(R (R Z7030 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2637,Z7675,Z2637,Z2637⟩⟩,⟨⟨(R Z352 u87 87),Z3820,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1172 23),Z6140,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2086,Z7210,Z2086,Z2086⟩,(R u120 Z2818 120)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4560 u32 32) u96 96),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z6730 u64 64) u128 128),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u107 Z2269 107),(R (R Z7367 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,(R (R Z5212 u32 32) u96 96),Z931,Z931⟩,⟨Z1849,(R Z6918 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z7542,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z5755 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1989,Z7074,Z1989,Z1989⟩,⟨(R u120 Z2672 120),(R (R Z7729 u64 64) u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1290,(R Z6261 u16 16),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7282 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u120 Z2889 120)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4586 u32 32) u96 96),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z6771 u16 16),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2309 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z5354,Z990,Z990⟩,⟨Z1877,(R (R Z6945 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2526 49),Z7583,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z277,Z3712,Z277,Z277⟩,⟨Z1133,(R (R Z5774 u32 32) u96 96),Z1133,Z1133⟩,⟨Z2028,(R Z7139 u30 30),Z2028,Z2028⟩,⟨Z2731,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z396,(R (R Z4012 u32 32) u96 96),Z396,Z396⟩,⟨Z1338,(R (R Z6398 u64 64) u128 128),Z1338,Z1338⟩,⟨(R u43 Z2213 43),(R Z7308 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2957⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4839 u32 32) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6798,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2326 109),Z7423,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨Z164,Z3512,Z164,Z164⟩,⟨Z1021,(R (R Z5467 u32 32) u96 96),Z1021,Z1021⟩,⟨(R u109 Z1918 109),(R Z7003 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2574,Z7641,Z2574,Z2574⟩⟩,⟨⟨Z309,Z3762,Z309,Z309⟩,⟨(R u23 Z1152 23),(R Z5994 u30 30),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2058,(R Z7173 u16 16),Z2058,Z2058⟩,⟨(R u120 Z2774 120),(R (R Z7839 u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z459,(R (R Z4214 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1382 u28 28),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2232 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2984⟩,⟨⟨Z764,(R Z5071 u78 78),Z764,Z764⟩,⟨Z1754,Z6831,Z1754,Z1754⟩,⟨(R u109 Z2358 109),(R Z7459 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3261 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,(R (R (R Z5148 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨(R u43 Z1804 43),(R (R Z6882 u64 64) u128 128),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R Z2482 u128 128),Z7504,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5617,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1975,(R (R Z7052 u64 64) u128 128),Z1975,Z1975⟩,⟨(R Z2653 u56 56),(R (R Z7684 u64 64) u128 128),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z357,Z3845,Z357,Z357⟩,⟨(R u23 Z1207 23),(R Z6170 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2090,Z7236,Z2090,Z2090⟩,(R u120 Z2867 120)⟩,⟨⟨(R u107 Z551 107),(R (R Z4568 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1454 92),(R Z6739 u30 30),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u107 Z2273 107),(R Z7375 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R (R Z5269 u32 32) u96 96),Z936,Z936⟩,⟨Z1858,(R Z6924 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z258,Z3677,Z258,Z258⟩,⟨(R Z1116 u30 30),(R (R Z5760 u32 32) u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1993,(R Z7086 u30 30),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z7771 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z3876,Z383,Z383⟩,⟨(R Z1305 u93 93),(R Z6288 u16 16),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2175,(R Z7294 u16 16),Z2175,Z2175⟩,(R u49 Z2902 49)⟩,⟨⟨(R u76 Z613 76),Z4630,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1572,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z7400,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R Z5374 u32 32) u96 96),Z996,Z996⟩,⟨Z1884,(R Z6962 u30 30),Z1884,Z1884⟩,⟨(R u49 Z2530 49),(R Z7601 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,⟨Z1137,(R (R Z5780 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2041,Z7146,Z2041,Z2041⟩,⟨(R Z2757 u56 56),Z7797,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z400,(R (R (R Z4152 u32 32) u78 78) u96 96),Z400,Z400⟩,⟨(R u92 Z1345 92),(R Z6458 u30 30),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2218 43),(R Z7315 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2962⟩,⟨⟨Z736,(R (R Z4862 u32 32) u96 96),Z736,Z736⟩,⟨(R (R Z1623 u87 87) u96 96),Z6811,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u45 Z2330 45),Z7430,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3542,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1025,(R (R Z5472 u32 32) u96 96),Z1025,Z1025⟩,⟨(R u109 Z1931 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),(R Z7654 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨(R u23 Z1157 23),Z6034,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2067,(R (R Z7179 u16 16) u30 30),Z2067,Z2067⟩,⟨Z2778,(R (R Z7847 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4276 u32 32) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u92 Z1388 92),(R (R Z6628 u64 64) u128 128),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2237 107),(R Z7339 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2988⟩,⟨⟨Z775,(R Z5085 u78 78),Z775,Z775⟩,⟨Z1769,(R Z6850 u30 30),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7463,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z821 76),(R Z5099 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1775,Z6856,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z177,Z3570,Z177,Z177⟩,⟨(R u92 Z1030 92),Z5483,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1953,Z7019,Z1953,Z1953⟩,⟨(R u113 Z2612 113),Z7661,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3800,Z341,Z341⟩,⟨(R u23 Z1162 23),Z6078,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2079,Z7188,Z2079,Z2079⟩,Z2801⟩,⟨⟨(R u76 Z500 76),(R (R Z4474 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u92 Z1394 92),(R (R Z6700 u64 64) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2242,(R Z7349 u16 16),Z2242,Z2242⟩,Z2993⟩⟩,⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z921,(R (R (R Z5154 u32 32) u78 78) u96 96),Z921,Z921⟩,⟨(R u107 Z1828 107),(R Z6892 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2490 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z5666 u32 32) u96 96),Z1095,Z1095⟩,⟨Z1982,(R Z7060 u16 16),Z1982,Z1982⟩,⟨Z2662,(R Z7703 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,⟨(R u120 Z1246 120),(R Z6233 u16 16),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u120 Z2095 120),(R Z7263 u30 30),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u120 Z2876 120)⟩,⟨⟨(R u76 Z596 76),(R (R Z4579 u32 32) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u29 Z1484 29),Z6751,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R Z5275 u32 32) u96 96),Z982,Z982⟩,⟨Z1864,(R Z6930 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2517 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z268,Z3684,Z268,Z268⟩,⟨Z1125,(R (R Z5766 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2006,(R Z7109 u30 30),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z7778 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,Z3882,Z388,Z388⟩,⟨Z1317,(R Z6316 u30 30),Z1317,Z1317⟩,⟨Z2201,(R Z7300 u16 16),Z2201,Z2201⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z657 109),(R Z4751 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6785,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2319 109),Z7409,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z5380 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1889,Z6977,Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z7613,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3739,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1144,(R (R Z5788 u32 32) u96 96),Z1144,Z1144⟩,⟨Z2048,(R (R Z7162 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u120 Z2763 120),(R (R Z7811 u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z405,(R Z4170 u78 78),Z405,Z405⟩,⟨Z1350,(R (R Z6492 u64 64) u128 128),Z1350,Z1350⟩,⟨(R u43 Z2224 43),(R (R Z7323 u16 16) u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2973⟩,⟨⟨Z750,Z4868,Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6820 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2335 45),Z7436,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3236 u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z6861,Z1780,Z1780⟩,⟨(R Z2456 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u76 Z182 76),Z3578,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1034,(R (R Z5609 u32 32) u96 96),Z1034,Z1034⟩,⟨Z1962,Z7025,Z1962,Z1962⟩,⟨(R u113 Z2617 113),Z7668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3816,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1166 23),(R Z6108 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u120 Z2083 120),Z7197,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z2808 u56 56)⟩,⟨⟨(R u43 Z530 43),(R (R Z4557 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1441 92),(R Z6715 u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2247 43),(R (R Z7364 u16 16) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R Z5158 u78 78),Z927,Z927⟩,⟨Z1838,Z6909,Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R Z7536 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3654,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1101,(R (R Z5671 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1986,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1986,Z1986⟩,⟨Z2668,(R (R Z7711 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z375 u16 16),Z3863,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1266 29),(R Z6250 u16 16),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7270,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u120 Z2885 120)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4583 u32 32) u96 96),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6766 u16 16),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2306 45),(R Z7388 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3420,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,Z5344,Z986,Z986⟩,⟨Z1874,(R Z6937 u30 30),Z1874,Z1874⟩,⟨(R u49 Z2523 49),Z7574,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3707,Z272,Z272⟩,⟨Z1129,(R (R Z5771 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2020,(R Z7119 u30 30),Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z393,Z3886,Z393,Z393⟩,⟨(R u92 Z1334 92),Z6354,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2205,(R Z7305 u16 16),Z2205,Z2205⟩,Z2947⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4789 u32 32) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1591,Z6794,Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z7418,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨Z160,Z3495,Z160,Z160⟩,⟨Z1018,(R (R Z5464 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u45 Z1899 45),Z6984,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2556 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z304,Z3759,Z304,Z304⟩,⟨(R u23 Z1149 23),Z5972,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2053,(R (R Z7169 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u120 Z2771 120),Z7824,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4184 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z6532 u64 64) u128 128),Z1358,Z1358⟩,⟨(R u107 Z2228 107),(R Z7328 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2979⟩,⟨⟨Z755,(R Z5066 u78 78),Z755,Z755⟩,⟨Z1742,Z6824,Z1742,Z1742⟩,⟨(R u45 Z2339 45),(R Z7456 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3255,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5128 u32 32) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z6873 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7496,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u76 Z187 76),Z3593,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5614 u32 32) u96 96),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1968,(R (R Z7033 u64 64) u128 128),Z1968,Z1968⟩,⟨Z2648,(R (R Z7677 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,⟨(R u23 Z1173 23),Z6148,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u120 Z2087 120),(R (R Z7226 u64 64) u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u120 Z2819 120)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4562 u32 32) u96 96),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1448 92),(R Z6732 u16 16),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2270 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,(R (R Z5237 u32 32) u96 96),Z932,Z932⟩,⟨Z1850,(R Z6919 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1108,(R (R Z5756 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1990,Z7077,Z1990,Z1990⟩,⟨(R u120 Z2673 120),(R (R Z7732 u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨(R Z1301 u93 93),(R Z6262 u16 16),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7286 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨(R u76 Z609 76),(R (R Z4587 u32 32) u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z6774 u16 16),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2310 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5355,Z992,Z992⟩,⟨Z1878,(R Z6950 u30 30),Z1878,Z1878⟩,⟨(R u49 Z2527 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3713,Z283,Z283⟩,⟨Z1134,(R (R Z5776 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2029,(R Z7140 u30 30),Z2029,Z2029⟩,⟨Z2734,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z397,(R Z4142 u78 78),Z397,Z397⟩,⟨Z1340,(R (R Z6400 u64 64) u128 128),Z1340,Z1340⟩,⟨(R u43 Z2214 43),(R Z7309 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2958⟩,⟨⟨(R Z696 u30 30),(R (R Z4859 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z6801,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2327 109),(R Z7425 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3531,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1022,(R (R Z5468 u32 32) u96 96),Z1022,Z1022⟩,⟨(R u109 Z1924 109),(R Z7004 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,(R (R Z7642 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u23 Z310 23),Z3763,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),Z6012,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,(R Z7174 u16 16),Z2060,Z2060⟩,⟨(R u120 Z2775 120),(R (R Z7841 u64 64) u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z466,(R (R Z4216 u32 32) u96 96),Z466,Z466⟩,⟨(R Z1383 u28 28),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2233 107),(R (R Z7334 u16 16) u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2985⟩,⟨⟨Z772,(R Z5075 u78 78),Z772,Z772⟩,⟨Z1755,Z6834,Z1755,Z1755⟩,⟨(R u109 Z2360 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3262 u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R (R (R Z5149 u32 32) u78 78) u96 96),Z905,Z905⟩,⟨(R u107 Z1815 107),(R (R Z6883 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,Z7505,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z200 1),Z3632,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5619,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1976,(R Z7053 u16 16),Z1976,Z1976⟩,⟨(R Z2654 u56 56),(R (R Z7687 u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z359,Z3847,Z359,Z359⟩,⟨Z1213,Z6206,Z1213,Z1213⟩,⟨(R u120 Z2091 120),(R (R Z7237 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u107 Z556 107),(R (R Z4570 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z6740,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u107 Z2274 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z941 23),(R (R Z5270 u32 32) u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1859,(R Z6925 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2513 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z3679,Z261,Z261⟩,⟨(R Z1119 u30 30),(R (R Z5761 u32 32) u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1994,Z7090,Z1994,Z1994⟩,⟨(R u49 Z2687 49),(R Z7772 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z384,Z3878,Z384,Z384⟩,⟨(R Z1306 u93 93),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2176,(R Z7295 u16 16),Z2176,Z2176⟩,(R u113 Z2921 113)⟩,⟨⟨Z618,Z4674,Z618,Z618⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6779,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2314 109),(R Z7402 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R (R Z5375 u32 32) u96 96),Z999,Z999⟩,⟨Z1885,Z6967,Z1885,Z1885⟩,⟨(R u49 Z2532 49),(R Z7602 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3719,Z292,Z292⟩,⟨Z1138,(R (R Z5781 u32 32) u96 96),Z1138,Z1138⟩,⟨Z2043,Z7150,Z2043,Z2043⟩,⟨(R Z2758 u56 56),Z7801,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z401,(R Z4154 u78 78),Z401,Z401⟩,⟨(R u92 Z1346 92),Z6462,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2219 43),(R Z7316 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2963⟩,⟨⟨(R Z746 u16 16),(R (R Z4863 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6812,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u45 Z2331 45),Z7431,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z173,Z3543,Z173,Z173⟩,⟨(R u92 Z1026 92),Z5473,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1939,Z7010,Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z7655 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z330,Z3771,Z330,Z330⟩,⟨(R u23 Z1158 23),(R Z6037 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z2072 u56 56),(R Z7180 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2779,(R (R Z7850 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4330 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u92 Z1389 92),Z6646,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2238 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨Z776,(R Z5089 u78 78),Z776,Z776⟩,⟨Z1770,(R Z6851 u30 30),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7464,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3232 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5101 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1777,Z6858,Z1777,Z1777⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7481,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3572,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1031,Z5489,Z1031,Z1031⟩,⟨Z1955,(R (R Z7021 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u113 Z2613 113),Z7665,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨(R u23 Z1163 23),Z6094,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2080,Z7190,Z2080,Z2080⟩,(R u23 Z2803 23)⟩,⟨⟨(R u76 Z501 76),(R (R Z4476 u32 32) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u92 Z1395 92),(R (R Z6708 u64 64) u128 128),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2243 43),(R Z7351 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2994⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R (R (R Z5155 u32 32) u78 78) u96 96),Z922,Z922⟩,⟨(R u107 Z1830 107),Z6895,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2491 49),Z7517,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z5667 u32 32) u96 96),Z1096,Z1096⟩,⟨Z1983,(R Z7062 u16 16),Z1983,Z1983⟩,⟨(R u120 Z2665 120),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z369,Z3860,Z369,Z369⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z6234 u16 16),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2097,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2097,Z2097⟩,(R u120 Z2878 120)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R Z4580 u32 32) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6756,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2299 45),(R Z7384 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z983 u87 87),(R (R Z5276 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2518 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,Z3686,Z269,Z269⟩,⟨Z1126,(R (R Z5767 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2008,Z7112,Z2008,Z2008⟩,⟨(R u113 Z2714 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z390,Z3883,Z390,Z390⟩,⟨Z1327,Z6332,Z1327,Z1327⟩,⟨Z2202,(R Z7302 u16 16),Z2202,Z2202⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1588 29),Z6788,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2320 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨(R Z1014 u28 28),(R (R Z5381 u32 32) u96 96),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1890,Z6978,Z1890,Z1890⟩,⟨(R u113 Z2553 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3741,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1145,Z5838,Z1145,Z1145⟩,⟨Z2049,Z7163,Z2049,Z2049⟩,⟨(R u120 Z2764 120),(R (R Z7816 u64 64) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z6506,Z1351,Z1351⟩,⟨(R u43 Z2225 43),(R Z7324 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2975⟩,⟨⟨Z751,(R (R (R Z5063 u32 32) u78 78) u96 96),Z751,Z751⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6821,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2336 45),Z7439,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5122 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R (R Z6862 u64 64) u128 128),Z1781,Z1781⟩,⟨(R Z2457 u16 16),(R (R Z7488 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u76 Z184 76),Z3579,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u92 Z1035 92),(R (R Z5610 u32 32) u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1964,(R (R Z7026 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2626,(R (R Z7672 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),Z3817,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1167 23),(R Z6133 u30 30),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2084,(R (R Z7201 u64 64) u128 128),Z2084,Z2084⟩,(R u120 Z2815 120)⟩,⟨⟨(R u43 Z531 43),(R (R Z4558 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z6719,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u43 Z2248 43),(R (R Z7365 u16 16) u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2998⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R Z5165 u78 78),Z928,Z928⟩,⟨Z1840,(R (R Z6916 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u113 Z2506 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,(R (R Z5753 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1987,Z7068,Z1987,Z1987⟩,⟨Z2670,(R (R Z7722 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z377 u16 16),Z3864,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1267 29),(R (R Z6258 u16 16) u30 30),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7271 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4584 u32 32) u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u29 Z1492 29),(R Z6767 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 Z2307 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3047⟩⟩,⟨⟨⟨Z87,Z3451,Z87,Z87⟩,⟨(R Z988 u87 87),Z5346,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z6938,Z1875,Z1875⟩,⟨(R u49 Z2524 49),(R (R Z7577 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3708,Z273,Z273⟩,⟨Z1131,(R (R Z5772 u32 32) u96 96),Z1131,Z1131⟩,⟨Z2021,(R (R Z7127 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z7787 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z394,(R (R Z3934 u32 32) u96 96),Z394,Z394⟩,⟨(R u92 Z1335 92),Z6369,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2206,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2949⟩,⟨⟨(R Z693 u16 16),(R (R Z4803 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1592 23),Z6795,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2324 109),Z7419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3496,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1019,(R (R Z5465 u32 32) u96 96),Z1019,Z1019⟩,⟨(R u45 Z1904 45),(R (R Z6991 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2557 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z307,Z3760,Z307,Z307⟩,⟨(R u23 Z1150 23),Z5982,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2054,(R (R Z7171 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u120 Z2772 120),(R (R Z7829 u64 64) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4186 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R Z6572 u30 30),Z1360,Z1360⟩,⟨(R u107 Z2229 107),(R Z7329 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2982⟩,⟨⟨Z756,(R Z5067 u78 78),Z756,Z756⟩,⟨Z1743,(R (R Z6828 u64 64) u128 128),Z1743,Z1743⟩,⟨(R u109 Z2356 109),(R Z7457 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3258 u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5130 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1792 43),(R (R Z6877 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2476,(R (R Z7500 u64 64) u128 128),Z2476,Z2476⟩⟩,⟨⟨Z190,Z3595,Z190,Z190⟩,⟨(R u29 (R u23 Z1056 23) 29),(R (R Z5615 u32 32) u96 96),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1969,(R (R Z7036 u64 64) u128 128),Z1969,Z1969⟩,⟨(R Z2650 u56 56),Z7679,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1201,Z6150,Z1201,Z1201⟩,⟨Z2088,Z7227,Z2088,Z2088⟩,(R u120 Z2821 120)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4564 u32 32) u96 96),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z6735,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u107 Z2271 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,(R (R Z5248 u32 32) u96 96),Z933,Z933⟩,⟨Z1853,(R Z6920 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2510 113),Z7547,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1111,(R (R Z5758 u32 32) u96 96),Z1111,Z1111⟩,⟨Z1991,Z7079,Z1991,Z1991⟩,⟨Z2678,(R Z7769 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z381,Z3874,Z381,Z381⟩,⟨(R Z1302 u93 93),(R Z6269 u16 16),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7292 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u120 Z2891 120) u128 128)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4588 u32 32) u96 96),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6775 u16 16),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u45 Z2311 45),Z7398,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z5356,Z993,Z993⟩,⟨Z1879,(R (R Z6958 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R Z7597 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,⟨Z1135,(R (R Z5777 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2032,(R Z7142 u30 30),Z2032,Z2032⟩,⟨Z2754,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z398,(R Z4144 u78 78),Z398,Z398⟩,⟨Z1342,(R Z6416 u30 30),Z1342,Z1342⟩,⟨(R u43 Z2216 43),(R (R Z7311 u16 16) u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2959⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4860 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R Z6805 u64 64) u128 128),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 Z2328 109),Z7426,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3536,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u92 Z1023 92),(R (R Z5470 u32 32) u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1925 109),(R Z7005 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R Z7652 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u23 Z319 23),Z3764,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1155 23),(R (R Z6026 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2062,(R Z7175 u16 16),Z2062,Z2062⟩,⟨(R u120 Z2776 120),Z7843,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z477,(R (R Z4273 u32 32) u96 96),Z477,Z477⟩,⟨(R Z1385 u28 28),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2234 107),(R Z7335 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2986⟩,⟨⟨Z773,(R (R (R Z5078 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1756,(R (R Z6838 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u109 Z2361 109),Z7461,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3263,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R (R Z5150 u32 32) u78 78) u96 96),Z906,Z906⟩,⟨(R u107 Z1818 107),(R Z6885 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2484 u128 128),Z7506,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3633,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1091 u87 87),(R (R Z5663 u32 32) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1979,(R Z7055 u16 16),Z1979,Z1979⟩,⟨(R u120 Z2659 120),(R Z7697 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z360,Z3848,Z360,Z360⟩,⟨Z1239,Z6218,Z1239,Z1239⟩,⟨(R u120 Z2092 120),(R Z7239 u30 30),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u120 Z2870 120)⟩,⟨⟨(R u107 Z557 107),(R (R Z4572 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z6741,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7377 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z953 23),(R (R Z5271 u32 32) u96 96),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1861,(R Z6926 u16 16),Z1861,Z1861⟩,⟨(R u113 Z2514 113),Z7558,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z3680,Z262,Z262⟩,⟨Z1122,(R (R Z5762 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1995,(R (R Z7094 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u49 Z2688 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z385,Z3879,Z385,Z385⟩,⟨Z1307,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1307,Z1307⟩,⟨Z2177,(R Z7296 u16 16),Z2177,Z2177⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 Z622 45),Z4676,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u29 Z1584 29),Z6780,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2315 109),Z7403,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u92 Z3082 92)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1001,(R (R Z5376 u32 32) u96 96),Z1001,Z1001⟩,⟨Z1886,(R (R Z6970 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R Z7603 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (R Z5782 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2044,(R (R Z7151 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2759,Z7806,Z2759,Z2759⟩⟩,⟨⟨Z402,(R Z4158 u78 78),Z402,Z402⟩,⟨(R u92 Z1347 92),Z6474,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2221 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2965⟩,⟨⟨(R Z747 u16 16),(R (R Z4865 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1678,Z6813,Z1678,Z1678⟩,⟨(R u45 Z2332 45),Z7432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z174,Z3553,Z174,Z174⟩,⟨Z1027,Z5474,Z1027,Z1027⟩,⟨Z1943,Z7014,Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z7656 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨(R u23 Z1159 23),Z6058,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2076,(R Z7184 u16 16),Z2076,Z2076⟩,Z2780⟩,⟨⟨(R u76 Z488 76),(R (R Z4332 u32 32) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u92 Z1390 92),(R (R Z6686 u64 64) u128 128),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2239 107),(R (R Z7344 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2990⟩,⟨⟨(R u76 Z808 76),(R (R (R Z5092 u32 32) u78 78) u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1771,(R Z6853 u30 30),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7465,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3208 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37597 ok37597)
