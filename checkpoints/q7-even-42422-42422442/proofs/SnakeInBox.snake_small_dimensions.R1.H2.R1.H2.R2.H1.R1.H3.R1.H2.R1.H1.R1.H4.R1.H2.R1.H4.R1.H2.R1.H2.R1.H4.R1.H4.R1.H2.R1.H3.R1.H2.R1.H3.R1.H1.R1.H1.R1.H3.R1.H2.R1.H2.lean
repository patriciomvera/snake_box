import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 1062942981286101034) (lf 57349)) (node (lf 855771900802187414) (lf 7527091316375616405520) (lf 9003056057440805912656) (lf 855771900802187414)) (node (lf 1515577) (lf 131948912050228) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 7674674271766769500168) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 110511187370119) (lf 3408183) (lf 6936777502612443775012) (lf 110511187370119)) (node (lf 1400875) (lf 837753101896597528) (lf 1400875) (lf 1400875)) (node (lf 35738356244511) (lf 112158508154944) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 801731996492808204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361882121) (lf 3342697) (lf 7674728331454972461094) (lf 44531361882121)) (node (lf 34637770743847) (lf 95661001654312) (lf 34637770743847) (lf 34637770743847)) (node (lf 1646665) (lf 950349691261059092) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 801728704132038670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6715326495144419672198) (lf 112163272884288) (lf 8707746005082144538672) (lf 6715326495144419672198)) (node (lf 30240126951443) (lf 918828887084367916) (lf 30240126951443) (lf 30240126951443)) (node (lf 14027448523) (lf 720654014831771656) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 6936723450620822208532) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1597587) (lf 3408153) (lf 882806692772347960) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 900799096754339856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638710399027) (lf 131949717749812) (lf 34638710399027) (lf 34638710399027)) (node (lf 118761350283414) (lf 8560226073697495678984) (lf 118761350283414) (lf 118761350283414))) (node (node (lf 10403045515) (lf 3506497) (lf 8560136017098110894116) (lf 10403045515)) (node (lf 1053944579064430763) (lf 954846692208443416) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12819292319) (lf 927851480844189768) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1062942977795899404) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559497) (lf 3391869) (lf 7674647268860702900266) (lf 114910844559497)) (node (lf 105015240155279) (lf 131948911951912) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906181) (lf 950350791846445092) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 6936723447322287325198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 113262784905294) (lf 7674701316454277955634) (lf 101715094446217)) (node (lf 1089973376620322962) (lf 1080958476085887020) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62128917192783) (lf 747685508200841224) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662549) (lf 6936777493816350752788) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 1062977066146562152) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 711652308303462424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138001394393267) (lf 954863183003811894) (lf 138001394393267) (lf 138001394393267)) (node (lf 761883) (lf 846758097832804364) (lf 761883) (lf 761883))) (node (node (lf 17043571204103) (lf 3391821) (lf 6936741474914936373286) (lf 17043571204103)) (node (lf 26941055082509) (lf 783713204902936606) (lf 26941055082509) (lf 26941055082509)) (node (lf 614467) (lf 954876377143345230) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1062947375842476044) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013756563) (lf 900827138461597726) (lf 7674728333653995716650) (lf 12013756563)) (node (lf 26941189365777) (lf 8322023464) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772262603) (lf 1044951123436044330) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 7231952417295469838350) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302683) (lf 6420178585559972954128) (lf 7231979461982978293816) (lf 1302683)) (node (lf 64325255864341) (lf 918829986595995694) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595529) (lf 7231862342004387381256) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056435) (lf 8560226080294565445652) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 7010528450110397169700) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 774702707113295896) (lf 26940786663433) (lf 26940786663433)) (node (lf 33539064504365) (lf 927843786141843514) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867216195738) (lf 127554087092236) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 96217938911367) (lf 3473755) (lf 7674647266661679644710) (lf 96217938911367)) (node (lf 130304007577765) (lf 86869740617758) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172896167502018) (lf 1044951121154342920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 1062957271447273484) (lf 15638257831) (lf 15638257831))) (node (node (lf 954846693886673028) (lf 109964249595956) (lf 7231952435987167510576) (lf 954846693886673028)) (node (lf 62125695639569) (lf 783720897457799212) (lf 62125695639569) (lf 62125695639569)) (node (lf 130305886871749) (lf 1099005866588143720) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 1062937482922655764) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 990895282853200020) (lf 8855211853688846254096) (lf 8707746011679214305340) (lf 990895282853200020)) (node (lf 93696104730989123407757334) (lf 954858786836348974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 8707628889501600137224) (lf 1728707) (lf 1728707)) (node (lf 7584096321) (lf 1098968479770247204) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 846773497706807344) (lf 155655)) (node (lf 10805829785) (lf 7527109330774125920272) (lf 10805829785) (lf 10805829785)) (node (lf 35737953558569) (lf 109957605818420) (lf 35737953558569) (lf 35737953558569)) (node (lf 680007) (lf 7231970428395444469768) (lf 680007) (lf 680007))) (node (node (lf 110511187435657) (lf 3359035) (lf 8560090981101837107236) (lf 110511187435657)) (node (lf 58827831894059) (lf 954846689523925016) (lf 58827831894059) (lf 58827831894059)) (node (lf 34638576148527) (lf 113258019799104) (lf 34638576148527) (lf 34638576148527)) (node (lf 827459) (lf 936839987327189004) (lf 827459) (lf 827459))) (node (node (lf 10035389073414974177288) (lf 3342701) (lf 9002947947960004640806) (lf 10035389073414974177288)) (node (lf 91276186993368266130636814) (lf 927837185984806952) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874249) (lf 950367283447365652) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941739) (lf 1062937482520002574) (lf 1941739) (lf 1941739))) (node (node (lf 10330573011789929414664) (lf 131954482479168) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 92484965266054652776169490) (lf 1080958476085624876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 6936615357632695353352) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 6789167512429386874900) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 1098979474886524984) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 918813495263854608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 32439015923739) (lf 900819985864589366) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 87970459795468) (lf 5973385241) (lf 5973385241))) (node (node (lf 13624500363) (lf 3195205) (lf 8560145024297365651492) (lf 13624500363)) (node (lf 1417261) (lf 783713199668396062) (lf 1417261) (lf 1417261)) (node (lf 35738356260913) (lf 954873080487510088) (lf 35738356260913) (lf 35738356260913)) (node (lf 1089999768121016514) (lf 846773490995822604) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 936845489248256136) (lf 3383707) (lf 6936804527508742930474) (lf 936845489248256136)) (node (lf 96218744414351) (lf 100062001020968) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 950362886474530852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824868412175078228012) (lf 8560054940210190172174) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119309428072601) (lf 131948912312355) (lf 8560172053591711318066) (lf 119309428072601)) (node (lf 64325255864371) (lf 918829986595897390) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418185) (lf 828750301493657608) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 9002812830075578630164) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 6567788577942053109796) (lf 1006706695)) (node (lf 127005875364007) (lf 83566373699608) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911211163) (lf 1080963974449463350) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 1062930883167813644) (lf 1007643) (lf 1007643))) (node (node (lf 43433863667727) (lf 3440975) (lf 6789194543922755797030) (lf 43433863667727)) (node (lf 59926672416781) (lf 6863008537417445982238) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 1080977168588996686) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 882806686598234124) (lf 16443613413) (lf 16443613413))) (node (node (lf 46730922074117) (lf 13086752808) (lf 8707800044979138199594) (lf 46730922074117)) (node (lf 62125695688745) (lf 109957605818408) (lf 62125695688745) (lf 62125695688745)) (node (lf 8634004080183119200394) (lf 950367285326413872) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175128783) (lf 8707709957593427836942) (lf 16175128783) (lf 16175128783))) (node (node (lf 10671579283) (lf 711647914283483152) (lf 8560226100085774745656) (lf 10671579283)) (node (lf 64324987297813) (lf 1080959575597252654) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 9002749773083725561864) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846250171) (lf 9003074038853966594068) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 8707628904894762926116) (lf 22541666230281)) (node (lf 57727112241161) (lf 8855220865286147522584) (lf 57727112241161) (lf 57727112241161)) (node (lf 68723839311925) (lf 102262903668794) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 765702099425329164) (lf 8389402717) (lf 8389402717))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 7231952430489609371686) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 918821191845249054) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172895966150788) (lf 116009482878988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 1062977062656868364) (lf 1908841) (lf 1908841))) (node (node (lf 2080563219) (lf 6442999860) (lf 9002839867066505691184) (lf 2080563219)) (node (lf 91882494582086001678942224) (lf 837764092583641132) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898132676) (lf 87970057125896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161841) (lf 6567779561946705330196) (lf 7584161841) (lf 7584161841))) (node (node (lf 1302559) (lf 7527055287578597376016) (lf 9002947960054632546364) (lf 1302559)) (node (lf 105015777091751) (lf 100059853537332) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 7674638242969750470664) (lf 64327135043605) (lf 64327135043605)) (node (lf 3219847) (lf 828753601639153702) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1062946279820984368) (lf 1138821)) (node (lf 88521290481808) (lf 918813493921579024) (lf 88521290481808) (lf 88521290481808)) (node (lf 35737953542169) (lf 112158508154932) (lf 35737953542169) (lf 35737953542169)) (node (lf 974871) (lf 9002857859474782650376) (lf 974871) (lf 974871))) (node (node (lf 900803497552822404) (lf 3178813) (lf 7010591500505180471332) (lf 900803497552822404)) (node (lf 90068884532266470469812234) (lf 7822320290746845429784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 11732417495893935570990) (lf 131948912312384) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 942187) (lf 792726996127137804) (lf 942187) (lf 942187))) (node (node (lf 88520417992841) (lf 3228021) (lf 6789194546121779052586) (lf 88520417992841)) (node (lf 11142112669538808283150) (lf 95665833492520) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135754527527676485861384) (lf 116009886548010) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056427) (lf 6567779558648170446862) (lf 2056427) (lf 2056427))) (node (node (lf 88520954929301) (lf 954873085252239432) (lf 7674674294856513683506) (lf 88520954929301)) (node (lf 102816619585683) (lf 900814489917128748) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 6051198663690790535176) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 6936768486617095995412) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 1062952876890751036) (lf 4630618117)) (node (lf 125355869642884) (lf 927820696397660176) (lf 125355869642884) (lf 125355869642884)) (node (lf 94905178124558541550600218) (lf 1080963973643763766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 936826793187459084) (lf 14564368585) (lf 14564368585))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 8707745998485074772004) (lf 9887652990688889487364)) (node (lf 59926672416811) (lf 86869740421150) (lf 59926672416811) (lf 59926672416811)) (node (lf 4362592305) (lf 927853679867445324) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 1044931877552914444) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 107212048400400) (lf 9002839863767970807850) (lf 1204243)) (node (lf 11745452175) (lf 102261024309288) (lf 11745452175) (lf 11745452175)) (node (lf 8560262142083443769480) (lf 1044951123167608870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823949) (lf 7010555459613533536270) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969822190145161576596) (lf 131954482577520) (lf 9003056040948131495986) (lf 7969822190145161576596)) (node (lf 29140480991253) (lf 6863008546213539004462) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 1062937482117349384) (lf 62127843418129) (lf 62127843418129)) (node (lf 15638143161) (lf 8560117993903508357140) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 7231871364596804927524) (lf 10134560903)) (node (lf 126455515504774) (lf 918817891967893528) (lf 126455515504774) (lf 126455515504774)) (node (lf 9224227824150620029082) (lf 954865381221597242) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056413) (lf 93469226123276) (lf 2056413) (lf 2056413))) (node (node (lf 87420906365063) (lf 3375445) (lf 7674638259462424887334) (lf 87420906365063)) (node (lf 59927477723149) (lf 837756398552432670) (lf 59927477723149) (lf 59927477723149)) (node (lf 97926681115943859833552900) (lf 131949717749856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1098979471933243404) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981059645083369476) (lf 107213927219244) (lf 6789203556619568693296) (lf 10182981059645083369476)) (node (lf 35737416605737) (lf 113256140750888) (lf 35737416605737) (lf 35737416605737)) (node (lf 42336231399437) (lf 1044951123972915250) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925327) (lf 738678309751390228) (lf 1925327) (lf 1925327))) (node (node (lf 12684894363) (lf 918813493921382416) (lf 9003056044246666379320) (lf 12684894363)) (node (lf 1499191) (lf 7600977388355065577518) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 6936723444023752441864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389369917) (lf 801730904363253796) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 6936768495413189017636) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 83569326587928) (lf 31338833158153) (lf 31338833158153)) (node (lf 95509714830349899919687724) (lf 954873077803057216) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14832804045) (lf 846766893925957644) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187857) (lf 3514795) (lf 7010609516003201613862) (lf 1187857)) (node (lf 1062952877965025444) (lf 954849988864278558) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 98531217785703672605851654) (lf 116011093688332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 6051198666989325418510) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671562903) (lf 107214598307894) (lf 8560136023695180660784) (lf 10671562903)) (node (lf 132503030833297) (lf 94566321913900) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062970472097464516) (lf 801715503818178568) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177961) (lf 7231862348601457147924) (lf 16175177961) (lf 16175177961))) (node (node (lf 10551960982613777367054) (lf 783705508321542160) (lf 7674728344649111994430) (lf 10551960982613777367054)) (node (lf 105015642841239) (lf 918836583665713204) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771141) (lf 6789203534629336137736) (lf 134704738771141) (lf 134704738771141)) (node (lf 3326211) (lf 1062940782262845478) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 936846589766008882) (lf 1204359)) (node (lf 417827) (lf 1080943082922835984) (lf 417827) (lf 417827)) (node (lf 11511056563710483300376) (lf 116554675683380) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1777815) (lf 9002866866674037407752) (lf 1777815) (lf 1777815))) (node (node (lf 1006739467) (lf 3350935) (lf 9002839860469435924516) (lf 1006739467)) (node (lf 102815948431499) (lf 8855355973274968883224) (lf 102815948431499) (lf 102815948431499)) (node (lf 12819325103) (lf 7822338331533634011208) (lf 12819325103) (lf 12819325103)) (node (lf 1925349) (lf 855777391849848844) (lf 1925349) (lf 1925349))) (node (node (lf 114909770817679) (lf 3449251) (lf 8560081977201117233194) (lf 114909770817679)) (node (lf 11879702699) (lf 112155286732840) (lf 11879702699) (lf 11879702699)) (node (lf 114912455614601) (lf 116012436684880) (lf 114912455614601) (lf 114912455614601)) (node (lf 15772246187) (lf 8560027918612425900046) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715631349911) (lf 927853686511222860) (lf 7010609522600271380530) (lf 101715631349911)) (node (lf 102266796662930) (lf 927836089560449068) (lf 102266796662930) (lf 102266796662930)) (node (lf 44535523155985) (lf 7674512142180183867400) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329169461) (lf 8560081965106489327636) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1044942876427747396) (lf 10000343173)) (node (lf 30239724216359) (lf 79173159485456) (lf 30239724216359) (lf 30239724216359)) (node (lf 105016045559963) (lf 918834385984782390) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564270233) (lf 765693303332175884) (lf 14564270233) (lf 14564270233))) (node (node (lf 9887797121270128132100) (lf 3424585) (lf 8707908128071660404772) (lf 9887797121270128132100)) (node (lf 33538124898317) (lf 6715398556030482104350) (lf 33538124898317) (lf 33538124898317)) (node (lf 4362543153) (lf 954875279510765644) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 855781789896425484) (lf 7315693605) (lf 7315693605))) (node (node (lf 82814444134824463330082835) (lf 107212585271320) (lf 8560136020396645777450) (lf 82814444134824463330082835)) (node (lf 12819226767) (lf 113254932676648) (lf 12819226767) (lf 12819226767)) (node (lf 7181295691) (lf 950360687853895722) (lf 7181295691) (lf 7181295691)) (node (lf 1080994218402152652) (lf 6789203537927871021070) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269787) (lf 684626314640162832) (lf 7674692312553558081592) (lf 1269787)) (node (lf 33538930286613) (lf 837765192497971246) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192721) (lf 6567779555349635563528) (lf 62128917192721) (lf 62128917192721)) (node (lf 134155989614776) (lf 7674692292762348781588) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 6494019616045590200356) (lf 11208351879)) (node (lf 31338833174565) (lf 83571205537816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548349) (lf 900822188377571386) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 103364830920716) (lf 1728667) (lf 1728667))) (node (node (lf 113810124972175) (lf 3539285) (lf 6789203551122010554406) (lf 113810124972175)) (node (lf 103915460059301) (lf 927828389891932190) (lf 103915460059301) (lf 103915460059301)) (node (lf 117111478853765) (lf 950352988990685192) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1044938474622779404) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876933) (lf 900827139535339566) (lf 8560090987698906873904) (lf 10268876933)) (node (lf 62126769446957) (lf 131948912312360) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132458639373) (lf 950373883738456132) (lf 51132458639373) (lf 51132458639373)) (node (lf 1695919) (lf 828750302298963988) (lf 1695919) (lf 1695919))) (node (node (lf 14832607393) (lf 1080943082922639376) (lf 8707718990081450033212) (lf 14832607393)) (node (lf 34638307680295) (lf 927837187193028654) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 6494019600652427411464) (lf 696403) (lf 696403)) (node (lf 2048190) (lf 882795697656070180) (lf 2048190) (lf 2048190)))) (node (node (node (lf 79791760605869320014209030) (lf 3424565) (lf 8560081973902582349860) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 819738701508034584) (lf 57728186064937) (lf 57728186064937)) (node (lf 12685099180) (lf 927853678659469376) (lf 12685099180) (lf 12685099180)) (node (lf 778319) (lf 1062939679260966924) (lf 778319) (lf 778319))) (node (node (lf 26939175854089) (lf 3342691) (lf 8707709970787567370278) (lf 26939175854089)) (node (lf 26941189349391) (lf 1080950780309930014) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503843527) (lf 134154579509260) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 7674512145478718750734) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282159251) (lf 918841538850160698) (lf 8560145030894435418160) (lf 12282159251)) (node (lf 131953275027600) (lf 837764092986343468) (lf 131953275027600) (lf 131953275027600)) (node (lf 100948774286038799349235726) (lf 936823494652559368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145137) (lf 9002749779680795328532) (lf 16175145137) (lf 16175145137))) (node (node (lf 105014166282383) (lf 79171280076816) (lf 9003056047545201262654) (lf 105014166282383)) (node (lf 855785096552530070) (lf 112155286831156) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9003002018649834406084) (lf 8560090965708674318344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 828755800662409258) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 1098971778305130538) (lf 90117)) (node (lf 855771900802187406) (lf 819734303461523472) (lf 9003074071839315427408) (lf 855771900802187406)) (node (lf 35737953558581) (lf 8322023476) (lf 35737953558581) (lf 35737953558581)) (node (lf 729159) (lf 8560117987306438590472) (lf 729159) (lf 729159))) (node (node (lf 84122371432581) (lf 3424567) (lf 7010564478907416199204) (lf 84122371432581)) (node (lf 32438747504683) (lf 900803493190172696) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356211759) (lf 954876376337989696) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 828753594659684364) (lf 843877) (lf 843877))) (node (node (lf 44533509398541) (lf 3178861) (lf 8560172046994641551398) (lf 44533509398541)) (node (lf 25841409253391) (lf 95661806960680) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874309) (lf 950352989795991572) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 828750301896310798) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 113262784528448) (lf 9002893910262034235440) (lf 1253401)) (node (lf 63225610018867) (lf 927836086473326636) (lf 63225610018867) (lf 63225610018867)) (node (lf 14027448519) (lf 6051171642093026263048) (lf 14027448519) (lf 14027448519)) (node (lf 132506789224625) (lf 7674593213570546450452) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 873778601320824964) (lf 3424537) (lf 936849888300892216) (lf 873778601320824964)) (node (lf 88255274414894044227608610) (lf 8855337954478412857360) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638710399019) (lf 837769590544482358) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 8707800026287440527368) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 3522881) (lf 8707709969688055742500) (lf 11476787339)) (node (lf 1053937981860438154) (lf 1080947480969609240) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12819226783) (lf 8855365006862502707272) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1098971775351734284) (lf 1990891) (lf 1990891))) (node (node (lf 114910844690577) (lf 3416479) (lf 8560090984400371990570) (lf 114910844690577)) (node (lf 12819243183) (lf 8321925160) (lf 12819243183) (lf 12819243183)) (node (lf 128106595131529) (lf 950352990869733412) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 8560036925811680657422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007061) (lf 116561319559252) (lf 8560145031993947045938) (lf 119309428007061)) (node (lf 33538930286643) (lf 94566322274348) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750412305) (lf 765699906710355976) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547861) (lf 7010564470111323176980) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 1099008062188847212) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 711652310450946072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138001394393259) (lf 954863184882860086) (lf 138001394393259) (lf 138001394393259)) (node (lf 778267) (lf 882786895388639244) (lf 778267) (lf 778267))) (node (node (lf 25840603766799) (lf 3457357) (lf 8560054953404329705510) (lf 25840603766799)) (node (lf 59926672416805) (lf 86865713987614) (lf 59926672416805) (lf 59926672416805)) (node (lf 1614019) (lf 954876379022393422) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1098976173398310924) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 8560172049193664806954) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 918844280247222312) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980235) (lf 1062965521945559082) (lf 13758980235) (lf 13758980235)) (node (lf 1974507) (lf 7231970431693979353102) (lf 1974507) (lf 1974507))) (node (node (lf 1269907) (lf 711647910256951312) (lf 7674701319752812838968) (lf 1269907)) (node (lf 33538661720085) (lf 927837185984954414) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858284177) (lf 7674584199774221926408) (lf 114912858284177) (lf 114912858284177)) (node (lf 2056427) (lf 8707800032884510294036) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3457327) (lf 7231889378995314442276) (lf 1122313)) (node (lf 57727649128487) (lf 783709902341521432) (lf 57727649128487) (lf 57727649128487)) (node (lf 68723570860085) (lf 954865382027067450) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 129753110380556) (lf 1810525) (lf 1810525))) (node (node (lf 113810124955783) (lf 3539291) (lf 8560090982201348735014) (lf 113810124955783)) (node (lf 130304812916909) (lf 7822320294045380313118) (lf 130304812916909) (lf 130304812916909)) (node (lf 7822338331541218279556) (lf 1098994316682887176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892551) (lf 1098986069003108364) (lf 1892551) (lf 1892551))) (node (node (lf 1237015) (lf 112163272884276) (lf 7674674293757002055728) (lf 1237015)) (node (lf 62126769446929) (lf 7527055302971760164908) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323589) (lf 1099008065611399276) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194641) (lf 1098966279941685268) (lf 7584194641) (lf 7584194641))) (node (node (lf 120958896832666) (lf 774698309066784784) (lf 9002893916859104002108) (lf 120958896832666)) (node (lf 105015777091763) (lf 1080959575597514798) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990867) (lf 6567833598545164107784) (lf 1990867) (lf 1990867)) (node (lf 3162371) (lf 765703206855852070) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 882802294725836848) (lf 155659)) (node (lf 10805829777) (lf 837748701971038224) (lf 10805829777) (lf 10805829777)) (node (lf 35737953558553) (lf 109959484866612) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 7674692286165279014920) (lf 679959) (lf 679959))) (node (node (lf 684626317392527492) (lf 3391803) (lf 8707664933691781955620) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 83569326686232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 34638576148511) (lf 116554675683392) (lf 34638576148511) (lf 34638576148511)) (node (lf 827427) (lf 1044926379994693644) (lf 827427) (lf 827427))) (node (node (lf 10035389090457605750796) (lf 3285391) (lf 9003056034351061729318) (lf 10035389090457605750796)) (node (lf 11142112670088899674150) (lf 954858784151683112) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 99135754527527676485877828) (lf 1062965520469164052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846266603) (lf 6125057700878335901710) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330573028832560988180) (lf 13087244352) (lf 9003056039848619868208) (lf 10330573028832560988180)) (node (lf 92487031319406406334308386) (lf 94566322012204) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893197967) (lf 7674485120582419595272) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 8707628896098669903892) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 855787294031331388) (lf 4630585349)) (node (lf 125905692565637) (lf 8855355968876922372112) (lf 125905692565637) (lf 125905692565637)) (node (lf 94902964506261946789871642) (lf 918834384642506806) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288969) (lf 792711602964119564) (lf 6510288969) (lf 6510288969))) (node (node (lf 909820593553129611) (lf 3227973) (lf 8707718976887310499876) (lf 909820593553129611)) (node (lf 26941055131685) (lf 86865713889310) (lf 26941055131685) (lf 26941055131685)) (node (lf 4362592317) (lf 1080973869248675912) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 855780690384781324) (lf 1876069) (lf 1876069))) (node (node (lf 936845490254913678) (lf 107212047908880) (lf 7231952432688632627242) (lf 936845490254913678)) (node (lf 11745452199) (lf 100063880069160) (lf 11745452199) (lf 11745452199)) (node (lf 7969930299079227113608) (lf 950352991003951142) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057873101) (lf 6567833601843698991118) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119309428007049) (lf 131948912312387) (lf 8560226096787239862322) (lf 119309428007049)) (node (lf 33538661834789) (lf 95663954493486) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535388905489) (lf 846764700003172360) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443580633) (lf 6936804515414115024916) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 6789149506826970382372) (lf 2617319431)) (node (lf 127005875298439) (lf 819738698689347608) (lf 127005875298439) (lf 127005875298439)) (node (lf 138001528610987) (lf 900822184887844922) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 1098959680723648524) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 87420906365067) (lf 3457359) (lf 6936768496512700645414) (lf 87420906365067)) (node (lf 33538124849165) (lf 819741997895434270) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734412161093) (lf 1080980466318442580) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 936849882931986444) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 13087014952) (lf 8707908131370195288106) (lf 46732801155093)) (node (lf 35737416622097) (lf 954875276826345512) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 1044951123838697520) (lf 1679437) (lf 1679437)) (node (lf 1974479) (lf 9002857862773317533710) (lf 1974479) (lf 1974479))) (node (node (lf 10671579275) (lf 783705503087001616) (lf 8707800052675719594040) (lf 10671579275)) (node (lf 93089501971846011145191444) (lf 95665833639982) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579089) (lf 6494001586253917896712) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566573) (lf 747687708834709540) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 40133852274697) (lf 3211569) (lf 9002776810074652622884) (lf 40133852274697)) (node (lf 31339370061861) (lf 783709906368053272) (lf 31339370061861) (lf 31339370061861)) (node (lf 68723839311917) (lf 1080966173472718906) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820749) (lf 792723697592205324) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600842271574581174410) (lf 3440993) (lf 8560118003799113007142) (lf 7600842271574581174410)) (node (lf 1062946280693907620) (lf 918821193724297246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1630279) (lf 116009885581324) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 1099005860212703244) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2080563207) (lf 13087014964) (lf 7010609521500759752752) (lf 2080563207)) (node (lf 97318524526737) (lf 94562295382060) (lf 97318524526737) (lf 97318524526737)) (node (lf 990906280989769924) (lf 747672307484426248) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129454063665) (lf 6789140490831622602772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960965571011592206) (lf 7600842263873569800208) (lf 8707908141265799938108) (lf 10551960965571011592206)) (node (lf 105015777091735) (lf 100062001020980) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 8560081958509419560968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3252619) (lf 846768000148668454) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3358995) (lf 828760198708920370) (lf 1204357)) (node (lf 303139) (lf 927820693310537744) (lf 303139) (lf 303139)) (node (lf 31339638497305) (lf 954876376337989684) (lf 31339638497305) (lf 31339638497305)) (node (lf 103367511432038938879508502) (lf 7231979435594699227144) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 900803498022609030) (lf 3244349) (lf 7674674287159932289060) (lf 900803498022609030)) (node (lf 90068884532267569981440010) (lf 900803494800850968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 11732417495893667069982) (lf 8322285632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 942115) (lf 801734195516096524) (lf 942115) (lf 942115))) (node (node (lf 97316511015049) (lf 3277173) (lf 6936768498711723900970) (lf 97316511015049)) (node (lf 97318524510375) (lf 102258474123304) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595147973) (lf 116010289201200) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925323) (lf 6789140487533087719438) (lf 1925323) (lf 1925323))) (node (node (lf 84122774184073) (lf 109964249792584) (lf 8560118010396182773810) (lf 84122774184073)) (node (lf 133603213631667) (lf 900814491796176940) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 6493920521460625080328) (lf 44535523156041) (lf 44535523156041)) (node (lf 1126034063570387122) (lf 7010555462912068419604) (lf 1126034063570387122) (lf 1126034063570387122)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 1098981673909780540) (lf 2483200005)) (node (lf 15302172804) (lf 954842292282884112) (lf 15302172804) (lf 15302172804)) (node (lf 94905178124557991190806554) (lf 100063880151094) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777877) (lf 87970862497804) (lf 1777877) (lf 1777877))) (node (node (lf 9887797105876965343236) (lf 3293511) (lf 8560226089090658467876) (lf 9887797105876965343236)) (node (lf 33538124898341) (lf 774706001621647390) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738222010417) (lf 8855365009061525962828) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258149) (lf 1062946276330831884) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 107212584779800) (lf 7010609518202224869418) (lf 1543675923)) (node (lf 105015105872015) (lf 102262903357480) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443753096) (lf 1062965521677123622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823917) (lf 7674638246268285353998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822186296669536392) (lf 6420151563962208682000) (lf 9003074055346641010738) (lf 7969822186296669536392)) (node (lf 64324987412517) (lf 819750793988456494) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 1098966279136378888) (lf 62128917192777) (lf 62128917192777)) (node (lf 16376463576) (lf 8707691946493453205524) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 11208302727) (lf 3195179) (lf 7674593222366639472676) (lf 11208302727)) (node (lf 126456052375686) (lf 927825091356852248) (lf 126456052375686) (lf 126456052375686)) (node (lf 9224227824150619963546) (lf 102261024358458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810587) (lf 96767761055756) (lf 1810587) (lf 1810587))) (node (node (lf 96216999387271) (lf 3391829) (lf 8560081975002093977638) (lf 96216999387271)) (node (lf 97318390292645) (lf 837756400431480862) (lf 97318390292645) (lf 97318390292645)) (node (lf 117111747322053) (lf 950340894362599432) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 855787287454646284) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981059645284720644) (lf 107213927448620) (lf 6936777509209513541680) (lf 10182981059645284720644)) (node (lf 26941055115281) (lf 113258019799080) (lf 26941055115281) (lf 26941055115281)) (node (lf 59928820162629) (lf 1062965522482430002) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925295) (lf 747685509006147604) (lf 1925295) (lf 1925295))) (node (node (lf 12684845205) (lf 927820693310341136) (lf 9003074058645175894072) (lf 12684845205)) (node (lf 34638441930803) (lf 918829987938271278) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118928) (lf 7010510420318724866056) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727329366077) (lf 828752502127525924) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79791760533807327459983364) (lf 3277107) (lf 7010555471708161441828) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 83571205636120) (lf 57728185999397) (lf 57728185999397)) (node (lf 11658900734477227950124) (lf 109957605818432) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810645) (lf 882795691481792524) (lf 1810645) (lf 1810645))) (node (node (lf 9346855575561) (lf 3539297) (lf 7231970444888118886438) (lf 9346855575561)) (node (lf 1433647) (lf 954849990743326750) (lf 1433647) (lf 1433647)) (node (lf 13893181639) (lf 116011630624780) (lf 13893181639) (lf 13893181639)) (node (lf 13282160193960348811304) (lf 6124985643284297842702) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10268893319) (lf 107214598537270) (lf 8707709976285125509168) (lf 10268893319)) (node (lf 97318457409680) (lf 819749694476828716) (lf 97318457409680) (lf 97318457409680)) (node (lf 1062970472298815684) (lf 828737101985054728) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16175177937) (lf 7674584206371291693076) (lf 16175177937) (lf 16175177937))) (node (node (lf 86441664369572064459407374) (lf 79169132593168) (lf 8560172060188781084734) (lf 86441664369572064459407374)) (node (lf 100617327796375) (lf 102261024309300) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 6936777487219280986120) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 1098969579281874982) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1044932980823097394) (lf 1597575)) (node (lf 1351717) (lf 79173159223312) (lf 1351717) (lf 1351717)) (node (lf 12416639129) (lf 116556554731572) (lf 12416639129) (lf 12416639129)) (node (lf 1728711) (lf 7674728314962298044424) (lf 1728711) (lf 1728711))) (node (node (lf 2885787659) (lf 3375425) (lf 7010609514903689986084) (lf 2885787659)) (node (lf 129205167038635) (lf 918817895189413912) (lf 129205167038635) (lf 129205167038635)) (node (lf 12819325087) (lf 918844281589432392) (lf 12819325087) (lf 12819325087)) (node (lf 1990885) (lf 882798990016725004) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559503) (lf 3187075) (lf 8707655929791062081578) (lf 114910844559503)) (node (lf 105015240155303) (lf 113254932578344) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 127557510103144) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9002749776382260445198) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 112163273048140) (lf 7674692309255023198258) (lf 101715094462601)) (node (lf 133053390700723) (lf 954857685445673004) (lf 133053390700723) (lf 133053390700723)) (node (lf 53331750412361) (lf 8707529810309797806088) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936101522781798452) (lf 8707655917696434176020) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 1044949473497514064) (lf 11074084997)) (node (lf 30239724199943) (lf 1080943083728535568) (lf 30239724199943) (lf 30239724199943)) (node (lf 138001528627387) (lf 918834387863830582) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777817) (lf 792714901499052044) (lf 1777817) (lf 1777817))) (node (node (lf 9887797121270329483268) (lf 3539273) (lf 9003074047650059616292) (lf 9887797121270329483268)) (node (lf 59927477723179) (lf 6862972508620426952734) (lf 59927477723179) (lf 59927477723179)) (node (lf 11806208975238779568176) (lf 1080976068271931468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564549) (lf 882803388063301644) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 878297595452440606) (lf 8707709972986590625834) (lf 10134659219)) (node (lf 1450033) (lf 116553870213160) (lf 1450033) (lf 1450033)) (node (lf 5302214667) (lf 950362886877184042) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218402152620) (lf 6936777490517815869454) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080595979) (lf 8855121781696298680336) (lf 8560136028093227171896) (lf 2080595979)) (node (lf 64325524332597) (lf 837765194645454894) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858317001) (lf 6789140484234552836104) (lf 114912858317001) (lf 114912858317001)) (node (lf 15571026104) (lf 8707709960891962720276) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 6567806592340562624548) (lf 13355835527)) (node (lf 22542605918217) (lf 774702703086764056) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738222026805) (lf 918836585008037946) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056395) (lf 104464342564876) (lf 2056395) (lf 2056395))) (node (node (lf 113811198713999) (lf 3473751) (lf 6936777503711955402790) (lf 113811198713999)) (node (lf 130303739125925) (lf 954849988058808350) (lf 130303739125925) (lf 130303739125925)) (node (lf 125908377247941) (lf 936823494854443016) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 1062952873400696844) (lf 6912794663) (lf 6912794663))) (node (node (lf 14295441557) (lf 918841538044854318) (lf 8707664940288851722288) (lf 14295441557)) (node (lf 62125695672337) (lf 8322285608) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551661581) (lf 1062965523690389572) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992568866095278) (lf 882793497827508244) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 14832607381) (lf 79173159026704) (lf 9002866895261339729980) (lf 14832607381)) (node (lf 93694038668630720082395158) (lf 927837189072076846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 6789167505832317108232) (lf 942163) (lf 942163)) (node (lf 8389533793) (lf 936838893184614436) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 79791760605869320014209028) (lf 3506485) (lf 8707655926492527198244) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 819738703387082776) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564735) (lf 954875276826345536) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1098968476816801804) (lf 778271) (lf 778271))) (node (node (lf 44531361898505) (lf 3178857) (lf 9002857875967457067046) (lf 44531361898505)) (node (lf 34637904994343) (lf 94562295316520) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893165191) (lf 950350790370050062) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 738678309348737038) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671546503) (lf 107214866743354) (lf 8707718983484380266544) (lf 10671546503)) (node (lf 131953275011216) (lf 837764095133827116) (lf 131953275011216) (lf 131953275011216)) (node (lf 12322848423588720623630) (lf 1044909887320064008) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16174948529) (lf 6494001592850987663380) (lf 16174948529) (lf 16174948529))) (node (node (lf 105014032031887) (lf 1080943082922737680) (lf 8560226106682844512324) (lf 105014032031887)) (node (lf 828762948696850582) (lf 113254932676660) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8117540287063797563540) (lf 9002812823478508863496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3211529) (lf 846770199171924010) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 801737501433020464) (lf 155653)) (node (lf 855771900802154638) (lf 819734305340571664) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 31339772813353) (lf 918844280247222324) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 8707691939896383438856) (lf 974937) (lf 974937))) (node (node (lf 110510650499205) (lf 3473719) (lf 7231925407792333471780) (lf 110510650499205)) (node (lf 25841543503883) (lf 918817891968090136) (lf 25841543503883) (lf 25841543503883)) (node (lf 35738356211743) (lf 113256140750912) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 846767993437601804) (lf 876645) (lf 876645))) (node (node (lf 44533509398537) (lf 3244397) (lf 8560226090190170095654) (lf 44533509398537)) (node (lf 34637770743823) (lf 900815587817930792) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535120437257) (lf 950356288330924052) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 936836692953399310) (lf 7315742763) (lf 7315742763))) (node (node (lf 31337759285257) (lf 116561319460928) (lf 8560226095687728234544) (lf 31337759285257)) (node (lf 32439150206995) (lf 954857684640202796) (lf 32439150206995) (lf 32439150206995)) (node (lf 14027448463) (lf 6124958618387998687240) (lf 14027448463) (lf 14027448463)) (node (lf 1085497268139327664) (lf 6494019607249497178132) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1089541) (lf 3473689) (lf 1044936279357980728) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 900799098633388048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064487979) (lf 837769592691966006) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288981) (lf 9002947931467330224136) (lf 6510288981) (lf 6510288981))) (node (node (lf 13624270987) (lf 3547567) (lf 9002857874867945439268) (lf 13624270987)) (node (lf 1053944578930204810) (lf 83571205996568) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 860289795624386718) (lf 927851482723237960) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925315) (lf 801737494051029004) (lf 1925315) (lf 1925315))) (node (node (lf 792721505079378056) (lf 3506557) (lf 8707664936990316838954) (lf 792721505079378056)) (node (lf 11879702671) (lf 100059853537320) (lf 11879702671) (lf 11879702671)) (node (lf 128107668971721) (lf 950356289404665892) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824881924623630630956) (lf 6789167509130851991566) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 101715631349897) (lf 1080980471888609364) (lf 8707718984583891894322) (lf 101715631349897)) (node (lf 31339638579237) (lf 1080958476891324460) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 792721504474628104) (lf 62127843434513) (lf 62127843434513)) (node (lf 134706416615636) (lf 7674647256766074994708) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 882795696851320965) (lf 3211559) (lf 6272640672762163413028) (lf 882795696851320965)) (node (lf 88859811120685952352403462) (lf 711652312329994264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911276715) (lf 1080963973644025910) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007691) (lf 936830091722391564) (lf 1007691) (lf 1007691))) (node (node (lf 43432789811215) (lf 3359055) (lf 8707628905994274553894) (lf 43432789811215)) (node (lf 33538393350157) (lf 86867861471262) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630403) (lf 1080977167783559246) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 846777889042399244) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 107212987695134) (lf 8707746001783609655338) (lf 1220629)) (node (lf 35737416622121) (lf 927851479636181032) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893197963) (lf 1098994318964588586) (lf 13893197963) (lf 13893197963)) (node (lf 16175161551) (lf 7674692289463813898254) (lf 16175161551) (lf 16175161551))) (node (node (lf 1269899) (lf 7526983229984559317008) (lf 8560172056890246201400) (lf 1269899)) (node (lf 64325524299813) (lf 954858784151830574) (lf 64325524299813) (lf 64325524299813)) (node (lf 132505178595473) (lf 8560027915313891016712) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056379) (lf 9002947938064399990804) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13745036271623) (lf 3506479) (lf 7674611236765148987428) (lf 13745036271623)) (node (lf 31338833174537) (lf 7379481339386699038744) (lf 31338833174537) (lf 31338833174537)) (node (lf 68723570860077) (lf 954865383906115642) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321749) (lf 134151156957196) (lf 6510321749) (lf 6510321749))) (node (node (lf 6420178585566483398790) (lf 3318163) (lf 8707664934791293583398) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 900806793335734302) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412634141899923931268) (lf 116008409006092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892519) (lf 1044949469739221004) (lf 1892519) (lf 1892519))) (node (node (lf 2080579607) (lf 113262784528436) (lf 8560118009296671146032) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 783720899605282860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306960662733) (lf 639585914816921608) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194609) (lf 6272631656766815633428) (lf 7584194609) (lf 7584194609))) (node (node (lf 120958896783508) (lf 783705504295010320) (lf 8560226102284798001212) (lf 120958896783508)) (node (lf 101717107957927) (lf 95665833902126) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 6789194527430081380360) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 792724804620124198) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 936845490254381104) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 837748703850086416) (lf 88521357598865) (lf 88521357598865)) (node (lf 31339772715033) (lf 954875276826345524) (lf 31339772715033) (lf 31339772715033)) (node (lf 974919) (lf 8560136001704948105224) (lf 974919) (lf 974919))) (node (node (lf 7379382255801213173892) (lf 3440955) (lf 9002812838871671652388) (lf 7379382255801213173892)) (node (lf 90068884532267570048622626) (lf 1080947480969347096) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 34638576082975) (lf 1080980466318344256) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 1062940778772611084) (lf 876647) (lf 876647))) (node (node (lf 10035389090457605750792) (lf 3457393) (lf 9003074048749571244070) (lf 10035389090457605750792)) (node (lf 11142112670088899674126) (lf 95663954444328) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 99135164195684672269221896) (lf 116009483894820) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726091) (lf 6272631653468280750094) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988168) (lf 918844288233209928) (lf 9003074054247129382960) (lf 10330573028832560988168)) (node (lf 92487031301390908245950482) (lf 7527172396562072010796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13893165199) (lf 8559928836122088685576) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 6567833605142233874452) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 936852087324147772) (lf 1409392645)) (node (lf 11544076420) (lf 918813497142902800) (lf 11544076420) (lf 11544076420)) (node (lf 94905178124558541550665770) (lf 927841584031465526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288921) (lf 828740400519954444) (lf 6510288921) (lf 6510288921))) (node (node (lf 24740152582155) (lf 3260741) (lf 9002866882067200196644) (lf 24740152582155)) (node (lf 33538393350187) (lf 927828389891735582) (lf 33538393350187) (lf 33538393350187)) (node (lf 35738356228145) (lf 109959485063240) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 882802288551657484) (lf 7315726437) (lf 7315726437))) (node (node (lf 7674638256168252850312) (lf 107212048171024) (lf 8560118005998136262698) (lf 7674638256168252850312)) (node (lf 105015105904783) (lf 102258876825640) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560226109437932765320) (lf 950356289538883622) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 6789194530728616263694) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6789122479188201341064) (lf 131954482479200) (lf 8707800049377184710706) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 1080959575597154350) (lf 33538661834773) (lf 33538661834773)) (node (lf 62128917192781) (lf 936836692550746120) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443580601) (lf 7231952420594004721684) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 6936723459416915230756) (lf 2617368583)) (node (lf 100067236438150) (lf 83567179005976) (lf 100067236438150) (lf 100067236438150)) (node (lf 102816351084699) (lf 918836583665762362) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 90170691190796) (lf 1810643) (lf 1810643))) (node (node (lf 96216999387275) (lf 3490127) (lf 7010555472807673069606) (lf 96216999387275)) (node (lf 59927477723173) (lf 819742000042917918) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926681079912863791333380) (lf 116556554829908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1044936275599491084) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801122309) (lf 107213926957100) (lf 9003056036550084984874) (lf 46732801122309)) (node (lf 62126769446959) (lf 112156629106728) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928820162635) (lf 1098994319367241776) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974447) (lf 8560145012202737745934) (lf 1974447) (lf 1974447))) (node (node (lf 12550660251) (lf 79169132494864) (lf 9002947957855609290808) (lf 12550660251)) (node (lf 93091568025198314593337380) (lf 7822320302841473335342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178546321) (lf 6567788562548890320904) (lf 132505178546321) (lf 132505178546321)) (node (lf 8389566525) (lf 765702107344224292) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 40134926016521) (lf 3244337) (lf 6567833613938326896676) (lf 40134926016521)) (node (lf 26940786647049) (lf 83567179104280) (lf 26940786647049) (lf 26940786647049)) (node (lf 68723570810925) (lf 918844280247222336) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369941) (lf 801730896981164044) (lf 8389369941) (lf 8389369941))) (node (node (lf 7600842271574581174406) (lf 3473761) (lf 8707691956389057855526) (lf 7600842271574581174406)) (node (lf 1062952877965025450) (lf 927828391100006430) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5302198343) (lf 116010288283660) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040680) (lf 1099008059235991564) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3691241495) (lf 13087244340) (lf 7231970450385677025328) (lf 3691241495)) (node (lf 132503030849709) (lf 918828887084269612) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062963875027697860) (lf 765686706262343688) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7583965233) (lf 6936714443421567451156) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960982613777399830) (lf 783705506442493968) (lf 9003056046445689634876) (lf 10551960982613777399830)) (node (lf 101717107859607) (lf 100063880069172) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 8707655911099364409352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293443) (lf 936839992696242214) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3391763) (lf 846774597218435122) (lf 1597573)) (node (lf 319523) (lf 954842291477413904) (lf 319523) (lf 319523)) (node (lf 35737953443865) (lf 113256140750900) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 7674701293364533772296) (lf 1777875) (lf 1777875))) (node (node (lf 900803498022609028) (lf 3162431) (lf 8560118002699601379364) (lf 900803498022609028)) (node (lf 102816082665643) (lf 900803496679899160) (lf 102816082665643) (lf 102816082665643)) (node (lf 11732412989545260630046) (lf 131949717749824) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 106994141370981130044981282) (lf 828755793682972684) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114908697059465) (lf 3309941) (lf 7010555475006696325162) (lf 114908697059465)) (node (lf 105015240155307) (lf 4295393320) (lf 105015240155307) (lf 105015240155307)) (node (lf 110514274869385) (lf 116010423418930) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925291) (lf 6936714440123032567822) (lf 1925291) (lf 1925291))) (node (node (lf 101715094462613) (lf 1080973874818842696) (lf 8707691962986127622194) (lf 101715094462613)) (node (lf 133602945163411) (lf 918828888426643500) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 6567707497755597504520) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 7231916391796985692180) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 936853186835775550) (lf 4630683653)) (node (lf 125355869642884) (lf 954842294161932304) (lf 125355869642884) (lf 125355869642884)) (node (lf 105016045559987) (lf 900819987475267638) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 738671705165299724) (lf 14564368537) (lf 14564368537))) (node (node (lf 81000834017446539126980612) (lf 3375433) (lf 8707800041680603316260) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 774706003769131038) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362575929) (lf 927853681746493516) (lf 4362575929) (lf 4362575929)) (node (lf 7852630117) (lf 1098975073886666764) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812111379) (lf 900827138058944536) (lf 7231970447087142141994) (lf 1812111379)) (node (lf 12819226791) (lf 109955995140136) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 950356289807319082) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 8560081961807954444302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822190145161576584) (lf 684626312492679184) (lf 7010609525898806263864) (lf 7969822190145161576584)) (node (lf 64324987412501) (lf 819750796135940142) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 6125057697579801018376) (lf 53331750363153) (lf 53331750363153)) (node (lf 16376463544) (lf 9002839851673342902292) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 8560036937906308562980) (lf 13355786375)) (node (lf 1035927981531652230) (lf 954846689523728408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9224218816401005428890) (lf 1080966172667019322) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 97867272699916) (lf 1728715) (lf 1728715))) (node (node (lf 113809185431687) (lf 3473749) (lf 8707655927592038826022) (lf 113809185431687)) (node (lf 103915728511147) (lf 900806791725056030) (lf 103915728511147) (lf 103915728511147)) (node (lf 125907840344261) (lf 116009215262728) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 882808885621522444) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268876947) (lf 878301994572759086) (lf 7231925414389403238448) (lf 10268876947)) (node (lf 62125695672361) (lf 116554675683368) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535388872717) (lf 950367286131720252) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892559) (lf 765699907515662356) (lf 1892559) (lf 1892559))) (node (node (lf 12684894357) (lf 954842291477217296) (lf 7231979464182001549372) (lf 12684894357)) (node (lf 31339772796967) (lf 918829989817319470) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360086160) (lf 7674593206973476683784) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 114852565098911132447113276) (lf 846766900637040676) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 7231916400593078714404) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 819738699360550936) (lf 57727112224777) (lf 57727112224777)) (node (lf 11658900736126696718380) (lf 1080973869248479296) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810637) (lf 936838887815544844) (lf 1810637) (lf 1810637))) (node (node (lf 26939175854093) (lf 3162467) (lf 7674692302657953431590) (lf 26939175854093)) (node (lf 26941189349415) (lf 1080950779504492574) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503794375) (lf 116012436029452) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960214593576) (lf 6789068429939049660430) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 12282175639) (lf 107214866481210) (lf 9002857881465015205936) (lf 12282175639)) (node (lf 131953275027628) (lf 819749696624312364) (lf 131953275027628) (lf 131953275027628)) (node (lf 1695823) (lf 846751500762972168) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 8560027921910960783380) (lf 16175177905) (lf 16175177905))) (node (node (lf 88521357582479) (lf 918813493921480720) (lf 8560226103384309628990) (lf 88521357582479)) (node (lf 105015642742935) (lf 102262903357492) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 7010564463514253410312) (lf 134704738771093) (lf 134704738771093)) (node (lf 3514795) (lf 792727003643379754) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1098976176351641650) (lf 1204363)) (node (lf 29140078370853) (lf 7527172381168909221904) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416630936) (lf 131948912312372) (lf 12416630936) (lf 12416630936)) (node (lf 1728663) (lf 8707745983091911983112) (lf 1728663) (lf 1728663))) (node (node (lf 2885804043) (lf 3408193) (lf 7231970443788607258660) (lf 2885804043)) (node (lf 102816082649227) (lf 927825092565123096) (lf 102816082649227) (lf 102816082649227)) (node (lf 105015642808479) (lf 8855355999663247949896) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876163) (lf 936842186350477324) (lf 1876163) (lf 1876163))) (node (node (lf 97317584773257) (lf 3219847) (lf 9002803834970951778346) (lf 97317584773257)) (node (lf 97318524477583) (lf 116553870114856) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 129756533358700) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 6494001589552452780046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520954912905) (lf 112163273277516) (lf 9002857882564526833714) (lf 88520954912905)) (node (lf 133053122240658) (lf 8855392013067104190508) (lf 133053122240658) (lf 133053122240658)) (node (lf 62127843434569) (lf 9002677715489687502856) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676543674628493180980) (lf 9002803822876323872788) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1062963872007028816) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 6420178589958019465240) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103916399648939) (lf 927841585239539766) (lf 103916399648939) (lf 103916399648939)) (node (lf 761931) (lf 801722100888010764) (lf 761931) (lf 761931))) (node (node (lf 1171471) (lf 3342667) (lf 6494019617145101828134) (lf 1171471)) (node (lf 59926403964941) (lf 783713200876404766) (lf 59926403964941) (lf 59926403964941)) (node (lf 565315) (lf 112158508318796) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 936846584397053964) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 878304192522305566) (lf 8560145027595900534826) (lf 12013707411)) (node (lf 26941189365801) (lf 6442975272) (lf 26941189365801) (lf 26941189365801)) (node (lf 99740291179273090748661770) (lf 950367284923760682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218401956012) (lf 7010564466812788293646) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3959676955) (lf 684626316519211024) (lf 8707709980683172020280) (lf 3959676955)) (node (lf 31339638464533) (lf 837765196524503086) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595533) (lf 6936714436824497684488) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056315) (lf 9002857866071852417044) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 6789167521225479897124) (lf 11208417415)) (node (lf 57727112241189) (lf 7379472332187444281368) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738222026797) (lf 918836586887086138) (lf 35738222026797) (lf 35738222026797)) (node (lf 1663131) (lf 107762877497356) (lf 1663131) (lf 1663131))) (node (node (lf 96217938911371) (lf 3359067) (lf 7010564480006927826982) (lf 96217938911371)) (node (lf 130304812884139) (lf 86867861569566) (lf 130304812884139) (lf 130304812884139)) (node (lf 117111747289221) (lf 950373879711924232) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 1098981670956531724) (lf 1908967) (lf 1908967))) (node (node (lf 117108257235077) (lf 107214061436974) (lf 9002812845468741419056) (lf 117108257235077)) (node (lf 35737416572945) (lf 131949717749800) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827939109294114947140) (lf 1098994320709419076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 936836693356052500) (lf 1974385) (lf 1974385))) (node (node (lf 103364831690900) (lf 774698305040252944) (lf 7674728343549600366652) (lf 103364831690900)) (node (lf 93696104730989123407855654) (lf 954858784957300782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 6936741458422261956616) (lf 679955) (lf 679955)) (node (lf 8389533761) (lf 1044925284241702948) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 9002803831672416895012) (lf 84122371432583)) (node (lf 57728185999369) (lf 837753097870065688) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356244535) (lf 112156629106752) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321745) (lf 765703198936973324) (lf 6510321745) (lf 6510321745))) (node (node (lf 44533509398543) (lf 3211625) (lf 8560145025396877279270) (lf 44533509398543)) (node (lf 26941189316623) (lf 94564442800168) (lf 26941189316623) (lf 26941189316623)) (node (lf 15503777927) (lf 950352989393338382) (lf 15503777927) (lf 15503777927)) (node (lf 15638241481) (lf 747685508603494414) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282224791) (lf 107214866972730) (lf 7674728336952530599984) (lf 12282224791)) (node (lf 1466419) (lf 837764097012875308) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720590862) (lf 1062924286097981448) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057856721) (lf 6567788569145960087572) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014031999119) (lf 79173159125008) (lf 8707908145663846449220) (lf 105014031999119)) (node (lf 855785096552431766) (lf 116553870213172) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002018649834406036) (lf 6936804508817045258248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 882798996190953514) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 828759099197292592) (lf 90119)) (node (lf 855771350710796430) (lf 837748699823554576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339772813337) (lf 954873077803057204) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 7010609499510527197192) (lf 729111) (lf 729111))) (node (node (lf 110511187370117) (lf 3211577) (lf 7674647265562168016932) (lf 110511187370117)) (node (lf 32438747488267) (lf 927825091357048856) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738356146207) (lf 1080977167783411776) (lf 35738356146207) (lf 35738356146207)) (node (lf 942181) (lf 882796790993436684) (lf 942181) (lf 942181))) (node (node (lf 10035244958226898321416) (lf 3309933) (lf 8707800042780114944038) (lf 10035244958226898321416)) (node (lf 34637770711055) (lf 918829986595848232) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729259970569) (lf 950357387842568212) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1044923084010487822) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330428896601853558792) (lf 13087014976) (lf 9002947953457562779696) (lf 10330428896601853558792)) (node (lf 63225610002451) (lf 94564442964012) (lf 63225610002451) (lf 63225610002451)) (node (lf 13893198023) (lf 6493893499862860808200) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 6567806583544469602324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 3490073) (lf 1062950677867495480) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 7600977371862391160848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576115755) (lf 837769594571014198) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 9003056017858387312648) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476885643) (lf 3178821) (lf 7674701308757696561188) (lf 11476885643)) (node (lf 1053944579064422538) (lf 1080947481775046680) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 35738356260921) (lf 8855392028460266979400) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990851) (lf 828759092217905164) (lf 1990851) (lf 1990851))) (node (node (lf 936836693155233928) (lf 3539325) (lf 9002812842170206535722) (lf 936836693155233928)) (node (lf 105015105904807) (lf 918834384642424872) (lf 105015105904807) (lf 105015105904807)) (node (lf 128107132035209) (lf 950357388916310052) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 6936741461720796839950) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 119307817394313) (lf 116561319788628) (lf 9002866889763781591090) (lf 119307817394313)) (node (lf 31339638579221) (lf 95661807009838) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 801728703729385480) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896951) (lf 8707664924895688933396) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1105927) (lf 3227943) (lf 6494001601647080685604) (lf 1105927)) (node (lf 100617059360903) (lf 783709901133512728) (lf 100617059360903) (lf 100617059360903)) (node (lf 105015911276699) (lf 100063880413238) (lf 105015911276699) (lf 105015911276699)) (node (lf 614427) (lf 1044916484389896204) (lf 614427) (lf 614427))) (node (node (lf 43433863553039) (lf 3408207) (lf 6567833615037838524454) (lf 43433863553039)) (node (lf 59927477755949) (lf 86869740519454) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663171) (lf 113258019946574) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 855785088431357964) (lf 15638241445) (lf 15638241445))) (node (node (lf 46730922074131) (lf 107212987924510) (lf 8560226092389193351210) (lf 46730922074131)) (node (lf 26941189333009) (lf 954873077803057192) (lf 26941189333009) (lf 26941189333009)) (node (lf 15772246155) (lf 950362887279837232) (lf 15772246155) (lf 15772246155)) (node (lf 1974503) (lf 8560136005003482988558) (lf 1974503) (lf 1974503))) (node (node (lf 1532059) (lf 711647912404434960) (lf 8707746009480191049784) (lf 1532059)) (node (lf 64325524299797) (lf 95663954591790) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178579145) (lf 8707601867903835865096) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846315707) (lf 8707908119275567382548) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13745036271621) (lf 3522863) (lf 8560054952304818077732) (lf 13745036271621)) (node (lf 57728185999399) (lf 783709904489005080) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738221977645) (lf 1080966172667281466) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321741) (lf 747687700647411724) (lf 6510321741) (lf 6510321741))) (node (node (lf 7600770206283894702214) (lf 3375457) (lf 6936804525309719674918) (lf 7600770206283894702214)) (node (lf 846773498580123812) (lf 900806795214782494) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8412670170696942895236) (lf 14161281036) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 1098992666072973324) (lf 15503777959) (lf 15503777959))) (node (node (lf 3691192343) (lf 6442876963) (lf 8707691961886615994416) (lf 3691192343)) (node (lf 91882494649641645491191848) (lf 783720901484331052) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 130306960629957) (lf 666607512983797768) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161873) (lf 6493992585651732906004) (lf 7584161873) (lf 7584161873))) (node (node (lf 120958896832660) (lf 7379481334988652527632) (lf 8707800054874742849596) (lf 120958896832660)) (node (lf 101717107957911) (lf 1080959576402952238) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 6936768480020026228744) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 801732003874881574) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1044931881311469616) (lf 1106053)) (node (lf 10805780625) (lf 900799095143661584) (lf 10805780625) (lf 10805780625)) (node (lf 35737953542185) (lf 112156629106740) (lf 35737953542185) (lf 35737953542185)) (node (lf 581655) (lf 8707709954294892953608) (lf 581655) (lf 581655))) (node (node (lf 900799099506311300) (lf 3506491) (lf 6936804524210208047140) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 83571205734424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 34638307647519) (lf 116556554731584) (lf 34638307647519) (lf 34638307647519)) (node (lf 942183) (lf 1098969576328445964) (lf 942183) (lf 942183))) (node (node (lf 10035389090457605734408) (lf 3482023) (lf 6567833617236861780010) (lf 10035389090457605734408)) (node (lf 11142112670088899641358) (lf 1080959575597105192) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 99135754527527676485877768) (lf 116009618112550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726059) (lf 6493992582353198022670) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560971784) (lf 927851487487967304) (lf 6936804531906789441586) (lf 10330573028832560971784)) (node (lf 92487031319405306755432466) (lf 7822320301741961707564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 936862535504150670) (lf 720657313366704136) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 6789194534027151147028) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 1044938478381236284) (lf 2483134469)) (node (lf 15302230181) (lf 927820694518611984) (lf 15302230181) (lf 15302230181)) (node (lf 94905178124558541550665754) (lf 100062001102902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 846754799297871884) (lf 5973286937) (lf 5973286937))) (node (node (lf 42334217707533) (lf 3293509) (lf 7674728330355460833316) (lf 42334217707533)) (node (lf 26941055131661) (lf 86867861372958) (lf 26941055131661) (lf 26941055131661)) (node (lf 4362592313) (lf 1080973870054113352) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 936845484885409804) (lf 7852597349) (lf 7852597349))) (node (node (lf 936845490254913672) (lf 1080971122617221136) (lf 8707691958588081111082) (lf 936845490254913672)) (node (lf 12819226795) (lf 918836583665713192) (lf 12819226795) (lf 12819226795)) (node (lf 8560262138234951729288) (lf 950362886608748582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307900154029) (lf 6936768483318561112078) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7969714099905612644488) (lf 13087244384) (lf 9002947954557074407474) (lf 7969714099905612644488)) (node (lf 64325524299827) (lf 95665833541678) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750395921) (lf 1044923083607834632) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443449529) (lf 7674674278363839266836) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 7010510435711887654948) (lf 9597689991)) (node (lf 126456052433063) (lf 900803493189976088) (lf 126456052433063) (lf 126456052433063)) (node (lf 138001260109995) (lf 927843783054721082) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 91270202834956) (lf 1810635) (lf 1810635))) (node (node (lf 113809185431691) (lf 3539279) (lf 7231916401692590342182) (lf 113809185431691)) (node (lf 59926403915789) (lf 837756396404949022) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115941660810297348) (lf 1080980467123880020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1062950674377408524) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182836929063844724740) (lf 918828887084204067) (lf 9003074050948594499626) (lf 10182836929063844724740)) (node (lf 62125695688721) (lf 112158508154920) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928551710789) (lf 950367285460631602) (lf 59928551710789) (lf 59928551710789)) (node (lf 16174932143) (lf 9002866869972572291086) (lf 16174932143) (lf 16174932143))) (node (node (lf 10805797013) (lf 900799095143464976) (lf 8707908139066776682552) (lf 10805797013)) (node (lf 93091568025198314593337364) (lf 900815591307804718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118984) (lf 6789149491433807593480) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389500989) (lf 792723705108496420) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 6789194542823244169252) (lf 40134926082057)) (node (lf 57727649128485) (lf 900803493190074392) (lf 57727649128485) (lf 57727649128485)) (node (lf 11658630518499585720364) (lf 927851479636181056) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8389369933) (lf 828752495148040204) (lf 8389369933) (lf 8389369933))) (node (node (lf 7600842271574514024582) (lf 3490145) (lf 9002839861568947552294) (lf 7600842271574514024582)) (node (lf 1062952877763674276) (lf 927828392979054622) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302181895) (lf 116010422517772) (lf 5302181895) (lf 5302181895)) (node (lf 108807456308923179341512744) (lf 720657313769357326) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268893331) (lf 107214598045750) (lf 7674692308155511570480) (lf 10268893331)) (node (lf 132503030849681) (lf 94564442865708) (lf 132503030849681) (lf 132503030849681)) (node (lf 1062970472298815690) (lf 792708304429219848) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13577312604388730732592) (lf 7010501419716539875348) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10551960982613777399822) (lf 8855220860888101011472) (lf 9003074060844199149628) (lf 10551960982613777399822)) (node (lf 105015642841255) (lf 102258876825652) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 9002803816279254106120) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3318163) (lf 1044926383753330726) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 855781796473192498) (lf 1138823)) (node (lf 352291) (lf 79171280175120) (lf 352291) (lf 352291)) (node (lf 94298575369917379513745432) (lf 113258019799092) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777863) (lf 8560145008904202862600) (lf 1777863) (lf 1777863))) (node (node (lf 1138699) (lf 3211583) (lf 8707691955289546227748) (lf 1138699)) (node (lf 96218878664843) (lf 918817893310365720) (lf 96218878664843) (lf 96218878664843)) (node (lf 12819325111) (lf 7600977402648716738632) (lf 12819325111) (lf 12819325111)) (node (lf 1892581) (lf 846770192460890124) (lf 1892581) (lf 1892581))) (node (node (lf 97317584773263) (lf 3252619) (lf 7231916403891613597738) (lf 97317584773263)) (node (lf 97318524510351) (lf 109955995041832) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 116011631378500) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 7674584203072756809742) (lf 16846250155) (lf 16846250155))) (node (node (lf 88520954929289) (lf 109964250021960) (lf 9002839868166017318962) (lf 88520954929289)) (node (lf 133603213598867) (lf 927836087681400876) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843434573) (lf 6789068426640514777096) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727329300533) (lf 7674638249566820237332) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 936856485370658884) (lf 4630814725)) (node (lf 1368103) (lf 1080943082923098128) (lf 1368103) (lf 1368103)) (node (lf 105016045559979) (lf 900819989354315830) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777865) (lf 747678904554258444) (lf 1777865) (lf 1777865))) (node (node (lf 9887797121270329483274) (lf 3408201) (lf 9002947946860493013028) (lf 9887797121270329483274)) (node (lf 59926403964965) (lf 774706005648179230) (lf 59926403964965) (lf 59926403964965)) (node (lf 4362575921) (lf 954875277631717452) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 828760191729549324) (lf 7315693637) (lf 7315693637))) (node (node (lf 3422724115) (lf 107212585041944) (lf 7674692304856976687146) (lf 3422724115)) (node (lf 11745419407) (lf 112155286831144) (lf 11745419407) (lf 11745419407)) (node (lf 5302231115) (lf 950357389318963242) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 9002803819577788989454) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7969822190145161560200) (lf 7822104113566684741648) (lf 7231970454783723536440) (lf 7969822190145161560200)) (node (lf 33538930286629) (lf 819750798014988334) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843385361) (lf 6493992579054663139336) (lf 62127843385361) (lf 62127843385361)) (node (lf 16376332472) (lf 7231970434992514236436) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 10134610055) (lf 3260715) (lf 8707610890496253411364) (lf 10134610055)) (node (lf 26940786663461) (lf 83569326489624) (lf 26940786663461) (lf 26940786663461)) (node (lf 9224227823600260169882) (lf 102262903406650) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 101165807632396) (lf 2056403) (lf 2056403))) (node (node (lf 96217938927759) (lf 3490133) (lf 9002803832771928522790) (lf 96217938927759)) (node (lf 130304007577771) (lf 918821190502973470) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713432342661) (lf 950349690455752712) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 936852081955274764) (lf 1892455) (lf 1892455))) (node (node (lf 14295408787) (lf 107214061174830) (lf 7674647272159237783600) (lf 14295408787)) (node (lf 35737416605713) (lf 116556554731560) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 1062965523153518652) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892527) (lf 801728704534691860) (lf 1892527) (lf 1892527))) (node (node (lf 14832378005) (lf 79171279978512) (lf 8560145037491505184828) (lf 14832378005)) (node (lf 34638441930791) (lf 7822347324439237607470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823225868432) (lf 8560036922513145774088) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056383) (lf 855774099891798052) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 7674638258362913259556) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 7822239225953552613400) (lf 31339370061833) (lf 31339370061833)) (node (lf 12685107373) (lf 109959484866624) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 1044925280483049484) (lf 794719) (lf 794719))) (node (node (lf 44531361898509) (lf 3309923) (lf 8560136018197622521894) (lf 44531361898509)) (node (lf 34637904994347) (lf 86869740879902) (lf 34637904994347) (lf 34637904994347)) (node (lf 13490512007) (lf 129756532932620) (lf 13490512007) (lf 13490512007)) (node (lf 16175145191) (lf 6936642382528994508814) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671546515) (lf 900827140340645946) (lf 7231979457584931782704) (lf 10671546515)) (node (lf 1080961229026328720) (lf 819749698503360556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12322848423588720623686) (lf 882780298318807048) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175145169) (lf 8707601874500905631764) (lf 16175145169) (lf 16175145169))) (node (node (lf 105014166282391) (lf 927820693310439440) (lf 9002947961154144174142) (lf 105014166282391)) (node (lf 855785096552530086) (lf 109955995140148) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 134704470204565) (lf 7674647250169005228040) (lf 134704470204565) (lf 134704470204565)) (node (lf 3547567) (lf 801734202898137130) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3375385) (lf 846777895753318456) (lf 1597579)) (node (lf 55528894308389) (lf 7822320286348798918672) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531963) (lf 8322285620) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 9002893888271801679880) (lf 1630359) (lf 1630359))) (node (node (lf 5033517067) (lf 3440961) (lf 7674692301558441803812) (lf 5033517067)) (node (lf 837765199746654346) (lf 927825094444171288) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12819292335) (lf 918844283468480584) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1044928579017981964) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817673) (lf 3375485) (lf 6789203553321033809962) (lf 114909770817673)) (node (lf 11879702695) (lf 6442876968) (lf 11879702695) (lf 11879702695)) (node (lf 114912455598217) (lf 134154579869812) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 6789149494732342476814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715631349909) (lf 113262784675918) (lf 7231979458684443410482) (lf 101715631349909)) (node (lf 133053390676114) (lf 954857687324721196) (lf 133053390676114) (lf 133053390676114)) (node (lf 44535523123217) (lf 738678308946083848) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724936101521842143284) (lf 6789203541226405904404) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 1098992669026058320) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 6862900447727854010392) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 103916399648923) (lf 927841587118587958) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007709) (lf 828743699054886924) (lf 1007709) (lf 1007709))) (node (node (lf 17043571204107) (lf 3375437) (lf 6789167522324991524902) (lf 17043571204107)) (node (lf 33538393350181) (lf 783713203023888414) (lf 33538393350181) (lf 33538393350181)) (node (lf 581699) (lf 1080976069077368908) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044932977064558604) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013723795) (lf 107212987432990) (lf 8707718980185845383210) (lf 12013723795)) (node (lf 35737416622125) (lf 131948912050216) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893214411) (lf 950373881993625642) (lf 13893214411) (lf 13893214411)) (node (lf 1067481769849749676) (lf 7674647253467540111374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3959644179) (lf 711647908646338576) (lf 9002857885863061717048) (lf 3959644179)) (node (lf 64325255864357) (lf 900815587818078254) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858316945) (lf 7010501413119470108680) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615675) (lf 9002866873271107174420) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 3408175) (lf 6936741473815424745508) (lf 13356032135)) (node (lf 31339370061863) (lf 774702705234247704) (lf 31339370061863) (lf 31339370061863)) (node (lf 68723839311931) (lf 927843784262795322) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056347) (lf 114359947362316) (lf 2056347) (lf 2056347))) (node (node (lf 113810124955787) (lf 3391835) (lf 7231925408891845099558) (lf 113810124955787)) (node (lf 103915728511141) (lf 1080950779504230430) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840311429) (lf 936823495659749384) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 1062953972912341004) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295408773) (lf 13086752820) (lf 6936804530807277813808) (lf 14295408773)) (node (lf 62126769446953) (lf 783720896652492844) (lf 62126769446953) (lf 62126769446953)) (node (lf 130306155323595) (lf 1062965524495695952) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194665) (lf 1044923084413141012) (lf 7584194665) (lf 7584194665))) (node (node (lf 120957017735316) (lf 7527046280379342618640) (lf 8560172059089269456956) (lf 120957017735316)) (node (lf 93696104730989123407855638) (lf 8855392014166615818286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 7674611221371986198536) (lf 1745107) (lf 1745107)) (node (lf 8389402689) (lf 1062939682751217700) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 110510650499207) (lf 3359031) (lf 6789203550022498926628) (lf 110510650499207)) (node (lf 89464347826477860678582280) (lf 837753100017549336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356244527) (lf 1080976068271767616) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288977) (lf 792724797103849484) (lf 6510288977) (lf 6510288977))) (node (node (lf 26939175837705) (lf 3309929) (lf 9002866883166711824422) (lf 26939175837705)) (node (lf 34637904994319) (lf 94566321848360) (lf 34637904994319) (lf 34637904994319)) (node (lf 8486430125394151096454) (lf 116009215361044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145161) (lf 792721504877281294) (lf 16175145161) (lf 16175145161))) (node (node (lf 12282159239) (lf 109964249595968) (lf 8560172052492199690288) (lf 12282159239)) (node (lf 32439284441139) (lf 900814488306450476) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322848423038629232654) (lf 1098953083653816328) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057856689) (lf 6789149498030877360148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 720663361889681550) (lf 819734301314039824) (lf 9003056050843736145988) (lf 720663361889681550)) (node (lf 855784546461073558) (lf 6442975284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 7010591485112017682440) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 1044928582776586282) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p36874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382c92e841f084a37dc936801304652c1e6ef85731bd2491417c8b0700b2362a92ecd7905ca382c6ef82170da21d042b98de90466003c58384b725252c1e2b982f3248a1fbe37282508e834a7c92e841f0e820aa45838233002649c471287ef24da0b6c1728df71bbe10947055271960e08cc01f8d991af20094009874105524a2c70d929f24ba107c2b983b5078e37dc705839905b20b949548ddf1c464ae404d855b24e20a3a583cd790e820aa43668b071bbe15cc6f486c71c42388c3b092b90d564a2c70d80310136156c94187268e8315cc6f4822f0d9a388c93c8740a57f04f493652bd9236210a94fc2171bbe4a7c58386cd05b608ba94fc2191bee085c6ef82a9253e08b2583c7ef0e822c1c712525d8ae637a492e82a9045e4aae3668e2324f30b246bc525da516386c2b98de924f21b34117823305ca0b6c0098015004a00fc7058d791bbe366404d83c707720eb47128e011bee1e3c1ce83d125520f949558dd510a2214c3f287e9108a497413192bb8f5a388293cd28b1c36388c3f78e2525721d045838ddf257608cc0128d790136156c93c52bb8fde38943a08b071bbe4ae471186b52516386c2b98de90d8e38843b08d790136156c92b8290a517010c945494f8d6a12f4018855b09a21e6439447418fde389471185731bd208c4117822d1c361a5c363800f007e38846bc856d1b32156c3a083b50782253c6fb8e0107ca484a95cc7ef1c4a388c2b98de90e061c146ef8b07046208b470d8011054635e42b683310ab61d02583ce230ae637a416c8e0b1af20eec1d783c71c0237dc6cc803f027a08cc34d86c70da648141cf8e211c3615b41f283e3052a156c6ea8b071c291fbe71185731bd21b441178233002600540128043007e35e470d856d1b32156c54c87ef0e061c146ef82d91c160ee41d68e011bee1e3c936839d0d52111414a83e50dba38546ea8e21160f098c17d8b0695334ae471147ef9c461adc2ad84bd0ae61c9c48289070fd61fbc455880709a2052c05c809b1bbe0b6470583b9075a38046fb878f073a1eb420d878515314ae63b28de8a56f09040268d8aa56b152c05c48f98fd6211a3f9c6950fe623e2959c19f1b594ac6262805b0b1a1b8c27f525fa4be377a957c70505194ab6385870d0cc14aae2b9929d1bd14aa66ef8de9248a0bdc1f78e14a54f076c33052a59086246c43452a39af2388c2618e1b0ada156c4ad52a1803a0a641cf529f9af200442b98de9058a0b247058e23087a49ca94ecd7901360abc145525d847e1b5c92e86a90ab61c24711529b923a214a94cc13707114a5e04d82930e061c1471187750e75496618092591bbd4a560088234a4b30bcc1839258a527026c15c846f051649a44485291a4d22002947c4c300861b4c272528d8986010c36984e6a4e71c3c15245ff8c6617fa40ec7ef103949be363822ea4d3246c4284573a4de49a22b6c5730c9e15b2937c2e105be0b4c7118e0b1af2377c93792731c364a2e3698232a513130c27480230cea150c2b75287803213dc0b086390a614a1691681e4a50702e4940c90724ff2394403527d8c6249ee33985fca4f30a44938d27110a149de4029275922e22aa939cd7900620b84711855b0d6e12f416f8e0b05a6377c937809b0e0a085c15482330d361b4471287d30e52240c48287e50fd62144455829109a2107c21285e91bee496c6cc52718fca4972937c09b0e0a085c1548013004a010c01f8e1b1b3212f435b855b0172200440287e50fd62144455829109a2107c21285e91bee3894936c78f073d49a61188e1b045a08bc01f8d991af2009400884bd0d321aac36686d11c4638942ad85e909a222ac3f5880524d2377c935c09b057a02e2934c319054508c602186d30461499e48b883aa4cb016412852638d7200cc1145261827a1e3c21e839ea4bf10f4705525b827a0e7a4a7d25b1baa098c5b686d905e6253c00980251af21d0492f83311bbd497e04d925d0fca210c428823f05160f441bf841f073237da92ec8010171496e6ea833b16c6491417e92599b16028c38a82a2a4af1c9c428891b1205277e21a83990736004c34d82348e8335e419d8d8b025203d44ef473d8e7a1a643a05255842e01341818240a4a7202c076c929105503ae075801701d949466e18e0b07863662927ce0b096a3802926c1c3038e0e7a925c04b0db20902924c0a90cc1491e051870f054d49166ea8de905ea377a921c0d1247d367613182571b8936466c88d9d076237226c8c3b507663642920c019001e05840ef523f838207fa290c32b2479144e29085130c4148f638a875aa477115491cc7c90f8e1aa291bd215040e48d60e58022a46713d427b82548a671b64121452d8a66185c2965231898617dc36784e8a45f1c4c3888660a45b070c0e28022a45718e40da522991d21bd649188d28de71bd434186f2919b072c05547f58fea2332913c4f30a7e16ec2c752258a7e15a2911c7c50f220e7a910cdcb1bca099c6f5521f8e2a0a9a90ec82b1252207a90dc41b0c7606d290cc29f0546071c38b81b78e3219820d6c1b70c3206b290bc7050e4948560bb81c9040d484e19b8254a4230734100520f880611f41bf83dea41b0dfc22d83cea4170704100520988fa0dfc8d05207807e08d2902c13d0739370610982249aef370401780291aed370673980271b81) (ReplayFast.packedGroup 6 0x386c21284e8a5d704cc6e1821310a2377c147809b1af14ba60998dc305520aac1528ddea5c704cc6e192e325cf0afc155925ea5c7107c0998dc31b3200cc109828d1bbe111421e8e151c164944254846f04412c4e0998dc3027a36640198851108637546f482130d0a1a3411f8241000e01346c58b13083e4b5c6ef8445087a38547059251057e12a4113846f9076245c449846ea5af084c155828a962704cc6e1813d1b320e6c3c78e2507922c0458983391c2a11f458a4903854e377a3f5c1331b86084c1e883e51baa095c11f43f3813604cc6e1802f1c2a084c41b83f3051e0a2c3428705083e108c2138dc11c46382c6fb82e31bd209bc13582571c4238046ea86e107ca094c392c01907310fce41b81331b8600bc10988550fd621c41f98dd50e4a08a411086bd0d66096496b8e248fd30f9c09f839c8e4b21543f5887107e6375442987e9108a240c45388370266370c0178e1519ba1c9471187050d72370412c825d1c02388496c8e2507660f244a78df71b32386c26186c500821f2c394854b09ca144c1f3819508394b666ea81331b8620dc01786b925b23702970c25925a91c960998dc304261c9471292e11b821a0c359823f1c420f5c96a52e18266370c96cc25904ba4b5e95d8e00a5a718c431047258266370c35e83c51b82382c12b82e31bd10fce4538837050204cc6e1802f1c2a33743928e210dc24b4c6fb83f325b2370496b8e1b25c2388c9718e25077e38041f2825300ba017c972c7b10c414b8e70d81331b861e3c971877f1bd209ac96a52e38d8212f43808501099e179c3d252e1897a04cc6e1802f1206229c38292570ab6253c3ae84cd1c4a140496fc6c30e014b5e0998dc325ae0bac17792df1c4a1eb470083bd1b3204f423b926ca5bf1b1437081331b8633741df8e0107ca093c129836d00ba4b762898700a5af1b1437081331b86337496b8e25077e38041f2825300ba144c96dc7710e014b5e362813325ae370a96cc1331b861aac35e86bf1c4a386c96bc78f0f4a1eb42fb8e01077a36621f9c6e10266370c1098cdd04521aac35c86bd0d7e388c7128e1b0f1e130c354872d0e02144c1f9805d04a54b4e3928e21106e04cc6e1802f0426109c96982290d0e1af41c58e2507a64b563d68e00a5a71c9471081331b860e941d98e0125971eb47124725920620dc400809b0266370c01782130d663704114826f04e637a470092c705c6388c392875d0dca0c7c1bc824f01e20f9405a8df70a96156c9658e1a8e4b1c1466e87270e4a495c2a58e1b259637dc1f2841d0c764b3c3e58e24a5a3017c12952cf87ca1e3c1ce8019027e094c966c6e70c414b2e0998dc307620ecc6cc8e252593010491852c78266370c705925107560f146fb8e2507ca4b163c7920486cf1da41b352ab8ed21bb266fc007051d200e48e880299b71f4c5d74b078672362a3f1c7e3001927d63e6847092c71c3c39d48e39af2388c2618e1b0ada156c4b148198d160cbc70a47898f1e389235ac6b51c491d060fe80e48e2f388c35ac7d308e51a2e179821507ae08f402685738662362a2b0c7170cc1156625e86bb0bd21342212c5670ac21982099c133055208bc0998573255637a2099c9f51c161094712868b0d6a004c0128d790086386c01f8d990f9a04ca09ac91b10dd04ce2f486bb1c021d042b98de919be336c099847508e612a420f8e15026a224409b8df70aa30f8c1cc41358f0e1e2c6fb83e3073904ce2f486bb097a224c3f58819115624440a88153099e13443ce8133026a18bc2ac85510f12192c4718829831a1fde3fb8828922b196c2b748918f3a054440e89148fcb1b34119479f8f3a152c96246b58ae608cc36386cd1c421e142128e2513ea382c71187d30ae637a43b0874118411a2e4fa8e0b084a38942b98de9096635e435a879f0d0a1a2c35d8e1b04620b6c6ef8b0701360a3c42887e51122382c71287410f9a11d23cfc9f51c16109471287cd0f3d4b162f385e909d2386a961c05b0c411e7e35a86cd0f3e08ca960c4c309d11e7e2b98de913ea382c25984251c4a1d04021803f1c3636642f4847511261fac488879e9643017c31046b5a51615cc6f489f51c1612cc2128e251c462c846bc87411c361ad46cc92b9807e08ca94fc6dd0e01497648589128d6b156c01884bd0fa61ad42f4847509a249d44494b6d8fd6224c23a4b219c461d042b98de90d8e38843b082790f0a2c824fac4251c4a1d042b98de92516386c35d89f50d8e1b347108e230ec235e42b6855b16da0b646ef8b0724af1c1410b809b0ab6495a4fac4251c4a4a2c70d86bb097a08bc11982d905ca009401f8ddf160e35e47118d99042e026c382855b0bd20a3c26888511236229a212c6d1084a27d470582d9045d27d62128a9905b649744fa929f052a35e471187412516386c2b6855b17e127d62128a991af20b6c71186d10e8215cc6f4841f25724a2c1198e1b0ada004c2ad926d1bee108470a832d1b1604a407a89f4a57349742128a9905b64a7e6bc8e230e824a2c70d856d0ab62ea2949c8032507247443552799b1649c6051921ea4bb109454c86d105b608cc6bc8e230e8215cc6f480431c3615b42ad8b19068a2fe254cc6d1045d1096368822f1bbe109471187050ae62a645838217251635e470d809b0ab61adc92bd257051d10966ef86d105ca)) (q (ReplayFast.packedGroup 6 0x10f46ef83010f12497c7118d790266370c1098e151baa0c04957885b1132242442c88e5100e215448b88ab1076214448d870519ba00bc04d83f325fa089496c825d1c4a38841e4894f0ef2366470d837b0986010428986c501e213942a580b4a4bf04cc6e1821305c635e401792630516215442c891711ca20ec403822504ba38843bf930b06f51e261ca86b5a62235e2239c3950266370c2398e230d6a0b3415b925e8d6b04cc6e186b5262a389435e8395083e1c946bc802f0f12382c21e84351bbe385495b92fd07923664959841c8f1304cc6e18d79005e11cc71186b5262a389435e8395083e084c3c487d326014c5e3e98b70a61f49a441b4473872a4c3c0e38472a62b1e3c1ce52b7860a0c0495b8d8b00b23752987c6b50f220e72239c6b5072a1c940998dc319ba11cc2a584251c3635e435f803724c64c44987531391ca22ba988c1331b860ad4165925ea61f107c0998dc3042602e44028801122e246c41d885104521e241ce8e0b0d3e10f421a8ddf1c2a0a2c1798301049e3752931c097013602646ef8d8b05ae1c3c488c317054511ce35a8395083e1c940998dc30426498c15482e305ae382c6ef8d79005e026c3ba891105221c0c9728e21259e20ec48b8893261a11cc3c4c1331b860f143c4839ca61b1ce436487cd1c494c2e07880b0a5cb1b0439c491190aa245c4888dad1c161ad4099839d083a1e3c0cf8e2524a24b92982d2bd106d4b3e0998dc30d66084c96753038d360e72980c2291076245c4498472a59f08a411292c72611498e35a839d242f1a6c351873e8d6b0e540998dc30d6a4bec705843d26011ad6099813d1b320e541cb8131259e494435a8e23242e389436481518266370c019821302a1485e0998dc30066084c35e93028d6b04f409992cf24a2382c6cc8395083e370c10992631076245c44986b5027a04cc96792511b86084c6cc92631076245c44989051c1604cc6e186b9072a107c3d68e210ebe1f3c23892170956377c2228e14a59f04cc6e1813d1b3200cc1ca83970282006420f872504263374974843d086a11046ef8e15256e4bf41e48e25260a388c9578855122e20ec11287ad0f5e3884967930984ba3752982c2e30d921e943d786730bf61984212870d0e7d4bf60998dc3042608a441b891b10a24abc1458e23013a0b8c6c5832516bd4ade1798301049a3752489c70501360fcc934828e872b4bf40998dc304264c141e883e307ca38546ea92e3072a388435986d904ba089441b891b1086090c11f804d05e60c046c592711bbd0e5696583950266370c1e283c91c161e1e6cc81d51b590e5697e87250266370c1098395073e49b471286bd0f0e1fae3f582288f0f20f448589130266370c35e878725ca382c3cd87cb08f20b8c7114395a60a0f946ea83e31c2a0f9c1e892fd0e4a04cc6e1821300260084098813d072a366401993091c4a4adc0a8c7a50bce054440d890b107a4ba411452b78266370c10986990d561b0c1148e21106e1b6412e891b10864ada984c1331b8600cc10986bd045220dc41d883d1236245c4858843100a206c0a885e70bd2386c98386990d8a388436c825d256f4adc11f83011bbd4c1e0998dc30426337427484e70a96144c710825d0a66001c05c8d78a60b4bf40998dc304260e6c1cc878f026204f47128d990d7a00cc1e49303845220f4485881b029e060c20e53019bbe4bfe15a8d78a5fb0aa497d84791c154bee0998dc325f30b2c6bc52f7809a091297ac30108460a34145868d000e0912979c75f242d4ade0998dc304264adc153801d01460e846c583d1009a090a95bc1331b86084c1798317256d4bbe27b8022a5db026c05c52e58f0e04cc6e186bd0f9a1e6a3cec4bd0bd2133a392cde90266370c39282571baa0f941378e210dc2094c02e805f19ba4b92392cde90f3a0f9439292ef1bbe4bb43728252a5db107c02c92f31b161e3c9768e24a5df1e7419583e525de0934979c3e525e300641ce52ef87ca1a7c12752ed8266370c35e821305f20aac04e828b10aa245c41d92e68e4b1e741f292ef0e4a4bb2977c79d07ca1a7c1cd52ed8f3a0f94129490385e6240c00b801d04aa1a7c1d0490385e61b9412a801900b20e846c586a305f2240a3cecde91baa1e7417982fd248a0bec6c58e1501464bae38a8445054d1e766f481331b86084c3ce891b106e2c4c97492e6a53704f40998dc3042648141cf83d1083e10f411e8ddf108a4a6c14552e98266370c35e8e250266370c35992baa5cf1fac11252e38266370c3f5c02f1af11e766ea8de90f3a225442888430266370c10983d10fd60f8c11e868d1c2a001c0268d8b16260a3c6ef87150662028c153841f087a382c2548490962704cc6e189f5858235e23cecdd51bd204cc6e1879d07320e743c78e2525ce04cc6e186bd083e084c3cf8ddf088a10f470a8e0b09520f14111883b122e224c4fa479f90a2210c146828b0d1a001c120479d90a237a40998dc30426007400980210262050409f813d1b3200cc58992e307361a6c35187870f221e3c71286bd0792089c41d883d122e242c482881b12264ba497582a50f3e382c16e8e2325da1f2c3ce52ed8266370c35e8cdd0bce17a470d84e709d2144c2a58e210ec21c9a3cfc1331b860f2435e92ed1c461f4c3cf8728a5db04cc6e183c9006633740a885e70bd2) (q (ReplayFast.packedGroup 6 0x106470a444d8dca362c02c82548833011c70084af082e2c5214fc1331b861ae420b83f3008e380410982591baa1b8438b8d8b08320a7c6ef8705013a0c141478855122e20ec3f5429f86260a7c211c01704a110660998dc3059e35e220bc0471c0204cc2398dc287e7011c70081331b86084c154842303060fcc16a82e31bbe388c6bc86b90e0a00bc04d84191c4209cc11288371072246c48e8851110e0a3c148841f089a3854244847f082e11ce1de83bf1b324afc712444d87e60b546ef8d7901360aa40998dc304260b8c7118705005e1ae40238e01083238841398225106e246c4288291083e0a3c179883b122e2414211844d1c364bcc23980470f9638943c786cf257e1e942f881b2889b04cc6e1802f0d72084c0238e0104e6089441d8917100a1e2220cc3f305aa377c6bc809b0266370c01782e31c461c1435c84230552011c700821319ba106421a84a71baa096411288371076246c48b8851100a0a3c1798473089a386c3c4c55b0171113695a844c894f0fbc370831b049d10661f982d51bbe011c7008e15115e1e246ea8305083111ce0b883f10949113636284c30a2613842728635008206ca20cc7171b150fce1f9844d1bbd0fce1548e0b008e38040998dc3076e0fcc6ea8259115620e448e88870846060c0998dc3076e12d420c43f3808e38040998dc31c160aa410984a704e63884370871708e6362c70a809d060a0fca253c0471c0204cc6e183b70846060c15488ab1072247444384a7063e2446372824e894f011c70081331b860edc1e883ef082e129c70a4717863a1b8493244238e2e37542118909863a238e372926488471c5c6ea844d1bbe362c211830512123852211c44d1bbe027438b8dd511c6382c21189098dca11ca455c1331b86084c4554423855204cc6e182131c2a0fce211828b10a2246c1f98d7891c71c5c6ea844d1bbe0aa40238e010266370c10982e30f12388c6bc831b07de1ae4382802f051e215448b883b04520894207840517651c5e2268ddf0552011c70081331b86096445787171b160274181804d04460ef41df83b71b323894705878f2535088e02683030426238c12086830d1a088c987847491c7084c42188451236247441b885304461a1423a48af8266370c12c82a90426385418083d70f12382c1db8909123620dc455d2e304411e2615481331b86084c1718e23122635e2392cb6d10751c5e6d6811709d307e41084447888e07ec2524475813a0c0c147447386360fbc127444d9af20b5470582a905ae388c3e7844c889f017c128444d8266370c10986b9005e011c7008e0b076e08a441d89171126493c23a43e78266370c18983151baa385412c868a872b05841c8c67303c505460518910808f1e2423983e51baa0f8c70a839507220e4c1e8872507ce1ad42278ddf02664944705841f089a20dc41d891b122e210c44980471c4a054492c831916bd054616b8716808f36640998dc304261eb4710825d0db208fc1219259008e002416b829911c6008c02286cf02a111360998dc31b3200cc92882130899113e0998dc31b3200cc9288e0b04260acc484891b106e1136227822887cf1e24705847307ca37541f18e1507a21c940998dc304260f9c22682a905ae377c6bc83011212246c1f9444d87ce1e2470583950266370c66e84e91c3611346ef82b319ba0e543c483e709d2386c2268ddf08e60f946ea83e31c2a382c1e881331b86084c484891b106e4b8c457844fa59e1af4455444d8d961134227870f084a1cfa457c789115d13a63c48e0b08e60f946ea83e31c2a0f440998dc304261afc01b84e91bbe0acc457883712362426421885125e922be70581331212370a394c1331b860acc109828b013a17ce1928d8a89d311cc1f28dd507c61e241ca87250d6a385492c8e0b06322d7c5b0846916cd0f9e3c48e0b08e60f946ea83e31c2a0e541c883e707a21c940998dc30426388c166894f106e20ec48d89171086214440292f51af2377c27492590be6386c2b6855b06322d8a2f9d2590266370c6bc802f1c16388c16683d1098601042f9925f02c20a74051819f024e0dca2f9ce0b0266370c71182cd0bee38941e2931689d304cc6e1839508e60f9c1f1839107ca37543c48e23129e20dc48d88431af200bc10983d11c160b344288e1525ea377c41f88e5115e1ae466e82990e520c1c6c584e90bce201c70d84c3008217cc961802289d304cc6e1821308e60f443c48e0b059a253c41b891b10a20f946ea83e31c2a210c97a8ddf072a0a5414c8725072235e441d8917100a241466d854b0ab6386c261804109d2138c01186c5250d336e0998dc3005e084c05c80bb000e03c466d824304ba0de43bc8e2099b704cc6e186b90d1a1c9c5d4c75d06f11ca60998dc3042611cc1e887891c16388c166894f106e246c42883e51baa0f8c70a884325ea377c1ca829505320f9c1c88d79005e20fc47288af1076245c40289050d724a8c66d925f1c3615b42ad8bc1175202e423480070e52498e3468244a4bf04cc6e182130082008c0239307048a1b1436c8e2099b704cc6e1802f1c461ae470585e7100e386c2fb8e25078a336a484c2131211253e3c48e0b0266370c16686b9042635e4017890984524b3c1e288aba5963882403c4bd0ab613423c4c47307ca37541f18e15072a0f9c20f872525d2) (ReplayFast.packedGroup 6 0xc646ef80471bee0914712878b0266370c1d982231c2a0bcc10983d9071621cc485884910ae17cc04e804d24c60a4a122c1331b86091418b86ab0d721acc7118e210efe0a2c16b89628517091418b82231c2a0bcc0238df70266370c6ef84270516362c18e8dd507e60f6442a891707cd0fce1118e15008e37dc21381331b860914179821325fe0a321f3c6870d06084c4238871047e087c1c5428b844638540238df71bbe109c0998dc3048a0c5c3598e2105e6084c04e829310aa214c3d68917123a3804423889707cd09161118e1505e6011c6fb81331b86084c381868d063e37541ec8319064a0fcc6ef8d8b1c46109c026809d0d921dd41228845123a214c145841785521cea18bc2231c2a011c6fb8317082e0f641eb44178446385417980471bee04cc6e1821306320c7c1928ddf1baa362c21386d9009a0274710829310aa245c42392e104790c5e18b8e2307e7088c70a82f3008e37dc0998dc304260c6418f83251bbe37546c583f307b2013442a88f904890fce1098427056e4aba1f3c2231c2a0bcc0238df707a60f9c2578ddf084e124218bc31707af0c7c6ea4317844638540238df70d920f5c71092e3062e382c17183191bbe109c17981331b86084c1ec825d047e211448e8853252e35e218bc2231c2a011c6fb81331b86084c1d583f30566377c18b83131b16375402683d904ba14cc982822687af4b8c0998dc307ae382c97c83f3808e37dc0998dc30756088c70a842105e6084c11488371236210c428828d0e52377c6ea831707b24bdc6c543d78efe1b2497182231c2a0bcc0238df70266370c10982e30e761c3c6ef84271af20ad494b8855122e20ec11483a525a9088e11181331b860c8c6f4825707ad088e11183d7866a375214fc2131076211c11280010479088e1978ddf0266370c11182ab064637a2111c3d71c160a7c21d8439083e0cbc6ef82f3008e37dc0998dc30426088c3cf83b10766246c6cc8e25106e106497343d7865e377c0238df70266370c1d582b304450a7e0238df70266370c110822307621e1a111c32f1bbe04cc1118dc284430aa423c40478266370c0238e01044237a4135829f082e124c22688371236210c1f98dd508e60f5c40c8dde87af0f5c70a847307e6375414f84170926011c70081331b8608846f4826b0447088c58343d788e60bcc1f98dd5053e105c249844d106e246c4288843008e38040998dc3044237a4135821307ae1a2c11f823d1bbe1a3466f4473808e38040998dc3044237a413583f308e6491414f8417160111ce24a84731b1512561f98dd5008e38041108de905fa35e425c849487e70fcc70a83ef12220fcc19a8e1487e70a7c20b8493089a20e448e886b008e38040998dc3044237a413584ad07e60f4448183651af203d46c58337094f0164126449384422c4c6f443f3808e38041108de9095a0fcc17984931bbe0ca46c58d79092b0a7c20b80471c0204cc6e182211bd209ac24a449387e60bcc0238e01044237a4256829f082e04cc6e1826b0556113441c891d10d60d9419b878887e7129c1108de907e6377c17b80471c0212b40998dc3055609ac14f8417089a20e448e886b06ca20dc48d8895092607a43f580590f111fae07882211bd203943c4cd8b01ea35e2253c0170fdd0fce0238e01044237a4256829f082e04cc6e1826b07e611cc6c58d79092b0b0407a844d08de0d92239c29f24e111be941883887e70a7c1108de905fe49e214fc0471c0204cc6e182211bd2107c14f8e15095a11cc6ef843d1c160edc15f846f07e511ce0238e01044237a414f8e15095a107c0998dc304d6084c15582f708e6382c1f988371072246c48e8851112a1e7c435828b1baa0d9404b809d0dca03c46c5833700b2484c07283d103d21252239c29f1c2a08846f482f70266370c155841f0426110421f84a708e61132253c2211bd204cc6e182ab008e38041358213077a0efc6cc8e2525c610641128473906e246c428929c88e31b2439f44198266370c66e8418889b011c70081331b8608846f4826b11550fce0238e010266370c1108de904d60edc455429f883e111421a80471c0204cc6e182211bd209ac70583b71bbe0aac45588371236084c14f82f3066a1e7c6ea429f808e38040998dc31c160edc1108de91bbe0aac13588ab1072247447e8837123621441f986850d1a1c14711844d05ce0a7a226c0471c0204cc6e182211bd209ac3ae87710dda38821f9c2211bd204cc6e18ddf0556084c148828d013a4914954844c853f011c70081331b8608846f4826b0e061a1434687051c461cec36092ab1c4108860238e010266370c14f8221076e105c21a8e0a844304cc6e18d79005e11cc14f83f3008e084c253841f088a10d49888ddf0442026c41b883b1236245c428880511260c8c14887030e0a388c3ba84710a9602d4078837688e3382c986924f08e1129e2538e0b25f611cc023924f07e62bea35ac0a70cc1129e1f9847888e70a7c0238e010266370c12c82731baa129c710429f853e1ad4239472985e60c4c3948dde8be318dc31044739c2a0fcc0238e0108e612bc5b54473853e011c70081331b860edc70584410fb1106635f86b91c36388c020842524610a7e70a8419008e38040998dc304e638841f98cdd053e388c3bf86c10e761cf4351870d0e1619d492686608833)))) (q (q (ReplayFast.packedGroup 6 0x5940b38ab3104e2dca95ac6ff0f661e8c959c7a10e054abe27a8620a5571bfc3d9879508020fcc954c14b16d54a8e0bb923ea53b19d40ef529b83d6191c2bc529789e6170c298528391d2248c46985d90bd61e543d94b799716296c1c586330c6e1ebc5c28b7f00de2dac20e87990296124c5bc847908c63ef47088039012249f600c8160a4f7059c93cc62d0cee06344358364a4c7166c478525f8a7e15ba42ac16510a9496637f87b2904f128441352518ce6057c0ef524f89e61882922c3c10792423a921c633129a1f6c5c487b70f761e841eb52318a3618826a6c5e91a99488646b8924a43b1f6c5c452138d8e1c02908c79916d5142e210850a81a3032c0688022912705c444951998b9a02240d7861f0a61389633d816503d920ce48c88b88ae720cc2b984ba9c4705c41068089035d386e2c98b949a27215c0c349218c7640346898921243537a620d87ba9bbf0d1c11c8fe49bab12843ec45ed8bb217b2087c06d021d203645c8919101936b6276850e9b1720c411c80c310c7243c431830e9af31eec66fc6df0c411fb600688e50fd933760b2818a99b7168c478c74b1705235e47888d6902322944084a5d80b603a2462c929118927861af835d13c1063e1c580931bca01a40368a5c830f063c303818696db1ecc42983d696c7215c44f4b5f8c0e18141f045f98bbe17e214fc5df053d2436487890c962718643db4b078dee1eca580c6210f661bfc27f4aff8b2a3fb257ed0f90aae3a1257dd0d304fa4882433c8a510cd27d611c83e092c7243c431494f8a7e1982490c5190c41245e0b283f29227056c0ba8635036124162c280ea9207022491548f9810601f401148ef838207fc34380cb022a11cc0d748af837a22ba465c5df24f922be1ef8881885e2204445c923111522ae2ec84cb0bd521fe494887e9147177c93d48a1914a228a44bc90f11952256035818c9127126c90848878bc619820c4c60f0311220e035818890e718ac2da8680906b229441a4871a03e40cc1df8fd490df2464441486b91d6215e48c88229057059c24588548d1319dc0de868111ce24a40b2848d0d111a2e345882a90ab18b433b81bd0fce07b23e1c7c30f821aa2429c5e30f821e4a428c6c10e0117fe2ef85fe8bfb177c33885fc9093177c2fe45f989a617e2423c6750b7e14fc2b5484382da113a41dc6c10e75209e0be87889033177c2fc47f991e223ba3f5c13d07311f9e90e818a8f3f059422747898416482a04ac17b09ee1882049c093001e02521ebc6fb07ad1e1e36e86c125b51d4e3a987570d51113633285d902ca18b433d844c8e530dfc8cc47038e861d1c35446e78c7606c2348c40707bd1a2e49488e68d1320ac0f643d38c760f4a343c17b2485072e0e580cb03fd14ce208853287e718a42ec83f28be723bc2b9c8f1114114ce2ec862902ca052c0c5881f104224a4491882b11a607b432085ee895f18dc37f87ba895b1c3c1514495883a1eea249c497051512460de87bf0cf605b41bf848b085e222c491882d03d911ce0ac8155004511be491892087170e2c57e444f8cf612040de81ec889b17bc4698923105a208447481eb031203ec340443986fe0f3a213c5110843234c49188b688330dfc21743f38bde062c1f3c8d3124620821ecc17103610f5e37b87430d510f4e0ba81b0871f177c3d1922f0d510e2e57d87df15fd0e264788832870b20ac494889a86cf18cc3db43658c5a1a02112c03704490c5e31886730bf50a7e33884d30bf50a3603a884312361fe2145c7c50fb1091635786ec847b1b9c96842238c421b9c22740098d4605041cf40058266370c1228de913ea0a2c1228de905e6011c6fb81331b86084c002823d001237541118e2104de22ac41b891b10a221bc146838f00164b5c14f428d847a09146f481331b86088c710826f115620dc48d88510012375414582f304261a44146832b1bbd0a7e6ef83290f110a4e4788826844708f414582451bd2088c70a82f3008e37dc0998dc3052638041e9826b095a22ac41b891b112a1242149c7ad1c4a08f40048dd50dc2001414582451bd2088c70a804719ba12c45f78b6b12be2c541b08c0318021f2c37d8e2324721cb43c986a8847b011c6fb81331b860e9470083b31c4a09146f482231c2a0bcc10992e30f5a388413786b3044a20e448e886b09620d9a002c2451bd2088c70a84b1000900261228de90266370c12b80471bee088c70a83d905160bcc10988ab106e246c421886f047a00241c44005851609146f482231c2a0bcc0238df70266370c0028d8b05260cdc6ea429387b2095c1b2886d122e0f9c14f4005848a37a41118e1505e6011c6fb81331b86084c0028dd507b2095c0268365254a08f2002c293000a3802149c2451bd20bcc0238df70266370c1d2826b06ca11bc4554005808e37dc0998dc3000a0ec43c392c6800b0a2c1228de905e6011c6fb81331b86084c1958ddf013a4b5c42a8853122e247441d887110d60a4c71286bd0f1608a4002838e852709146f482f30266370c1b2826f25750a2e1118e15008e37dc2138ddf0656088c70a80471bee109c6ef8573048a37a40998dc31baa095c0238df7044638541ec82f30426013411e8843108a246c48e88370fce2c4c45583851af200bc04c82250d120032122c2231c2a011c6fb8245084e0c646ef424587ae) (ReplayFast.packedGroup 6 0x83c55989dd0b6a19dc47388eb01da231441989dd031e18ec1c5806d11ee1eec374850f09da23c247bc9dd031e106c5b9816d11ee23c2992c0d500454c8e27386cb0add4c8606e80e1004523de27688f6a44b16f4912531f8d161a0298ec17103961a1c239439387261e4a982c6d325812dae0c78b87123a2dac98281a1095d4c165c3891d263a063c5b5808913ba2e1498f8b810b5e021c04086390dfe4c842e08519170614dc0c79323156605c4310864d26094c8e31286650d02239c46280c50af54c860c783d313ba2e042d7838b0c724c84294823125821a5c129903aa643063c1e989dd0b5e0e2c11e822d207740ec7f6825d1fb54c760c7931d16d54c7e4a6818f010e0204916867503be063c98ec1a5095d4c6e44b88eca6174c2c2f753198bda4c2e37a88e90d014aee3078578a50716549214b6b970a19943128b8b25064aec5c08b6b26161bd447493190b221a0298cc18f0c72253437f85310a5a23d430f861b09e613d49648b0096d7063c31c86650c4a06bc0b88ab3263216442e68b6b13b94c660c78639035e187c98d52bb970a2e2c941818f129a171c33a8639262e1bfc0aa81590a6214b447a8023245a186c27a84d50a86078c330923908f14a0e0c786650c4a08241078ab313ba4c645c085af16d71a0447486f511ce23140c786390dfe4a0c2e08b8316d603143cc92bb0bd613242975319831e083c4ee86390b8e4c642d18b8309e64c6e37f8530a633171c33286250d024a0e0c786390dfe14b426492829c47122c0de8e22a62f19d4982531182e622e2987c64703d54c3627985d291df05c4477530b828a48442f7420189420802983c6dd0eb5109e265866b084e17b2982c1df03ce071c23c40e381c648fa980c5c1259d4bfe27680c525aa20cc28752fd906614320c4c5110a1e17a40c452fb8082077a97cc66d02961e642f752f782fa12841fc52f58cb615c247bc0c511ed4bce24d828aa5d3014431052a9838e1f1495452e78fb211ec0f8857b25c7225c41852e182960fca96dc03d0ad90f9e1f38186a5b3150435452d780720232210c511084217aa96ac82f119223da968d22f0b161522967c4f30b1d4b2e0b3840703194aee27584f325754aae3ca92aaa58f150c2b552c389da15e295dd28717054ade01e84e2a56b1b2439d52ab899217aa48cc17f1231230626585ed0aba230446a52a98b021982285c66b0996142c2f6529b82ee008a94cc0ab00454a2636784e4a50f14dc2bc527b8c8e15e2931c6b31b81495e0bb8142a49748bc3ad52458fda22ca921c5370aed48762af8660a41b1b14270491d923a2e1a8ccc4f30a513676206927a93c30244494c039007a17ea491c17f1243015431044db89b6206248ed21d1715246e36487b2923305e4011490f8aba15dc46288be92170104944490182ea24821c7c7a1071d23de33c929a91df083447748f5801e4a1a472c63923311a2631686888a6719ec29948e1857a495a46fc403241923761e3924490e70d444f046778cee21ca112c6bf044911d610a8474900f1adc40348db84c23672461c21925312296134924a83df19ec0f7438d84320e32120c215048108fe10a823e851f085c1474291842e0a42266c4bd0999133e25e84ce89a312f42684229842608a22bcc6790af117be2ec85ee8bd717642f541f38cf607ca0f5c67b03d507c633d81f08aff19e42bf457d8cf215f22bbc6790aed15ee33c857a844f084c113487d914a21f2454c91d115120e648e88389183243c461480f921e203a427c919109d21e648c88789027248c40947f192461fc244cc923118121de4918876902b24a440a4139925204e2444c92911112176494885c8a7b226429e48bd91322402458c899116113c647284f08ffb23943fe481b9216206a34ac91b0d291f8e48d87e28d2b23d434a48b391ee1a52325c8e10c95205646e864a9027237c325461391b6184a29ec8bd0a7913c645984f08273204c09c47f1902a04e2006c7f10019486e36c8243842a090a711c16d03db19ec0f64df78c5a1a0633b86809bd300741cf47e98f1e1fa22fcc6310ce217e26e1c1c1041205c41004cdb8c7637a25c4c6391c450f4e20d83d2862f177c18b4559806a1562290c6e50a41138626184e089cf130c27347938bc61e4a0a1c5e5028518062ef86008bf7177c2fd4549898e1522271c4c309c5139626184e489ff131427f4b798266370a52dc0471bed234e0ba921a9173008c239816f035d208e01e856a86cb18dc37f87b8831f234c52d838b16f2336c5c3818f14b60e2c4ee8069095e2dfc2da84af16fe18b433b8b8924f20d9430788eb123222e4411850f030e1ba43dd863325522e125c4c6691715063e52d838b13ba01a45c4837b06c216e45b58413031e458c6f286370a4e1eea5bccb8707162de466dc41316d52de65bc8b89095e2dfc0378cdb170a490c5c54cdb895e2dfc33292b724c52de63ed8b8a91a72e1c5c587db17122de45c586690802296c316867707164aac4ee806911a62dfc43985b511d649e448c860f02ca059c45c882315662dcc28681871baa13240a28b6b0ca2195c2fd814b1709234e52d862d0cee253437f92b50f662e143ca85d919b60d94474892311a64aa42f752ab96f22e2c334840114b60e2c95b92ab16fe01bc931d26324f14aae52d92b7129a4ad49558b84a56f)) (q (ReplayFast.packedGroup 6 0x942a1dc053049950e63708250a86f03cc0248070955b031c0618aaca86b02c441f543384a2006c35440b1a4fe02c2a18cb410fb62cf2a17c04b048550b602780eea85717dc9b154298e5e1aa25a2cb49168a16545a1542791ce4cde3129336a84b1a2c0f854238aa62d0aa10cb3d1672165459b541f8dde22f4426541d809e039aa0dc59513a1474631d87ba8c230ee41de90a487bb42648e8826f22d10f6e1ee861107b5506613782751bc9505e31b863b012150560c9936ca82700c426692770165504602f80590b1d503e38782d702a14c3e38486e50ee61614987540d805e3702a04c04d2811502e19882a2a5270da494980b4a8131b64952c2fd06d24a9412046838d061a34393540791621ffaa01c09b05ea0a3a7cfd4031f3e0f0c83f5403875a0eac7b5519189da166c2bc43f58fb21b9419a83f504a932cea018faf21260ec48c84ca3994632742cd8cb2a80b0ef41d3906ca807500c7d283bd210d500e1d283a71ee55006a0083bd074e422aa00d097076246529ffc13f07e20e7264bc5ad192d4ff62cb859d1935325e2d085b3192d328e2ca85a71945472e38487389f873f0c85a83bd23954fee028819327b54fe606f88cca7ef148c362803d09cd4fd630f851b035d246e360891aa7e7180c30786810d1607b29f8c67503c94fbe98d8576a7db18d4041815d035d4fae0ad93e98ce6077a9f3cea920e20b3c8b953e585e20a82272c03d0d8a148c27253e382b617ea6e2d3e3212a41541328dc4a7c74f8c12c82711bad4f8e701825b21d54f069e0826f04c609ec6da53c1a78209d412e8dcaa7834f046db53e18e9617443c253df9b5e3fbc12d8fdca7bb4f7413a825d1b994f76871825b1bf14f6e01c8090a7b33f447f3825d20354f2e9ec93cb1d2e0adc73853cb857a4f2a9eccedb21460ad489d53d7a7ae0ae41659068a7af3a841598e78a7ab09741319070a7a71b3411a53d1806600dc0178e42a79f1d9c377530b8c4a4c2a9e6c81111e54d3e312934ea7970b3c82f53c9859244fa9e3ce7b21760b2483e53c586324f0e38a82a0a78309a482353bfa77e4f0415b82b51d814f0684582bd1cd94efe892905b059e3a4a9ded3bd277e42341e08f68a77f0efc1de8fa8a77b465c7cf83c920fd4eee9dd8e6d05563a929ddc2b5055e41b29dcce93221e0b0482d53b78d9a08ba9dac57b276718f434053b191fe1bba9d7c5850f094eb601f8600a75700fc02185faa7531a643ad53a78ce620629d2c0c903e148d60e381e28e1b0e6c3c887d8872317542e9829f8c620a7a102c70d0a91079e339815f03cd080e0e081e281a305dc068417ba45a0e42068c0d101a705dc102820302f648d2066c0cd01a6008a9d1c673274307040ef41dd83ba194c0f3539f8f861f62460c5b511814e7634d839aa73703640955399917a21029cbc0430a5d4e5630c861f0a5d4e4e27d80d50b1d12462318490a7232e1c266538f8b9a04ba92bc1c924ad05de0bb920aa71b1bbc03a87fd11fd4e2e2c285d2a71314dc2bd537d82964df294dc17b25354e1e06b8202a687052c9a1538583864e0e2a48660a703070c1cc5345a68a07ca0f0c1c303c14dfe0648f2ea6fb19b41f953538bde4d4c1e7537b9d6a0ad488e5379a4ce20129bbd35308714dc69b8937926ee444c1658e90a6f30aac16082bf1d2d4dde15982b51d514dc69b890711cd60ae482c5371a6e239a4162905ea6eb0aac16182bf22754dce15982b722e54dc615782ad1ce14dbe15582c11d454db609d8180a4fb003c93e536b807e4da63688234a6cf0dfc2459016a6cb004400e8160922f199448b47e782ca1f9c712536380824b02460c06b24f1142e33585370a161d7c46045258cd617ba28bc5250a2e18829b0c6650bdd4d7e2d48426a6af18943148627152540ce1bf8a02a02b40cc80a83af26ad4d7617a90e0a6b3059c0c55033a0664d6480e535b899617b29a1c66d26854d661d58fe0a6af0f147e85015a02a0ecc7ea5355852a114a9a9c8d710f510e623184389dff38a46c080ff1dfd4d4627985c10a6113662e48128862f13640af8316a69f1a2c99b534d8a6e0324973418780d2061a9a5c6370dfe14a29a1c1670f324d0a046c01101191fce31388c080cb0d3c086400d8fe6019400653498b0a17529a3c71506560a8a9a2d2e30af94d0e20383f2a683052c99fc40703154cf62638660a67701b4086533989da031c2be53378cca1a0299ac6dd0f854cce36e86c30d514cc624780c303e14cbe0de932d891a07ba226c14b08994cae36493298e121aa2459c8b326261332993c011264d11463e28450a64f19d4942530f866e1d6a95dd27709994846062930f0af52e2e33a8660970f22c44204b858eaa1d443544b738fb211ec5b9857c970713fc3104b7f8f7e20525b9c8cf106a07ba4a6d2bb03d5247607681ee91e31b3c270418f923a063c4788635129a056c33985fb10921b3c9594b6b8a8615c25b0c17503692ace0b981ae91e323c45c549dd8b9615ba478cb73028a24745b58b7f170e2e143328625242217bc46888c511e21d2c4ee859b170527760c7894d0e961d345c18b6109da15f406480c715664c744ee53178cba15ba5c0c6cf09cd2dce48e8b6b16fe2e1c5c286650c4a2e2c90888f1262e2e042d384cb0bd62344462874b170623de276924291e3063c33286250412) (q (ReplayFast.packedGroup 6 0x531e29f85bf0add530e359822890e721cca6394c313b123de2c988f6aaa7134c9f15551a4fa4b5a559c45b18d10716a04863502b64f8c0e281c309ba008c47c8ab28c63134c31892ef00fe14aaaa7c4d30a595536269829f258e4b4aaa5d3f70ad94bf697e88eaa5a70c5c96994beaa93121c2428bb6aa8f11e4aa2c7350add4fbe276859b27dd247648e889aaa8705949be55418b061882a9fc5cd0f0954f69588620a50f1654943553ba7c652d40ad803d0359548e29b952297b354ec3a5874d17b154ee662875917c554e6339815b03c954de1ae8b58aa6b24a40d9553388ee0792a98c6cb09c1529e31c820f02b60c5ca539529a7c6130ca94552f84722f92a96c371271d54ae23b81dcaa5348b4a0455278e321522060c0c10fc5492606285370cde19ec0de84810f7e07bc924882d0c16204aa92d1dd0ab63b5aa91c5990af14bbe26292eeaa43200c3fd54c589963192924c67b0a6e03142cc94c503d61824409882ca433492490c407b8a6e01ea146c8a500960a32a8fc7fd00e95476a8e834d06b22d92a8ecbe3067e2e82a8dd51b17c60d7c586551b868a0d345ac550d8ca25432a8ccb0d067e0e2aa8bc487090a2ed2a8ac37105d9544e2cb951181924e22971c597019207cc9719388a487487ca7981c50cc123562bb889711a9192e44b864a902b14dc46288150c12490aa87c12f0b0a0492a86c65f03c9542e2438481177554262468bc6aa0f1a6439982a705d5541639986d105d54b4e48c92d2aa0746fc1e190989f3f3e7c847918f07623eaaa80c04f01c94e3e044938e936f295403689b6a60b010c9825039899640e2a7fc4e30082077210cc217043210caa7ec32d248d53ee01f93d2a9f313ec31054f7849a093c02e92cca9eb1c841ad80af1d6553ce05482a6a5a713dc96954f1a2be0eb48a854ef8c320fea123c24707fd53b601f8160a9d718641fc54e9809e022aa73d1cf212e09d470243f787ee0ff40bc839ea9cb50047d98f7729c70e947d343f187e21882a70c6c90d961802992c69b0d461ce25bfc67b16fd033e0679324a99b1b4411948cb91965332a6fc0ed0fe153763398660a76313cc96944bf897e4ec2a6dc48d28a1536639686a8a9af018c93c54d5a63a2e22a69c595190d4c36297930d0a5946662799198a9a3014c04754cf89e6493c8cc8918a99b4a3c3004a238b4e288aa0cc6352831532e0e3847703c55326007801101c9531e43983570715531629b80c503d64b8c2bc54c386be0d641c554c1873e0ffaa5fc15702be008aa5ec45b08be11745b854bba0f6277488d535589321f140e3847726a952e60e281e2a96f13142f08620a70b00742f29384a96b4f8c31a928928314c4630c9310a9673ad42f48e3aa22f445c16482af2289445e8c082bd222d01860b98060a963194432f81dea95f07142a280aaa95b392471a82c31c7552ae2f1839f07f54f2615793c8a2eb45b48ba85e91f2152a6298852b0d8a4b0203dc5d90cd6204a03cc079000201ea5bfc1bd16fd4fb69f1941927da4a22a53c173010206baa0cc15b11454b3e2e192ce893b05f424e920aa6b719ac9ad5409841e4faaa01c26328114df63cc937ca6bf189c9af531d84164c72968c64f25a1109e3138426a7fb0abca014ca3992e328a9fac5a127f94dce1399418a6171994985461187821842998c61727e9277615593728fe305b499845dd8cea277229ec5dd0fe104e62ee813889e3130429e44bf897e13c2324c6cf0c910fd602e83f4a82b0144a0a53f98a8a4fe2a52c03b04594b1e33a92c6840305f410052f98c524be2112c2130449201e0188806a947052c31686650bde23440768e24a633189433293188d0f082c34352d38bbe4b4aa50c59b09da15daa4fc0ed0cf61efc22781bd0c162052a4ec5df0ce6526e33092d1814a4b421ecc20907b1526602a851509fd243e29b890e80cb01ac03254978a6e4642a4ac5e1098a18ec3105493930a1f7c4d3495588fe11f44aa51b7a37a3b142ad91b6a70f082c0e09386a92319d40f1548f8986131c33a85cb0ad5478e8f191ef0ab63b729d3c633274d523633a948aa7c719cc9f1548b8986131c2b854898b9215aaa3fd3bd1f6a0e947bc53c18b9a521246dd3c128fe236c82a826d1bad4f761d593dca4574e54915548784364f2c16693d6889311243304999a7ca0ba24c7c9990b2a169c4c749999332166c4c653e38c6a4f8aa42c4c3098a022431c852aa9073a9c76782b11d2952062e6808aa8ff4f046f5907904b6434a9a5c4c3098a4d2aa37d46f28fb1f843ed898b0d5151ee31994798ce617eaa3bc6330bf551d631d85e1098a51ce0ba8620a69f4d3c0f6546fa8de1aa2a38c17d07f951be4c387dd135d51b67ab83b31ea151ae21a839e9efb3e347b482571ef951a64c084cb1309466606785450b1d17062e091988c9317dc273442d89320a2a215c42d0c9210aaa33c6dd0e221aa2a05c0a30e2a502aa32c00f002203baa31c0c517b151860638aeea8bf4b24294545d8f261aa2952c04d2549229610a88a4a8b74e64376545980a6049aa2bc117064203aaa2ac3e928a71b841275451837a3892a27c6c7289b00ec11a544b907e1ff4038544980ea511e3fe883ea88b156c5c6477f8efe0dea470c6b711c1510e3c58137071951065e180c513c950fe01c808ea8671b84a19543d80a6) (ReplayFast.packedGroup 6 0x28c44ed89f102da0d1411c80c9268a07c26c5c7d908f64aaca768c3f17b62d4c1a58d8b0fe133ee33a81c70f8a1d2c1cb820f03d21f7c249874d01d618ec3ec891108f653b44ff8a1313e627944e6816d019208e420281f11e3e33ec41881990cc2225c310853509d615faa76c7d908f64aac5e18b39185a1fc406193a5868e08e49a2c86310614aae3ec847b018a168cad686070c064b9c3239344999313b49d947458e6a15c2398d3f7007a139c36787b88cff168c93d467d8e6a171c2b74541838e11dc9f84397838e19d40f4959b0f8a124cab2839714f6084454784850fc210b45538a6b0e8a172c3a38743153e56e4064853503e24b9c41688310cfa19fc2cd86f5112e2a542bf86ff29da18dcb0684eb0a524aac5504397872e18b40b284930f8a566c9d2867503d20844b04842d051611ec66495eb0cca052c66e87e71042215c32386f511d617b46fb84c90b22211c2b58ca90a821cc43ad86372c0b1be427a8528abd7333c3f08c8e99930e5c21687c50926071c33a85df0c661984917853f2c0d32a666487e119111cc639887e12bd51cc65f3960b195d0e5e249959b274a07a410896092c0a579c145847b0e96172c3a6862d0cea071c3e2933d072e10d465486650296567c66e879510421e4c37a85ed099215b4398870299532f846618ca92c270324ad643978e96172c3168675038e1f1499e81e903ca05149b2927d19ba1f9c077882110ae190437a88eb1bee32a4acf85ed0f2a13242b687310eea1c0c094885300720e5c0b04ca99952166c6615611880e567ab07c14b2615583637f841d0f691d16a4781c70cea1d12b04c411080e30caa76c29f062e055ca76559b8fb61f7cacd8a8d2b36124c3e287df038e19d40f4874d042229d453185cb02da1d1c3a587432b722a1c29a80c925ce166caf38a82ab37124cb0487df0fb64e94acd8c8d268630c2acdc4932c121f7c9d281c70cea07a43a682110b961d1c3a587432bce124c3e2959b0a6a56e2acdc1652b36101c9be8c83178a31c4b05c0c92c15566e616959b1852582e2cd92e6a9db18cc2e386ff09a653b2b04c5df038e19d43e284930cc2150429f96050c6610b4b03c75b0dba1252b02c6752be7071c3e2933d092618cc3a395f2ac071b443d2560185da1f9417355ff859239c2a76c529258e4bba09ec13d29d927564ea806b168d57f63639206abf71be43dd55f9886a0ff2799c6c90f4938c671880ff1e6555262f285e307394e969d295492bef1f84afac7df184156e63e2933d0ade15ac3658886aa9307a49d28211038e19d42e5948f0fbe1f14249874d14e65594aa48bed175e18b4205874b2bea305c06481f12b5a20b4417859b0dea215c605818d0dfe18dc03187b30a5a1e54adc55f58e8e306c31995f3871e57c620e87b6abaf03b4ad7c0c92bad1d16423853f0e8a56bc36585dca74b4e94af7cc010fb6300aaf6ca8f0fb62a32af5d5e117954e963a6849314da2e9c0b2862d274a1d2c5fd80c92b46166caf4cbf72bcf107425755e5a63615e2af1c1e90421537ea6f9336ab731324adc55e18b420324ad181f0a74b0a2c3a5847b274a2feaacdcbb3019230b2ac8d59b2b2231d2acdc5b32b35577e2df81288bfb18cc2fe55dd8dfe14b293dc8c501da03140f881ef0c1e49eaaedc16503e15766140830aa333170c8cc55d7890e07c2aeac61907fd308e2468c22aba70d1c08655d18a8602aaae7c7350ade15b42a094f325160bba99ec5e1267957369168660ab97283c2d18c6eab7f56fc50785b918e9572650d85b91929571e371875aab8b15c42b6853f0ba9570e2da859b14255706368909e88c3118462b55bf8b6a16cc50c55bd8d9e15c2a99c1c72a6556eeada93f0ab7319942f552258a7e16f42b7474989ba17ea395c53f0e924894398872b110d56de0648a30ab6b19d432e8570a4234844ad9c60f0af94cb60de932cab6301ac08653b3906203b444b88e7276615e2ad7c749110d537ea6f88e6ab1b196c2b785c70cbe196cac681e4ab5b1f6423d95a303de19043238681263615ea4a6c5a30cce1a0447380ed118a2532443c6a92472221aad5c6410d01253629b80c5129956a633a84d30ad5569e46288e71bed56962d18cb4ab4720c4076889711ce4ed22b4c4d50ad14cb6061932c87e705141f955a1837a528aacfc14b122d56462d995909c433884859825b2209567624f831f07f9566e2d08c6eab3319740ef559789f21882a69c5ad29a556564298702ab27523c4c455918b36321aac7c6cb258156362b88649808219225d8c485176121262fd92891091562e01f822c8d171a2ca28558982da12140f85587824a04bc05e85910af1091e0bf8246ab0b0fa43ec55838e6a0dc4178450d89da164c28655818b2e32124fac16d091e27d2abfc6cb0d922062abbc59d09da0324abb557d8d961ceaabdc7d90e9a1292a88c5952a21208e33a865d104648b2abcc65d03c555de2469344aaeb4a2c2b8557390f22232ab8c71b29060af41649110aadf13b42be556d9112207aab5c60b03e555a62ca8c4eaacf172c097556582ca05b453d54c598b2531462e5323a64615aaab1d56306960d3451d556393e20d8c5f35561867e0d5c4f8555f868a0d445b3555d97b603144f85281a5021c9aaadc34b0219556634e8022aaaf127c3ec4bb1890e2ec2aaac5cb0255))))) (q (q (q (ReplayFast.packedGroup 6 0x540a83fc3c520fd463e1d79196a103463c1d483bf2101463e84783b3231d59ee2d5967989961082b3bc07d0112066c5c1545783f2515a0d4c1a903321882b3ac2df29490fb6a7b83ed04454c6e35c82cf28192e76391871d17390fe60ba83f894671a5c37087a50f7128565198a14946b4c6c3404a3394661f7c51a56738c1a15fab38c82d1062204c44b86090afd59be24184bb070a594a09dc19102760582b36c7ed10b14bf631584ed0b364bf4340566b92522122b34c6c10f6922ce25e88b295231f1423c4a1f8ebe09124eac2f305ea0be47f488e31e0526de4db89d500de01a450f49b7936e2a42b33c6c509cd59962a985050999598e1d883b51fc1598632b87d8acbf1f7c5d0565d85be08ba148c09b0e0a0a42b2dc6e12339596639a856ca33b08f4129805d0c41429611c8efc8eff0b8c3bf508d802e00440474fa9a012095c7f54f699ed24674b2c83c507563ea27b4cf69211a42941da9080a11b0eb41e3908c9ed33da47b683af1ef159668ce8fa107663ef28cec3c907860ec48ce53d7802e004404553cba7964f5c16882bb1cd1511e015944700e9595e00b801104a20a5c11a422784b2089ab2ac65f040d4d662059358aca7032444ac16d03e118c6317889482af172418b829f09a64b1c0ab8631297d594633385af1bed593e105923eac9b070410343e782960f9c97c564b8c6a529c10781c527d9592698685d6a067282c81989f889eb13d429756478c6e175a4f7c9ef06ba0d845e449ef93de0d7c4f2564580320074074564180225902b21c3990fd604fc0d7564181465802b1fc15b0359511ea238224ac7b4a2c11986c70a5d58ee05182a6aa3306f49715407aa320d141a88b6480f31ac42838079280e1332aacd559046558e65f58bab2c6f08e458f56358f1e0e6ab19c1bd02da122c0f945bd8cea14fc2de9544838b083c0e255ff8d62229426688a9108953f60d2808aa7cf4f9c17894fd05cd4f9e01f87e504660bb434c80a3065a0a9a8dfd3e72bfd181e303860f0a1d465e8df908d233a0edc8cb51bfac6642941d291beac670e8c1d59098ab9b06b40da81590c3a05ccae6563186fe101486c562f880a08e41bf90d8ac5b10449be44238dca0cac2119346ac5708e418756298c761edab13d4770f49589601d96238d8e08cab10c0990169587e02682fd048158760298090a7a34f44b0e8e35006a39cab0ec02d00623dc2b0dd06f212a098c82556199ed60ed484c53e7ac324f9c15f82c11db54f9eb0c8eb305964f9ab0cc2cd059e0b0c75455ffac3257fc73582d127cd57fe16395feac3341ec73c82c521454b369668b82ac2b177cb0a5617a49e4ec4b0ac5e30f4901962db8064ab6316d4ad855e38b5e4c7c3f8559b8b4619fcad1955391ce56aaa13c013002210f416c82a50d460e7a1cac1c707294ace01386ad0ab6484628384cc9f6b0b6c9e94fab80ae016c31081a30c6649f242dc0f12b7e31cc2db8c908e333eac7da83c51ed5182e38c82a282ff05fc1fc44f197961f6c5e444dd98621f6c61941eb98aa1f6c62b40bf872e07a4a1380bf0b22168c2da85b903d61f7c31d8ca91342329425786ff034a106c298852d2af613d4af14433880612ea0f5c397189e31bc64386ff19b630b45fd8491191102fea1381eb017e10cc99b87df0cea32a466189a12832136c959443389ba02fc0f588e701da4cb43ef8bdb0e9a32a205fc4dd03d6509c2a59211017e239c99b885a817f06f407688891c464cb40f781ed185a2f0c05f81630c16106c24f83f919120df433487bf16fe10cc217870708ca13c2908c48d178632243ed874d190d13761cb81eb18c20e5c0f587df189d07ae06281eb242206f424084dca42307ac0629427072e554c93d88e7266e56ac3ef8cc92421554e0f58397090e1f7c3f08bbd0e9a31aa908cc592aa631920f5c0c52b3606f40f584ddab4607ba0f5d59b037a0314a1380f1072e122c90893372b4607ac30386810cd2323c26e8c32ab37509c1cb9211266e3144aa98c572b36312a908d21111cd583637e86f90f85216e64195531912566c63744f189e2216c14755ab83e207bc30395aaac17336c3db86c319f54cee1ae933a89bb106c23d817507f218ec9f194192aa6056c26e87a1073e06cc00c808eac0f005c15355a39062568c44b86030af9484606280ed118a4842af1c4d50f85136e3d1863309b557262cb9388a5a3197496854f38c6e246a9b0c62526c14d6e313935a960f1c64a794b01960e2c020c4c62f0311142e2ce850a82f7079c0bd44218c4e1082abed57d0ad5566e3348676999318ac2da80c51991509e07895e299f71e3c3d240c1817e0302443c6170f7515a62d1867f284d0e5e1cb820f19f6221c2b48a1b29db1f8451d4569910e0e5c67d863b0cea071c3e2933d29da566c29f894f0bbe178c3ac87e12bd6124c6248be70cca2e143f8891b01da239c33b9337195e16442b4559b910e33ec3e292ab195153b64438397041e33ec3e281c70cea5724a768c89129e177c647933711ce03b43ac8bcb0fe2124c61954ed8f8a4aaa443c7df110e0e5c1078cfb1b171f6c50c48878fbe19a41cb8cfb0c7619d40e387c5267a1f6c249842d18622f243f892ab01da321c473853f0ea21d5433b888718ea246c2dd856899f71f141cb820f0e9633ec21687d9092611ec6c58a1b140a) (ReplayFast.packedGroup 6 0x1b6413482428a33301c60286710a3149767aa8da31ff206b40c283c114dd49368808fcd23230aa4a525101856e0b3c7284ff580a2066c04547ff91621ffc03b479b8f36396472882bb1cc509163ae82449827496c92681de97131a8c36484790f4a19cc0e392ac970f28b450887df14512c6e2aa8101143927de35187a492cb4ae40ee490b85524eda47ac6d12cb9232636888b3855208ba456c03f11230aa4116479b8f36400415c90308f370b4415e8ffa8f171d341b946938d2639441558e4c8d270b041578fcc8cfb1a4c33e46db8bd200d409b878b076a2242349c69305920af47fa4693a0020abc808467d9ca6398c1588e508a7b2d8c25d453b890206f4b5e4539970e0892006c06700190d4e1a9935a8a33010c9d644efa5361882184c63b19b64b7c3db428389da14dcac340e382122ffc084851912d64c744fc820902e248fc0aa81592642056c60c80e3182a051405e8dc308f6224cb4f87eb17d6307c33687dd183a18ec5b68b1f2c721e54204828306123024276859f0af90c266e1847b0a3205140ad810918320824b4f8beb183e19b44b58171247e05540ac93210fba3074b1c88930fd618ec5b68795163e10241419211094e4c744fc80e3182a02f437f84af0342236c1b983090af616442cc88f50a5a303c367873512150c2629a8537181e19d433e4283918e232437a886f16be17ba084c51902b604245fe87df1835042608482830a32257c98e89f285071f7c4fe851902e2082434381cb2d91042618482830a3205141048171247e02f429c810917622e9a084c5a30fbe4c2c98c933711ce23a447988c5102215f42bd93890c1e13bc323853b0a7a00c401581088a7b12f435d84cd114e22b492e879b0d261e2c29e45398612168c1418519028a08240b8923f017a370c23d896506964c2c98c93370d7612f447388e911e621744628811061e0c342be857b2712556c08582150db6012c04d860f0c8e14e401388b3099a1e2c453853d8a7a1f8a4b2c309050614640a2820902e248fc05e8dc308f62fdcb4f8be90c72168c58a82392522217c43288610dea1fd443793610afa1e54307860d0f6e10041f0430981c62fec3ef8c16850714640ad80e3041205c491f80bd05062594609931d13ee16d45fd933711e6204499d8b1a8507166c31585010a32056c0a2820902e248fc05e8dc308f6219c449969f17621fac31d949517121f7c3ed8bfd17de2fa45d38c01263a27cc58a834704722db43ca86490bde234442e88c50612525c8c882830e8b2fe429a818f0cea1d125c4c171292a14640ad88670c56082491f80bd18064c744fe8b230d0223be9e6933a90cf19943348c1a8a33038c1048171247e070431d83d3035e013c4338c1517fe2c7c477889317625b3c4fc80e9094e58e40ef81dd211a193433a84790c42303c28c85150b323a2488090d10ab60b8c88348679762038c4338b8917f5219e4338b8982e2082431d81af07a6038c91f81c10fbe4fb45c4953ca7db129c02780e903be4234326867518222c8c5d78bed13fa16bc11c86210a323fb2433c17104120f4c91f84a70c7602f46e1847b03822fa45d38b1504724fb44f981df0c9a19d43108bf909d64a0c9488867119d4fb61048171035e48fc0e0929d171204549f68bf917ee4adc5fe85952d955b460e0929c91df038c60a896b02e2082431d81af07a648fc0e0929d1712035c4779409181e302495b84a72c723064265859322015b3e1a2835d1756035c4fc56c992da11ca071d6c909e618e41048171247e5b3406f80e308e606bc04380230bca1882b64d6c92d9b05c4a4a56cb89964402b64c20902e248fc06f80e308e654f61048171247e070431d81df0c9a54f21a9c8d1118a23da087c353021d5b1e66f8700a63f4cb42d7931ead8b1e843d18752ad8712ec1c2879ead8301ac31884b902194e6e105939aa2fb132c8be56bf828a2152b5ec4111893052c3f34c3198623122622c7130a9130c661887df18895aee31b87baad731b143d956b78d2e1b743d287b2ad6b18dc92756b382de1b9a988d31103695ac633a81c1263a077aa5ac1c5294e52d2b57c6370a615ab633a94caa4ab19d4abc8570a4231b4495c468d8c42146c0da400b8d624842003c00b000e0f541c6868f048511d695e926924aa1a3423a56ab8c2e187c30d8cdf0a361c02b54d13921ee0c0c7a356a7ad4e414c1348e20ad4f086c13a8e20ad4b082491f56a38b4e4cdab05c41b0c76582a285c62509da142a948c3472c55038e0b980e281731c1404d80b925220a3ab50c5e3073d5a7e0e08200836305d41fe81b5036250fe029943ead3b0d3c5e5487382b2077a1adc873031e5a7459f835b13995a761a9835514312ec62518dc2959302940744abb9ca603cc6d24ab997622aec564847f15712aee23e848315755a6e45887ff00e55a6693b80b8ad2f141ca09569582e624825d8c48117615a4e2ad9412ad1f5a3c7e75691857a4162b47cff5056a394ab46c6212d17146402a84fe97672ee455e848b1765571e310922f2b8d5a26b43923f09495a1e0ba817109495a1691785810a915a0e0e3844b24315a060a2862f26b159fe24993c2a0bf23dc3158667146917c62f8870093bb417c9ba89dd2225417e83890a30562417ab3ec27104ca4132a81c6dd0e1251ba46ed0f504b2427a38cc71911ba)) (q (ReplayFast.packedGroup 6 0x412c1d890d894bf3fbc1398fca8cff0314664867f2aa5278e37b87ba92a721dc41046f19bca373c12b8dba89f736a4a1d8fe880cb494c032406189f6018229dd3ef266d0f863788a5f0cca0f8429d818f171a12bc5c98a6112a6278c33b85b511ce23143a5874d17324ce45b34a618a7612bc5c987b52c521ddc3bc8a610e961d341c5841517322d9c1a28ab692a70f84378818f0a762e342578b9312a61ddc3bc874b0e9a0e2c5b88b9916ce0d142078ab78b36458a4a9c79507c2297c0c78b8d12a611ec29d91d114c22adc5b48b7c956f1e549798ab70a662dc25b4c41f031e2dc4a5e8479082214cc80f820b156d254e0c789530a761d343ec828b16ce2dc43e08a9116fa11fc1eb845b23a246d42088a6096cb1b0c3944a5f87c22e7c4a9853b0c660d9c3d08e508f17199caf146f187c22e8a005c02b00150f863c583e08c271e640a592f9080e4dda1f0d24d071614ec1f087b70c6e1ed41b38b690de22d943a587770ef21dc45cb8613068a063a309ca5f17220e2c0378b9b20564fdc2b68b950c2645f2815cdef0f9637b229ec53d0c61254631b960d0f750f864a8853b07c21a5c34f87a50c6639463dd83d724990f8654c83e1031d2dbe875826f21910f861c58b6914be2dbc20986f116ca14ec5c6834508d212bc5c8806f07c2423c8af877923760974873943d1bf90f8654884790fb2124c24d874b08f60f825bdc41107cd2da65b4924c96eb59f46e84b698a7658a48e886c30c761bc43c58b6512a212bc3bc83d707162dbcb0a874b0f1e2da45bd8e5116ea05d41fd947300be4b32728c3d1047210141bf891121b12da61c58b650a76124c5ba8911031e08e4202834521912ad624796528f3717242b74729a66a1f6229dc53b0de3063c3a68b8c8d2b432c7978303222514ee1c584010e52106c2498479031e436c29d955f16ce2dc45be845b08fe12ec44d80ed29b62adc3788dd502fa45ac815865f06e6045c103453b8e52106c0c790db171a124c23c84010fbe2da44a88b65280e2dec23f853b0d2a2e6c3cd8ab51ca206f448e479b894237548b586510cbe1d1c3bc838f0f651a565b792f90d2a236229dcb6f031e188c31987af0a762e6c250879aa1b729843ef8a5e8e531ca45bbc63b08391ca6488872916ca2d9c3c5c7df031d1ca61c584010e5211ec3c5849b031e2e341a2874b07c21f7c5bb8ab7173208e406493452ca50f865ba8ab5172e08e40b68e51061e219443083890fea21bc0f983e11a5f191cb39478b8e520e2c0c784a5171a0d1469787df16ee2df411c874b0e8e107423c94bd0f162dc2697c38b031e0d142528b7504721d2c3a3818f17462dec22f8b75083a11e45b7878b9a5e432c1bf878b21b60834b3b96428e530e2c145818f0e521f7c92e8b7a8e53063c145870d08f21ca45b8525d831e11fc1458b75174608e422f847921e1386e11c8e1aa49b2e340c7522b866a24428edc1bd0fcd14ee5b78b7b156a14ec5cd510180a206027ffc3e912213ff624f841c9fc700e40b04e6183424b242974e5b84124e82440c88107b53946064874b172d393e0d181950c41386e24490dc9b4719acb3d491d923a12ea602c62d00d20d1c2d180c7021a202c40788c511da4ed25b4c469297a2da25d2c6290a7522be1bf88ae971b2e345d187e117492e363ee965e8f371e648ed472996ee2df424194bd0e511bc62508ab68be712ec2f993368d2b228425d464382960d4a309c6130b36386a309cb910b2a2e322edc6670d0115eead388f68a9f1b043b8873a8a3310d41cd44cf8e121dd495a44bf8a3a1c021c3cbc917c61f7c5f3425396222c0c3ef8b0c845f0c7c3f7410b8216094c15e9101055239341188e5c8217094c15e91010216393210bc04900561adc282966501f65a6a085c10b04a60af47308147855249ba085d10104a6042c15e8e4c8217042c283851904a60af41588e532cea35a2085c253057a0ac472982530a32051c08582f30d6e0af415488c9045a59d4732803f1ad238cc3ce88a7257a229418f8e4e82170af4154810b045a59d4117800f1ad21a5c1288e4f027309a43cd410b89921c6c154810b0ada0dcc2e5837482170a1415e87050562085c154837306ea04e472786d9060638a40898d69005609a40854139870e396c09c86e50ef6516412841398dd21324253811302360fa46b4852d1cbe04e472b438786020c1472788e31c51051e12982bd2202393209cc27d2845042e35b84bd00961bc447d88fd11fe4af434a87e311521ff4a1785db2cca002c267807700ea059c1c387a70e42153c31481470216202c40788c5027215ec32184bf0c251bc635b86f08f371b64283802b0d6e57fc4528721283d146638d879a84a748ac7fc924d1ffa14648808fcd0552232480186b70a0208b4117800f002600fc01d8e510d2e1a6c3638f551b46156c7ff85e90f3a229c95e8135180a400c92e82691fc6094c1e883e528863fda92ecb190bf22c72915d24d0a3244047e682a908022324801822d045e00fc01d86c71eaa368c9158fff078209f40c28a488f3b00d43ce524da2023f34603c2a9046114668808fcd055214649378ffe8a3344047e682a92b1649346d191011f9a0aa41188ffd0a0e3d54728855b2566229c95e822d00262a6411790030d3617a492e8519180b0ed47fb839d07a20f947f182438096) (q (ReplayFast.packedGroup 6 0x9ac13990d29267412c823827920a924c612b825d1e9924be34c89f6925740f42ad9036917f38fc72583a91c791a761d888be8bd70cc4938457b87620f241de91512c6a45a22bcc1770732405a263c2f3049e386a1efc0c9090e07ba00ac57907be00544c1897b0af6126424b895d128a25c40b680c9130e1f14263899b0a6e56bc41888972a2626b497385910b264d2c4c9457b87be0054145897a8af30f7c00a92f312f50f7e498869d127e0f7c92e898f002a260c49585791286417c4a04579a4ba15e44c6862b131e00544c1893d0f8a17aa2bcd25d131e260c92e85790986199c9f1867328ee0514497897f0af624ca497c667125e239c47588c510ae23dc941893512c2180c2088cdc925f37dc3ef89388af31d7449788c511ce176c99b862b0af124be92e88f72a221d344ac492b92f225dc350c62b11ee231449743df802a260c495893107be24ec4c1828b08f6566c350493d885a25e21efc0c507be10b449e469d8d3a26243ef89b092634bcc498801512f924c600a92f31261251e31b852e92631f7c4ba492b92561f7c49843df818a0f7a49fc4c7002a24ee4ba87df12f921f63758dac8d4b19c4a3b46a1928e1f7c49f44c78f8a131c2f081c717151a7635286a70d421a74a3e45fb84720cf485e43df818e24ea073c5cb2cb100860de9576803712846ea817d2ca9005607383df004217ec4c586691266260c2d18df711e6204407880150036022c4a480691b3a25bc43e8957000a1d344c485d506c218dc0869253018a24fa43ec0c72ba517ee07389868bd7584c4ad4579934a49744c843cf89da166c9d943a1a1324ef41d483b32c31008607386a50d4e1a8434e892b0bd6039c4c389810cce260c2bc897f0b360f7c499867913161efc010893f037a37dc40a88e68043039c4c589871302199c4c1857912fe166c1ef8933083e0054352801f0d3a209c4b780210e9a0a9c1d0871b0e46063c1b8823305d50e864c084ed074251a448743a18f7e130c31993a70ce617ec4af8795028a118c1bf8407079e21f43ea402181ce25bc20f80210d4e0e844c589811306261c4bf859b0d4a1a744c487390b9e1c748d6837f12bd15e607386a50d4e1a8434e8578926f130c2638675291115e692e8578925f239c2ed492d87c2521c9e548dfa32e237c83f908091bf465c1dd9080898b074c95343df898a0f7c07389831256237cb66893e91bf261c2d184c3037a05b4245934f27c62612262c63b01ce1784262947312dd0f7e07383df130522fe1de901287bf262c35286a70d421a741ef89810bd751bcac94579a8de26221efc537130e165426186a50d4e1a8434e93e3130a51bca4a898902e24f0449f85eb12fd039e46f857907be039c4c184c3126e24bc29b89af249224b43ee89ad2782264c2c985eb27c6268a2f5c66f0bb2132c3138b7f117e23442ae87cb0bd524be07383df126e237c2bc8983133649344d6948f125a031431d81bd090217842629473129626bc4b8840906ba117c48e48df87be039cb6689368af325141efc3df0fbe251c46f87df090206f43f0857912a64d3c0b194948af3260c2c8859b0b4615e44ca9485125d254e26193e3134d237e3ef80e7127121f643e892687bf1f7c07396cd1271039e1ef87df0c5a1a9c34e86a50d42039ca3789b10af21d344d0897302ce102c46f9493266e23ac42b818b029625b246fc9730816130c319896d274e267c22d837f0f2a05141e7860992a64d621efc6a70d3a1a94350898301ce51bc26189ad0c1226bc4d187bf08be18cc9d3867324a61e542fd896b0e9a25544b8814508220dfc46f895d02ce21d443f8889118a0f7c1ed842f0856183418186470afd182630489ae929b03a491f46098d4e1a7435286a101ce51bc4d6874d134225c49a1896a8af3260c2cd85912696265a073c94d0fbe25144a687dd0fbe260c4d680e70b224d2c4c9859f0b2624b4a47899a81cf25343ee87df130626b43cf8831101e225c4178857105a06f43df8183003e006c2bc899b291e039c4968211018a499478285c7132515e633c85370cde204c304857901921d344ae494d928e1e7c07688e7037a120435286a70d421a74a3781831306007c00d89af136218b42ed899d291e039c49880c51299176e2ca85da929b26bc07885a3129a19fc108899d132e171c782526582ca0314b60525d8b9a4d2a4d0c4a1003e006c0be882701d259324cfc4c328f1260e4c1899f0fbe268284cd3bd28fe0e9c1d89098a4a705f4a5b524d8d4e1a7435286a128dd45f6042812ea2d739bc74a82b71d9d458e39994d8863b0c74932483ba55a20ea357c6af0a0e1e728afc6d119f544f60fc832d2a0143be39e87090e761a5c36588470eb5436e0b3933e9ad303d46b44b05a99a1eca532cea71cde0aac74a4a4794ca291c0358b0494cb01a40368a64a1b34e74119502b9b7a0984826501fa8023eca7f7c5310a5a135c9774f4d84b24592794c5c90255394610594909993128c9c3469182ce0dfc3484ba381b2593a5cfc63311452e6e0b896a4973310440a58cdc910718bc441406582ca030c03281f2972f2e5c17c82ff22792e5e7a682f71e512e4e2cf92fe97234eac9b44b8d880659ba5bec1f901d52dc61fa8b2196424b320dbc1b708ad2da695f83fa96cf0fec11b830e851f59b41474ab7a1de412c1d990d894c3) (ReplayFast.packedGroup 6 0x4d469a868f05522c6c69f8b1d00ea01240258cfd121234aa58ec77b0a0233ac58e854b016a026467e811b26912c7628082130bad2c6e28480750092012c67e838b91c634aa09accd9026a34fc014826d0d7a210445e838b163a35021c5c6dd07160cec347821b05d504d666c833b0d1e086c09a8b1b1a821b741c582ea826b3364014826d0d7a20fc3fe833b0d1e086c09a8cfd19d60bac07f807500964c3c6954b1b8d1e086c58d82ea8efb1b043be8700963b09b43b585090de52c6e2ef85010a0e34f42b195308d7b1a3c15480071a72370435e86b31a8a1eb46a04b018dba0e2a534c25b063e34aa524c5df13ef17944bdc1a11fc525ae4b58d109187045c688468f8cae1f64347832306ea1a3c46187950c2a1de43d9496f8a0e25ba461cd451336350c1f082cf19d51fb60d28d108d1f34d41f082c119d50e2e2f185e10d824ca2038c2e707c1001e0038d3504d601c469d82bf04360e2a003c0711a7612d40038d2b0dca10042f185e10c2a1a3c38486a90d821b243dc468f800e34ac1178cd904e201c46a18d3b0f9e2d02113c7750e121d6a109c1231a2104d602480f900e901c60388401043618545b78d03026a33641098d3504d6089c3dc821307ab34d410d899b1a860b0c1c6c99b047f0bac1f042279a6a177c9fb8b1d1a7a17a46a2899b05d626841f04213826a3364003822f1a5504de30a87b8826b2dbc68180710802187430a806304e206140d98a4880e30edc1de8b8b1a75001e20082372cc2001c1db83a514d2251469d84351a6d001eb3082590bbe089c41f87fd000e1afc35e86b31a7a35146a093f719d63364017804b160201d40388501030a1924681400799d60964b308227106e4af409a883f12f634f401b89f70426001c22c86590bbe179432681e503c600e40ce8160800f34ec68884bd03aa340c50f8237080218741fd8d3707aa001c09b88c30fda0e3420f804d0d1e33f411f81f905e6129250fc5e30bca51aa4fbc22712f634f401b883f0ffa49fcb30825919b2012c58089f700ea340c68881d519b2141469f8b01006e086c2ef8d3b05960e2c0918985142a33f4265962087170b9c1c5497b908222f441f87fd24fe598412c821b0bbe33ac0178b1b12f634ec1658a1f19b2012c58080750a02138c2a580ba943f177c9fb8d410db2287c69f8afb0a024f3a57dc6550bbe193457d4a1f8bbe147c271856305de0f824bdc83f0ffa33ac58d8841117a09642ef897b175a33649fb851f256e35045c085630db2351450f8d42975b59840258b0113ee2e2e6818b6f83aa3442580c0f316012c6eb308259007a010466c8d03009606144fb896d160303fc67e8d11130a34d24bdcceb005e096469f897b007a010466c8d03009604044fb497b9a7e33ac42088bd107e1ff432a85df0c9a25ec6a086d9279e140457dd32309c525ee2ef93f72cce3364280804b12f5089e11386ab0d7a58546a24227844e00bc6754a69874a552469b4a658c2a19824fbc25b00520ef40c2944b044d26be1568eda934f269c4d78e9105763aa24d7c2d1057a444a4d3ceb322360ae48b949a5aae2520c157912e934755c48b349a193420b0416482af20d126864d08e7905563a824d0c2b1058639a24cfd28f242220624cec55b1ab1266e3649614932f155c6ad49958b6a16e464e49938bbe5372455c6271155264633a9322931f263c2d885ad1441263e50e85b91935261e2828b1a8b13186c2c486608e333b2c4c38ece8c23106cb14444b8e32112c3088f6d077e3ef24c6cc730996322a4c5cc770996323a46fc8df2102465a4c2c9850e96515a4c3c5531d91039600c801d01c92616190811706f1260e2f285df02c1237e8c788de9303306c2658c0a92ff57142eb444b8e3218441db83bb1ef11126225844892fb009c4bdc10100e925e64bc834b06c62f8a4bcc9ed069a28da49ed00d2016403c7e78e530aaa140c49e4977a9663ab2349ca650d2641bc157905c8d270b0415a911088a31a4cb4741cd839a11424bad55d018656da4b9c4e111e25ae2392c725045125c655c8bb292df00acaff4079805601e249ec037127925b601394368db7028c89e46bb8d761b6a33fc59f0cfd21ce107887292d70474a7e4937818a566a0abc93702ad25162f28944803f007c99344d18d7e13424b0c3351ffd153e384854e8a330f8c28c479d8d761e724afc03b2c39257619792ea848f127c123495b8caa4b424acc03b299902a605495268c1702a430544db8ce2136a4abc74b0029063e1a58341031d255600a8b0092a71c54921494b8bc6533a40ac67910292526105812a928b1874a5547f38cd61fca4a1c62d19b9134601b84d091df082c0ee48edac4a04ba405c6e123a11f1e405880f01da23b4ad5467791de19da1c9c7c7072524fe8df893e92833e1415a8e3a927f0bc41f0493d8d7e4e44112422f80a608ba471c33711c51ae635c8dc0927724ec9bc931a927700bc2ab80f70169050621f814124d924e65f38bad17be29a49a18c3084bf098412f86f08e9319c43a44935926a24e483b8263216524e612e8257230924d688290d104de414a499d097059239ba132c26512662bec13c82771bad24ce1328dcf219209ec875426584ca24cc13082631c0524ce1328de504d24592132c25f04ce09946f54931926624c4b0d825f04ce41e2499c93316de)))) (q (q (ReplayFast.packedGroup 6 0xe7209ac0071a4601244ac813680f300ec1194049809200cc69a80071a4633641228183026a35040a9827b05ca33ac6a180ff00f24a2c69e40798ab601e209ac0071a46012409a8d3919b200cc1c58d34848b001c6918049026a34e466c80331a6a09141c5c6c70f5a588c6a2926f25164ae40128ceb05520b9469e8d0301fe350c2ad855906db22c440480ba848b001c691804919b200cc69a8d4104f633ac07f815305520b946a186ad0ec2091469e85072566156c989890711fe1a0c3774245800e348c32a85df0bca1934982928d008615bc0b085c70b92340c4dd89fb029628520a9cd41000e348c66c861b0c2a08c469e852f0a0e09144cd94fb1a8a054c68142459a7a33ac0198d350caa19346a18571059251120a9ccd9000e348c1188d3d0a0e00cc69a827b0bbe17a45a3413599d6054c6a08cd9000e348c0248401026a340c0c286150c3a06cc0198d350bbe186c07f8245260a4a34118853105ca171c2e48d430ec226ea122c0331a6a336407f81531a82001c6918049080204d468181850c2a18740d982770c3634f429780790a0e156c5378d430782266c6a2415399b2001c6918049080204d468181850c2a18740d980331a6a09dc6758049000e348c32a864d24de4a2c1728d3d0ae2350c2ad8a50826b177c2f2861d0c2a00fc0b081d50369012601980071a46012401f96012b15012632c864d03c900de003928b1a4500ce0038d2300660b7c32c86570bc6179401b8049073e0e741f184528093001c691803305be34ec69b80490cae196422a82e11a8633ac32a864d251634f42b8855b17e22fe43268655251615c422f8c108093001c69183ad075e340c9088d44806f00dc30a87b6806f001c691803305be1964326921103c900ce0038d231532351401980072b16348a019c0071a46196432680331a821b1cb2e81e48067340c0038d23046234f42f4803319b2186c30e86150dd2141c2978037035e33ac2ef8b8f0caa19340248c990ad615c4091878106f50126057820f142900de30d861500661ba42978cd91a7a141c32a85df0c9a26dc688812319d634fc2b58555193100ce0038d23294a001c6918049242235140198d390caa177c32682df05c234ec6a183bb0fa600dc6a18ceb0caa193469e85710ab63042024c0071a46196432680490066001c6918615289a513c36887b88067001c69194a5000e348c01986590c9a012616f81e4806f4c14946851f0add00ce01d85df0bca06840b040078bbe17940038d39009200cc4bd8d02806734440a98cfd006600dc6a086b30092001c69c81a5026a04740498501048a34ac12e86d9009a1af441b8841257a22f412086ef05e62ea2122c049023a001c69c81a50d1e196430e821306da50ec10883e9040d084e18f8378826b04d41ea8d4482a704d46a2868f0436084c6888153000e34e402481a504361a3c122804f006e18549eb8093064a03a42e083788427001c69c8049009e00cc01e896b006e350469a826f0d7a084c1c542458226054e4cd82ea826b01240a9813502223442114c03d2b1d04d60a9868f055200cc01b8d410d660f24114883f2626012409a82451a7a1e742818d3f023e3442122c0490cb219542f085e5007a084c6958053253104d60a981350091054e34782a9006600dc6a086b3079208a442088bd106e4af40a98d3d0fda09146954213806e3504024803d108222f4347821b0bbe34d440d84e70a02147c109876b1a7d206e36582ea848b00dc6a086d904ba206c67e804d2c3e090469a82f3048a0de240dc049007a001c4618d388fdb012401e80071a72014c3f6808a84271acc12e86d90ddd054e34782a9006600dc6a086b3079208a441f9313107a206c02485e902a500de024868f0552001c69c85df27ee34f401b86bf0426242468187ad1a8a17a41e48229107e4c4c40e81538f3a1404049818302a5242602485df000e27dc69c48c38fda53a2109c0490bbe4fdc69e8d110436001c69c868f009229246818ceb01e200dc154811f023a044469f82eb19fa15544cd80991a8a02d493b8558826b0474688407782420baa024c9090092230c09a8d350ef225b2024c8c300ee34fc66c821319fa03ec024861b0caa163c01486bd13a6275c41f859b2a3d230e03b8d3f19b2084c67e80fb009200a4461850114d2512435e4a6992121a3c09a8d3506d6001c69c8cd90cae29a2461c68f026a34d41b8836b00ee34fc66c821319fa03ec02480071a7224241548657118634f4282944714d3096c69594550fb1230e48486c5253d084e09a8d351186242409a8d35064a1de41bc4077826a34d4484878300ee046c58d407799b233f40248909026a34d43c180290c9a084c1bc896d1a221af441f87fd14d201dc28085d70dba1df4ae240778052196430e807703060844191820694d31e0c36286dd097d084e09a82131a6925b666c81351a6a29a41bc4909826a34d466c80291a821acc13a86bd107e21043fe88bd121203c458e85010a1201ac69f8ceb12da33f45c086ed0dae1b6418e8d2a97031d749a44b1d9a822e0458e8d3e9703242466c810119d52c766a0890901e2336401482750d7a20fc3fe81351a6a196430e877b163a33f402480771a22060c108820716df0c8c1bc4b1d826a34d43bd8d41121203c458dc32506f1242666c802904ea1af441f87fd24fe) (ReplayFast.packedGroup 6 0x20a445d4ecb8e420f825cecb9d0e42333a751c91b2395061e20981869d2f1b743dd47038e061f6273dc01904a139a611c8fe69ca700441534e4b8b961cd407393f70f0938f604487009c0b03fc8034cb98e06375265bc0c92add2b2e19f8aca98f7016c0774badabd61f7c3ed8c8c954331943ef8c5095132a843ef8a8894ab295463d4ac981122eb252accb70fbe32e2527ca55149d267e054844890fb18bc037887c91974eac4cf94cd119514e602d861b0cc2162456444d18a7213426f4c93104ca379601d87e49baf00e40934dad857a3812525cdad0822100c5254dad964a101c5264a6194c23dfa38cc5570e3135ee6bd8f2d060643226cecf8f22d20ed48a84d7b85ea0be478f4afb95f644bc8b582b5212d35ae3298454963318d40d0966a962f2c7c58b85a7163106ae0d596769abf0f248ae4d5b9cda41b4164908a9ab34eec9dc4d45894e50ec0924d439dda0ed47604d41855e0af48ad83b5231934fe2838d3c9a2f269468b4d3d80961b649c649dd8c9e194c05542ad87c2277469e8d3f055a0b1c8344d3fa0f60aec82c4d3d93ba4dd416694ba934f269c1f04a51949e294c3508a509a77185c3d948ab8cd622aa69cc011299934de2ca893480f719e403d4d359a6a098c1308d7a9a6b35ac13d8e8a935f26bc791827b1b0926be13182611b190ee66b78e7f04d23ac21d1c3b907463e3a1dcd4f107470e8c1dc83a722a50e8e7c883a31f19269e4d38d351a6e0abc4d74d379a6a44ec1628ea09a6b0b1c16482b11d2d34ae17e90c09a470f047f04d218d3e530268ec22d00760492069d32101a52ae608590009343268455c4d1b8592443a68cc3a91a05345e7c58d119f0a0b2471c4d03a23a3a8c164914e97230ac477649a5934a0abc15e8f9a934b38ec1588e48854b481c34d925a846b0a94a138234934726944d148199722206255ccab91a060b3cb484d039cd60adc7484cfd9cf60abc8354ceba9c6407a673cce719d63e3c1d8915099d70ef41d28f8c99cf41bca028f66926724cc83742a58d321a6c6f482a499c7052c2098f6a99c3132c2d393188fe714dc3f94cd98676041407c8e30852b0a541f04a5f99b2297c7f44cd999b2409412c8fdc99b309741338fd2861b0a041864cd7818e5722438c87119ae0f141dd8fd299af40a41db8fe099a71974329957482ff093c0bf8250993b3f6c81183a52031326601f925b0d3608ca52aca5109962952611c08303593036338863310312fc65f8827104ee41e25f8d16504da42525efc7df15552ece3ef8b24975b18e494b4b8fac6a58a25c5c1c124a12e060b88209035d2b2e1ac8351161d2ae64d0907b22360ad475947618ec2238249dc2cf127525c655c8971159612242478ace9597308c5654afba2d60af4167905c936f0754905497d92fa26dc8ae83a520f926de1df83a920d9260e75283a91d6925f68b4906f076645423fdc63724b1073624d81cc8e2f1adc01884cc80e7028c0744033807a2bea016c62117162e0408b86210c9a046c08986590caa2e3c2a5856f281e001c019802d00822bec28085311306060c03982e303c501ce38b811301e201cc66b82b507c101ce04d802700e61fec40180b280e7009c039804b07c20ad4690402d82361954326856f005a00ce1708230805b045c326811b0caa15bca0780070a96044c07880330e2e25f4016809b1a36343415a89b717531acc13a8dc092fb00b404d8cd719a6338415a80b5100a499ca6183c91336338a019c1170226335408b864d023619542b780f1005a503c003809b0a962c04687804b1a3234340198d1b04b6142405a952112f92e3e3108b8f170100ce68682b5059e00cca078d1c971f045c32c864d0236044c97d85df29522bea5c0c1170236188468c862117022e2c08d86550c9a15ac089852b022e335468b85050aaa327463687e119352e2e08b8ce6970318843ba8371022e0f8468e940b02150a36013828c94df13c45378bc696972574a2e4b1d8216398c80082b51fbd2c6e338894e83f718cc31040a18fae1b140fd8741014210948e541fb8d8a144c310863309ce54c4a6481fb08491d0602b874094df2f8c534c7dd17c927ee31b852a925724ac72f44f189e21f7c3f08be693ef00549cf42e58d9a0b9490349bb8f821d4a381c7c10e052206202837f091208e444049b7a6f202d2347d2110d1d26762488c30873b0e746e849978e3a32424bdc37f185d23e631988f892db1f6c62948f991f21e8c3d9496bac8a488a484c61910362c4a47cc6c50d862062461c65f0ca218cc1b387bb0dba0e3a458ccc30e96333a42cc02115c12106009808e907b0dc41f0481d8fbe2b1240dc6c30f752026594837f16610e761ce90f68fdb23e40d747d38fba2bd23cec09b25251af637184fe8d1f4a2c36896268d0700fcb1145e1890e11fc569455985ce4dc41f0451faafa1cf2229c7e118610f566f3826922e10e7613a904c87171794b504137826e26746af42dd834a024a16cc2dd07c1095616d83e0848b0b641f041538bc61784999402d805e00b468041378aaa265a09ac6e5066a0952058c5e30bc24caa024c2e507c100de0588858800f001c69180492c4a001c6918049007600cc69a86550bc6177c2f2864d1a8200dc69e8ceb12b2351409a8a491a061f942f48d430ae2156c5a58c0d04c60ed46958d3707ca)) (q (ReplayFast.packedGroup 6 0x4a6c1034a27aa961e124e2ca2713890e56048801700320e541534f278e9600543a3874316961c0a6eed4652c452dc63a580150e8e22bc3e185e316e1362607592f30bd534ae6958f2705ea3c82695c2f91a5526c66c482f91bb903fe08280ff1dad26b6a078e0b01fa36224c4c98913621f7c4d6468b8d1637da9f7c91907f502ee2ad855722da4fbc8b740b7808615c2001c0b7000602eaa1dcc8d151a32549a18c00a86f0704a485435a5164952a14d623251600fcadd468d82da1a328f1d4cd0f6946d693e808aa1f7009c03a4f819f0217a48f14fb79f020614a134f819f7639042ad8fb6919718cc33988ca8e83324c8da8cbc865b028c19687409def43ec87985e91f01383e77b8d751c1e37f470484b90ab6284277bd43509723bdc8db9429064e27441a289e8a86b27345088277236d50a687391b704c22742a13cd751c1e156c70451b5897246da7a5cf4b1aea03d46c449a785da269a7a5c0f901fe38ba79dc1c302c13bde25891b4961b023c049863b2d292c2e13d826121ed1aee7a48f431dee3d2c79d87cb0d752c2655489cb161a2c242b48b0aa847286463f85af192140ae815826d04ae3742a0fd1e701fa3d225aecb5d16b21f7c59f540f820a03e47a253fd82023daa976d2ed26f25032976c02f25d91a1634293fca80b06849ed424185ea09029fac33513ed00a6014943517514fbe28e928e943b28744cac5af13294fb604c93eca57700c40818555257602ea9f6c0f727951c5e018969909990db601882c90ab60db438b53cf82021554a094a238dba484a50eca1d0b5a288a9e6c1a5034207729e5c5030aaa1ac4a094a2b8d5a156cb4b4a1d945616cc50e42f1ac4a0bc29e0c34513dd28fe6178bc704722cf21efc3df081628fa5ccc62917314ef637a88aaa777546c59e8c9106922f1a4c6c98d18f94b46b0591509fff3ffc9688c9106c22cf27ffca371ffe285a04ac637012932c6154837a99434fd465085a919614ee62d48a28a76b26d4541806d1499279e4f3806f13952af655e9441018603245094abd93862b640638abca4871244649497b92f6314a8d6c06f14412a4e4dc806d1525289e4f480c9144d14960a586290a493b2e38792428d6b1ad41534ba1ac8e3a8a5cacae709962bca2b0cb070ac11c7e38f8cd11d9632f24cbc99718f91c7e38f8ba10e3a2e52818d031235a3f529d9cec5211e0b3c8de471f8e3e1c8c65d53b1aafe4972405c80b06114eb673c83b31d814e869d0871f0e4232029d0cc950e4631fa9cfcc75099631fa9cec3712aa94e469c889cd00de283a9c8c06b00d22cd25b3c37d16cd4e3648c93b0a70f2d541a28bdc97b3030c0628bd8a6570d2c99552d9a5b228e29bbcde701e63cba9bac33f06ae27b2991c01126454d2e11c83daa32f465c4f6834b068a275a9a4c3712acd2c3e1a58b0ea647150c9915335a66a20c29a2c33f2cdd19de2da8676a67f1cd499f531f8cce4c7a99cc6552671252e353894a9277026449d44bf8d8a12fa5c5c20b17152ea60148ba88e2f156c38b46db82221b6a00fc017003d22be3a387430e960054354468d891622ba31cc6390d1928ce34f8a329cc3068c730533f8ca25632624c62918914cee3609502a673193cb42494b8b86252a25fc783097d3bfe03196a69ad30824b584abb9dfe2aec07c8d688a634bbc2985335912e4baa999c4a313754cae061891ca6530d2c2195327a4ae1fb21e7c62b079d4c8621b8b1ca5d714dc97547ed82e208340e587ec937726ec3ec4ae38d422b8a51fc41117d528f651f847f14794c6e31987a30df61eca97fc5cb2a894bee31987b2a5d7164c96152518dfe494296fc4f313f52e765ce83e0a42b591490a52d986ba2d6a968c3632a6d4b363ef94eca56f002491752b390a61d4a937c5c724dd4ab64a7959724712f5e1a28a56979b2f5c3508bcca54f2f5461d8239169d4a6694c87e10fbe32fa94cccbb0fba32f294acbad19961f74666529398622f8c11c8b58a4ef2f4c61c8239169949c63ee8c1e9fd33fa4633526f8dfe553a932c5c92c094976956873aa4b315b4929c73507c1033600a80cca36b12e48da525181121734b575207a9d61eea204c4091652103c5f551ad859e39628cbc35d06962c328c7c0e707c145ae8f2909f04ba43d28b4c6190f65454e29c8620a2a3088c1fd417382e601f40da513da18213562b6856f09aa4b6288ec5b5195d444e3db92df0f75434e322842ea1831cdca145099828a338265bc59d196d420647485daa0ff4a541514073809e01ca73dce7b073d05de250947081a7128c3ac8177002a034a83dc61924153f967f2900f04d236924e0c41b002a18ec37f87ad07ae2db42f1816f07310ba61a2835d138105be00c816f17050ab617482aca0bf268411f50238192166cad643df94e2100c53c43cf81920f3c1ef501f8fbe29127bcc69f1ef10b8e17183e08ea71d6400a8752881310242018b1ea02f1f7451c4fff86c60d7c4eb4fe98fba31a27f1d0f70ebe43e27ded63717d53e46090856c96cb336ca3a849f16ca1842289c6c50a265b1a7bfc6370f653de6351875a90fb167443e4f6b8a1234f23e9cf6b0fa52dce29b80c916e6183c9734aa78fc21f7c5534f6d8fba2a927b5c7e11e9b1f7c57c47d38fa62bda796c7e10fbe31aa791cc311e3f1f843ee8c46917701ac2cf810c9053) (q (ReplayFast.packedGroup 6 0x40be8f590a112763b627d0c6ad0d66428a72cce591fa9025604a81a523a102560458093012a084276dc1a123a139667f5825d205d383e1d283bd1f412f4632b808b012618dc491427184e242846de827d211d09c65e8827104e638325e8d1bb04ea37f24f5d13321360adc8ec49d98e8227644f590f8868f09e48f383471db52ea62aa8eda9533562c0ee49e9a3c23b5415e913493b31d04a13826923d6156c76c49c5ab165432496ce591faa1d4636c86b30dda4e64a06439d873a1d4412e82691b79232e4ba8ac090031acc13a945b17511d468508e0d04b643da0fdc5df03f51d068ef8e0904d243ca1a3c55523c10bbe177892c85e3479c84f82cf1dad0a8674280f71e4109e6a9285570aa63b52098cbd113d2168c5e9404d865e26ea018cb9d14a9007e018801f04f224fc8b9804d22e21d7c3ab87591d52269c178832f0cea1f644ec89f6809b007c49f86c71da6269a018c74d003f00c413c893f22e601348b8875f1d52269c38a82f10cea007c31b8131298e0a8200fc7b32422007c54c42f185e202ea026c279127e00c402642178ea22e14a378988826319d4ae2928d0c6608c43d985f7003d02ee94c8c7e809b269c75491730dba1b1c91e804d017602ce94c8c7f013332043ed8c7c809b19d4a458346808702640798a2a8063085c3c2893f134e00c433a85cb251615c492a865d160e07943a092f30f6a1ecc0d18210806309e410b89a71d521d1c3a5878522e224fc6a39173008603c42e689c52516232c797916d013212f42ad8031145602cc6f38801287a00ec08f90cb03ba085402692110fc61ed409881ab02c1010e3a5827922e645c435693e11b1214043fd857d1e5e2a640218099055245b46eec55b0e2d0bc62ad928b22d9085e13c893f251645b4a1489a71c1e269c84c90cb0e861bec83f877722de45cc2a986ff25e6124c1788ddd254e49dc6f381291e5e1f7c9c88216a1331d0c37d86dd1222595c24982a6870f2d741c3823918613ede12d8de69f034ddc7544f4381f63cba729d4cd1ca60bb20d3c1a7032e188277bc715247a46641534ed38eb2005419787289c1f1c5415380112c4532be3bb9442961f005c008809093d7156c742499f8f420d9a3cdc7af0c411ad6054899f0d691aee2f58124872b4d9490f434f869e095c13190a0869f413413790f684f30e5413c8675291a24fc4d389eb0cea0d3ca6389a70e2a24fc150c2a1247a1a5c35d42a18cea182c15082a30ae21e6c3e281c700221b4c4c984e695c71f4c56f49ef8d3e5ada1a7c675127e269ca45834f13d70cbc4dd87d913b31b4c97a43478cea14fc3aa8b850f86178c57142ff85fe4f044f7834714310bfe4ec8b0f167d09e61ca89eb04f224fc4d38759002a10b4195832f0fb226ec36386d10f661ed430c863b2a1a32641ff841c84f34eec27882ff04f2269a17fc7e10fb60d245a04279927e4eec278898916ba0d1463f8c9504f232bc20082ff025225647078949190e2b7c2ca80c91e89383e095820f151a04a401d80630cce4e6c56f816524f2169c63a86372c461eca17fc5eb0f8a0bfa657cc7f127e13c465787d705fe04a4210c03b2c4a478a17fc5eb11c6124c0e384dd293a08e498290f921ea154c8794279a7760d1463f86670e2a09e417f875b0b9e1b7437186370f6625649cb94cc85ff31fc2e1858511964a3c63a8c8d09963d0c17f82fd1da6258487942798b221c5413c86370b864c1c3dd427998fe232c9478c75191a46dc265827904ee47843e58420995f1f644a888c32a1a31d484c8c8c93d7269c1ca834f06560cbc19887590eae27dc2e989eb16ba2f341ae941f192a508c3e590f523d2095cae0434f9ffe13c465787e106920d3c4e64caf96ba0d1c5e64bd5995e1f7c6554bcd946e4b3450c4ae3a3aa1f62550c2a905412a268cd909f07623ee24f5c7650eda479a1cac3950cea1d343a58015127e269ca1487850b964a2c92a85710cb6150c58387d912ba4bcc3a08b6d0c760842476d40f033e08423a0d21119a64fc235dd2b9003f007c2a082a68afb53343fd43958e9a269c38a893f11da1e142be85cd0d7600ec08f81dd24221ed40d083948d7724fc4d388ed0f0a15f44e285cd01e21644092820b041e232c94787470e961d343ae8741083a124cb3f921f0552005c008801d014e4d941288233299a0794a20869b0cc60e7c35d89eb14aa3bdca0182fd23d647b43e58bd493d73e044f59387191527ae5508a891f6e2f343448ae28e834a3c3da92110e8127163a5874d023217ac05181dd25e648d490880ef0c9a3eac3da457d8f0a16443a5874d0e2a36249f086370ff653344ac928b00220c5c7a5852f054e285427592f313d6383c99b88e7118a4a0c4e2857c9c1f465c50b49eb93a6284c1a289ea91db269c49f87771c1e23b41058ddd288758940944ddd8e9a1d2c6ee4e0f8e9a1c5437d907f28861bfc947874b1b1258947a58e0ea8871d2c00a86fb0e061d1c3e187ad1e4e565400e82990aa13ede64187df198526f66498c2f17fe4d0c64547418f6a1e543a091b71f6e12e45438a8b0d422a0a3a0ca55137a510c3a08c7d15d2303c0b2962ca887583c5fc8a978fbe30424deca85152e1f7c54d49b9937a1f7c4dc4fb79f6e46da8eac32f12a711244a94ed3a3aa47642ad8ed2a883477c7a1940321e54a6e94d923ea81f) (ReplayFast.packedGroup 6 0x24864d88de68dc326b44908de6812b1b84a1c805f01292716a0b8b0492cb3d2c7c049219e8645ba028c05112411a566958694922b1eac9188b0c87ab0f5413182611c1923b650d806d18ed23768158fb720e11ae602590fa8afb18cc31b928c89cb194448a44d586461f62261c65125e90fd61ce811d1cb10d1e329931686332f0411c8c2a862704841ce419d807615f458640bb906e1ae204cc4c316b9025602e85f0803f0c4c17783470176025400f821306321b94117891104a2003c00c805f00ba07ec04c819d02462ea204cc6c709aa17c494580991aae33c42ad8d5486270d1c189801e868f0fd418c80bb012a007c1bc837505a62374272801f01760fd418c809506f21b1c26a83470246259226ac675291613521a3d28b068e026218cc01f0632007c4e28095003e0dec19183250eb21d5c3ec801513ee194432d865f2a1a1b44363822b03c602ac47687b493673c8c26e8c2e87eb26cc05d8095003e0de426183f5073a04840ce43f5817626cc04a801f06f2130c1fa8123024227a246ec4f114d22f1a261d4310fba1f845ad43f5812a02ec17789b3003e0de436e923d0e8202641fa84c3068d026694c809889871eb436e871509861b14a37870123321ca44ae885287eb26cc04a801f06f20bbc05d86dd247a1d0438a88dd13b20d1c26186c528de1ca44cf83f526c6045c0ee47418cea531a1fac095003e0de436e923d07ea1f5c1ba89d9068e1b143a087011dee4b3c32795328e831c540eb81cf267a1d0414c92c91695276694c8b368e832c1c77b8a6522250fd60ee83f5024e375c9679393282e444a272c19d0236291a1fac64f246a2c1a05dc01f012a02ec5ba8b8713120c7c3a083f50fb21b94117891112c20944007801900be07ec5d4812309ca19d426a89d89753077446981608e83194432d865f0e82078a5c3c0bb003e0bbc189c31302a31b940a84b7581760254109801e95fb18dc04942798c6e288a05dc01f04f22bf405d8675286a048c2b7856d0cba1b4c95c93f093b319d43da921119a6079226ad4c70d8e1b7494f875b0b921a8c26a40bb812a2d7457e8279003e02ec9458347024604840ee868313b12716191836b138a1f6257ec09504f2007c1bc80951312007c19189bb0fb21b4c36886c70ca2196c2b887b30176591c1a34741824615bc272c0bb25160d1a178c6690d1109e6177801f0632025438a8b7504f219d4a63875b0dba0c641ba8b5d168a04741ce4279812a007c05d8b7516ba09e4090834709ca0bc48b54279812a0bbc00f831916ba02ec5ba839d0dba2e1c091874115fa09e41c386c509263bdc94f4b87812a27a45ae4b75812a0bbc00f831906f12d1633a96ad2972487a523cfe32d521d7c89d83031e91237646e8763214643e412c91bc91bb23748dc4185830a46e23a0c7411c1527a67f58dab04b63f524c7c5b7131d24ee49d8b7521cd24ee49d825b2cfa423a49dcdbd04b237f20cec19d23ce1d7c8f2419d8ec61d9c8f54095803e24ec04a8675033a0bbc00f877b062615bc58386e50926093a0cec19d003e24ee04a877b251615b20cec2ef012a19d4912801f13661de44f485c70ade19743058b0703c60794154837112760674979821093d3007c04a89b30ef21dec1778675244a15bc32e860b160e078c0f282a906e224ec0ce809292771d7497980eb1275279e1b38393872610724d9c2ef0632007a401c53f28211d0684f825b21e9138627184e1001e1a5c12842a1948e279c4d94095812a007c3bc877b054208bc471928b0e82479409991e71dae3d1402191dc8e8314b413c8741125a477c2848e088e8314b413c880312590a8604a801f0ef21dec4f482a905a60dc4150803b0afa1d0213cc27923c209e45d447418076024c31d8b0485431d74945852d05421d2c3a091e50266479c89b8ed723ba1ac4283827901361c5a3a0cb4523be478476a90f31c121ab401393fc85430a843a049e9812a007c3a689e915331c541518011045927a63a6837301e208c41f087790ef627a45c3811d15312e1e3ae852d05421d2c5a291e5026643d476b86b1004e34fa5a2c80316890a8629689d9054224b66368c9b0fbe327a150c80305424792401c5030a0a3832150c13304d243d204ac01f05de0c6438a80950dca244412884932c0d05464888251002e124c90f4095803e0544177871506321de43bd875d170e1d2c3a3809506e204749e282a32cfe48d400b80110c9a505c3dd81ab0839025600f82ef06320dcc6c482a9012a479484f90f50ea23b5a04acf21205e3e84496809511fa1bb436c82a115fa274204ad02f1f4220e44018095214639c407b855700050256a068dc119e2009404a4b8782a20bbc18c87790ef645ac178874b170e0dc408e903107c12e1e6c48e0f170d0bc676c8afd05e209742ab90a29db347ac2ab8ed89c1f0a8417880f71e8e097478a42f19ce2097476c415185de1c5418c874b05e205441b88d8885e31d2c054877b0ef20e7438a83190eba24ec15493c506e60a8cb3f81c70f8a0a2c2228127002200744c9820f05e22c5e20e84af1c1e423c5258b169c1f10740b084af162e383c7cf493b873a3c8449d91e5213e200487a4f219c5e3c847a387511e2924ee1ce902f1f4224ec738904d1b7a03dc0138f6a9277200487c893b1d0920063a886d9100235d2496c92d1fd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497a580d6870fb1293e2ca8b72948f166c63c4a0f8c2230ca4fbc165269d264615e8e6692cb168c63c495d8b9a45f249dc5e112431d345de490fa8720fea1aacf9b230217a48c6434386860d545814695975a322a00ac6950eb2005246ec675129e492a175c5eb05d5233e1a8833f162122de2da85af18d922d611c90d0906b124c20e4385870a1fc2414c4812d851ce6265866b0e7110660de8418902723c490687b490071644213462f88ee0f82286c62f10521432400c7d524424be239cc4ed121d1b860ba841b07f50e161c284328db7059c97046a7837a312231ec8b5116e231437a863c8d2b127c4dd463d8c7a15da29ec40b02ce11f429e463d8c7a17ba138c66d04e116fe94e85bf0cba003c4c845bf90464a7215acced056a34922b3c6eb2071135e6019609151d112618f8226888f598c80e83c91fa110866d2900f04ea3f3a190c421064236a472b80f31e0510866d48e051cad0fd64e18a15136a27ccaa18a1a87ab177c9d8437b9cea39141d88ebc869f46649c6432d96f236641d88a5a864b561c09288c7119e02f440988352ad50c4e2d2927a84e319bc52a421381fa040c6b2419d820238aa051c0a31ae506161c29588814736b46ed405f9b1a361412e8d8280af16bc4e7401f80ae238c02b801f04e21b94a1e401f80ae007c0c2805f0eea084a02fc05704e21b94128805f1222061400f819d0ee21dcc66d86e12d5e2dd41898151003624840518509042240b2189ca21141e1f7c51240a3814645c2138c057063e09c216dc14b263109c602b832b003e156436680a0833b06144b289b0831f03fc63e418580ae007c37281850eea1dcc094943d065637942ac418580ae1b9400f8185063e089c128819d031e16fc401419d8dca0c7c128805f12c21f64328865b0cbe163c09181e2831f007c02b831f06ea0b84117870901324b94138418580ae054400f87090ab21b340c280a10dca1d6ca1e95de830b054439c855881ff2e1c2d3859518dd028e7a382f922710286372875927e901e69cf8c8c80e7185c48d405780ae01e43a5874d003e1dd405180ff0ab201cc00f80790eea03fc2ac8771069e1dcc5e080a081ff028c02b8079003e1b3445785e3033903562cc85af1909028e02b8079003e1dcc3a5874d0ee21dd407f83d5014615646c480a180f21d3402b89cb0e96274c4eb801f0ee61dc43ba80a127864bcc0c7937f137d02863ae82a90e6a506c05040a3803e01e43ba877301fe015c4ab874b0e9a1b3438180a31b122df46948b748147007c36680790eea1dc41ea877301fe015c3a6870913961a5416d907e80af015c03c874b0e9a007c3ba8185009e028c06a8558830b015c03c801f0ee61d343b887750256028c2ac81852cfe34fc00b8011282e1eec10bc1a50839061600f80790eea028c3b8834f00ae03c43b989570e8e1d343ae82a90e6a458c05082531a5635546788f21045251046ba93ed1d09028e02b8de5003d015e00f80790eea1dc41ea877312ae1d1c3a5874d0eba04a409782170ab2502c2f580a305521ccc39a91630f8a124c1458f27188a25742f181f908925194077801900b6015c6aa96af0c422004ac7820f03ae1ebc6ab8b17030a293a10bc6cd0e0607e4a32823281ab17ac05192f301dd02868b78f4523ca500c87a4079803e026406a89b1014201e41bc837b05c21d643ab84d5064a383c00a87c122d643045d040a181aa007c36086dd01420de43ac832313ed028600f87870e121b7436080d513620c4c6e8875b0b0a085c35380a10e510c4e5e0852712c9035606a80790132007c189837505c20fd2189c7090eb21d5c26a832306d6194432d8ca10626147a03cc0790131035604c801f0e121b0436e92e50f0e153c58085c90c6e0354170836b044e085c2799227249e1a9c3e081130e5224ec4fd87ad07d61094223885281ab007c3c3870925ca172436e86c101320cb43ad8217244e1a9c39480d50ab2237436d8a4681ab489c06a84f30d8210842918846884317244fd92b90ace135c942432d8d82374476981292c4a1562050cdd10e121b743c38b010eb618dc2c6924f014227ec19681fd0ab253247fa842093632f344d892cd202d37463ac875706720cc465085589b57178c3e089530fb135d63b482fd1e4134ae8b890f705fa3d1a026c759002a0132694cfeb20120bd47fd4ca3994632ac65d85931989254e3eb89528e731c24366873899431b344fb413f827e0e6203cc079003d325e64b8ca080f30d3c3668078978334a45e08d2a99e333c47544079869e01e41ea4d579daa43cc84e875123bd355631987a10f6534a66948e2e9a8f00447da4d3f8e9a12b2695cf2f01ee45ba694cea901fa3b5a046c017011933c61a790cb20e21d448b84cd380260e6264dd40527f649f402a81fa900336f46e888011c192f0608180f51e892c2e6948d47058233c207fcb0b178245bc07f8e0a978304040818de696173aa407f8d74830b06147dc49c580762712047c6ff011d0f561ea8b0b219527a64f481dc96170f545858dd09753390476a85e91db92e1e639859319092dd64f289ed0fbe27c25aec61d03652d2e364966894d300e48da4a479f523f520c7c3e1031e0cfc4e6434f869e432c9ea917091bb237481590ca93d307940e0821093b30fac20e49b1942e1f6c50d49ad8fbe276a0a8c32b02a1) (ReplayFast.packedGroup 6 0x1aa2011c9570045359630a861d036919c60908f910ade19c49fb4d1da31245c41688eb0859f0b3c9e3422d845a519468e4a75859a0b447374a4b94961014207841314e93536236846716813526ac88c73190a16746484d2392ae1e84339957f0e76472c3dd86dd218123364ab862109de07d4466469d9a921a741de8d228d3b40a41e48fd285d7353434e82ea9a9b3d5c7ac83a51ea135266b28f6290b71b2467d47c9ab7e216c50b427784d609dc6da47b98c761ee23c0cd491a9a3412224d11f20ba0ec47c443719ab2339c34983a5074e3cba183c30722620e948934307877e0ecc88f43058dca1122146c37107c20a341828afa851b39bc146837107c20c1484b82d1211e10dc23c428da1220a3484981231fa50a361468f13022e3f4a182c78121263f4c1b883e101e21d7408e8e6f1b76009c7a287790eea108c84a90972096142435687c8851b0dc4182828d1fa50c16182830720b90a36737811d1b760dc41f080f10ef21dd484a8afb0a12108c146904a9e8b1dd457d4307860e108c8254f4392ae278c8b14f2f9eca0abc71a473b8e121cea793c9a31a360ac415e89829a233c9c6818ed50bd23442793c2b1057a25da68dcd1b1d253c86283828c9d833b044d14eff9dfe3c848ca83b523a53c8677f83c1074e46ca760cec10752463477682af229d3b068ad8ec1055e449278ac9a51f153bfe7e48fa707523eca76bcd5b22b60b047604ceb8c6651ec424851503f50b3e76b82cf231a0b0476b42b799d60ec41de9401056e447a675cceb056e3e241d28f8690371984532881b2c293b7616082cf231a0ecc8ad4ed99dae4eb41d982c31d493b5e77682c31d6911c65c384709cfb42f41648e7c9dab445c74d4dcda1aa46044b7918884bf097c9bd907c8397255c34381cb297d22160ea847707c211443ba8b1c90c70dfc202962f0472068482483db1b9a09b443188849da752c4abd4e5b8ce6396a75ed419142936366c683e09d53199420186da9c3712840be83fe9b43104422d8828983b1f6c600cc011839308634b93a8980357d46004b6ba76e269a58cc95700fa020c91681de93034d7c5b58c0e838b300c0e28231184116fe22c85f3183d08c63f08c1e838b2c8c4ab820f04620714a0c93e30ce6079ca5394092a764a2c3d68b19038e10841b884788463255c60f863b041e306c1188bed02ea106c46983d3130205cc48181450e620a0c2df498192ae05d460d820f083618ec46983d302e6240c09081450e6216fe2398c0b19c24b1c6084231983e083c1e885bf06e20dbc5d782390462302c488877b1fda166c6c242318112386c92886ff046248cc6d093df04ea3f2a2dfc20f271e255c601820f183e038c5638283130219d4aaa812f2646013c2df4981981605b42428c1b182226042d3934f201a40dc0de835129fe18bc5fa428390ce306c2c885cd0b96171499b8c0b1822305c47384cb25fa23140318282931354ac1f0495792ae2622742c5031c2d262692689889ce3117400f4e59896e007a729d06d20fa0ed47b340d184160342725c0cd024939060a28b9e83cf083c0f394b49c5f071c1cb94909c4319cc1c788a29c371734aee4e1982ce4d02068cb8b01a116fe23985be8d230dfc43f8889118a1a44306857f0c8e434a707d0ff1c3209a48fc4d89847234b25f3d2db1fdd05ee343817a95f32be45f3874b11952be670789c915f2031c6c44e0f818625d43a58a3a9c1b314ca848adc9a7b1a7c1fe83fb086a496a5bcceff1c424c245bc418f9a7a063a6b2cd651eb1382e1d98fd282bb18d40ae4e01877a41f240cc23110312da6494829f012105760ae95348777052c0de88550776528a2fcc6710bf1202e0ba880b16d218425c4c6e511c650f40924a218c9e55e206dc4d31711033606d80cc943b2a740648a66931f263c50e8a21277228da6eec0c328c5265635b8ddc861b258c186498f932a263a65dc0931c01263e4c78cab0b5632ea704c675244928be4f68ab5145d15862b082a69c0b58d43db4dfd81d602aa6f3c25d1b7509963da826512b224c24ccce531331379631b92ae9ba318dcafd4b679116258c5b3842e9ae718ec6b987b69b5f199c3328a549b5b19ac97041e18fd607841cc4cd399a643626d4c70d1c35366611c8911219910862108d991b3e09ec7ee4da5849e093434f92f085cf4fc4b00803f05cd3666210826f04da36ba6c6c3972d591cd695f926d108206ca175cfd1074e3f4a073c73501ce4e7494582ea946b28d4a5045f989a617e45c485c90f4244f2420c019108136263a58aee9b0b1d2c60b4d83a57e18426bad6a3245222aa6b9d21112b206b26b2c3bf1ea1037e31d86ff26a2021c040802301be15149804d5786e234a269fc5cf025d34f6ae195ca82df08340b787ec83ff168c64341c9807655620b7c1710392495c0ff839b01b21a7c0b74d2b882601a46cb4b1b8bbe2c6a694c6ff2a7d33f62e192de99e316546444ca3867a58aa650c5a316a531be33596788ea309743a84953865e254a5e6c505279d1ce62c987389783325c651498f81e2263a5c4c63724c908de19d823687f3106c1fc49c18dee27020b7c5e502dd1f261348d3c836f1f240db4b8793362e22184c41b06112df61c592b6877334d41dc4b7586e2392a146c2690519097e9b78cfc846f08dc12f4b17a6e249cc8df45bb8b76)) (q (ReplayFast.packedGroup 6 0xdd2065c1c104161a1c2e58675253a1e9c7ac80cb0a8602ac4c984432a8d1e9e10585cb205604bc51381c104164a746b485cb205604bc01c955501ae4d9492987a7095a1142816d0651cea0abc83b502b8eea20f41b785dd0c16082c0e0929d115a2c7280bc3df17fd403e5468aa70019360e2098b3e9533360c3f542a985522a6211ac2a9046900c615480309e870aa490b473b85521cea1f0cf4307c108b6154822c88e30aa42384b1785522c5a4ccc99907c1402680483e08bf317e41f0481985522062173c2e707c13f8e97f83e081cf039c1f04d579aae0f827dcc2a927850f5615483d4968b2d141f044238552108a38fc2a90e3d39269a483e09c6f3f8c1f04ceb85524972256c2a909593346154907e973b0aa45ce42ed85da0f825bacb7507c1332e15495fc854b0aa4152451f8552147a03bc07707c10d6e154835a90770aa441d4cc99f720f82655c2a921dd153e154854e970f0aa45c344cf8552133a648d33f07c1319e154968297c70aa4b3f4a9185522a425bdd6ad07c116f62de83e096cf59041f04b59a7ce0f8257ac2a9280d2a8eb0083e08c170aa43054a37ab060f824efc2a926d126ae15492b49353573c1f045418a820f824bcd53307c12276a9683e0911f541c1f04879aa0a0f8243bd51507c1202e15492188f4f0aa49e94797855253ea39fd4cb07c11cf615493c48e6f0aa49a3473385524daa397d2a107c11cb615489de8d1b1cbc1f042e185c20f8216fc2df07c10b4e16983e085af0b5c1f0429b85360f8216ac2d507c10a5e14b83e086e70aa41b9437785520dda23ec72d07c10dae1b583e088ef0aa439e437585521cfa151c2a905450a6639b83e085131ccc1f0422b84560f82143c29907c108ee0be92ae817718cc7da88a2801b33446488c0108d20dd41f0801f08ee319c0068a3701762a8c11d882715ea36845d28ccb0ce623e400a951a84770dd41f08cd119223004234801f08ee003451b8c6701762a8c618849115ea082c3098ccb03824fa43f58cc916b2107448892932c6102ee1ba83e1001a28dc6688c91180211a400f847718ce1efc31d820f037e30c403380bb080611f41bf8af506d606f43468b59085e1814306888d111e21e4419886f07120f6cb1980bd025604942c88063011201f40418cab2a52143c665825d0f320f320dfc1750836202c1e940bb97c618ec0068a3719a20dd41f08c91180211a400f847718ce1efc618806715ea06f44408b5880cf3d4471b400d86ea0f846688c91180211a400f847718ce03c45b38af5001a2a8c31d8bb11b8605c41048979094230c41bf891106f24a4c69690c70c4258d41cc96430f66004c28d8b0c801b2d9c57a80f119a20dd41f08c91180211a400f847718ce1efc4d489ab08222dec5f1897908fe12ec44d889d113e21fc444887708de215c6758c3102ce0dfc907842b07b610bc30287a90f4e0a24143823b047219040df818d001a019c3cb87e3079a02ec3ea4ceb992233acb4f4b7b99222d9c57a8cd11802128c7f587d90ca223e46658b7b00d22d625b3c0f119a20dd41f08c91180211a400f847718ce1efc2488c3116ce2a8c6d08ba512f2332c5ecc0150ce623e25b3c1bd19221204078817508362d945f1897917b24cb44168b671061391e3e2882f106221bc4b183db06fa576422a447d86ea0f84648847d0906319c9aa8be29c87117c00f480b9206202a23cc46708650dd66008c9108ce007c1ba846b855210b423c4375855211ac38f873d1922390ca8e828b09260dd4915929321a93316154837488d7390c2498c011c8e3244668846b055254745f18c311c922bd466290ef0e8139269798e429c8f28dc6008c9119a211ac72182a92a3a2f8c2498c31070a4bcc57a438589060e12721cc9118ce11741548479003d15ce2408573089d0c361868830998b2e346624ceb99d6124c6334ceba776116c00f81d917c611fc2088da109762bd444e817d0dea334497c8dd519961c443e081fb11f21b8c3544b1b864e236a0aec63b083605d40d983d30bbe19cca0c815d19d65a543d180bf1e92565c3e18b1a9c6f3e840b74e2ba30e3e5c1e490769acf0ed48ab42fb85f604e25b5c0fb1c5525de7218e371ace25bc72342c796d625dc16282c71dc23bb42f48e4892ef0d5416889769f77185c30f91509dbb1a7493682ea860f0c1c82d906b075241725d4c7790f692dae8ba8ba905923eec8f085e923dd2a6654c8b6a9db33b7476c49578e2a1aa2068c95701a1079e4ab81e69c43255c710417b92ae05ea804c957227917e64ab85f89ff7255c99340df92ae037a0b7c95702dd0d3e4ab834e9feb255c9f744ef92ae13ba7f7c95725353fb64ab940e9fd7255c99947ed92ae1fb27f1c95721813f564ab92ac9fa7255caca4cb992ae32e2381c9570e0526ee4ab89ba9187255c4614fb992ae458a4a8c95712a11ca64ab87289f6f255c98840cf92ae033a7dac9572d8935a64ab8d689f53255ca5a4b6d92ae2db27d0c95729a93e7e4ab95cc9f23255cb254f8792ae58327c0c9572a991cae4ab872a9047255c4114f6b92ae4b4a7acc957297d24664ab89189eaf255ca334f5192ae4c725c2c957170922e64ab88b888e7255c239438f92ae0e3a1ebc95707ad1f0e4ab87c29e97255c9424f4992ae48b27a3c95724713d164ab92369cdf255c91d46a992ae) (q (ReplayFast.packedGroup 6 0x76c5b0806327ee0dbc1c480810a4e11cc9638c0f0b6224044958cb105c50e26073841514e218ec187840103aa2d840ba80cd0e0250fc69e436f98021ba406680e70dfa1b0460495c526be303a066c30f0802039c20a8a710c762ffc1078173081205d45b0891307a6240c0318c19028a076c2398c090e6203341b786e90df61b044c08c0086df039c20a8a71061e10048e840cd81ce1054538830f08024744073841514e2083c31d830f08022ffc2048b6101060f4c0aa8173071211bc12880cd02ea240c60481451226306403186e90e020dbcaaa812b1006303a237c0e717fe1054538820f061e102420081751226582c1fd438981ce1054538820f061e2ffc20483d30802244c0ba863b146634f2187c0e701522b145ff80d718022c7c237862f092610b41a88beb0e96545c5d5816d182a3ef4064830f10ca21841c487f510de07cc69789f488df035c600874d01ce02a45628bff082a29c406b8c0102a62fac0b68bf3163e11645d583450ae5054e31d8b6502ea106c66d861120561d0c7c8815325a110560738bff103a11bc110818301ce105480b8beb17fe02a45628459085a1d2c5d59345182911be0738c1f0306105480b8bff01522b1422c862f17e61e7c414882d067611bcabd86510cb61f041eb848318121d2c3fd8c150f2a13ec60785c72a8d13ee3df80e701522b145ff84590cde49243ea89f90e3654fa241c18301ce105480b80a9158a2ffc3178bf30f3e20bc42b957b0cb61944418889702ca18c44fc874b1fc6305447b8c0e882b039c0548ac517fe11642418bab09262fcc58f8415068a20a2241c0d70b7d102e07380a9158a2ffc243840a8153039c5ff8c1f015230543a582008153039c60f80e717fe02a4100c7dd180102a697980e717fe02a44fc82010696102e3a68baa8403039c5f9840b17d62ffc0718a71015227e422c8200881705f42ba840b015212842498dd50e9a1f0447196452981102e073840b00362faa205cca301c60f44205964d0e061074484440b81ce4bcc5f98bff01c629c41e88ca3015227e422c84a317560d2c100c53d031b579c60440d781ce032e9388bfe8153039c5ff881d01ce038c06b964f02fa405c105816314e2032c054874b181e306460a818d0b9a3024265850d00de2c7a0c6c0e7202e04ac093836f00c62eac20e8fbd09f5035e0738bff01c629c465180a9183218a40658c0f0382082c1008beb02ce035c5d58483202e036460a80bd08b24bcc20584bb1136227c462885725d6063460480630b9a0884463c83d025d102e19d840a8e7323dc39c88c70f964ef2651c0e717fe20769388c008817039c5d58bff163e0d1453883d1081610742538fbd219115162168493174e1fc45f440e781ce1514317902f207220743a5842d09262fec5d38be90192123c55a883112c6328c58a5039a5e6039a704cc070ae101ee312807b21012fb623981de81cf151481c8a6d18061f6c60080e717fa4c6c0fe941881cf151460187db180240e45368bed1c1206f40f480e713e640ac5f4957b02da122c328865b269e16442d7954717f1039e2a28e09207229b460182210fb630040f4883d041e039c9c78bf917ee33840a283d31da540e62a2904b20722e9a825ce0917da536c07688e70a8a300c11086690fb637dc600904b209b1d2c5fd504b8b46166c2ca89f317ee2fe49298d56a0731d34af7503191ea051c3da4e099c1220742a280e3041640bc3a580cb17f62fe4b4f86a12bd140be2a295ee9c1315146018c1d0a8a27cc3a68ba70a8a2c542a2881d01c629b43a58c0517f525ae00d8dd525ee1d2c4b54bed97de15162a287e10b7f1d3460045458fbe16fc5d78545103a29cc5f68bf502ca11648178573068a2c8a5f6c545103a1164317833f0fc2124c6008bed0e96102cb378c168b7f151440e87df175e07144fe834b018616fc5fa87e10f8a30043a592ab182d16fe31d85bf0a8a207422c841f037a24743f084011802278c3dd902b0df6219e3e1957a8b7f151440e84870b7e1a1e3ef8bae8b7f151440e8481085a1f7c5fa45458d0e15143f08c010e9a4bcc3ef80e310ce2fb45d78c1b14e608842418167081616fc4fe820b0e96032c41e8c1718220a0c2ca94d7025d16fe3f08c010fbe0d2c2df85af0b46382460846878a8a1f84600874d25e61f7c22c84a1104e27f46ea8baf18362fd43a5834b08fe485460b92230b464bdc20085f28a8b038c31995f7263632e4af881fd8f4222ba0e5d3a32d3e18cc33985df03821a1c06881cb1eb207f42a2841d1d2e492a4a9c6730bbe2c1c4a945458ce6177ca57854512a538269298e09182d1d260af8748a05f2c8c20a8a72a05705d431d841b0e9a1eec3a18611095e054c39a9150903b2b0c40e8ac69d5f1ab436c82690ddd35a666c8e3101e63aba20bc6cd082d26f64de8a8a9a2345ec86a830122352dd638a82a2944f082c0ef47ed8c761fb23d3cd03231a0af475a45479a220d521b2cb751c9102a606881c1281219cc065820b0d0e1d2c0ef81cb0c3205f40fe83650152264c21d822101a2082c33981c103be072c0fe868728120d942e68a26815317347ac80a90a8e1e9c1108a27907a4f6c09247a78ce618bc3d3881913421e0c24a436581a2082c33981c103be072c0fe817d0c3e186434394090196049c9ed841d0dfe517c1b247a7aafe) (ReplayFast.packedGroup 6 0x18fc32287bd0c0a18343d486812af61f642c884f10eb20ce465492ab0afe528496692a517aa09840dd92cb201d035e06b80cd0c5e0154634818114fe100c0b6937d18c60f440f481570c6618bcabd931b0f8610744f14181819a18bc1e881e900aa116406b8c690fba003431d957b166219443e0839b07ae2db43dd868f01ce282c1ae83850e9a2eea073c62f041e20f476981a10841035e02a849116b607a4066862f01ae01541bf83d117ca12944888da881af0154201816d08b21d34006835f0ae503360c2822101ce033402a8403090a11640e3940908d61f7c0c080d7119e17ca06bc22115221f6421a80cd0fc21f7c235818501ce121402a8591044e07bc0dd88cf017a035a113c20f0b36169c1138cab19521d0465f42278c760f4402a874b16da2f6c5a988c91222080610e82391f9507be06687e10fbe11ac02a840308b22f545e7874b268a32920ddc20f0112049a0c2c45900aa100c0668221090a0f440dd81850fbe1f842f38c4917325844323881f10ae1e54462889f08660cfc21689390e961fec5ed94a1179d06ee11080cd00aa100c22c87df0fc210b4807874b14d64d1454f41858442033402a840308b21f7c0c0818515221f64216843509e219cc9a288f919522e143d08792830b08841e881c70ce618ccaf88747071d06060668bad0fc21f7c02a840308b21d345f093451161039e0f480cd00aa039c2428479113603b4ac487e1044210b43ef8af8820f10b453740e7819a0d5c3ef92cd0e9a5582066c0e7019a0884242805508b21f74006842d0e96041c076889b26ea10ca083d5891bba28ba073c18501ce0884216874b0e8e06040668221038e121402a81d903aa06c40dd81ef00aa11645338107153906ee02a845917ba041c66041b18c660e3c4514181819a08840c28a910fb210dc3a5842d01ce071c02a8403090a0f440f481810c6606ec0d8833f17ba299c0f7c7990a6506ee31981df14ca49f49b280ef188a172c6eb9417024d06c60c282210e8e2a443ec8437086a1d2c21680e700aa100c1e881e903b6015420e81b1045a339a0d8c055044e40c415b828c83031d1c3a595f103764a740ef84710c9a06044ef841d15f506060078013030206c20ddc1db071e49f49b2936d01de06ec0b08dd700721dec09241bb8bca06c631095e709fd06160ab80cc81cf039c06641578fba0032073c221038e502402a840307a2053c5aa8351252a015411081c728122d5410e8a910c760f443a687d90e9624445ee8435086e1d1c11c8b6d1192411c822822701cd053e5488221038e11ac3ee800d0fb21d2c4888435086e055c391871b0c762db4464820f13424efc57d87790ef6061494e88e524ee053c4c89044830b083c0c241578c762db446487471522083c0878779044e1dec3dd93bf02ae06160ed81950342049c016861b00b61984a4d854308e5055e464820f28124a7447288f1029e415c85a8e792162155493b414f80aa08741d88b51169a0d4c5a4410f841e2684349899b0ee606ac0974107867e2e32066c0cd090a08845488499020e00341ac810f08ee1c7c26a917a821f041c0068359090a015423c8b630cea08840668499021e28e40e3848500aa053c552820f10e62d6c448821d1fad053e02a8b99199a3ed4319815711465a04656410f820e00341ac80cd090a015423c889b06261d6466341078e9a033206bc18508f103360668a910fb103360668221038e10dc06b8107199a19cc319881907aa2c72083c0d7044210dc0668be5067e116402a838514722f941e8805516b633146a2821d047217ec8238e7f251622b448588c9057a0d5206bcbe5067e116402a84030e96035a073c99120ad035eb378cc6819b2f9419f845900aa0e1451c848503aa083c5c68479154a331c44f88571732333431988a301831e8c3d08b84815b083c20e405581ce0c3c2008055082a474453840a991a607540d9408f8c76585467d947307f2127c7dd405581ce2ffc60f820101ce10545388055183250643d083d680ab1ba407380cd13f22ffc054830f08021054538863b158a179c02a814501ae300437f8b1f081230241ae817507a6102c0368627036607440ec962527ee4f440478b93182a02b40608c0f0b56132c0578511101a043a060c72b044102b6073841514e218bc0a9408f8c4e039c06689f901520c3c200841514e22b144b489670c1e05ac0b4814f102e03043f181bb03de20b441788312c521bd4419880f0f2a143c08388ab0b3e02b460785bd182902062a789a080ab039c5ff830f0812039c066830f08021054538863b02ea020437f825903aa05645b081b1011e534402a83fb143e188212cc0e7019a27e40408b1f0dfe302403686f70816105453881750bce1ba418784010c7606ccb1293f704b21e0c3bf96290ada1e546d18c0e84b30c3c20080e7082a29c431d81b317fe03344fc8b1f06ba34147b38f932d2a09647bd833504a10206073841514e205d42f386e9019a0c3c200863b1802020437381b303b2018c9fb836f071230249af8c0f2b8a039c06689f917fe30041b1841514e218ec380877f1a0a337a1c4c30f0802039c20a8a7102ea18ec0d980cd13f22ffc60083630a361be41c48d050be10e26073841514e205d4066830f080256741bc408181ce03344fc8bff18020d8c2f3830f08021054538863b03aa)))) (q (q (ReplayFast.packedGroup 6 0x47dc85383b3234103860708c92864f42cc3b49076864b0ecc1e48fa486373e5c1e4918681bb070406e40e180aa314c5458c2f0c26322a06ecb9b0412038406e8bec86270c4c50b85b100190c4e2d785ad143107fe11681ff14310c3e3ef8aea856f06a4108428f8cf259c2146c5df0c661d242774259955e027c59e422d845a32142d28a16845b16e42d08a12844f0874113810f0b2e05a2113d4d30b4231e210ec00d29a631fa0d3c74d0eb2069c14c86c90d823dfc5e041a78e9a1d6402a8015085a3fac0d3821d044e31544ce8c94844f01541138c2f2486314a113c5a11912313c2488c2c843b2b7456c85a115bd069e3ac874d1fd608744dd8339002a16441718055013e089c1168169159a169420180d7034e04a4044841c845b16843ef8aee844f3d3400641a78e9a1d645a58015085a3fac3a989bb0142178c19c899f034e08766a48219813e1f4a0d3cb4b2396164402482e32d7618dc7028099034e1bc40c089b1020a04045b541a78c6e19d44d9859100aa4fdc28d856b0c421974a0a81df19ce069c3b681fda876027c57141ef9606272c04f812f04162aa20c2d0d50ec643420c0c2e3025105a6576809f1909043e574809f18f9039e1c58d0d19fe0ec468a40d7938e027c50b40cd9b2236e2062c6c30f1e1b745be86a8817744b48e782bd1d99027e0b4874b02d2039c05d80c501ae015404f87fb095e100408780e70176031406b81bd0902015422c8da1123a29ac0648a9e813f039c05d80c5013e035c0de8055019a36845358a9f079e2a52066c16901ce033405d80c501ae01540c28181263618cc1b3814f0e05072677a8f1307623ce20ddd365111d06160b480e701ae02ec0628055021f043c0c0c181068a29ac5d28be0830329645d28b5682d3039c04f87e10176035c02a900f09e236841a2809881cf033406b841f02a602a431d8cdb0c221b0cb0a96ab28e5033604f80cd08a607a406b841f01761294062809f037a12040668221176e1c0c3a58289187e0f3c49b8c371aae281205dc0bb019a039a05dcb6502d2027c02a841101ae120442a81450fc22e94062874d0176333a0b5cedd00a905a604f874d154d03163ef809f818a035c02a8169001a027c6d08ba50fba0d3494a8bd917c9027e0b4800d013e3db20b4c0d7013e06f4240805508b205a46d0874d14ae103c48e874b143905a606b809f00aa05a40c08ba502d506063a6938682d71d345eb8a6682d3031498d86330e06043c1b3814f87c62db2087d31b03f9031604f80d7083e03340f4805514f22e9462081bb1365027e066809f03d2035c20f80c5094a039e3a689b2818b033404f80c50c76035c20f8f230e1a2db2062c09f01ae107c0f4810f018a083c073814f03422c64328957a818b033404f810f1652100406b81bd09021164501932b06ba2ed448e80c5187a1d3c4d9414f813e035c0de8481083e033433d820f01ce0884623883d118e39243df938f187230d42e2866f187a13b429b8324821f043c073c0e70019043e8e886c3013e035c20f81e90dee219a073c09f019a3c7a04fc0d7083e05d420d80a9013e184495f83d303b2083c8e886c3257e1e3c31d87350a46589a04fc41b2c52106c05480e7021e05d41fd832700a60c6c199814f0c76027c0ea8473295e2c8431c91d0813f039c087841b02ea035c05489590f2a0fec18d8249064e0bcc0de848100aa11641e9837119ce083c11f92d91ffe1c6c92987bf19921e8413882290faa4f4448f80ed1112527c227821908621304383809f02d605a4147414f80aa179432a8659015611cc0e48371071a0e82087c0a9083605d431d810f07f6014ca1c87ba821f039c06b841f0c760e2c1f8841b029e05541e9820f021d053e9369628821f02a420d863b1082146c3dd40e7883605d431d80d7083e0fe41fe838b16ca088a054c41b02ea18ec05440d781ce124c06b410babf20fea06bc0d70c76039c06681e900aa18bc0e3810b188e26cc3a6828b0e962ed457a8435165230f40648b6d043a2324087837301d63c3a087c409019a50240a78c4082171f7c07387c5019a042c50289b30fb21d2c23d8937187d042e07387c50c5e035c31d80cd00aa083c4d987d90e961d1c21a843716562db4085840f043a232408784cf1fbd039e0668181184e039c06b81531e5906063ef80e798d2055c0668c2502a6035e02a845901ae039c53f8165082231a43ee800d0e9a542c5dd8b31068a12ec44d80ed2b5e1d2c62f40e78fbe035c0f4805508b22a0479684110e9a24ec5de8b3302ca0d1425d889b01da56bc3a58c6081af039c066849301ae26ca073c1810926039a0c0c0cd0fbe1f840c084931862033402a8a7b2aca1d343a58b99176e30fcaeb881e8303124c62140e7819a015453c8c4102ca58b462340d78ce657ca066c0e7030a060406b80cd0c5e0f440f480550fbe2a04316957b0ca2196c0dd8c650cca2e640a596111042215c3ca86f511d61fec2f68df7099253142c8856a837755ec3e083d70c661252073c1850302116406b80cd0c5e0f440f480550fbe18ecabd8b330ca21f041cd83d716da474434780e7141a0d741c28920830b060406b80cd0c5e3cb20c0c0d7019a18bc02a840302da12141e881e908b20dfc0de8843092215cc416882f106203b43f0888b10ae21bc44b88e7085610bc90783db05ea) (ReplayFast.packedGroup 6 0x19ca58828924a60284024871b033a1eb4200879500aa1d2c3ec957b115e0fa41e987a10816567c52a8b3b1a6e320a205ca7d14c62a1454381bd149d06763ca8459159e2b8456b86690f7e1f543a588af124a2b643d087f90b2a4cdc56d40fda9621e5438d8055013e03f43ef8aeb0e9655ec4578aef07a61e842ca8a452c1e2bca07ec09f0f2a015422c8ad115ee043c3df866f0faa55ec457892507a61e8446b8a430a4a2bc207bc0fd01ee35ba07dc0fb1ad104167188105033909de20589be846f08dc13b8a6086bb0d747ed435f894a25c41af443380ce0a247e943639ca60d8c7c683b31f390d8e1d88d5e86bf0d8c1af44318382593431085390dc61f0a1f3c0551516324c1f38c8a8843111ca368f62881f1a4444d440b813e27321f8c68528190e3630a899b0f650df66c1900e866b18ec1ec43278b5231ca183c21105d5085e0e08a2682ef40a47059012811f056423996951f6d019e0338b4b01420124171862f23961a3418383270132472c04781770f6a3ccc10b8f790dca238c0e8943d2bbe2aec4d84177812a178ca19408f811e472c537871b128a102c0bb872904320df41a4833486fb32546468c55085e403a047c08f2c510cd620580550fae1b7499d87871ef2237431b84f303a60fc4673432780ce0c9a183c067169618bc0508a6f05b201241718307064f0d9c3198d22860f472c18383271e66085c3c68420864f01543db83a10c2a0e6c1fe869f0f822372183c05503a61fac10b830712fa1ed4b1482f51496514c55b4217a396266c2078f3280cf18bc171804901420cd4033832706fa0e344cd82171e661e3420784218fb20704252421785c60124050833500ce0c9c1be838d0f5e266c6aa8e37042e0264a7b88da842f1ebc10b84fd25d1085e10b85f7258e3d6210bc8230cea085c0ef437d871a1ebc4cd841b01320fb433a88db1246208c1be840f16d23cca207c69f0f1a23721bec99b12460754a0280392d3e3e040458f3326ca04ac4a5942c864f019c0508a6f066a0124171871b0f663dfc97d863b0c5e0df404c832703aa49f4a028420864f1ecc31d92fb00aa0c9c006900f175a052c2078c9518aa10be3df8358881f0d1410c8f2d094211fc7c9437d80ce0d4e5bb87b2867f19945478c770b66069a033c0a105c61b043d6872928aa1ec48e5868d06a6019c21d84350dba1e4c3544067936629bc252833f0412019c207809886a70f8c42986dd1c6d0cfe25095f0864f0c9c71587671f32462c1e49078864f1db43b48431064d0cd604c80a105b20b8c38d805508b218bc537833f06fa0d4c19a800d1926314c56e8e0d02d21efc0de88811366106c545816506b200849718c8b18e602cc2e4829f1ed603ac0e995d086a729bc1a9841d136608245cd863b00ce129c207cddf13610df65378345043207041a9841d13662e6c31d817100ce08e42538ea312361754696819b1bca1f0a1a9cdd502fa006c41384a10e161d6c98796451a410cfe19f821901320cfc0508a6f0c5e0b8c38d805508b20cd40068c9318a62b749dd8e0d0f7e06f444089b308362a2c1a983eb06b2322c2ef86332a810d6602a84590f3219b4400435385c61f643aa86510f821f0c71b933b0d961b2447c8f7f131a45da19aca6f0b22100419a83490fb62b8462b848d06a6106c4d984a51b310d4e570848d037a164402a8a8f0d1221546248667028a2eb405985630d490cd662a833515c50cfe19f841d0b0a006a19fc58517350cd664a86690f7e015422c81bd0d122204546841b1365069e6fb886b1c3102860508353034e0a642af87530eae1f0c2f184c4834f02840ea83530532494c0d382e313760ce4095833513610c6e4298e368337159490e40a186a60a64929842d137600547f581a700920b8c05087530eb20ce43eb85e30336103c19f879306fa154409f801906361ec431086bd0a36136452d8d6913610c6e024835324a60a643a985e313761f5c00a833f0f260ff421293d1085a19d40ef81a705c63fac050819b081e152c17982d900aa1ecc49a8617056e03c4217835908621da418d4431a4020f247e0433f8092069c1a9829924a6005421682e31fd626ec050819b081e1eb419f442f9cea419483b83270f3910569bc8002881f015465996350779066e3a985e30fae19d44d9855f0cc207441fe81c32566066c20583390eae015404c877d080a3ca429383211361102e498809883371d5c3d687af0336102646d809887fb10fc9c043fb8f1e589a0cdc7592d1618840cd9100877b0ef47b990b70782424a1dec3bd1f8a0efc7d743bd877a0f248e643f985121eec3da863319f50f560d2811f04210f3e01c9405034252021b7cf4708ad0d767ae83b120310d4e3a6835306de0d740d38049071a015419281d506ad0e363d78ea286a70dbc1ae81a7009201541a98c9c87130fa420e4385a28650ac8a6436f8e12472c97286c90eb23dfc2e7436386c642b41da908286c70f241d891a686bf3e8c7b783b31f7d0d760d3804905c60d749928ea30ea61d6431b86c11696173c1f2833e86bb18bc992839a86b30d641e48f831c8a1d447e04325864a42dc84383b51ee50d6677392010ea24422192c325235e0ec47e243579fb640641d9903e86ab403c55387db151d0d4e02a81d519650d361448702867f24d404c4335a01a397c07a8f048667)) (q (ReplayFast.packedGroup 6 0x229442688bd10961ff436c804b0d62141c4b786ef29ea01d2151d0d5231237340578f20836f34147ca8f7b1f3206dc09c82f305450a2630a8b5c84df4ce43c2421399b2084a135c2b11cfa3b5474c8e9f05f635b212bc6dd12ad04be0ea812e8007000c483424d91be0e840ea8257049a095c46f83a103aa3f8212bc8df074207541df83a5203909361d48fd0849703b44738831112e176c3019286836748444ac81b284834c5496296b2844b1f6c57042238b9e24aa102d1491d3a156c8a0406780ce45e20f7c17d027d019e75590730ea24332000c06700020d3207ec3530f6900060008067086a0e2c07e851907c615443c7813f003210743a5863b12a903f60338001089e0fe2024c3ef1b49000603387710092019c00081ef01fa0a2492987731fa64b240ea8e4d1fb63f7419a8fd883df0b8c000804901fa07547e740a19262236c0d0841c80bb09dc0758aba80b306840cf812e8003000421940539fee0ecc801400180021b9400080fd1336028402e82508003016403380fd24a64b2402986b30dd21d7416c82e300aa000411186ed0de61b643dd91d129de08145258dcf0a0e43a2000c6b311f623f495e8839044a50346e081ef1d0e3a6c00086d9048108164cd806724a61d7417186ed0de61b5c2808cc90f1a1e84aa881d5098a08142e2895b0255088e03380fd00b2014c37482890c5e088c381841b00ce076c3d792532592266c02483eb0c42092c3a5820484971acc3ae87a119921b5c95784fd0dda278447e8839044a35dc6e0420593363ccc9b2878d040a1312111c0a104460e342524223869a019a0f7c225281a3ab202cc06701fa494c964899b00a61ba405082d900920b8c137825d00b2433c49888db217a39fc3d781a10072026c20e8923079e022c49a80f127950166205937300ba07ba029c0fd00ce028402482e304ae113c02c80531336102c02e81ef17e2380c1358dea83df00e4a1e869f282e0f82029c05503de088c1d991931aa245641f6826d00a637e2111cd6123160f7413683ed1c4e014e01c8053282d016602c843283df0e941df91b080b3113c07e806724a60b8c02a92c900b2088c1d2877303dd088e8b291c51d9a10543b991c883df46ac75f91a9082a456202ec05d0446060600c800f0bea18ec0b0405984ae113c07e80670512028402c824d07d21c0a02cc06701420164664824b12210166029805900ce494c96480a10d3e093c1f4877300ce494c05082d905c6060417a8b9703de075455d42f58a5a4614758917f130e37aa12bc0670ee210fc07e806724a60b64171805504ae4564758911907660e948c59165259245fc35f855525da0b8c0339253259245fc75882d92232026c6a5804911b6068420e87af12465014280871684af10fc07e806724a60b6402482e300aa095c69890e31d16430c1d983a5005e040c04d910b21d64b2488186bf0aaa105405a88db100a068493a841d099a1ebc49185012809095e21f80fd00ce0a24929875d05b2015412b8453020610541c282f506d221b4434926724d20fc21c2d12307660e1220ac1030aaa10541124003a4fe000a229c25705b23a7c17a8452887f10fc227c77100cd10fe03382e3087e1dcc8c2443f80ce0b642278257087e114e0508252889f019c3b99104887f0bd43b99146871b019c3a3806703b6074c144838d24a611f466487c30e963554262949b270a08145cd801102c10f4e7c183b121c10cd6281844e84c741d483c8e6b27da3c3a07ec0a10866266c07e806707a63ccc171804905b20a24381878d1baa1dc419a840b0f5e1dcc02a841d02e22e6c1048621035e4ac428a8501087e24d41318fcf08a609747cc83b122b1114e86383b11ef5098e131825704de087c88192bb1d15098e131905120aa399c227c6b12575098e1318fdc887f019c21983d31e661e3407e92f31baa0b8c02482d901420a243818771066a10745cd899b0f5e05c431092b1041206bc28a92570fda102c3a5877324a624f41298055087e111c5969421164a0dfc9ae9120888f0d2c4d6443fa32e2cf219ac05519ce0cd49158a4b12622984224843b85ea094a20cca55142a16bc2cc8cc088171ebc1f643d381fa10cc03387a11992102c0b883d28817019c21980fd0f4233242058633083a0f82205c17d07a71b8c0fd40fd80ce1dcc21980670512494c050804905c618bc07e83d3013e102c3ef8aeb013e0154381874b094a2bbc2ca8cb30f5a0fa449a8ab08817027c033879524a6028438d805508b22afc5688af7021e11fc3df866f0faa249c450840b041e054c4e393291599102e033809f15ee494c087866f0f2a1c6c22c8ad10f7e1f5449388a101422afc23f80551486104425d834504b10f4e3ca871b00aa11641e98add021e314c6498bc7092219bc3df8c2f0faa054c205891e87a70f4c640866715c2315c5e58703094a054c547874b19e21a221e9c7950e3610640a983d3159e2ee453e8c4d02ca18b43a58703189e11ec06494250bb51066252870287a719a422c87bf0faa24943fc891f01da0f4c20c8a63265e03243a58a86883306f4712847b0e050f4e56b8a410c5a176c3a58ad8833b015422c841881fb0124050806724a60a24219862f01fa1e5438d805508b20bac0ce8add021e314c6498bc70cde1efc24887d5185e247c1e9840b81da536c545419d85c6) (q (ReplayFast.packedGroup 6 0x3b12057c2bd05a244a2015c2b90682268c57d802b015e0af485f88b30d2e0c740218f24815f3a0c45988910d2e003c256402b85720d0401584bd0d5a2bec10a86d9009604e4005824307a202bc74a82bb0e0a0c041428ec51d8e015439683811d6d02be15c834104d2141c057875f1d5d0d064d18afb06820af4168912b08a244a21a0c9a315f63b2474a845105760d02005c84d117a2114454850700161c8475742b993462bec8978ecf057246f4b3a80a3096a23d48e9438187020e0c92244b5857246f422891c700aa1e5445688b311223ecc77f8697001e1abc0c588a707a24af412190ed095b0c7c12840af8a0e23f447f88a90ffa002c05786b8894f323c62b86a715c1123e5798da118c9121e3d287c309aa3de2242cf790f491186236846089070bbc1ca950c887f10fc68383c31a4d10fe1d683ab1a010b1623482c485970b2c63b846318950b2e234845b18b10b1622d8a80857f0afc58582c505963492156c2ad087d120619787d8855b1c5438482ac88fb13541bc447988c6116c6194471842611a455e445d937226d222bc7950f323af209bc13719e633dc2a98cf488a3301c16f42e7aac6286cb4e8c9485c34a2c170919105c2114428085e30bca1934238805512b20004122800712f20e7c22b846f05ce1172238c64d0cb211440f242e18c2a186c29781470c9a196422881e500aa185430d852f0d8e14042f185df0bca25e40008245073e1e9400382e101e2115c22e86b708de026cb49446f99ca33e41da8cee88bb342c6b183b51aa5115e6ae8d09076a353a170c6150c3614bc29586c70eee0b842f18b850ba5114630d8615007e58f42f285df007e0584b1281a112b21ee2173c09b13290b8617086550c9a242c2b842e18caa19342b8800104aa0b8432c82e6857f0afc58543f383aa114215fcced057e33a2126ce651c9a0ecc72a4177849a05da1ecd52f188d0f3e6ee8abf018e2bb2109c21312ea27221a0d1bd057a3b12166c507001600ac3ff410d8c160434704408b80a2022a159c03f03b905ee0bd89ea850719d41ec41c5a76629d476782cb212d06363cb81dc831722444598013260505ee0bd82bb056642aa0bdd061059a44fa086cd470959038e086904d021a038c536817b03162fdc0358bff0b6a0634479881111ce231460186690e9a115c06392fd11764bac96184c906821d120c5c18d11ce23140868bff0e9a115c0bd874b17f6168c06395b3021a07145618bff00aa1d3422b817b0e962fec06385a3095e10040c688eb10ae239c46281c101c629b4316818b028a4fc49c48bf8838b04340718a6d0e9a115c0bd818d11ce03b4a6d854517dd06360868bff180619a40718a6d02f637dc2d1904c81c71d3422b817b021a038c56180c3089e2c545f487f1091e4e920bdc74d021a0714561818d00aa05ec1a580e317fe007c5fe847117f10716086904d021a300c14181c517f10a0e0868bff00aa007c0c685cb0cea38bc5f784650e9a26a20e2c10d17fe300c02a801f0fa2063429b8595038a2ff40f38a6d08de1d3422b41c5821a2ffc0c6874d038906364f9810d821a307c02a8453021a06342498282831b043402a818d01c62b147218bf3079e1d2c60a43cf821a2fac2428b1f00aa071c2168457156a3ef41a28e46831b043423c874b182a2fac538805508ba2b141418485038e1d0c3a3847d2bb606344178831181e215c44b86750b9656e40f28535028a15fc3018cdc831b04343a58c1508ba11f45f58ac5090a29c40c683cf0c6e30220c6c66f021a11e43a58c1508ba2fac562848514e2059caf8879507e60f3c0c643f3821a1d2c60a8a7100aa11f4105817b18320fcc0ee447d821a2b1414180c9085a115a23cc10d08f2115c216828380aa0a0a23cc45d0e96107408682f301d62b141088c1501923c0a22ec10d00aa4bcc141ce4317e5043608680e305061f7c4fe8a730e9a1d2c22b8c17180a2c8a141c055021a05ec141810d00aa0d2c54b42038416080a141c055003e39643ef810d04161d2c9798bf5182e11742ca883d050640320e2c1c500aa007c238c66b08ae01545368c030e962fec29b859508de2b0c10592f317de119441e86a117ee1734694895d1292491c551446f82ca032434492e70f8a2fba0e2c46f038a083c22b8055003e300c3e68d75089e1d2c5fb8be912222fec58a85cd04722bfa237c1c501c604320e2cc1d0389115e5d58687174d0d2e0e08e5082bb056c0ae410d8fbe2b1c6c2805508ae304433a874d175e04344fe8e2f0b962fd473889a8821b121c06485a3069615a433f87c7021a306c605806324dd115e0f8874d175d07c629b8595090e032412581f12b56183caf24453896a007a227c49302a510fe9f282ac8867164c3f9441588e20002205c6291c3105ee105817a87f32e1c0004235846a0912041c9ab000101f6107808300fa0f667a481e2841b1e3c354416f9f423d441ec8171041a482c7fd83e303ba10d40b743f18342326a1f0c779195d0f761e884c6879f4cd4aed438d8ca235aa1c2c01100262f9a1b4c25d1ba5084e078821311950d4e04980eb157a03ec6c0421392ea5182099d18f251a28da082c2691e1503ee9c893b481ef03ec099821301ee361a07dc0fb02090bee96b81e485eb3b1c6ff91c3130e4702171c11306f1084e1098cd902650b66a3d960280eb) (ReplayFast.packedGroup 6 0x24a4b1f40038d6e156c001872685d3027c17443d38cea56642b843a59a061e9c1318b90872f2a2c04f8a4286df1b1496e435baa1e34fa195d3c91dbe0ac474c40cd819a36446fd83c91b290ca6837857b1f1d0c662b689fb09e64e0a0c5c6b71799043677f810d0592062c6ce410d821a22fa167d2b12c990b0e33a8570834700fcb1192fb0f66068c0b042c181c63002157c2af1f4a0f0c84342af875a0eac7b9429da10e1d448d5426792560c6459b426187a6414a06fc5a30b7222dc63c80df18fd06de0ad8e5a8207040ca7289331ab60b241d394ac82070b041618ecf074a3b5a018c03102060fd402a81b7044226840ea843d06c506de0ea803102060fd40db8267134106de02a82cf1db2356c1da94ad05923dda0c5c18b07820e9c8ae418b9f3a0ea47c6413993463b044c182b11a32346a086c10d1d860e9c768410d87820ed475b4031980e0fd4464810300aa08840e381d503b218040c5843d088600c42378661101610f4464829d021a4acc39b8759188a152c36382f3180e01548c8897702720ed475f413992ee350c1da8ebb1d0204e46b8410d85e6301c7768ee3232235fc0a38eeb02720cac747403184420fd408181d51192076460386010316110c0e38261059200c4179810d2306156c8c88def036e435c4b78147231506de60382c92306051c194918b00863cda086c3f50442071c0ea81d90206232460386010316110c13082c900620cac0a3822107ea040c0ea88c903b2301c300818b038e110c13082c9006210f421b8055232206da018c8c9180e180408680310f02202a0dbc2f3053a0abc1da81b71b250abe8aa90c71bc604e48ac426184420fd408181d5119207646038601031610f402a8eff04860d6c1078834848746347cd83b522b5062e1108c071192086c02a82610f4e0abc88b818b1e2a0dbc6a083c1086a459c8c883511bda34440a382a28317301c88b88c9044209843d3854700aa0af44038f85114e0ed41e092bd221e268c8c883511bb239f40a3818b22320f4412142af919209843d38c070a8e01547598e911c763ab45ce83b507823a944d1843523220d447558d6f1cfe0c044b781471d61098660388c900aa098c15789a50562350c7708eed086a00d41e08edf13460bdc8c88d7d06a23a341308075028e3ba21a8c3e503150abe4648263180e01547508d031c720ed41e08e93134610d48c8814703160f94135426380aa0abc16483968207242c23b854b07ea015411081c703aa0764228846b04be001c41d8ceb0d561b2ca70849d0882066c4a792c7020638ac1558e6b20f2416483a82630136140ca098bcd01e236dc979941c85570f244a0410383aa0154081811185820aac1e48e38820707549e883f5205a040c71a8e731cee17a428184cd0ed64c4c64688ff06a21bca081c2af02063d9483390630bd21dac9f68503142a3c3465381110a59127612f83631ab20ecc1da8f2e88d7088422bc4370515114623b80dd0d9233aa041c3f9010510e6091837287eb08842168cc486df453c834836f115a3e2a1cbd14f06de3e2c0ea8ab886df301c8a283c1076a44bc89291911bc2051c0c5914b07a20f9435790c5114e1b6413492bd285d0cde19883368683052c22e4337802a19443c6868f20bd0c7e7d58b828233046427442e596f2026215ad21105dd092648c83fe81bb1954b0a899b2b7900163d681d5000a03740d0815502b202a49088e4b0e9a02644d880a1066e2aea06ec00503a6076c06e8a4912b2092482f80010d920ad46754249865e49840e9800501ba092401c841d07fe05e47da81608493256420e838904920f94195905f00021b241b7822081bb11ac002800101ba4844195905e81bb00143d6921111b61d3404c401586721f62002c46b0e9a07543d687af0c5e0dac95f80dd083a127410c8fb5063e127c00a875914d20ffc3678341272a592400240dd8e9a02640ed80dd034202a431792bf05be07543a687ad00aa0c7c9ec821913660dfc62b8c530fb6315215ac2e5000222141104007800e0ad415582af19d10dce1b9874d19610e0e0b38882860b054418282ee87030dac7254285850a36f46e483af1b710a161428dfb078a37ca142c3ab0766384213ac2750509034e50d89ff01a611742038383138612441fa8a070ce6071c1c0438387064bcc5034383838227fc069845d1436184c50a86730703107431985df136223e4917899f04fb278c35440d3943627fc1c08a0701a6082424889c281a727fc1c08a0706fe286c23187bf04fa26c44e68405003e0e0c43a8439028a0e5c4e18bb101a6279448883991cd10e5e0f48ed2870721fc44483831386122c0ce43839b862ec423d934b13c90e064ff83811362224c3e289ff085a1d2c3ec89e5157a03ac4e6922b21490e0650b820913860e5c50889b1085a1d2c4f28a13157a092c55a436982b60772141c28302b20772069d2a30026285c069964514361d2c6c5434186461b3c36484c30fb10c7602a8c8b25f22a2a168c05508b210440a583ca80af2d2402b8b428577038c15cc46708c109d613a90fd04b6385a13ac27506d10a16854904f04d236fa13ec457143500160c7800484cf10f41104005812603ec0024215883603f205dc14b030d02be133827d1b69028e82b90b904d2371a015cafb0176268c15c802b014659d40578e950576))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc07992fb1efe1ecc16b8619136e1e24b23898f04460e7c4208099021a0cb2111c055064a0b7c7ff91871ace3e5a0f7c047051601cc66d8dc30e1a26cc10c8c5319262b74135899709164692079c2850f5e02cc118804705161f643e0865f0cae19440f792c90d9e26ec3e18b850f4a29bc37195c702c61fa407983170446034410c8e0d02d2314ca8c8adc84471ebc2e9808b2d5d03ce0b180550ca2212464b85cf00424a3cb3594b117160dec19681f5136203cc15e8f1707623cfa0f7c2850f5e02cc1188047051601cc3ec87c10cbe19440f788f928f20e3c7da8b8503aa1b8c16e8c970445008610c816918a62b740108c7285bb29bc27a85290ba604540688121043238340b493bb15ba032479841ef850a1ebc118804705161f643e087bd0cae0b5c16e81ef261a107400d8bd111c6004c1cf8e1a85bb0b5c10582dc83df01542eb898f059e07bc0be80e11366482404642cf859e1882142c231008e015403987d90f82196c3de88c323a21ed43dd89512c061e9430c86cf058602cc16b89b70f12175c4c78fc30ebe3b942ad91fa808f015403987d90f82196c3de86511eae3e1c36286c3047623e404c82c3050a2c4cb1482d7136e1e241d085d7131e024c0868046850b1f6432d828b00e61f047ab86c50586026432888f904761b0c7c386dd00aa1ef43d8828505ba0c244d982fb1b861c342eb898f04320ccc629848b15b90bee4d982210ca252c4609816f034205540ac82190702314c13583dd14dd0b7620e969f05af08641cb8c931916265c1ac42858802026402a81d5050a082c1078219072e0f9c0378c72850b25fc7ff898f05ba0c94715832d07360de45b2810c84630a2c00f8231019508ee7c38a228463080c21e8c928407116c046413b811a116c1604073877e000400f807305160d34046845b05820efc000801f00e60d34145808d08b6117c118408d9e5a3fa2039c7d9077e000432f865100e61b3495c81e480e71f643e083bf069a04ec32f8651000202340f181e501b60b5c00f865b0cae0a2c20b83d1087a01cc4d88211151e080c47c863302be1f0c37188cc8407496c799927d1efe0bec165806b0509036e0cf91d080e70a2c1df8c570fb2197c3288001011a078c3e0834d0276196c1018123023a0dac08b8ae100e629bc04c8305091a09d2046c7d90f820efc1a6813b0002196c14585590bd602342c880731a9207fca798f7f0f86472c06d87a4811b1f6432f8651077e00040f281e30ab20234101820f0475091e9858bac84771f643e083bf069a04ec000801f0516496c20b83d1087a324c62b8ae1151e08ec200920709ad08ee31681bd028a250c41587e710ae11e424688eb17964cdc14b82471eb22eb2046c28b077e00042ac85eb0fb2197c32881e503c61f041a6801f0cae26c40468ba1053238dc0268b850dc629bc2ea8dd10c6e496c15b823b1366105c1e88465887a324c62b8ca906fe12240638f3c887b118c4b6441798aa0b9664a84630581023614585eb0fb21f041a6813b0cb601cc290808c82771b047ab40738b1e01cc5c2408d869a1f6432f865b05ca3b6c01c82112c9a3fb430c813b011a56a4751434d869a0efe14587d91522007c15d87d915221c4420b83be82f70a2c0bd873d127d05ee00f828b02f612ac21cc46117de119460143d198061f6c5ff43bf8e76246c31d87d90e22194447c84770cbe196c145949103ca147c9b28439162d08d611a8e1523e2141c8fa4235846a384c28491f2846b1414742410d952601a48d64035919201540868235119201544d180351a2d0ed61da83c1077e3d9a1dace011f3908b61168a8487671e845cf40cf819e173a1d4cfcb1fce0ecc7f943a59562027c5a0438580aa0bac34e814127d10aae820827b1b6104460889006845f4a2c90894cd05b2003c34f8250822340948138e571ff240844ea8760816b044415540039d5645ec88a800322ed00be07882df05aa000482090011cc63f7c7f8822f013600bc12e825924c620dc41f847524fe3c2405a811b0b5a40f21a8c09f0bc22b02195ca3d148108be8208e631fbe1d447f840a591c608bc093405b805a186c02d8661014a10f2126c1d524fa4d944a64101849a04046d38d9f064f0ecc6d942f787fe34841c5839f0c421a8c3c884ff0cc215242e3838485933bc478883b51e3509ce06a8c7c815f371413980ae857b3be40798e448563473c76688e123890a8e4ac812484d725ec02a422d94aa4be464041ff83fe08b400642638c661b8c7104075844200040e086750b8e551c27283390caa454a004c009054d00d61e083a480170f44603919107c60d4401a807504c60af488b8e7d22323764134800a84c739fc1dc8eb11d5a35bc005c04b0016486a03ac2c904d500d660382a304c634d41958ea11dd23b846be8e8d05ee00d403a42439a2e0154158824304c6350a158cd1707520af415883268753340c1da8d1a805700ac76042a39d6646046f68d1105450c9e7528eb5076a38ea09cc5ad064d00ae793802b02720ea416487a6887b03bc2c48620846b10f411a43c9895a0f248d983b11f910f261e483b31f4d12b685d8f77076a422a24ecf9b1f2a38ec7c280038e0a000a237c63b02e206ca228c4350fb1110e317800107360e64351801d0e9a0a9c3bc823e8883083c0ac8c2287cb083c3398fa90c6a) (ReplayFast.packedGroup 6 0xf5c14582210e9a01cc6ab8f7f0c6e1b44367808b2bba14bc9ca877b09ee08fc0dd85eb296201147a282108117011c03d87030fb21f041eb8f7f0d9e18dc4a88073051608846ab874b0e9a197c32b865100a20fb405d877b2bce022c9eb85290026187c17b40bb808e1d343ec807b0e061f041eb8f7f0da20a2c11080731aae4f5c447407b808e1d34145807300de0ab43bc87d90cbe194438188f90906078c06d81e480df1d343ec87c10cbe1944145870307ae23e436887b301fa18ec0f2925b24fa1fbcaea4047808e0034145806f048e2eb405d8c55192a01ec308870d13660b041bf8dc30f32469c2458ade80f7011c03d80bb00de0a2c0068247175a04ec20b801e8277403c64a8c55001a01543cc861306fa1374acf882715c503467c38f7e80f7011c00689b100e601bc1238bad01760a2c62a80d11b86403c64a87d905821e6403d960e81a326c464a800d15be06f4160879909221374308844d201d02ee023828b0176086406840bb808e0a2c05d80d18276007a05dc047001a370c553806f048e2eb403987d900aa07bc0a5820b136201ec99b88eb10ae061c04c407b8b2216bc27280b280df011c00680730fb21f0432f865b0f7a195c328828b00de23e431988c31f6a2e14ae382c1080229bc03d808d04061f7c23f801f195208646e180d102fa2a9c4d882e71366031c20784ba80f7058c160800d18aa325420b8c870cd201ec56f81bd091a24dc0648a1903e65024147900f0a6e1a2405985910add01ee0068c950cd2321c6e180d102fa403c4d881ff1366031c6fb84890d22239a037c7d90f82011c0068bad0f4a1e54023800d00e61f6432d828b0d9e0b0403782030fbe007c10c82c31b8602cc5538ea92c1e3c8c2d78827147501be02382c10d9e1b4434b87d90f8205ec3ca80730cb61ef432b828b18aa325420b801f058602cc0378adf00f618ec66d870d029226ca03dc00d0cca176480792f906b2583c468854d16fd01be64a800d1b86403c97c86130dea137447488272ca226c2023c0730fb2196c02387db0fc202ec037879500f62b846e18a8f03ea2eb410386cf07a20b0c05985ad2c1d081e5d687db0f2a1f045c28ca90b42081c98541f5808e1f843ed807b15c201bc05d801f0516315c3ec87c10cae194447c86331f6a03445c283d114de48544d88431073e05f44d9837f091211940fa857880f71f643e0806f02f60a2c02387e10fb6315c32f86570ca206f403d88f90c663ed45c28a6f1952571c24685a10192058cad181f282f71b0c7ab407b808e2eb4037879501761f843ed87d900f631dc4a8840102f62a3c48b8207828a54320bdc0470fb61f845d6807b18ee18dc3ec806f0516315c3e0865719b61c344d983d12c0627bc0a4c09906fe122c8ce90dd23460974841407b80de0a2c02387e10fb6315c2d9807b19b61c344d983d101320dfc24586eb234501ee3ca87e10fb62a3cb0783d080df011c3f087db0fb2197c1238bad0cca01ec3da8f7f0f66100463b863b0b662a3c0a48ae102ca49e40378098829316cc30c866520f6081c10580bd266e26c447588f3118201ac41988110c0e1da4ad8407b808e091c5d680bb003e1f843ed80730fb21f0432d828b0dd23d5c7c3823b0d561b1463b809902f616cc03d8ae10586370c0598a8f131601bc6378427028a0f1c0a488ef0e4a175c857407b8fb61f8463b85b318ae196c3de807b021b0b0c05940bb8516011c3f087db18ae01cc3ec865b021a02ec05982c3099213942c8822315c208c4a588145048e4c645d642478fb2194447c872925f508c602a81d5173e2eb499b931911ce052c0768a8f1c46283a111c073017602cc3ec84e50b22196c16184c9021a015402387e10fb6370c0f78a8f03aa2e7c16d8bac817704341458055008e1f843ed8c570fb21ef42d6822303aa2e7c5d6933711d6215c03d8ae11b86082c54789b10176026203dd33711ce03b433381bd1c4601ec6198c890c221d64547868914dd088e14580470fc21f6c62b810d03de2b840de87d90f8216b43288c130cce01543de93671866184454786891bee2f2c4738759102a32a20f7cdc320f65a7caf8410d821a02cc02387e10fb61f640f7814504461d640028fb5195225445d6850b18ed088e08681ef259207540a28047016616b43ca87e10fb601cc53782470cce0a2c62b87d90f82194447c93e3170a2a3c3448ae101a2174c49541ef808e043405985ad0cce1e5414580550fc21f6c62b87d90f821ef432894b103de26c41118ae11b862a3cb078df7175a239c47c8fb5118a2e145378cd71951088e0de822314de4c7c2468625126e2eb464488f91709088e3ac8fb5195201ec5d641ef8f2a085c1078ae1151e583c3448bad1f6a2f2a086c28b008e1f843ed8c5700e61f643e0865b05861b3c27289bb0f862e143d28a6f0dc632a42fb84d3072207ec63b80d102c62162079c6cf0f49011e118804701e61ecc31d810c81e701cc145823101e61f64272865b05860a143e0865f0cae19443d786cf13762e143d28a6f2b8e17dc269839102c60344010410d80e608c407987d909ca16441428401008e015497d8f7f0f661864311810d0f121d0410c839702d2324c6458c7309da052c3cc863d10fa0262086c9b10baa1614b268219072e0f9c0358c7281e708c4023828b044201543ec87c10f7a)) (q (ReplayFast.packedGroup 6 0x8e42ca826081770d742d795a4817318ec02b808702e208240e081a103be1934310800508360174317874b036e27bca4c8001125e2e6cb1d823f0ef65b4492b8911000e015406980b90176099c13040bb81aa037a05cc26b147e09cc8704005810e00140d2805d0002015c3d6841b0c5e082404c8003094a0c8c58d823e800b001c043805701720de400294b108f902e6043805d000208fc05c84572962106c24087d90bd65a2205cc057010e1eb420d800503422444204405d810e02e40d0819f00ae0014110800706e61eb420d891111b60264979874b00b902e611081c700ae02e420a867503be021c00380570172105433a899b0d9208840e383730f5a106c31d82090332069415b8fd5047a236c13b8259074a02fc5ef40b98442001c1b984571341016e0ef93e90c9a27bcaa0968c800f016c02b800701571b44459862e811f26bc78e400780b6001c02b820f0c5e071c94e841526420a2a045c05f1de2096c779405b8c76001c7fd8057010e106c110820f000252c43ec84a506460cbc19c82a320bd001e02b8087083618ec002816f00ce015c04380050c5e076c0e9863b02de06540d0819f00ae484414587c5086e016c097905f000e066c20a405b998a1dec02d4087810e022c8e880570d861ca421b842d088218bca66854f20be1de4662408ba3a2015c3618729010e18ec1f2844102de022ca6684a504421e943a6836b0d3e38f4047408b810e083c0a981be810f18ec04380570f761b0c2578b710dc21d0c3b887790e9a0154055895901164234673810320be18bc15340ab8c761eec02b86c30e52278c3e187710ef21d34055862f1602129410481b48157015c464905f086e3ee2043c08700ae18ec8e886c301521ca405580bb251611bc0d981471ae623d4a6693e30c3a18bc12281d103b2004401287a5094a1e3417986610eb231142a58055136602644d88219080a02e47ff8361017e2b7a05cd1671d4e02e488840bb810e474402b86c30e522dbc047c05723a21b0c055808f20bd02ae39d8000811f18ec8e880a900aa023c0ea828919ce596c11b8098811f18ec8e880570d861ca421b81ad036a3594047968704420a5a043c0570c7602ac0cb91d10d8658546bc8915010e444a055c05712b20154175808b8072064c02b91d10d86585448a408184b60c9c6d3407b847226ca039c78501e217449d78aba80af184402b862f00e6051c07e407380ae01b4039405b80b6049a039c0570c5e18ec1458b6d085a10dc3d98cc5010101b621a828a80af1844110805700e601b41cd8b8f0f220e2c09f83990d361a7c351801d042a0ff4000863b08861884380836f0a364cc428b81d9063101b6039805704420004308863b00aa0e8403d81a50412083c066835f16da026410c89b100da022c23e80d118e623b43ed8c748117015482f8363066209b407c82c880f7015c02a842100e718ec3db861101fa01cc0ea8a990c2218ec03d945316da26c4537809906f2377c4d9407b80e606840ac81db03aa2a6402b82210002506431d805516da214c4d8807b01161bf43a9408bacce25fa03dc10106ad01ce0d0815902aa075411086110c7605bc1c08067894a000a02bd62900ae05540d14015802a2c0202bc61119a618ec00188530f6658943638b810ea61292023c16f0949000e023874b051601ec0018dc30e9a1f6432b874704421c0c3e083d723a218ec3d9808b01d6196c03986cf05861b44200844f12e20fb432888f908b2197c033833b05aa1dec05580bb296205540ac81a10a62015a05dc40108b20694aee805784ea08d412c8b35168e015c2f940679b8625c4110875d0f0a019c2c880bb034a236c12c827704a6111c5568b3915562cb4ad1932e817752c40d080a100b9022e41e820f03561aec43c4003808e01cc3ec87c100f60f5c1458221011602ec41e87850b22196c2ee86510e0623e402a874b0e9a04c4001823f0376054410b88db04b20e945288daf0fbe18b40f74003808e01cc3ec87c100f60f5c1458221011602ec41e87850b22196c2ee80f10ca21c0c47c80550e961d343ae82452c061b4c11587b301fa188c413814903aa000c0bd827103de32146458c730e72043a0f7c68111ce23a446286f503de08b43509389177e032456a41ef989e2b645438689178505ee6448c8119261a8463b40038442027c0bd816900062ac40c3c345158105a604f87df02d2043c572873915e105fe04f901f072d05ee1108055013e12c41a8832b093a1f7c0a58af082931f0432894b118262e249b28248826320f432888f9161e047c44794b124fa271205dc09305161f6432d865101761decaa3822105aa0b7c38188f90f820f5c3a3874b0e9a197c32b81310f7625cc1f6841d029205ec16783ff0422304a0bdc17d1bfa24620a4c221001e0044009804505ee07540b1817d06a605ec81a90371fb624ac5bc814909a105ee20c8149046a09d402b4149813e01541a8962d065504c63ec865111f21f0414581311026138c270841d00260e7caea41318c320a2c3ec87c10daa1ebc0988e7b02fd04c602a83f70e1a292c17a8971136e32cc53094e508920c0438c813081771f64328870311f21f041eb828b04421d3432d865727c20b0c26f86cf251a1ed469d87b3047e06ec44786190bd652c400b8f45056d022e3ec8651008e01ec38188f90f82) (q (ReplayFast.packedGroup 6 0x339c3ca8765001a2b8c8078c8d2b423152004c46b093e09141c580090176076490f801d02d5029e19789528013029c00440bb960e158433087c10e5d016e3a68b0708d6000416a80030fae487c053899301761e14002921f160e000c3eb80a713264d9400e80170bd611ac12282d500aa1fbc02d841d14960ca41cc81c91262298417e825280b7487c00b87ef0b22001458380030fae029c4c99365002211ac12282d51baa02fc13288db07d60f54a0b805a817f0e9412c82530cd21f7c5968a4d0d122aaa05dc005243e4d9404b80110bd62c1c235800105aa015437f83d70eee599c5878dab0252076455d8a1508ba052c7ad8d8f1ec238cc0c58f5c8173267c319827c815f001420e40ab894a082c0e540a98dc60e3a052c2c101230f443f080ca810f119c2368c8e8103077479d81e280f71d3423d828b12e100e601c836b094a015403d842107c61a7203dc0330073000c110836b000200e409181170416012601184a48073048c0224033806600e40028049254605ac20e83eb1745012601c808100660dac00084a500f60124aa080228103039c02a404980aa1ebc3d582eb0132012452f403386d6000401c89850226046c06c84a50e82163403d802d0c6e00ca03dc3eb02f205aa01cc07b03a6076c001822106d6030401c80d9094a162c2c687d7103629941f5802c80db08640364039800a49f49b287ef007202043eb861b0b0e131201cc1d503b6074c7f787d700710206002927d0fde4d940ea81db03a64afc25287d7007205847fa89190bca1e6a01cc0391bae16043308cd51a1e343412d809880f7000c03d822106d501ee02285c302360484091805500a61ed40bb806724b5014e66282d5000a015420e838907c60ea40298a6f01320c0c0408efa80a7014c7e64045808a33142168221008b18bc018800706d61ed400280550f6e18dc033804528a60e6c5258ab7013201ec537404580621ed41b587b70c6e019c1b3800700022c4c0028827008a021693e925b121d019e34d869f0e0100c6200847b000a107424983e307d6014400082df0062001402a8827043200f4036835700af01543b180570fb6129c00a4057872e324c629842f191500f62ef863325f6144c9d34031822e00f40184051800a019c20e4031800a00c400082df0926082c0ea8b9f008b015410c806d00ae0f8c1de81391a921d04059403d8046019c00184a10432127c1bc82df00aa3dfc31b86f90dfa1edc1f183eb10a601143548713007a049c0ea81d9064a4024113403d8a465aac33885f1026e02ca019c0030942086400280550c661ebc3d588f10151008e03380030942086424f837901320b7c16a80050fae021c05283e30f5e56141f58023024e01fc0428741016600f40198136807b049c04c82df00a2024401e903b005e154c2ab8e5c810b30847bc96150f4a014433989e080ff01fc0428f49008a30847bc96150f4a19ccae34045ad6a1954967402383aa074408e814316f2008c29696af252e1b3c3718263090d008e6a48741295e1d540598e2111e2011409b94f90045029604380670006128410c849f06f20b7c249800500aa1eecb5d8633014a075408e80a910261b3c3a08484815302642b680b301520fbca728cb30ec60df438c40a9815e2de438c94e6814b049c05294ef24da00640099416810f019c00184a10432127c1bc82df05aa124c3d687ab0dba1b0c8899615010e049cb558051010a17c47a48919295e277492540878dba1eac002805503aa07440ec8e21018a5394659876300db04ec64640678926088202bc3c90ec60c9200ac17f151d001e81882de800b0014003960b02ea106c66d80570c7602a41f293e30a4600f439a94d10215001e02b800500da58d2002c0570c7600149088959170202ac02b8005000e021c20d805d002a55ec4d8401580ae021c003800511ea533436888b3000202ac033841b00ba58544ac821b08021e5402a8459002a07440ec80f70b22000c25287592af60adc3308219136613ac29a80b906fe0f3443a80ed118a388c2bb8ad881732b3c62992ab189d005602b8005015601744ac921111ea18ec0d78015157502ae02b80ab0009019e19b94c880bb19443c6868e800b00143a6805d0c5e019a03ace291dfa3c1c3a88efa80cf01d4043841b00cd01d6002805d0002001c02b80870f5a106c31d8171122218bc10481b71b862e6c0e0892f2c7608fc05c81af03b601d405d87d71b5e4b240a280bd08021e5402a84590a721deca4d8e61026e24b452a862b26a602fc1bf8a01164e19dc61540bf9412313433b8b2e80eb076c0e08b9b1b8601743178171000a000400380570c7601d406e86490c42130c29c40bb800224bcb1d823f25921dec05e847b00aa1f5ca4d813718b62f4c5a68863187102e602e80010c5e015c0db892f173658ec11f80bd010e106c0e082090c7624440b880050eba001c3d680550342013c0ef96d10e96193433180e90ef627bc3108097211a52642758501017202ec05f80d5019a0dec1308205053a20241ec80df188230942ec87bf085230f433c95230a6e192a06fc05504720dfc5dd40cd8b32033206ac05518b62d3461c927706fe412486f8e81043e1c5a066c05518be30f45a8837f27b102fe02a89d72066280c4f68a2904720984872855321bd02ee3ef80bb13b627c45168a051462) (ReplayFast.packedGroup 6 0x1c3c2859103b207440ea80130eba001400a87b50da258543dd84af0c4615f431982d907f61e3433085350b0200bc3a68003023200f401c80430fbe00d45ee4043800a000c08c803517c100f66478c8b190631c43348a3480730154201841102fe4bdc53b402f800e1e140ec81d1002a004c3da86d10f76002cb0a81d50afa0b643c686610b0214d41fd8633095e1e5400285910eba01540178039261600f4208817f25ee0f7a01ecc731926321418e84ed11a900e602a83a70296053401c84b91506020c29d8a868073001c004915b1d4a4554019910e805f001c3c2801500261eec0ea857d0c6600143ae80550e9a000c08c802f029600d45358a630fbe299a01ac1d5005e001c0048039006a3a9c74a82f91c5900e600380092256458417c8f40806b1ed400280070012015401a91111e4a44bc89680f50086008c08f8dda806b001c009822f1af500ce2ad926b0d6e1c14940402f800e00247c78f891f5a38fc7d98ef505f2238200ac0070006005400986d10e861d1c1068785000a258401785cb0422386c057402f83b2074400380030fae005400986d12c2a198469c826e802b000c23d80070e8e07640ea81d103621f5c3a5874d080200143c28591001618bc009875d001201543fd87b3251a188c0578dd5017e084407885cb005a00540bd802b093a052c247402d800a0154138816903de020c6298add0d4e322a015c17b013e061a014c05514aa043c33281ef013e0c3a005c029005607540018013028e001c46480091a2e090c005872c8057001c004867c8053001c00980351522001c00988c900120154665802b00261144152400780260b7c1108493015e001c009402386822852009c0290012000411f801300060014011875d0ef21d34014883d083a0e2425082110e9603ac03a8abd04261f7c1e780d680530144009402387ea004c01487ad0002000c00280090c5e10747fe838906f202644138a6f0432008c2c88077024600b4807800d15be32541788c54805b4f7c3af802e8047004c00180051ffa0de420e882704320fac04c83890c5e00a43d687af000211ec2008023022600b45bc803300ae01b2019c219256217e418b834f044d00c62ef80090bae17543a493f909f213ba014c0290026000c0ea8001000a00247fe8379006201dc08d8052805302d40098003000a015420e837907c600c409184208027002402a807f0002004c014862f047e00143da8b13107a0dac00187b708f6011431986370246046c033923f003a021434e4029802601fc00080090c5e08fc014800306f20014589847b093e128c01e801c805301fc009800900022ea411f4013814e00cc3bc87bb0066029c03f8005107a004c001862f257e1d3430c863303021fbca7784a50e960932009c029014e00cc3a6807f107a18bc01c963524da006400984af251251ec67d86970d860944257800512d6084452f874b074a05a41a940398e9a01fc41e875d000a0154257877900724bdc183403980fe001404987bb0c66204c00180010012015452589110892298402480390542094c6f382b0809301544c282ea8053029c019874d00fe20f400280490176030401484af012500a603f96d103a2000433a92250e9a20f4002800900aa000c3bc896b095e07e44438a4b2ba20724146802908ba01a4488803914c237141508de680d3094c0638a528053002402a807f149611240e4809d0052094c4888038805301a450a814b19c638fc6cb80291f6101a60348d2b1b760ec46f840c18c5e25acb1a40bb80fe029c01980490cea20f400280550422077c0a082ea809312bc324877b24b100e60048055089207241818a60806701fc001862f014e000401980b5007207644c280bb042e048c02440bb80fe029c01980b506f100e603f80a7006602d4001862f00aa0bac0b58385028258d467d81df2d3e1b0c610864f0cea221c3dd80392c8e03942c740b5800600141b584a309aa0844a58403380fe000c23d862f014e001402a81d500660dac24f84a309aa26c4525801d0cae2544190815f161900ce03f862f257e07540e981db0006029c02a80b50d361a7c2f1878d133e121c40d88dd0066160405989b1193a02e62d885af001902d60ea8005016a49f43d286970d8602641288a5e816b074c0ed85df0bea1e8c91787bb0dba1aa2053c00900fe000411f407f814e002402a905f0d2602e41b8807f016902e600480a707e502d612f83b5016a0f0479740a78442029c0048afb000a01542498a4a814f1dd41fa4083800a2a2a01bc4252b1d009e04d8027006e0a4203fc3f90d92020c05c8cfa80b7001457e87b2801311ac317800300120014053847b00b60a0402a89b300fe00348078bad029602ec64a861318a902ee316805508b202341bf90db2ada10aa03fc05b08f6029c002800913660a0402a845901764a5404687dd0fc20dfc03f8aa48177016c23d80a7000a00244d9828100aa11640708bad0fb62a3c62b837f00ff10ac4468857081500764d98055043203840fe87db002a135c2534009800a029c24f839508d6016c250849f000a029c122800105aa015400483e3003a0f241b1876500da0bfa00ec46b00b602641f583e9093e0014053824505aa24bc3d787ad054e58ec46d93d700fe2c3a004c46b00b6128410c8005014e11ec122800105aa015400483a129ca)))) (q (q (ReplayFast.packedGroup 6 0x6000806e81030004040410380020ad2080c001073903fe00082ac81f300041b440f58002114a078c001279903a6000813281cf00040e240e580020d2a070c001056501f6000807c81bf00041c640dd8002063206cc0010505035e00089a881ab000415440cd800223ba065c0011cb1031600089e8818300040f340bf800238ba05dc001144102d60008998815f00040f040ab80022d12053c00105d9027e00083a2813b0004438409b8002269a04bc0011921024e0009254810b00047b440838002112a03fc00116cd01de0008b5880eb000449f407380025432038c00127e101b6000953880d3000443b406580025242031c0010ab10186000901480b700047a54057800239ba02ac00123ad014e00090f080a30004177404f8002078a024c00103c9011600081dc80870004038403f8002381a01ec00108a900ee2dc911c807309a41664035800250da019cca116b500c63e0957a805f00040ee81e30c9a393a012c001053600940e6402d809e4f5c074402b868e1474ada40298dba4a7c12b8e3d1dee1eb41c940258d860832011c0010e66156438780230e9a26aa011c0010e66156438786c906ea19d44d582bf1542319c381402198a655a4626401f95960d0c5e4833d167d007600082af1511005607f8c6d148e31f2009c47303420182005c00300260cbc00a800b06ed0056000893f180e22b416385ff175a4a54645400b8002000c00a893f01e2002c38a842314de2dd45f18017012e26cc6688099180e1b1c19e8239138a34746e58e7f21aa28ac8674015862a3312009c0010006002c66289a6801700041978323134d00269a18c28800f000400f40058082599a000c01500160014001847b0c5e008c10c802515ba324c62987bf0056000400e89b304d60674ab98028800300ac00a800b004608640128c93001a000c23d8001093e4eec00483eb002a4eec12c8013251629bc10c862f18a62b740de8005072e0594649800d000e00b45118c7300421bac032918913621d044cb402d802a29bc3178c53037a003400982e10c6e493c6f28c850eb64b8c389810c8013004c9458015000e00248b08ea722ce444435b809b0ebe1c748b287170a02288a015c01500460094002839700560152012c015004608640028055005a0094015c41301310096001847b0016008c012862f002a08640178005005a06f40098055189221545d681450ce62e7c1d9868e804b005410c822515c5008e005862f0006001400980150436015422c84a1136600940158bad006200b4017814b080e0dfc01183ca8063189400a8013043601540468aa706fe052c30482d08057009400a800b000612844d984a3038218bc00280550bbe19cc055922f00620234553840306fe00ac43d8028806318bc0028055005a00ac43d802f080e0dfc014402f802a07aa016c0152bd900ae14987f9002a26c433988f90c66070400280550c5a594486d92cb0166051403181df07660a7c01780310d5100960058003094218bc0028013004a18cc33988f9275608ca014c0130436015422c83cd07961e547204025802a00344d9801304360154070808d252a1f741bf8aa505a2008e0a5862910f60a4c86d400b8016000600a801300021b3439d40158026005448580008033166c0d34015800e00d43c28591000a0054005862f00264a2c01189590076016c9d387b3046654fc1b285c5022a505c34d895f00320e7c3a687b30f6a02bcaea847b22d248fc311840100264a2c9d380050c5e02fc0028029000e00b40bd802b013e2e54805402380264a2c00380350f0a16440028015001618bc011803f2422074c0ed8c9904661ed469d93a70f66490434c80af128e05843a687ef2baa1d2cb4f87d7270a02fc724835305d23f92011c74d00264a2c00a8007006a0014004805500465a7c0578a4b0221008e011802500264a2ca3d801500160f4c00380350f0a1644002862f017e00cc01c953f024a17145c4946507722c142ad8623005100e6002800700720152019c00b0c5e001400380350f0a164405f801505564042011c0132516001c01a87850b220014005862f004602fc01991811c3a09ec8fe4023804a004c945947b002a0f4c0038035000a002402a803d00e6008cb4f8b89015e292c1329161225610ec874403d800a5a7caf34033804a004c945947b000e00d43c28005002a015401980398046241455d4033801618bc0028007006a1e142c880bf00264a2c00a83d32a7e04942e29465299a402c01987cb005500ce8ff827b1c3d0096009928b28f6005400594b107a6001c01a87850b220014317875d00120094a6687b51a761ecc05789470c4601cc24e874d0e965614b4f80bf077200a4019855b1eb500ce6cd827b1f8d0096009928b002a002c00380350f0a00143ae800900aa003c0088025007204942e2874d000603bc25080af14963eb47c48e3f00663eca01cc011001e0054009928b07a600d40038039157601cc9d7863701d20cdc3d94039802a002c1e980350eba001c004849d27c214047ad8f6106da38ca01ac005002a002c009875d000e002402a96250d064a2cb11947b001e004401287770e961d3446380e901ee008c7ad8f611eaa00cc71940158016004c0e881d9002a1b1c945962300221bdc1eb87770f861d0c3a585e324b24e0a017c013000e03c427480f6802b) (ReplayFast.packedGroup 6 0x2bdc07c87c5020e0424320866b16e64a5404a8cc681f303e40134109816602040138079001a1f7457b80c1020e0424417883110ae225ca898cc7012a4a545cc80a48213124c4d98107016602040138079001a1f7457b80c101ea2ad466380a5012a4a5436d87952be102563aa81c70ce623e41c789e717090246091807480f3000c23d86670fbe1f841aa8ae31bee059447380ed03da51440dc808d0926041c4d981f1012a32a2013c00308f602cc009802719262a3c333810918ae01e43458ae080f3029401380b31926199c0098a8f0102000c25081c1136601e474b809080f3000c250807882232a3c6498ae1037a27da084c0b3004e324c3338013151e011c040800308f6124c24d8107038e26cc06e8c89012b1d5405280919bee23ac42b862d034e436c5d681451c41009e0098027106a011c0448006804f011c003808901021edc3dd86c30026011c3ed8a8b000e1f3c7518493085a26cc0529615080e025451f90ec8017002c0408ea3004e004c41a801300061f5c059800700f23754aab8a6f014a10f46498667012101e6009841c804f001c06187ad00c2000c3eb849300f202b423e400b8f5a001c006804700162eb4a0c80a5083a124c101400b808e003406580b30f5a0204751800b0dd2000c4b08401013211ec312933711ce23ac42e884f01f2107c249849b085a041c4d98ae3070e1e2c883830b04fe009c74440f98186001a073c1c7018500a63eb86dd0dfa014403a832f247a11f40148cfc8187080c05240bd8e2a0cbc35a923d0ce627ba040c0b3017a124c4d980a50c6618dc31d8623000e020494a84690182052c86d88210dea4d6c65687e117a903065538aa4817b02943198637000e080c20b843d05961a540878c92810318cc31b863b0c460204023409186aa1f6c62b868915c101e624989b3020e000c04c922b069208e40c24013808e001c0098079011310f404840798026000c03c86950c76011c0598c9318ae16b40448ae10942128c0b7810904122e6c0b889b305ce01bc1bf938b036a1edc12082e322ad022662b81bd192619ac31d800308f64cdc9a793f311ce058c0b688c513664a0c3088cdb19121e543618d752c2e31da03cc013008e000c00380a5087a06dc060941919262b844d8815d1f6a1292009c1c700da02cc00983131362124c4d981070006126c34a80791926537c5704079820e011c00989b1092626cc001849b08f61f6c0618adc802710b424987c50c763a8c0598007041e03e40e389ef014a004c3db91d1088205cc120892f0d8638f496088b9007a1d6c67e8287242611b407393a113160edc85840478166000c02387d700f23154249849b020e30c456f816d022101e61728006808f001c05980030fae011c1898079082d011e3ac80030fae001c64a87cf0f9a003405980bd0c763a8c08a804700f216442d38c7509e62b2404486fd12220e1c2958b851a663fc4886928b25921e3c05281a929c9011e31d8047000502f600380bd022b124c20b40bda01e1d6400187d7000e32543e7800d016630c405e80790b4e31d431b8911167e0e1c751840d0227107487640bd882e001a03cc7591792001c64a87cf01660034333800308f6124c24d811318622b7c08a89b1022e403c6fb88e711d2071c07688991c4a225432380bd0aba02ec967899300f1045e24980030936044c31d8ea30eb2001c64a87cf12220e1c7f84115800611ec061c0c30fe220c44b192910131044e2498c310eb22f243aa8adf001a044c4d8821129be071c31d8c8d02b63882089c007092630c43aa8c950f9e1f340e3820f2876177c319867325523a8c1c792028223321c10e934c821f35d41e38ce081bb18b457081652bc102be2f3800308f6001c36d89b3092e5a7c1018417087a129a00fcaa7151d004e20d89b3013201bc083823900c21ebc001849912221f14052879508f610040e393eb125e1a544f7875b015e004c01e915f10b60142009c41b136602640838239000611ec140830b0622007c05e828700262622057c00710be218437a886f16be0f6c1d693610bde1f44649406f883626cc0528061000e58d41018417087a315c1bf80610f5e1eb4001901b0ed240143eb84d501b90186200806f021e106c05289b30132044c08880b301b219d400780af2c460182089c10f0132106c4d980a500de001c0018499020e515411c8ff3078a0f1c7e586831ea50446052800308f6001c1018417283210f434a8c9318ae19ac31285ad06fe1a0447380ed10fe388c1ed8ae104722ec4537410f800611ec003810f014a044405988350406105c6498a8f18ae16b43338df711ce03b4a288ae109421072088c0a5021e100441a800308f6001c101803519262a3c62b8ae12d7e0112087c06f000e1f343e790430d821cec3d88ea31a3e000c086841d10a20fac66f410d8df2034420e8e3707c61e4a085c43d082d037620d89b30006258404c8a6f094a5a2411c834902de00d49c5847d1d460612037c06f0f6618ec00180a500c20f8c20e40818d2a02043ed93431515020619f8c9280df029402281a30386037403280b30f6618ec97d813d01c23dfc946806f05a6020404c80df000e080c16584170ace1a5206ec0dd001501be02281a303861ecc31d92fb027a3dfc003806500de175c4c780a520320ebc81f406f87e20d6a019c03313b5)) (q (ReplayFast.packedGroup 6 0xac799869f264a3d0c8ce889d107a37a403f877d025500ae014815b005658a431d80750f7600d42578004806b1b0c3d2877900cd00ae1078d728053083c022402796562ecc594401f8c7605ba006c46908b6119c1e383c3075a05145068a390a82071c4bc804500e600345168a15029635d422e8a25041218ec32684670dfe007c02180df22be1eca00fc6ff08ce0a5401385c101d611c400f84b71e55007e222801f22be3cdc2548f4e803f007c03a4027a60a01d401b822929924d442388f11003f216c78d401788d2116c632814b05890036233867312f201240e1801728ee2e7c945926d001a20f4002401788ce19cc4bc846908b601240e08073141a31a40628ad302ba1f84abd8c6a801b12dc836400b809600e2002c005000e0294233846108da4bcc02d8c92800b000c23d800b000e005c00285fd001a1ed43d984010c76150403881c1014a080c00f84a7151d003600280170006002c36e800d0a8201c401381c30056154418d4027801a02940058017000a000c2a08071038615445118084801b029400b80050f6e09e40414005802e003403087b5004e18dc31980050c76002c03280930cbe1a3414c86dd0d521e4c052813d013900360a280170006002c01d8401033e00a40068041181a1a549ab8035008e32546498a8f18ee1d9c99b931911d6141c68940418016000c00b803b033e00a4037806c805319d47bf80d10df21bf495c804100ea014401484bf09aa497c91e4041821a3dfa006c03b033e051400b806f001a1ba43d992fb0c460104052800708d2080c979806a80df002c33a80171a761b7c037807905321b1cae280910ad901e669d86df0e0101be3628700801b00ec0cf8145002e000c006806d808218cc0fd83eb2be1010602081cf0016005c001928d000a139c3d986970532185403a8051062a1f5c46e400d8016303494a9357001900ee0a280170f6e0d9c3da96290c4618dc3748005008e4a54006c00d0fbe055a006c0cb001619d400180c100d6039425089b12b8a26cc38d9359104a215c48688eb001a00ec99b400d801a32b42db876e80d7030407a800308f6002c108884700d600346568af7198e16740b28cdd23b613b442b808d25aa0324083406b81ea000c23d87e100b62b8c8ed8c6a808f000c23d800b0d2a00d464a8c93151e31dc2d9930b266e23ac4198857031201ac4d880e500b600f60888c56806b000c23d800b000e1f443e685ef11a2236407688c50fee00d410888471a924c2c0068c7315162b746429451196e041c62940358006002c07284a113621f244d9930b18e60e0c545401f800e042c0524017802e000c00387d7008e007c01a80cb0fba01b466380c3000611ec00592f3020e071c249854115ee03244d992c5112a0c3401e406d80061f5c0058675000e1d5405880e7129d00d600f804700061f5c00580170cea001c649806d006a1d54058894f014a071c21e406d800e10b40444035803e324c023800b002e1a3414c80071ef21d6c37180a50f4a10f431981fb09262dec2a08e970322107200fc04700061f5c0058017053219d43ca87db0fc2007c570803501ca07047f581f7136201c42dc81452c2a4c2c4a78bad0c66571a00fc0470fc21f6c001800b002e1a3414c847b000e07a46c68c5700da32a43aa8759170a02c410684a50f42029434a83bb003e18eca39841b1f7501b63f087db18ae07a400187d708f6168449b89b100da2a3c08880dd175a3ed4537406d801619d431d820f00fa01bc05d8f9e808f001c0238c950186003400592f31b1a2b8a023c00d0fbe001c005806d008e2b8a036c00725e6105a023cd8d082d005e00586750006005c02680470bbe18cc26d87a102b63ed42fb8b85058619741c795c713b23a5a02dc00b017e2b8c3f08224809b19d403886590cba475402880b72999011e00b8675009a0b0c29f80470da2308426a8074808f1e940238f78809b192436787a5008e16ec7bc4047809a040a00bc7c1098601cc2fb80f28027005c008936500b5002e00380b301023a8c0058591017226c4052806d00f2011c00985ad0ec61d646498a8b013210f42098493147e24440894079814a001c07a820308d2119c3e28493038e1d5404a879500f21cfc4c480bb0cc619cc9629393252a00f4057828708e6030203cc795000e080c24989b3038e11a407a820f0182059c03c81d7071e36b494a4079800e080c24989b302ce071c23380f51c4225e494a866325c101b605280b3001602e44d880810006001c03682030f8a124c2168f79184201e404ac7b7015a009a03cc1c70f4a585433980a903f602f49ff803c80db002c059804729a65602013c0610f6d002e03c802701023a8c0598007014a080c233849300da002c04a89890e7e4b2496281590c9a037c4959541050e06540c98fb6812b001c01380a50406124c4d98107085a01e4065820f01f20264488809481f301e4107806d000e009c0528203092626cc083842d01ea032c2c1809912220de411c8d2d03524322005c06d000e009c0528203092626cc083842d00f2032c04080032c521ecc030819928aa002c107809906f23624aa0406d800e009c0528203038e10b403c80811ef2308403696290f660184005820f0ba501b603687a480f3009c001800700f2126c061409586f222d203cc027010202cc03c800d0fba) (q (ReplayFast.packedGroup 6 0x5c00d83ad078641b48428e6d066a422200dcf7d07563d9c7b88f75066a38d200bc0172841004e3d9800700360844009401b80c62564094401980fe31ea005c4930015005607f88c90169003e3d686fb029e1ca2004c00d0006000400487b316da1d2c37d877100321ca2004c00f001a1eb422780030e9a244400480a100ea1eb476d815b01b605143a587470e36008c3b980b124a6231c72792c92bba4ac455d8a15139e274c21989d080131d3422789110e961d0c3a3800f001a1eb4001800101c601d448d87c3041a001c00a801f041e0024abd8d4d13110056071800f0e8e1d0c0008003001a1eb403a891b041a001c3b9801d0f8622bc058874b0e9a113c00a8b012af60ae43108b9b00fe297200ac1c701e2012401a86750029003e00687ad089e000c00080e3160a4a2c90888c90da201744ac800f00220384a3d87032c2a1d343a58b81026a03bc10781a908f655ec35e85410a5a16440038471003626bc0478f3504d2361a00dc0271612005c0698b3d1556537c59d400d8006000407187bb0f6e0f5c3bb87710f1e1d2c3a6801b089e01d42378683299a2564a32809f088203dc00380d3096611c40068ef4803700043dd8771000601d400087bb0e9a1d2c1eb86a30ee21edc4f1800301aa1a0ca6680a7016a01140078011004a084407783e080332704222809a8013236c050843f0355000e00484930006002e15d80068007002400087790f76106c3d9874d01c620f40058211000e000c1f1874b002703ac2388f01075a0eac77792111df5002e3dd841b0f661d340be84a11baa1d2c65c801b0cae0b3c3bd86cf005a14b2004c00700021d34004874b0ef224443d980e3001600a40098021003100a6000877900121ecc94592110da20b4c4ac947b05b233ec5c0869f0062071c02b402180021de43d9874d24a6025c02887d9009a036c0554019804e20f43a680171606034c59b8b3d16822ce423180c704962cb43f892f31555005e234845b169e2d6c5888b53166607c49798ab0802b508423480328027038c000874d0ef21ecc3dd80091222002c41e801508d2034c0098209034a067c03d8275094a15043a5877b16f209cc2d789648027004c00b80210025005607180010e9a1de43d987bb00122444005883d002a004c00c802187560f0c12e93d9258a3d7a00cc0e300021de43d9874d0f760024488800b107a005400980179fba09a40788d9e802b1d343ae8209034a067c03d8275130a2be4045805f0786041478c40139f960eac1e18fe7258a3d4a005c3731192119c2368d4d041e002c1008bca801300043bc84948003002400086370c7618cc0718015000e119c00980e925e6005a00ac74b0012000431b863b0c66038c0148cbd195a2a946668643198d004e2348ab280131d2c00492f3000218dc31980e3002a4bcc000863301c6004c23380068013000431b863b0c66038c004865f0f8a0064003846701d20844032401981c60056003846908b600546324009800218cc071874d0012006452a800708d22f8457981f11985006600480010c6e18ec31980e3000e021c234845b01d2319400bc21116f500263ec874d000218dc31d86330c46038c004800708d2119c074821101d6084c07a8017106a3c0a004c74d000218dc31d862301c600242498007002b0b2c234845b021e3172004c00708d2002400a8c9f179e32940f88ae6802b19940878a9b003232d2004cc3f18761a8461b40018c6e18ec319862301c6000424992f3085a1d2c0108007137a00546388c7700122a0a00ac0150f8a00ac6418bc520462b6a015c10f005629046c68a8480571e649a1960f0b3630b200aca8f19260054647402180021d2c24986370c7618cc31180e3000e021c2368a8f18ee324c00acc891866199400c4001800210e40034001800200ec00a86750e9a035a00ac00100761d2c31b818f005d000631986370e9603a40008773002a00ba000c637107a18cc074806900ea000423d874b01c618cc31d86370c3217acb27817b000e0b2c0158463004200e201dc7770ee61dec31b874d27c203fc2be82c3160e026a017c03b0c6600ba01dc6370c6620f431d861901c6001c00182cb005611ec01c964f00ee033201cc03d08c6314c0878c4c805f038c311863b0c6e000c00b874b031e00bc3a684a1157a03ac1088f04805f18dc07186230c76000c00b874b031e107452580fb1975004e3a681c10c76185433a925301ae004c2b0877b0135005e23d8007059611a422d82c5002e3194634866519c231743a580e918c228342b485a315a6069c2508c26805731442318c8e805311a4003400b841e002c7a880448017029431d802902b205541078183004e00ac0d08039115a588c94587e52572533404986970d360e04902824f16da002c0e3873f01be00bc169828700b2049497780ce801725c42528e0f00160ebc01f805304d20152005cdf5233e468c75c90dd234a156c0054039805200ac0ca81a10c76083c01c803b00824814aa4869f000a1bfc3bc874b0eee0c7c096404196da001201dc0fd007300a401581a1004e1eb49628039007600143a689108077028408093dd01461f3c0028c3308ce20f201cc02902b600ac3d681a10c76009c79980350eea001201ac5e30d3e467446d402b8c7600a40ad8159041e009c0b980d908e63d24027864d2c52) (ReplayFast.packedGroup 2 0x28001001a002420e800f0f66124c3a680030e86005448d8003001a002420e874d0926000400787b30e86005400592530ee61d2c3a380e30e06585445787c3041a32e44b083eb0f42188400c801304aa3b2c153865300224d9401b801d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36874 : (runProg 6 (evenMask 217) (s36874,get4 s36874 0) p36874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h81 h84 h90 h96 h112 h119 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z7328 u16 16),(R u1 Z3 1)⟩,⟨(R Z773 u111 111),Z4841,Z7835,(R Z773 u111 111)⟩,⟨Z1413,(R (R Z5613 u90 90) u96 96),Z1413,Z1413⟩,⟨Z2206,Z6842,Z2206,Z2206⟩⟩,⟨⟨Z176,Z3574,Z7435,Z176⟩,⟨Z1042,(R Z5010 u126 126),Z1042,Z1042⟩,⟨Z1575,(R (R Z5766 u96 96) u126 126),Z1575,Z1575⟩,⟨(R Z2457 u16 16),(R Z6948 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z366,Z3800,Z7546,Z366⟩,⟨Z1159,(R (R Z5327 u84 84) u90 90),Z1159,Z1159⟩,⟨Z1837,Z6174,Z1837,Z1837⟩,⟨(R Z2677 u84 84),(R Z7057 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z559,(R Z4560 u96 96),Z7669,Z559⟩,⟨Z1257,(R Z5465 u96 96),Z1257,Z1257⟩,⟨(R u119 Z2025 119),(R Z6732 u16 16),(R u119 Z2025 119),(R u119 Z2025 119)⟩,⟨Z2882,Z7206,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7355 u16 16),(R u65 Z32 65)⟩,⟨Z904,(R Z4871 u112 112),Z904,Z904⟩,⟨Z1467,(R (R Z5648 u90 90) u126 126),Z1467,Z1467⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),Z6869,(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,Z7456,(R u65 Z231 65)⟩,⟨(R Z1090 u81 81),(R Z5045 u126 126),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u127 Z1617 127),(R Z5797 u112 112),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2513 113),(R Z6967 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z398,Z3874,Z7582,Z398⟩,⟨Z1182,(R (R Z5348 u84 84) u90 90),Z1182,Z1182⟩,⟨Z1877,Z6294,Z1877,Z1877⟩,⟨Z2750,Z7086,Z2750,Z2750⟩⟩,⟨⟨Z605,(R Z4668 u126 126),Z7706,Z605⟩,⟨(R Z1306 u81 81),(R Z5499 u112 112),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2057,(R Z6765 u16 16),Z2057,Z2057⟩,⟨(R u124 Z2975 124),Z7239,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z7388 u16 16),(R u65 Z70 65)⟩,⟨Z959,(R Z4927 u96 96),Z959,Z959⟩,⟨Z1499,(R Z5693 u112 112),Z1499,Z1499⟩,⟨(R u45 Z2301 45),(R Z6908 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z305,Z3672,Z7492,Z305⟩,⟨Z1107,(R Z5233 u126 126),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5838 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6988 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4220,Z7612,(R u65 Z449 65)⟩,⟨Z1204,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1204,Z1204⟩,⟨(R u109 Z1924 109),Z6430,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2786 u126 126),Z7130,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4770,Z7741,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1323,(R Z5543 u96 96),Z1323,Z1323⟩,⟨Z2081,Z6786,Z2081,Z2081⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7278,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3539,Z7415,Z139⟩,⟨Z995,(R Z4964 u126 126),Z995,Z995⟩,⟨Z1524,(R Z5736 u126 126),Z1524,Z1524⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6927 u16 16) u70 70),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z343,Z3738,Z7516,Z343⟩,⟨Z1134,(R (R Z5275 u96 96) u126 126),Z1134,Z1134⟩,⟨Z1778,Z6010,Z1778,Z1778⟩,⟨(R u113 Z2605 113),(R Z7018 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4436 u90 90),Z7645,(R Z509 u90 90)⟩,⟨Z1220,(R Z5421 u96 96),Z1220,Z1220⟩,⟨Z1975,Z6682,Z1975,Z1975⟩,⟨Z2853,(R Z7184 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z720 78),Z4809,Z7778,(R u78 Z720 78)⟩,⟨Z1385,(R Z5575 u126 126),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6814,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3284 64),(R Z7305 u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7334 u16 16),(R u1 Z9 1)⟩,⟨(R u78 Z804 78),Z4851,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1418,(R (R Z5620 u90 90) u112 112),Z1418,Z1418⟩,⟨(R u43 Z2216 43),Z6849,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z185,Z3589,Z7439,Z185⟩,⟨Z1057,(R Z5015 u96 96),Z1057,Z1057⟩,⟨Z1583,(R (R Z5772 u96 96) u126 126),Z1583,Z1583⟩,⟨(R u49 Z2493 49),(R Z6953 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3817,Z7555,(R Z375 u16 16)⟩,⟨Z1169,(R Z5333 u84 84),Z1169,Z1169⟩,⟨Z1856,Z6206,Z1856,Z1856⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7064 u16 16),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4576 u96 96),Z7678,(R Z587 u16 16)⟩,⟨Z1275,(R Z5469 u96 96),Z1275,Z1275⟩,⟨Z2035,Z6739,Z2035,Z2035⟩,⟨(R u49 Z2898 49),Z7217,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R Z7360 u16 16),(R u1 Z38 1)⟩,⟨Z908,(R Z4878 u112 112),Z908,Z908⟩,⟨Z1483,(R Z5663 u96 96),Z1483,Z1483⟩,⟨(R u43 Z2246 43),(R (R Z6885 u16 16) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,Z7463,(R u65 Z239 65)⟩,⟨Z1095,(R Z5194 u84 84),Z1095,Z1095⟩,⟨Z1627,(R Z5805 u126 126),Z1627,Z1627⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6973 u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3881,Z7588,(R Z402 u70 70)⟩,⟨Z1186,(R (R Z5358 u84 84) u112 112),Z1186,Z1186⟩,⟨Z1884,Z6314,Z1884,Z1884⟩,⟨Z2759,Z7102,Z2759,Z2759⟩⟩,⟨⟨Z610,(R Z4693 u112 112),Z7713,Z610⟩,⟨Z1311,(R Z5513 u90 90),Z1311,Z1311⟩,⟨Z2061,(R Z6769 u16 16),Z2061,Z2061⟩,⟨(R u43 Z3019 43),Z7246,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,Z7400,(R u1 Z89 1)⟩,⟨Z980,(R (R Z4939 u84 84) u90 90),Z980,Z980⟩,⟨Z1506,(R Z5703 u126 126),Z1506,Z1506⟩,⟨(R u45 Z2311 45),(R Z6913 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z320,Z3683,Z7502,Z320⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨Z1731,(R Z5848 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R Z6994 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z474,(R (R Z4276 u84 84) u96 96),Z7619,Z474⟩,⟨Z1208,(R (R Z5385 u84 84) u112 112),Z1208,Z1208⟩,⟨Z1939,Z6466,Z1939,Z1939⟩,⟨(R u119 Z2819 119),Z7141,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4782 u126 126),Z7754,(R u109 Z657 109)⟩,⟨Z1327,(R Z5547 u96 96),Z1327,Z1327⟩,⟨Z2088,Z6791,Z2088,Z2088⟩,⟨(R u109 Z3151 109),Z7288,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z158,Z3545,Z7419,Z158⟩,⟨Z999,Z4975,Z999,Z999⟩,⟨Z1532,(R (R Z5745 u112 112) u126 126),Z1532,Z1532⟩,⟨(R u45 Z2332 45),(R Z6933 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z349,Z3759,Z7524,Z349⟩,⟨Z1143,(R Z5287 u112 112),Z1143,Z1143⟩,⟨Z1782,(R Z6042 u70 70),Z1782,Z1782⟩,⟨Z2628,(R Z7027 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4451 u90 90) u112 112),Z7650,(R u43 Z525 43)⟩,⟨Z1224,(R Z5432 u90 90),Z1224,Z1224⟩,⟨Z1990,(R (R Z6715 u16 16) u70 70),Z1990,Z1990⟩,⟨(R u64 Z2858 64),Z7191,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z724,Z4818,Z7785,Z724⟩,⟨Z1391,(R (R Z5588 u90 90) u96 96),Z1391,Z1391⟩,⟨Z2175,Z6823,Z2175,Z2175⟩,⟨Z3320,(R Z7310 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7339 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4860 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1425,(R (R Z5630 u90 90) u126 126),Z1425,Z1425⟩,⟨(R u43 Z2224 43),Z6854,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z191 u84 84),Z3598,Z7445,(R Z191 u84 84)⟩,⟨Z1067,Z5023,Z1067,Z1067⟩,⟨(R Z1594 u63 63),(R (R Z5779 u96 96) u112 112),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2499 49),(R Z6959 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z384,Z3845,Z7568,Z384⟩,⟨(R Z1174 u55 55),(R (R Z5338 u84 84) u126 126),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1863,(R Z6242 u16 16),Z1863,Z1863⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7071,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z592,Z4600,Z7691,Z592⟩,⟨Z1292,(R Z5476 u112 112),Z1292,Z1292⟩,⟨Z2049,Z6749,Z2049,Z2049⟩,⟨(R u113 Z2937 113),Z7229,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z7366 u16 16),(R u1 Z42 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R Z4887 u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1490,(R Z5668 u96 96),Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R Z6895 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z268 u14 14),Z3641,Z7470,(R Z268 u14 14)⟩,⟨Z1099,(R (R Z5206 u84 84) u126 126),Z1099,Z1099⟩,⟨(R u64 Z1634 64),(R Z5818 u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2525 49),(R Z6977 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,(R Z4044 u126 126),Z7595,Z406⟩,⟨(R u119 Z1190 119),(R (R Z5368 u84 84) u112 112),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1888,Z6382,Z1888,Z1888⟩,⟨Z2772,Z7110,Z2772,Z2772⟩⟩,⟨⟨Z614,(R Z4716 u126 126),Z7725,Z614⟩,⟨Z1315,Z5521,Z1315,Z1315⟩,⟨Z2065,(R Z6775 u16 16),Z2065,Z2065⟩,⟨(R u124 Z3098 124),Z7252,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,Z7404,(R u65 Z116 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z4944 u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1515,(R Z5711 u96 96),Z1515,Z1515⟩,⟨(R u109 Z2316 109),(R (R Z6919 u16 16) u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z331,Z3707,Z7506,Z331⟩,⟨Z1115,(R Z5263 u112 112),Z1115,Z1115⟩,⟨Z1756,(R (R Z5864 u112 112) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z6999 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4352 u112 112),Z7633,(R Z484 u14 14)⟩,⟨Z1212,(R (R Z5398 u84 84) u112 112),Z1212,Z1212⟩,⟨Z1950,Z6514,Z1950,Z1950⟩,⟨(R u127 (R u119 Z2827 119) 127),(R Z7173 u16 16),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4791 u84 84),Z7761,(R u78 Z700 78)⟩,⟨Z1360,Z5559,Z1360,Z1360⟩,⟨(R Z2097 u112 112),Z6797,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u64 Z3174 64),(R Z7296 u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨Z162,Z3557,Z7425,Z162⟩,⟨Z1003,(R (R Z4986 u90 90) u112 112),Z1003,Z1003⟩,⟨Z1541,(R Z5755 u96 96),Z1541,Z1541⟩,⟨(R u109 Z2360 109),(R Z6937 u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z353,Z3763,Z7531,Z353⟩,⟨(R Z1147 u70 70),(R Z5298 u112 112),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1807,(R Z6066 u70 70),Z1807,Z1807⟩,⟨(R Z2652 u60 60),Z7038,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4496 u112 112),Z7655,(R u107 Z545 107)⟩,⟨Z1243,(R (R Z5441 u90 90) u126 126),Z1243,Z1243⟩,⟨(R Z1994 u70 70),(R Z6720 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u119 Z2867 119),Z7195,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4824 u126 126),Z7797,(R Z749 u16 16)⟩,⟨Z1398,(R Z5600 u90 90),Z1398,Z1398⟩,⟨Z2195,Z6829,Z2195,Z2195⟩,⟨Z3327,(R Z7316 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R Z7347 u16 16),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4864 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1439 u60 60),(R (R Z5638 u90 90) u112 112),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2230 107),Z6861,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,Z7451,(R u1 Z195 1)⟩,⟨Z1076,Z5032,Z1076,Z1076⟩,⟨(R u127 Z1613 127),Z5790,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R u113 Z2507 113),(R Z6963 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z388,Z3861,Z7573,Z388⟩,⟨(R u119 Z1178 119),(R (R Z5344 u84 84) u90 90),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1870,(R Z6270 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2726 113),Z7077,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z597,Z4624,Z7697,Z597⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5492 u126 126),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2053,Z6758,Z2053,Z2053⟩,⟨Z2965,Z7233,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7378 u16 16),(R u65 Z63 65)⟩,⟨Z941,(R (R Z4896 u112 112) u126 126),Z941,Z941⟩,⟨Z1495,(R Z5682 u112 112),Z1495,Z1495⟩,⟨(R u107 Z2277 107),(R Z6904 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z272 u14 14),Z3654,Z7479,(R Z272 u14 14)⟩,⟨Z1103,Z5223,Z1103,Z1103⟩,⟨(R u64 Z1643 64),(R Z5826 u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2529 49),(R Z6984 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z429,(R Z4116 u126 126),Z7600,Z429⟩,⟨(R u119 Z1194 119),(R (R Z5375 u84 84) u96 96),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u45 Z1904 45),Z6410,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2781 u126 126),Z7118,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z618,(R Z4746 u112 112),Z7735,Z618⟩,⟨Z1319,(R Z5532 u96 96),Z1319,Z1319⟩,⟨Z2069,Z6782,Z2069,Z2069⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7259,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,Z7411,(R u65 Z126 65)⟩,⟨Z991,(R (R Z4950 u84 84) u126 126),Z991,Z991⟩,⟨Z1519,(R Z5723 u126 126),Z1519,Z1519⟩,⟨(R u109 Z2324 109),(R (R Z6923 u16 16) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z335,Z3715,Z7512,Z335⟩,⟨Z1126,(R Z5270 u96 96),Z1126,Z1126⟩,⟨Z1772,Z5978,Z1772,Z1772⟩,⟨(R u49 Z2579 49),(R Z7004 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4388,Z7638,(R u78 Z496 78)⟩,⟨Z1216,(R (R Z5408 u84 84) u112 112),Z1216,Z1216⟩,⟨Z1961,Z6630,Z1961,Z1961⟩,⟨(R u127 (R u119 Z2833 119) 127),(R Z7178 u16 16),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨(R u78 Z713 78),(R Z4795 u84 84),Z7772,(R u78 Z713 78)⟩,⟨Z1371,(R Z5567 u112 112),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6806,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R Z7300 u16 16),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z166,Z3566,Z7429,Z166⟩,⟨Z1007,(R Z4997 u112 112),Z1007,Z1007⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z5761 u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6942 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z359,Z3774,Z7535,Z359⟩,⟨Z1151,(R Z5308 u126 126),Z1151,Z1151⟩,⟨(R u107 Z1827 107),(R Z6094 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2662 124),Z7047,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u107 Z554 107),Z4524,Z7662,(R u107 Z554 107)⟩,⟨(R (R Z1252 u84 84) u96 96),(R Z5454 u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨Z2018,(R Z6725 u70 70),Z2018,Z2018⟩,⟨(R u119 Z2873 119),Z7200,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z758,(R (R Z4833 u90 90) u112 112),Z7810,Z758⟩,⟨(R Z1409 u123 123),(R (R Z5609 u90 90) u96 96),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨Z3351,(R Z7322 u16 16),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R Z7330 u16 16),(R u1 Z4 1)⟩,⟨(R Z774 u111 111),(R Z4844 u112 112),Z7838,(R Z774 u111 111)⟩,⟨Z1414,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1414,Z1414⟩,⟨(R u43 Z2212 43),Z6843,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z178,Z3575,Z7436,Z178⟩,⟨Z1044,(R Z5012 u96 96),Z1044,Z1044⟩,⟨Z1577,(R Z5768 u96 96),Z1577,Z1577⟩,⟨(R u49 Z2490 49),(R Z6949 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z369,Z3810,Z7547,Z369⟩,⟨Z1160,(R (R Z5330 u84 84) u96 96),Z1160,Z1160⟩,⟨Z1849,Z6182,Z1849,Z1849⟩,⟨Z2681,(R Z7058 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z565,(R Z4564 u96 96),Z7671,Z565⟩,⟨Z1258,(R Z5466 u96 96),Z1258,Z1258⟩,⟨(R u119 Z2028 119),Z6733,(R u119 Z2028 119),(R u119 Z2028 119)⟩,⟨Z2885,Z7209,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3434,(R Z7356 u16 16),(R (R u65 Z34 65) u81 81)⟩,⟨Z905,Z4872,Z905,Z905⟩,⟨Z1468,(R Z5653 u96 96),Z1468,Z1468⟩,⟨Z2242,Z6870,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z232 65),Z3619,Z7457,(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),(R Z5047 u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u127 Z1618 127),Z5798,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u113 Z2515 113),(R Z6969 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z399,Z3875,Z7583,Z399⟩,⟨(R u119 Z1183 119),(R (R (R Z5350 u84 84) u90 90) u126 126),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z1879,Z6298,Z1879,Z1879⟩,⟨Z2754,Z7090,Z2754,Z2754⟩⟩,⟨⟨Z607,(R Z4676 u112 112),Z7707,Z607⟩,⟨Z1308,(R (R Z5501 u112 112) u126 126),Z1308,Z1308⟩,⟨Z2058,(R Z6766 u16 16),Z2058,Z2058⟩,⟨(R u124 Z2986 124),Z7240,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R Z7393 u16 16),(R u65 Z71 65)⟩,⟨Z960,(R Z4932 u112 112),Z960,Z960⟩,⟨Z1501,(R Z5696 u126 126),Z1501,Z1501⟩,⟨(R u45 Z2305 45),(R Z6910 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z308,Z3675,Z7496,Z308⟩,⟨Z1108,(R (R Z5237 u90 90) u96 96),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5841 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6990 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,Z4224,Z7613,Z455⟩,⟨Z1205,(R Z5382 u84 84),Z1205,Z1205⟩,⟨(R u109 Z1925 109),Z6434,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7138,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4774 u96 96),Z7742,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1324,(R Z5544 u96 96),Z1324,Z1324⟩,⟨Z2082,Z6787,Z2082,Z2082⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7279,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z7416,Z141⟩,⟨Z996,(R Z4969 u96 96),Z996,Z996⟩,⟨Z1526,(R Z5738 u112 112),Z1526,Z1526⟩,⟨Z2329,(R (R Z6928 u16 16) u70 70),Z2329,Z2329⟩⟩,⟨⟨Z344,Z3741,Z7517,Z344⟩,⟨Z1136,Z5279,Z1136,Z1136⟩,⟨Z1779,Z6022,Z1779,Z1779⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7020 u70 70),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z512,(R Z4440 u90 90),Z7646,Z512⟩,⟨Z1221,Z5423,Z1221,Z1221⟩,⟨Z1981,Z6694,Z1981,Z1981⟩,⟨(R u64 Z2854 64),(R Z7186 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4811 u126 126),Z7780,(R u78 (R Z721 u70 70) 78)⟩,⟨Z1387,(R Z5577 u112 112),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6818,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3317,(R Z7307 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R Z7336 u16 16),(R u1 Z12 1)⟩,⟨(R u78 Z805 78),(R Z4854 u112 112),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1419,(R (R Z5623 u90 90) u126 126),Z1419,Z1419⟩,⟨(R u43 Z2218 43),Z6850,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R Z188 u84 84),Z3591,Z7440,(R Z188 u84 84)⟩,⟨Z1063,(R (R Z5016 u96 96) u112 112),Z1063,Z1063⟩,⟨Z1584,(R (R Z5774 u96 96) u112 112),Z1584,Z1584⟩,⟨(R u49 Z2494 49),(R Z6954 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3823,Z7559,(R Z377 u16 16)⟩,⟨(R Z1170 u55 55),(R Z5334 u84 84),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1858,Z6218,Z1858,Z1858⟩,⟨(R u113 Z2712 113),Z7068,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4584 u96 96) u126 126),Z7680,(R Z588 u16 16)⟩,⟨Z1276,(R (R Z5471 u96 96) u126 126),Z1276,Z1276⟩,⟨(R u119 Z2038 119),Z6742,(R u119 Z2038 119),(R u119 Z2038 119)⟩,⟨(R u49 Z2902 49),Z7223,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z7362 u16 16),(R u1 Z39 1)⟩,⟨Z928,Z4879,Z928,Z928⟩,⟨Z1487,(R Z5664 u96 96),Z1487,Z1487⟩,⟨(R u43 Z2247 43),(R Z6889 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R Z244 u70 70),Z3635,Z7464,(R Z244 u70 70)⟩,⟨Z1096,(R (R Z5198 u84 84) u96 96),Z1096,Z1096⟩,⟨(R u64 Z1629 64),(R Z5807 u112 112),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,(R Z6974 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R Z403 u70 70),(R Z4012 u96 96),Z7590,(R Z403 u70 70)⟩,⟨(R u119 Z1187 119),(R (R Z5361 u84 84) u126 126),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1885,Z6350,Z1885,Z1885⟩,⟨Z2763,Z7107,Z2763,Z2763⟩⟩,⟨⟨Z611,(R Z4695 u112 112),Z7718,Z611⟩,⟨Z1312,(R (R Z5516 u90 90) u112 112),Z1312,Z1312⟩,⟨Z2062,(R Z6770 u16 16),Z2062,Z2062⟩,⟨(R u124 Z3092 124),Z7248,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7401,(R u1 Z91 1)⟩,⟨Z982,(R Z4940 u84 84),Z982,Z982⟩,⟨Z1507,(R Z5708 u96 96),Z1507,Z1507⟩,⟨(R u45 Z2312 45),(R Z6915 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z328,Z3684,Z7503,Z328⟩,⟨Z1112,(R Z5248 u96 96),Z1112,Z1112⟩,⟨Z1742,(R Z5853 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2554 113),(R Z6995 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,(R (R Z4296 u84 84) u112 112),Z7623,Z475⟩,⟨Z1209,(R Z5391 u84 84),Z1209,Z1209⟩,⟨Z1943,Z6474,Z1943,Z1943⟩,⟨(R u127 (R u119 Z2821 119) 127),Z7143,(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4785 u84 84),Z7755,(R u109 Z659 109)⟩,⟨Z1328,(R (R Z5549 u96 96) u126 126),Z1328,Z1328⟩,⟨Z2091,Z6794,Z2091,Z2091⟩,⟨(R u64 Z3169 64),(R Z7293 u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z159,Z3546,Z7421,Z159⟩,⟨Z1000,(R Z4977 u126 126),Z1000,Z1000⟩,⟨Z1534,(R Z5748 u126 126),Z1534,Z1534⟩,⟨(R u45 Z2334 45),(R Z6934 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z350,Z3760,Z7526,Z350⟩,⟨(R Z1144 u70 70),(R Z5290 u126 126),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1784,(R Z6050 u70 70),Z1784,Z1784⟩,⟨Z2647,(R Z7029 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4452 u90 90) u112 112),Z7652,(R u43 Z530 43)⟩,⟨Z1230,(R (R Z5433 u90 90) u96 96),Z1230,Z1230⟩,⟨(R Z1991 u70 70),(R Z6717 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2859,Z7192,Z2859,Z2859⟩⟩,⟨⟨(R Z746 u16 16),Z4819,Z7787,(R Z746 u16 16)⟩,⟨Z1392,(R (R Z5593 u90 90) u112 112),Z1392,Z1392⟩,⟨Z2176,Z6824,Z2176,Z2176⟩,⟨Z3322,(R Z7311 u16 16),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3401,(R Z7343 u16 16),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4861 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1427,(R Z5632 u90 90),Z1427,Z1427⟩,⟨(R u43 Z2225 43),Z6856,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z192 u84 84),Z3601,Z7447,(R Z192 u84 84)⟩,⟨Z1068,(R Z5024 u112 112),Z1068,Z1068⟩,⟨(R Z1597 u63 63),(R (R (R Z5781 u96 96) u112 112) u126 126),(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u49 Z2503 49),(R Z6960 u70 70),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z385,Z3847,Z7569,Z385⟩,⟨Z1175,(R (R Z5341 u84 84) u90 90),Z1175,Z1175⟩,⟨Z1866,(R Z6246 u16 16),Z1866,Z1866⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7072,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z593,(R Z4604 u112 112),Z7692,Z593⟩,⟨Z1293,(R Z5479 u126 126),Z1293,Z1293⟩,⟨Z2050,Z6752,Z2050,Z2050⟩,⟨(R Z2942 u123 123),Z7230,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7368 u16 16),(R u1 Z43 1)⟩,⟨(R (R (R Z933 u81 81) u84 84) u90 90),(R Z4889 u112 112),(R (R (R Z933 u81 81) u84 84) u90 90),(R (R (R Z933 u81 81) u84 84) u90 90)⟩,⟨Z1492,(R (R Z5670 u96 96) u126 126),Z1492,Z1492⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6901 u16 16) u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R Z269 u14 14),Z3649,Z7474,(R Z269 u14 14)⟩,⟨Z1100,(R Z5212 u96 96),Z1100,Z1100⟩,⟨Z1636,Z5819,Z1636,Z1636⟩,⟨(R u49 Z2526 49),(R Z6978 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4084 u96 96),Z7597,(R u1 Z408 1)⟩,⟨Z1191,(R (R Z5371 u84 84) u126 126),Z1191,Z1191⟩,⟨Z1889,Z6386,Z1889,Z1889⟩,⟨Z2773,Z7112,Z2773,Z2773⟩⟩,⟨⟨Z615,Z4737,Z7728,Z615⟩,⟨Z1316,(R Z5522 u96 96),Z1316,Z1316⟩,⟨Z2066,(R Z6777 u16 16),Z2066,Z2066⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7253,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,Z7405,(R u65 Z117 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z4945 u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1516,(R (R Z5712 u96 96) u112 112),Z1516,Z1516⟩,⟨(R u109 Z2317 109),(R (R Z6920 u16 16) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z332,Z3708,Z7507,Z332⟩,⟨Z1122,(R Z5266 u126 126),Z1122,Z1122⟩,⟨Z1768,Z5962,Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R Z7001 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4364 u126 126),Z7634,(R Z485 u14 14)⟩,⟨Z1213,(R (R Z5401 u84 84) u126 126),Z1213,Z1213⟩,⟨Z1955,Z6518,Z1955,Z1955⟩,⟨(R u127 (R u119 Z2828 119) 127),(R Z7174 u16 16),(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4792 u84 84),Z7764,(R u78 Z703 78)⟩,⟨Z1361,(R Z5561 u112 112),Z1361,Z1361⟩,⟨(R Z2099 u112 112),Z6798,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z3176,(R Z7297 u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z163,Z3559,Z7426,Z163⟩,⟨Z1004,(R (R Z4989 u90 90) u126 126),Z1004,Z1004⟩,⟨(R Z1544 u14 14),(R (R Z5756 u96 96) u112 112),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6939 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z354,Z3764,Z7532,Z354⟩,⟨Z1148,(R Z5301 u126 126),Z1148,Z1148⟩,⟨(R u107 Z1815 107),(R Z6074 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2653 u60 60),Z7039,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4508 u126 126),Z7656,(R u107 Z547 107)⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5444 u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z1995 u70 70),(R Z6721 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u119 Z2869 119),Z7196,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z750,(R (R Z4828 u90 90) u96 96),Z7798,Z750⟩,⟨Z1400,(R (R Z5603 u90 90) u112 112),Z1400,Z1400⟩,⟨Z2196,Z6830,Z2196,Z2196⟩,⟨Z3328,(R Z7318 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7348 u16 16),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4866 u96 96) u126 126),Z883,Z883⟩,⟨(R u124 Z1449 124),(R (R Z5641 u90 90) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2232 107),Z6863,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3614,Z7453,(R u1 Z200 1)⟩,⟨Z1077,(R Z5034 u126 126),Z1077,Z1077⟩,⟨(R u127 Z1614 127),(R Z5791 u112 112),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2508 113),(R Z6964 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z389,Z3866,Z7574,Z389⟩,⟨Z1179,(R (R Z5345 u84 84) u90 90),Z1179,Z1179⟩,⟨Z1873,(R Z6274 u16 16),Z1873,Z1873⟩,⟨Z2734,Z7080,Z2734,Z2734⟩⟩,⟨⟨Z599,(R Z4632 u112 112),Z7699,Z599⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5494 u112 112),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2054,Z6760,Z2054,Z2054⟩,⟨(R Z2968 u60 60),Z7234,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R Z7383 u16 16),(R u65 Z64 65)⟩,⟨Z953,(R Z4899 u126 126),Z953,Z953⟩,⟨Z1496,(R Z5685 u126 126),Z1496,Z1496⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6905 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R Z273 u14 14),Z3660,Z7484,(R Z273 u14 14)⟩,⟨Z1104,Z5224,Z1104,Z1104⟩,⟨(R Z1646 u16 16),(R Z5828 u112 112),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2530 49),(R Z6985 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4200,Z7601,(R u65 Z434 65)⟩,⟨Z1201,(R (R Z5376 u84 84) u96 96),Z1201,Z1201⟩,⟨(R u45 Z1905 45),Z6414,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2782 u126 126),Z7119,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4747,Z7736,(R u45 Z633 45)⟩,⟨Z1320,(R Z5537 u112 112),Z1320,Z1320⟩,⟨Z2076,Z6783,Z2076,Z2076⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7261,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,Z7412,(R u65 Z127 65)⟩,⟨Z992,(R Z4956 u96 96),Z992,Z992⟩,⟨Z1520,(R Z5727 u112 112),Z1520,Z1520⟩,⟨(R u109 Z2325 109),(R (R Z6924 u16 16) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z336,Z3721,Z7513,Z336⟩,⟨Z1128,(R Z5271 u96 96),Z1128,Z1128⟩,⟨Z1774,Z6005,Z1774,Z1774⟩,⟨(R u49 Z2591 49),(R Z7005 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z498 78),Z4392,Z7639,(R u78 Z498 78)⟩,⟨Z1217,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1217,Z1217⟩,⟨Z1962,Z6638,Z1962,Z1962⟩,⟨(R u119 Z2836 119),(R Z7181 u16 16),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4797 u84 84) u126 126),Z7774,(R u78 Z716 78)⟩,⟨Z1381,(R Z5570 u126 126),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6808,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 Z3278 64),(R Z7301 u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z167,Z3569,Z7430,Z167⟩,⟨Z1008,(R Z5000 u126 126),Z1008,Z1008⟩,⟨Z1572,(R Z5762 u96 96),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6944 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z360,Z3793,Z7537,Z360⟩,⟨Z1153,(R (R Z5317 u84 84) u96 96),Z1153,Z1153⟩,⟨(R u107 Z1828 107),Z6114,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2665 124),(R Z7053 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4536 u112 112),Z7663,(R u107 Z556 107)⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5459 u112 112),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R Z2020 u55 55),(R Z6726 u70 70),(R Z2020 u55 55),(R Z2020 u55 55)⟩,⟨(R u119 Z2876 119),Z7203,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z764,(R Z4834 u90 90),Z7818,Z764⟩,⟨(R Z1410 u123 123),(R (R Z5610 u90 90) u96 96),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2203,Z6837,Z2203,Z2203⟩,⟨Z3352,(R Z7323 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7332 u16 16),(R u1 Z5 1)⟩,⟨(R Z775 u111 111),(R Z4847 u126 126),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1415,(R Z5617 u90 90),Z1415,Z1415⟩,⟨(R u43 Z2213 43),Z6844,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z180,Z3577,Z7437,Z180⟩,⟨Z1045,(R Z5013 u96 96),Z1045,Z1045⟩,⟨Z1578,(R (R Z5769 u96 96) u112 112),Z1578,Z1578⟩,⟨(R u49 Z2491 49),(R Z6950 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z372,Z3813,Z7552,Z372⟩,⟨Z1162,(R Z5331 u84 84),Z1162,Z1162⟩,⟨Z1850,Z6186,Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z7062 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z579,(R Z4568 u96 96),Z7673,Z579⟩,⟨Z1260,(R Z5467 u96 96),Z1260,Z1260⟩,⟨(R u119 Z2032 119),Z6734,(R u119 Z2032 119),(R u119 Z2032 119)⟩,⟨(R Z2892 u128 128),Z7215,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3436,(R Z7357 u16 16),Z35⟩,⟨Z906,(R Z4874 u126 126),Z906,Z906⟩,⟨Z1471,(R Z5658 u112 112),Z1471,Z1471⟩,⟨(R u43 Z2243 43),Z6872,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,Z7459,(R u65 Z233 65)⟩,⟨(R Z1093 u81 81),(R (R Z5049 u112 112) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1619 u96 96),(R Z5800 u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2516 113),(R Z6971 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z400 u70 70),Z3878,Z7584,(R Z400 u70 70)⟩,⟨(R u119 Z1184 119),(R (R Z5353 u84 84) u96 96),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1880,Z6302,Z1880,Z1880⟩,⟨Z2756,Z7097,Z2756,Z2756⟩⟩,⟨⟨Z608,Z4680,Z7708,Z608⟩,⟨Z1309,(R Z5504 u126 126),Z1309,Z1309⟩,⟨Z2059,(R Z6767 u16 16),Z2059,Z2059⟩,⟨(R (R Z2997 u90 90) u126 126),Z7242,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3500,Z7398,(R Z87 u70 70)⟩,⟨Z962,(R Z4935 u126 126),Z962,Z962⟩,⟨Z1503,(R Z5698 u112 112),Z1503,Z1503⟩,⟨(R u45 Z2309 45),(R Z6911 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z309,Z3680,Z7497,Z309⟩,⟨Z1109,(R (R Z5242 u90 90) u112 112),Z1109,Z1109⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5843 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6992 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,(R Z4236 u112 112),Z7614,Z459⟩,⟨Z1206,(R Z5383 u84 84),Z1206,Z1206⟩,⟨(R u109 Z1931 109),Z6442,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u119 Z2816 119),Z7139,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4776,Z7749,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1325,(R Z5545 u96 96),Z1325,Z1325⟩,⟨Z2085,Z6788,Z2085,Z2085⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7281,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3542,Z7417,Z146⟩,⟨Z997,Z4970,Z997,Z997⟩,⟨Z1528,(R Z5741 u126 126),Z1528,Z1528⟩,⟨(R u45 Z2330 45),(R (R Z6930 u16 16) u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z347,Z3756,Z7518,Z347⟩,⟨Z1139,(R Z5280 u112 112),Z1139,Z1139⟩,⟨Z1780,(R Z6034 u70 70),Z1780,Z1780⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7022 u70 70),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4444 u90 90),Z7647,(R u43 Z519 43)⟩,⟨Z1222,(R Z5426 u112 112),Z1222,Z1222⟩,⟨Z1983,(R Z6713 u70 70),Z1983,Z1983⟩,⟨(R u64 Z2855 64),Z7189,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4816 u96 96),Z7782,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1388,(R (R Z5579 u112 112) u126 126),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6819,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3318,(R Z7308 u16 16),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7337 u16 16),(R u1 Z18 1)⟩,⟨Z808,(R Z4857 u126 126),Z808,Z808⟩,⟨Z1421,(R Z5626 u90 90),Z1421,Z1421⟩,⟨(R u43 Z2222 43),Z6851,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z189,Z3593,Z7442,Z189⟩,⟨Z1064,(R Z5017 u96 96),Z1064,Z1064⟩,⟨Z1586,(R Z5775 u96 96),Z1586,Z1586⟩,⟨(R u49 Z2495 49),(R Z6955 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3829,Z7562,(R Z378 u16 16)⟩,⟨(R Z1172 u55 55),(R (R Z5335 u84 84) u112 112),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1859,(R Z6234 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7069,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4592,Z7683,(R Z590 u16 16)⟩,⟨Z1278,Z5473,Z1278,Z1278⟩,⟨(R u119 Z2041 119),Z6743,(R u119 Z2041 119),(R u119 Z2041 119)⟩,⟨(R u113 Z2924 113),Z7227,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7364 u16 16),(R u1 Z40 1)⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),(R Z4881 u126 126),(R (R (R Z930 u81 81) u84 84) u90 90),(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨Z1488,(R Z5665 u96 96),Z1488,Z1488⟩,⟨(R u43 Z2249 43),(R Z6891 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z250,Z3637,Z7466,Z250⟩,⟨Z1097,(R Z5201 u84 84),Z1097,Z1097⟩,⟨Z1630,(R (R Z5809 u112 112) u126 126),Z1630,Z1630⟩,⟨(R u49 Z2523 49),(R Z6975 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z404,(R Z4032 u112 112),Z7592,Z404⟩,⟨Z1188,(R (R Z5363 u84 84) u96 96),Z1188,Z1188⟩,⟨Z1886,Z6354,Z1886,Z1886⟩,⟨Z2764,Z7108,Z2764,Z2764⟩⟩,⟨⟨Z612,(R Z4696 u112 112),Z7719,Z612⟩,⟨Z1313,(R Z5517 u90 90),Z1313,Z1313⟩,⟨Z2063,(R Z6773 u16 16),Z2063,Z2063⟩,⟨(R u124 Z3093 124),Z7250,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7402,(R u1 Z100 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4942 u84 84) u96 96),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1509,(R Z5709 u96 96),Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R (R Z6917 u16 16) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z329,Z3686,Z7504,Z329⟩,⟨Z1113,(R Z5253 u112 112),Z1113,Z1113⟩,⟨Z1754,(R (R Z5855 u112 112) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z6996 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z479,(R Z4332 u96 96),Z7625,Z479⟩,⟨Z1210,(R (R Z5392 u84 84) u112 112),Z1210,Z1210⟩,⟨Z1946,Z6486,Z1946,Z1946⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7147,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4789 u84 84) u96 96),Z7757,(R u109 Z660 109)⟩,⟨Z1329,Z5553,Z1329,Z1329⟩,⟨Z2094,Z6795,Z2094,Z2094⟩,⟨(R u64 Z3171 64),(R Z7294 u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨Z160,Z3547,Z7423,Z160⟩,⟨Z1001,(R (R Z4981 u90 90) u96 96),Z1001,Z1001⟩,⟨Z1537,(R Z5753 u96 96),Z1537,Z1537⟩,⟨(R u45 Z2335 45),(R Z6935 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z351,Z3761,Z7527,Z351⟩,⟨(R Z1145 u70 70),(R Z5293 u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u43 Z1789 43),(R Z6054 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u60 60),(R Z7032 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4464 u90 90) u126 126),Z7653,(R u43 Z531 43)⟩,⟨Z1231,(R Z5435 u90 90),Z1231,Z1231⟩,⟨(R Z1992 u70 70),(R Z6718 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u64 Z2860 64),Z7193,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4821 u112 112),Z7789,(R Z747 u16 16)⟩,⟨Z1394,(R (R Z5596 u90 90) u126 126),Z1394,Z1394⟩,⟨Z2177,Z6825,Z2177,Z2177⟩,⟨Z3325,(R Z7314 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3403,(R Z7344 u16 16),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4862 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1430,(R (R Z5633 u90 90) u112 112),Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6857,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3606,Z7448,(R Z193 u84 84)⟩,⟨Z1070,(R Z5027 u126 126),Z1070,Z1070⟩,⟨(R Z1598 u63 63),(R (R Z5784 u96 96) u126 126),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u49 Z2505 49),(R Z6961 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z386,Z3848,Z7570,Z386⟩,⟨Z1176,(R (R (R Z5342 u84 84) u90 90) u96 96),Z1176,Z1176⟩,⟨Z1867,(R Z6250 u16 16),Z1867,Z1867⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7073,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z594,Z4608,Z7693,Z594⟩,⟨Z1296,(R Z5483 u112 112),Z1296,Z1296⟩,⟨Z2051,Z6753,Z2051,Z2051⟩,⟨Z2946,Z7231,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7371 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z4892 u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1493,(R Z5675 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2272 107),(R Z6902 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z270,Z3652,Z7475,Z270⟩,⟨Z1101,(R Z5217 u112 112),Z1101,Z1101⟩,⟨(R u64 Z1638 64),(R Z5821 u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2527 49),(R Z6980 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4088,Z7598,(R u1 Z411 1)⟩,⟨(R u119 Z1192 119),(R (R Z5373 u84 84) u96 96),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1890,Z6402,Z1890,Z1890⟩,⟨Z2776,Z7113,Z2776,Z2776⟩⟩,⟨⟨Z616,(R Z4741 u96 96),Z7733,Z616⟩,⟨Z1317,(R Z5527 u112 112),Z1317,Z1317⟩,⟨Z2067,Z6779,Z2067,Z2067⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7255,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,Z7406,(R u65 Z118 65)⟩,⟨(R Z988 u81 81),(R Z4946 u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1517,(R Z5713 u96 96),Z1517,Z1517⟩,⟨(R u109 Z2322 109),(R (R Z6921 u16 16) u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z333,Z3712,Z7508,Z333⟩,⟨Z1123,(R Z5268 u96 96),Z1123,Z1123⟩,⟨Z1769,(R Z5966 u16 16),Z1769,Z1769⟩,⟨Z2574,(R Z7002 u70 70),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z486 78),Z4376,Z7636,(R u78 Z486 78)⟩,⟨Z1214,(R (R Z5403 u84 84) u112 112),Z1214,Z1214⟩,⟨Z1956,Z6574,Z1956,Z1956⟩,⟨(R u127 (R u119 Z2830 119) 127),(R Z7175 u16 16),(R u127 (R u119 Z2830 119) 127),(R u127 (R u119 Z2830 119) 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4793 u84 84),Z7769,(R u78 Z709 78)⟩,⟨Z1362,(R Z5564 u126 126),Z1362,Z1362⟩,⟨(R Z2100 u112 112),Z6800,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z3183,(R Z7298 u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z164,Z3563,Z7427,Z164⟩,⟨Z1005,(R Z4992 u96 96),Z1005,Z1005⟩,⟨(R Z1545 u14 14),(R Z5757 u96 96),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6940 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z356,Z3765,Z7533,Z356⟩,⟨Z1149,(R Z5303 u112 112),Z1149,Z1149⟩,⟨(R u107 Z1818 107),(R Z6078 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2654 u60 60),Z7043,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4516 u96 96),Z7658,(R u107 Z548 107)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5449 u112 112),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z1996,(R Z6722 u70 70),Z1996,Z1996⟩,⟨(R u119 Z2870 119),Z7197,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z755,(R Z4830 u90 90),Z7803,Z755⟩,⟨Z1403,(R (R Z5606 u90 90) u126 126),Z1403,Z1403⟩,⟨Z2197,Z6831,Z2197,Z2197⟩,⟨Z3337,(R Z7320 u16 16),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7351 u16 16),(R u65 Z28 65)⟩,⟨Z894,Z4868,Z894,Z894⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R Z5643 u90 90) u112 112),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2234 107),Z6865,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3615,Z7454,(R u1 Z206 1)⟩,⟨Z1082,(R Z5037 u112 112),Z1082,Z1082⟩,⟨Z1615,Z5792,Z1615,Z1615⟩,⟨(R u113 Z2509 113),(R Z6965 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z396,Z3868,Z7576,Z396⟩,⟨Z1180,(R (R Z5346 u84 84) u90 90),Z1180,Z1180⟩,⟨Z1875,(R Z6278 u16 16),Z1875,Z1875⟩,⟨Z2748,Z7083,Z2748,Z2748⟩⟩,⟨⟨Z602,(R Z4644 u126 126),Z7703,Z602⟩,⟨(R (R Z1304 u81 81) u90 90),Z5495,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2055,Z6762,Z2055,Z2055⟩,⟨Z2971,Z7236,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z7384 u16 16),(R u65 Z65 65)⟩,⟨Z957,Z4923,Z957,Z957⟩,⟨Z1497,(R Z5688 u112 112),Z1497,Z1497⟩,⟨(R u45 Z2299 45),(R Z6906 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z300,Z3670,Z7489,Z300⟩,⟨Z1105,(R Z5225 u96 96),Z1105,Z1105⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5830 u112 112) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6986 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4212,Z7607,(R u65 Z440 65)⟩,⟨Z1202,(R (R (R Z5377 u84 84) u96 96) u112 112),Z1202,Z1202⟩,⟨Z1913,Z6422,Z1913,Z1913⟩,⟨(R Z2784 u126 126),Z7120,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4749 u126 126),Z7737,(R u45 Z634 45)⟩,⟨Z1321,(R Z5540 u126 126),Z1321,Z1321⟩,⟨Z2078,Z6784,Z2078,Z2078⟩,⟨Z3105,Z7263,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7413,(R u65 Z128 65)⟩,⟨Z993,Z4957,Z993,Z993⟩,⟨Z1521,(R Z5730 u126 126),Z1521,Z1521⟩,⟨(R u109 Z2326 109),(R (R Z6925 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z340,Z3733,Z7514,Z340⟩,⟨Z1130,(R (R Z5272 u96 96) u112 112),Z1130,Z1130⟩,⟨Z1775,Z6006,Z1775,Z1775⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7007 u70 70),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z500,(R Z4404 u112 112),Z7641,Z500⟩,⟨Z1218,(R (R Z5413 u84 84) u126 126),Z1218,Z1218⟩,⟨Z1964,Z6646,Z1964,Z1964⟩,⟨Z2840,(R Z7182 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R Z4803 u96 96),Z7776,(R u78 (R Z718 u70 70) 78)⟩,⟨Z1382,(R Z5572 u112 112),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6809,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3279 64),(R Z7302 u16 16),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z172,Z3570,Z7432,Z172⟩,⟨Z1009,(R Z5002 u96 96),Z1009,Z1009⟩,⟨Z1573,(R (R Z5763 u96 96) u112 112),Z1573,Z1573⟩,⟨(R u64 Z2449 64),(R Z6946 u70 70),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z363,Z3794,Z7541,Z363⟩,⟨Z1154,(R (R Z5322 u84 84) u112 112),Z1154,Z1154⟩,⟨(R u107 Z1830 107),Z6118,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2668 124),(R Z7054 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4548 u126 126),Z7667,(R u107 Z557 107)⟩,⟨Z1254,(R Z5462 u126 126),Z1254,Z1254⟩,⟨(R Z2021 u55 55),(R Z6727 u70 70),(R Z2021 u55 55),(R Z2021 u55 55)⟩,⟨Z2878,Z7204,Z2878,Z2878⟩⟩,⟨⟨Z767,(R (R Z4836 u90 90) u126 126),Z7823,Z767⟩,⟨(R Z1411 u123 123),(R (R Z5611 u90 90) u96 96),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2204,Z6839,Z2204,Z2204⟩,⟨Z3357,(R Z7325 u16 16),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7333 u16 16),(R u1 Z8 1)⟩,⟨(R Z776 u111 111),(R Z4849 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1416,(R Z5619 u90 90),Z1416,Z1416⟩,⟨(R u43 Z2214 43),Z6848,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z182,Z3582,Z7438,Z182⟩,⟨Z1056,(R Z5014 u96 96),Z1056,Z1056⟩,⟨Z1580,(R Z5770 u96 96),Z1580,Z1580⟩,⟨(R u49 Z2492 49),(R Z6952 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3816,Z7553,(R Z374 u16 16)⟩,⟨Z1165,(R Z5332 u84 84),Z1165,Z1165⟩,⟨Z1853,Z6190,Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R Z7063 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4572 u96 96) u112 112),Z7676,(R Z586 u16 16)⟩,⟨Z1270,(R (R Z5468 u96 96) u112 112),Z1270,Z1270⟩,⟨(R u119 Z2034 119),Z6736,(R u119 Z2034 119),(R u119 Z2034 119)⟩,⟨Z2893,Z7216,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7358 u16 16),(R u1 Z36 1)⟩,⟨Z907,Z4876,Z907,Z907⟩,⟨Z1477,(R Z5661 u126 126),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z6876,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3632,Z7462,(R u65 Z237 65)⟩,⟨(R Z1094 u81 81),(R Z5052 u126 126),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1626,Z5803,Z1626,Z1626⟩,⟨(R u113 Z2518 113),(R Z6972 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3879,Z7586,(R Z401 u70 70)⟩,⟨Z1185,(R Z5355 u84 84),Z1185,Z1185⟩,⟨Z1882,Z6306,Z1882,Z1882⟩,⟨Z2757,Z7098,Z2757,Z2757⟩⟩,⟨⟨Z609,(R Z4688 u126 126),Z7710,Z609⟩,⟨Z1310,(R (R Z5511 u90 90) u96 96),Z1310,Z1310⟩,⟨Z2060,(R Z6768 u16 16),Z2060,Z2060⟩,⟨(R u43 Z3015 43),Z7244,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7399,Z88⟩,⟨Z979,(R Z4938 u84 84),Z979,Z979⟩,⟨Z1504,(R (R Z5700 u112 112) u126 126),Z1504,Z1504⟩,⟨(R u45 Z2310 45),(R Z6912 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z310,Z3682,Z7501,Z310⟩,⟨Z1110,(R (R Z5245 u90 90) u126 126),Z1110,Z1110⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5845 u112 112) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6993 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z463,(R Z4248 u126 126),Z7618,Z463⟩,⟨Z1207,(R Z5384 u84 84),Z1207,Z1207⟩,⟨(R u109 Z1936 109),Z6458,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u127 (R u119 Z2818 119) 127),Z7140,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4779 u112 112),Z7750,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1326,(R (R Z5546 u96 96) u112 112),Z1326,Z1326⟩,⟨Z2087,Z6789,Z2087,Z2087⟩,⟨(R u109 Z3150 109),Z7283,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z152,Z3543,Z7418,Z152⟩,⟨Z998,(R Z4974 u112 112),Z998,Z998⟩,⟨Z1530,(R Z5743 u112 112),Z1530,Z1530⟩,⟨(R u45 Z2331 45),(R Z6932 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z348,Z3758,Z7522,Z348⟩,⟨(R Z1142 u70 70),(R Z5283 u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1781,(R (R Z6038 u16 16) u70 70),Z1781,Z1781⟩,⟨(R u113 Z2617 113),(R Z7025 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4449 u90 90) u112 112),Z7648,(R u43 Z522 43)⟩,⟨Z1223,(R Z5429 u126 126),Z1223,Z1223⟩,⟨Z1986,(R Z6714 u70 70),Z1986,Z1986⟩,⟨(R u64 Z2857 64),Z7190,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4817,Z7783,(R u78 (R Z723 u70 70) 78)⟩,⟨Z1389,(R Z5582 u126 126),Z1389,Z1389⟩,⟨Z2155,Z6820,Z2155,Z2155⟩,⟨Z3319,(R Z7309 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7338 u16 16),(R u65 Z19 65)⟩,⟨(R u78 Z814 78),(R Z4859 u96 96),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1424,(R (R Z5627 u90 90) u112 112),Z1424,Z1424⟩,⟨(R u43 Z2223 43),Z6852,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R Z190 u84 84),Z3595,Z7444,(R Z190 u84 84)⟩,⟨Z1065,(R (R Z5019 u96 96) u126 126),Z1065,Z1065⟩,⟨Z1589,(R (R Z5777 u96 96) u126 126),Z1589,Z1589⟩,⟨(R u49 Z2496 49),(R Z6957 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3830,Z7567,(R Z379 u16 16)⟩,⟨(R Z1173 u55 55),(R Z5336 u84 84),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1862,(R Z6238 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2714 113),Z7070,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4596,Z7688,(R Z591 u16 16)⟩,⟨Z1279,Z5475,Z1279,Z1279⟩,⟨(R Z2044 u111 111),(R Z6748 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2928 113),Z7228,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7365 u16 16),(R u1 Z41 1)⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),(R Z4884 u112 112),(R (R (R Z931 u81 81) u84 84) u90 90),(R (R (R Z931 u81 81) u84 84) u90 90)⟩,⟨Z1489,(R (R Z5667 u96 96) u112 112),Z1489,Z1489⟩,⟨(R u43 Z2251 43),(R Z6892 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z263,Z3639,Z7468,Z263⟩,⟨Z1098,(R (R Z5203 u84 84) u112 112),Z1098,Z1098⟩,⟨(R u64 Z1632 64),(R Z5812 u126 126),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2524 49),(R Z6976 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z405 u70 70),Z4036,Z7593,(R Z405 u70 70)⟩,⟨(R u119 Z1189 119),(R Z5365 u84 84),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1887,Z6366,Z1887,Z1887⟩,⟨Z2770,Z7109,Z2770,Z2770⟩⟩,⟨⟨Z613,(R (R Z4704 u112 112) u126 126),Z7721,Z613⟩,⟨Z1314,(R (R Z5519 u90 90) u126 126),Z1314,Z1314⟩,⟨Z2064,(R Z6774 u16 16),Z2064,Z2064⟩,⟨(R u124 Z3094 124),Z7251,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z7403,(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z4943 u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1510,(R Z5710 u96 96),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R (R Z6918 u16 16) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z330,Z3688,Z7505,Z330⟩,⟨Z1114,(R Z5258 u96 96),Z1114,Z1114⟩,⟨Z1755,(R Z5858 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6997 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4337,Z7628,(R Z480 u14 14)⟩,⟨Z1211,(R (R Z5395 u84 84) u126 126),Z1211,Z1211⟩,⟨Z1949,Z6506,Z1949,Z1949⟩,⟨(R u119 Z2823 119),Z7150,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4790 u84 84),Z7759,(R u78 Z698 78)⟩,⟨Z1330,(R Z5557 u126 126),Z1330,Z1330⟩,⟨(R Z2096 u112 112),Z6796,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u64 Z3173 64),(R Z7295 u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨Z161,Z3553,Z7424,Z161⟩,⟨Z1002,(R Z4982 u90 90),Z1002,Z1002⟩,⟨(R Z1540 u14 14),(R Z5754 u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2337 45),(R Z6936 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z352,Z3762,Z7529,Z352⟩,⟨(R Z1146 u70 70),(R Z5296 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u43 Z1802 43),(R Z6058 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2651,(R Z7037 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z542 107),(R Z4476 u96 96),Z7654,(R u107 Z542 107)⟩,⟨Z1237,(R (R Z5438 u90 90) u112 112),Z1237,Z1237⟩,⟨(R Z1993 u70 70),(R Z6719 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2863 u55 55),Z7194,(R Z2863 u55 55),(R Z2863 u55 55)⟩⟩,⟨⟨(R Z748 u16 16),Z4822,Z7792,(R Z748 u16 16)⟩,⟨Z1397,(R (R Z5598 u90 90) u96 96),Z1397,Z1397⟩,⟨Z2178,Z6827,Z2178,Z2178⟩,⟨Z3326,(R Z7315 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7345 u16 16),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4863 u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1434,(R (R Z5636 u90 90) u126 126),Z1434,Z1434⟩,⟨(R u107 Z2228 107),Z6858,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z194,Z3608,Z7449,Z194⟩,⟨Z1071,(R Z5031 u112 112),Z1071,Z1071⟩,⟨(R u127 Z1611 127),Z5789,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2506 113),(R Z6962 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z387,Z3854,Z7571,Z387⟩,⟨Z1177,(R (R Z5343 u84 84) u90 90),Z1177,Z1177⟩,⟨Z1869,(R Z6266 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2725 113),Z7076,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z596,(R Z4616 u126 126),Z7695,Z596⟩,⟨Z1299,(R Z5489 u112 112),Z1299,Z1299⟩,⟨Z2052,Z6754,Z2052,Z2052⟩,⟨Z2964,Z7232,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨Z936,(R Z4894 u112 112),Z936,Z936⟩,⟨Z1494,(R Z5678 u126 126),Z1494,Z1494⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6903 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R Z271 u14 14),Z3653,Z7477,(R Z271 u14 14)⟩,⟨Z1102,(R Z5220 u126 126),Z1102,Z1102⟩,⟨(R u64 Z1640 64),(R Z5823 u112 112),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2528 49),(R Z6982 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u112 112),Z7599,(R u1 Z414 1)⟩,⟨(R u119 Z1193 119),(R (R Z5374 u84 84) u96 96),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u45 Z1892 45),Z6406,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2779,Z7116,Z2779,Z2779⟩⟩,⟨⟨Z617,Z4745,Z7734,Z617⟩,⟨Z1318,(R Z5530 u126 126),Z1318,Z1318⟩,⟨Z2068,Z6781,Z2068,Z2068⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7258,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,Z7407,(R u65 Z125 65)⟩,⟨Z990,(R (R Z4947 u84 84) u112 112),Z990,Z990⟩,⟨Z1518,(R (R Z5715 u96 96) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2323 109),(R (R Z6922 u16 16) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z334,Z3713,Z7510,Z334⟩,⟨Z1125,(R Z5269 u96 96),Z1125,Z1125⟩,⟨Z1770,Z5970,Z1770,Z1770⟩,⟨Z2575,(R Z7003 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z492 78),(R Z4384 u96 96),Z7637,(R u78 Z492 78)⟩,⟨Z1215,(R (R Z5406 u84 84) u126 126),Z1215,Z1215⟩,⟨Z1959,Z6586,Z1959,Z1959⟩,⟨(R u127 (R u119 Z2831 119) 127),(R Z7177 u16 16),(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z4794 u84 84) u112 112),Z7771,(R u78 Z710 78)⟩,⟨Z1365,Z5566,Z1365,Z1365⟩,⟨(R Z2101 u112 112),Z6801,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u127 (R u119 Z3252 119) 127),(R Z7299 u16 16),(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩⟩,⟨⟨⟨Z165,Z3564,Z7428,Z165⟩,⟨Z1006,Z4996,Z1006,Z1006⟩,⟨(R u78 Z1553 78),(R (R Z5759 u96 96) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6941 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z357,Z3773,Z7534,Z357⟩,⟨Z1150,(R (R Z5305 u112 112) u126 126),Z1150,Z1150⟩,⟨(R u107 Z1819 107),(R Z6086 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2659 124),Z7044,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4520,Z7660,(R u107 Z551 107)⟩,⟨(R Z1251 u96 96),(R Z5452 u126 126),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R Z2017 u55 55),(R Z6724 u70 70),(R Z2017 u55 55),(R Z2017 u55 55)⟩,⟨(R u119 Z2872 119),Z7198,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z756,(R Z4831 u90 90),Z7806,Z756⟩,⟨(R Z1408 u123 123),(R (R Z5608 u90 90) u96 96),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨Z2201,Z6833,Z2201,Z2201⟩,⟨Z3339,(R Z7321 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7353 u16 16),(R u65 Z30 65)⟩,⟨Z898,Z4870,Z898,Z898⟩,⟨Z1466,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z6867,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,Z7455,(R u1 Z213 1)⟩,⟨(R Z1089 u81 81),(R Z5040 u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u127 Z1616 127),(R Z5794 u126 126),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R u113 Z2512 113),(R Z6966 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z397,Z3873,Z7578,Z397⟩,⟨(R u119 Z1181 119),(R (R (R Z5347 u84 84) u90 90) u112 112),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1876,(R Z6286 u16 16),Z1876,Z1876⟩,⟨Z2749,Z7085,Z2749,Z2749⟩⟩,⟨⟨Z603,(R Z4656 u112 112),Z7705,Z603⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5497 u126 126),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2056,(R Z6764 u16 16),Z2056,Z2056⟩,⟨(R Z2972 u60 60),Z7238,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z7386 u16 16),(R u65 Z69 65)⟩,⟨Z958,Z4926,Z958,Z958⟩,⟨Z1498,(R Z5691 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2300 45),(R Z6907 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z302,Z3671,Z7491,Z302⟩,⟨Z1106,(R Z5230 u112 112),Z1106,Z1106⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5833 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6987 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4216 u96 96),Z7608,(R u65 Z446 65)⟩,⟨Z1203,(R (R Z5378 u84 84) u96 96),Z1203,Z1203⟩,⟨(R u109 Z1918 109),Z6426,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2785 u126 126),Z7122,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4768 u84 84),Z7739,(R u45 Z637 45)⟩,⟨Z1322,(R Z5542 u96 96),Z1322,Z1322⟩,⟨Z2079,Z6785,Z2079,Z2079⟩,⟨(R u45 Z3115 45),Z7270,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3538,Z7414,(R u65 Z130 65)⟩,⟨Z994,(R Z4961 u112 112),Z994,Z994⟩,⟨Z1523,(R Z5733 u112 112),Z1523,Z1523⟩,⟨(R u109 Z2327 109),(R (R Z6926 u16 16) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z341,Z3735,Z7515,Z341⟩,⟨Z1132,(R Z5273 u96 96),Z1132,Z1132⟩,⟨Z1776,Z6007,Z1776,Z1776⟩,⟨(R u113 Z2604 113),(R Z7012 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4432 u90 90) u96 96),Z7643,(R u78 Z503 78)⟩,⟨Z1219,(R Z5418 u90 90),Z1219,Z1219⟩,⟨Z1972,Z6658,Z1972,Z1972⟩,⟨(R u64 Z2851 64),(R Z7183 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4805,Z7777,(R u78 (R Z719 u70 70) 78)⟩,⟨Z1383,Z5573,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6812,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 Z3280 64),(R Z7303 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z174,Z3572,Z7434,Z174⟩,⟨Z1014,(R Z5007 u112 112),Z1014,Z1014⟩,⟨Z1574,(R Z5764 u96 96),Z1574,Z1574⟩,⟨(R u64 Z2452 64),(R Z6947 u70 70),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z365,Z3799,Z7544,Z365⟩,⟨Z1156,(R (R Z5325 u84 84) u126 126),Z1156,Z1156⟩,⟨Z1833,(R Z6170 u16 16),Z1833,Z1833⟩,⟨(R u124 Z2671 124),(R Z7056 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4556 u96 96),Z7668,(R u107 Z558 107)⟩,⟨Z1255,(R Z5464 u96 96),Z1255,Z1255⟩,⟨(R Z2022 u55 55),(R Z6729 u70 70),(R Z2022 u55 55),(R Z2022 u55 55)⟩,⟨Z2879,Z7205,Z2879,Z2879⟩⟩,⟨⟨(R Z772 u111 111),(R Z4839 u96 96),Z7825,(R Z772 u111 111)⟩,⟨(R Z1412 u123 123),(R (R (R Z5612 u90 90) u96 96) u112 112),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2205,Z6840,Z2205,Z2205⟩,⟨Z3359,(R Z7327 u16 16),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36874 ok36874)
