import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 116011228856368) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 134151828045866) (lf 1925315) (lf 1925315))) (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723149) (lf 7527172396562072010796) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458639373) (lf 855774098280972296) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 8707655926492527198244) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 13087801408) (lf 10268876947) (lf 10268876947)) (node (lf 11437233557518980268054) (lf 12885917760) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 123159329734856) (lf 1071946878649925644) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023667) (lf 1044939578966605872) (lf 2023667) (lf 2023667))) (node (node (lf 17044242358287) (lf 7600833261072361553944) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 1144024264971616328) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 1153011674090078222) (lf 1007643) (lf 1007643)) (lf 17249067201))) (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 7379562407478526738462) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 140753058463827) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 17181327410) (lf 15906709733) (lf 15906709733))) (node (node (lf 909820593553129611) (lf 3539327) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 26941189349415) (lf 17046683694) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472298815684) (lf 7231970428395444469768) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8523735143) (lf 1153052357497307172) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 139651802185806) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406036) (lf 882802288551657484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443580633) (lf 936853188714823740) (lf 16443580633) (lf 16443580633))) (node (node (lf 1351843) (lf 113259898847256) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 1004399483054063624) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 1044939576684904462) (lf 1810525) (lf 1810525)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1144001175227432990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 140746615259144) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 15973466222) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 1008913529518686238) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288719405) (lf 918844280247222318) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1153055654153191432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944113) (lf 1153029267886997542) (lf 7449944113) (lf 7449944113))) (node (node (lf 101715094446217) (lf 954870336271843392) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 954863184882860086) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728711) (lf 140750642249740) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 140753059168360) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026915284114751620) (lf 7379562404179991855128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 175926223011896) (lf 140751649488910) (lf 175926223011896) (lf 175926223011896)) (node (lf 778271) (lf 114359142055956) (lf 778271) (lf 778271)) (lf 3440927))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416811) (lf 6863008542915004121128) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 93467615510536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638012073) (lf 17181818990) (lf 15638012073) (lf 15638012073))) (node (node (lf 1225023082331226120) (lf 1597486) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11879678120) (lf 123157516910646) (lf 11879678120) (lf 11879678120)) (node (lf 5436448841) (lf 11811553292) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 1062953977073467434) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 86871619387416) (lf 1269899) (lf 1269899)) (node (lf 105016045559987) (lf 9371954898024021098554) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777877) (lf 96766553096206) (lf 1777877) (lf 1777877)) (node (lf 1720444884832141406) (lf 1153052362329145452) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1004399484933111844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 12752044070) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 1044957720908464176) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 103365904662576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130303739125925) (lf 8265060173910305767468) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 6789149491433807593480) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 7674692301558441803812) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408773) (lf 13691805772) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 1044926379994693644) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 1153035865627951152) (lf 17114783987) (lf 17114783987))) (node (node (lf 1288081172555022350) (lf 837753097467314200) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 68723839311917) (lf 1144026463994871884) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810635) (lf 7674611224670521081870) (lf 1810635) (lf 1810635)) (lf 3252619))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 128105521225897) (lf 8265006123018195828766) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486430125394151096454) (lf 639585914816921608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270128132100) (lf 13087473688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 864793387331960878) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 882809989696618504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 855780697364103206) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6715326495144419672198) (lf 100066497888310) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 15033401440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729111) (lf 1071953475719790604) (lf 729111) (lf 729111)) (node (lf 17248886969) (lf 8560226102284798001212) (lf 17248886969) (lf 17248886969))) (node (node (lf 1351717) (lf 139648178307096) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 122606955347980) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 7674728318260832927758) (lf 6241820749) (lf 6241820749)) (lf 3457297))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 1008898681950552104) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013061) (lf 6272532570977943535624) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 130855037943876) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739465) (lf 11274616867) (lf 1006739465) (lf 1006739465)) (node (lf 4362477615) (lf 1008919572671741998) (lf 4362477615) (lf 4362477615)) (node (lf 44535523156041) (lf 765690004797243404) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315529777) (lf 1153049059096592422) (lf 7315529777) (lf 7315529777))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639129) (lf 7379562422871689527354) (lf 12416639129) (lf 12416639129)) (node (lf 1630359) (lf 140751447654412) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 1153035866970128452) (lf 16846315707) (lf 16846315707))) (node (node (lf 56628540203047) (lf 8265006119719660945432) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691421881) (lf 14161412144) (lf 106115691421881) (lf 106115691421881)) (node (lf 1826975) (lf 93469494558756) (lf 1826975) (lf 1826975)) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3309933) (lf 40133852209157) (lf 40133852209157)) (node (lf 33538124898317) (lf 11543101484) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 103363220307976) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 8560036937906308562980) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 123158389325870) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 109963645616186) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223433) (lf 13153894412) (lf 6510223433) (lf 6510223433)) (node (lf 68727329415253) (lf 1153035865225297962) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550660251) (lf 7379409281792660979736) (lf 12550660251) (lf 12550660251)) (node (lf 138001394393267) (lf 918839885421969472) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 12751847438) (lf 15101272217) (lf 15101272217)) (lf 141304358985967)) (node (node (lf 57727112241189) (lf 7379472335485979164702) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 1062972118612672548) (lf 565315) (lf 565315)) (node (lf 876647) (lf 130853024677926) (lf 876647) (lf 876647)) (lf 3227955)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 819742001921966110) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670170696942895236) (lf 950373883201585212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 129754184122416) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 12482723886) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886871749) (lf 1153014972222357512) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1044939578161299492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 113263388508236) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 104465013489676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1153055656837546032) (lf 16577781943) (lf 16577781943))) (node (node (lf 999903581552459926) (lf 1008889885857529880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559227) (lf 9371954909019137376334) (lf 12953559227) (lf 12953559227)) (node (lf 1826971) (lf 7231916388498450808846) (lf 1826971) (lf 1826971)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 900806795214782494) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 765686706262343688) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 114361826410556) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497671) (lf 107212585271320) (lf 2080497671) (lf 2080497671)) (node (lf 61026049810447) (lf 1008908577555300398) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967751) (lf 1071961174046523400) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017663206) (lf 1153019372282200102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10330428896601853558792) (lf 900827140340645946) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 8264979114614571089974) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 1062952873400696844) (lf 778263) (lf 778263)) (node (lf 1153056760913395896) (lf 1153049060572987452) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10773348921001831055364) (lf 9371765728147973521432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9371810785588751548574) (lf 122608163454988) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101305037) (lf 1153035863346249742) (lf 15101305037) (lf 15101305037)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578930204834) (lf 105564391079976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 855762003652886536) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 130855843250256) (lf 7047028777) (lf 7047028777))) (node (node (lf 5435940873) (lf 1008913530189774888) (lf 5435940873) (lf 5435940873)) (node (lf 4362477613) (lf 1144037459110920238) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 936826793187459084) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260282928) (lf 855780697632538666) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 972878684850651272) (lf 1008922877850550356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 864793391358541882) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288981) (lf 1071986461069115404) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 1153055658179723332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120682653817520134) (lf 8265060162915189489688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 14161674320) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 114360215797796) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326245))) (node (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 127552476479496) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 7674611236765148987428) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 12215148598) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322978) (lf 123157785346106) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 15972810764) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662549) (lf 1153055656434892842) (lf 16443662549) (lf 16443662549))) (node (node (lf 14832607381) (lf 711652312329994264) (lf 14832607381) (lf 14832607381)) (node (lf 105015911211163) (lf 927847084676726848) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 130851414065166) (lf 761931) (lf 761931)) (lf 141304358887615)) (node (node (lf 31338833174537) (lf 900806791724908574) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 116011228774438) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 101166478721066) (lf 1925349) (lf 1925349)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 7822257243650597011486) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528711) (lf 129756533604460) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 12752142386) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 13825065006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990906280989769924) (lf 8560081958509419560968) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307833036972) (lf 1153035864822644772) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10671562903) (lf 1335420) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 139651667968076) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 1071950177184858124) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001705) (lf 7674692312553558081592) (lf 17249001705) (lf 17249001705))) (node (node (lf 303139) (lf 102264782405656) (lf 303139) (lf 303139)) (node (lf 106115691405495) (lf 950337595827666952) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056395) (lf 8781442890692871716878) (lf 2056395) (lf 2056395)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3490127) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 927828392979054622) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877768) (lf 936823494652559368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 17181409340) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842871013425166) (lf 954868679756480558) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131405532717199) (lf 1153035862943596552) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976937) (lf 1153024869840420902) (lf 7449976937) (lf 7449976937))) (node (node (lf 10330573028832560971784) (lf 1144021520219095098) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 864791192335286326) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 129755123646476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 140750643249220) (lf 2056315) (lf 2056315))) (node (node (lf 774711505958748292) (lf 7822257240352062128152) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1581121) (lf 17181597708) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 8781713106670514438158) (lf 1810637) (lf 1810637)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8781289765007005958152) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 130857453863016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219405) (lf 13087637548) (lf 5436219405) (lf 5436219405)) (node (lf 401449) (lf 109963377180726) (lf 401449) (lf 401449)) (node (lf 6510223439) (lf 9932275724) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 7674692304856976687146) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 139648916504700) (lf 3959676955) (lf 3959676955)) (node (lf 33539064422427) (lf 9371864826031473524794) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288921) (lf 81373390077966) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675216444) (lf 1153055658985029712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981128999074) (lf 9371873814539030609944) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197728433) (lf 2097235) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345441489) (lf 93469628776486) (lf 141302345441489) (lf 141302345441489)) (lf 3424553))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416781) (lf 123156845821996) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 17180983304) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 6936768495413189017636) (lf 16040943787) (lf 16040943787))) (node (node (lf 46730922074117) (lf 13087752250) (lf 46730922074117) (lf 46730922074117)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 846766893925957644) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800691) (lf 7674692308155511570480) (lf 8523800691) (lf 8523800691))) (node (node (lf 14765490330) (lf 9371702677753190219800) (lf 14765490330) (lf 14765490330)) (node (lf 9224227824150620029082) (lf 1144019866925105216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007699) (lf 855774098683625486) (lf 1007699) (lf 1007699)) (lf 9445881521099197104318)) (node (node (lf 26940786647049) (lf 86869740470302) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 950357389721616432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 114360618450986) (lf 1925351) (lf 1925351)) (lf 3359035))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 112160789856286) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 950373882396278832) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 17181261866) (lf 1925283) (lf 1925283))) (node (node (lf 900803497552822404) (lf 3449251) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 7600959372857044434988) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 1153018272636338212) (lf 8389501035) (lf 8389501035))) (node (node (lf 14295408787) (lf 13423108168) (lf 14295408787) (lf 14295408787)) (node (lf 11437512781245968695334) (lf 139650862661696) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 696403) (lf 140748494503948) (lf 696403) (lf 696403)) (node (lf 2089207) (lf 1062953977476120624) (lf 2089207) (lf 2089207))) (node (node (lf 10551960965571011592206) (lf 774702707113295896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026797) (lf 8265069198701746569292) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608356753915930) (lf 855775198195269646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248821441))) (node (node (node (lf 1597587) (lf 3408201) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 7527136360068471586846) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512007) (lf 140753058463839) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 12752191544) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167489035) (lf 878288798956634136) (lf 5167489035) (lf 5167489035)) (node (lf 26941189349391) (lf 837769590141796398) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 7674692286165279014920) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 1153055656032239652) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546503) (lf 878307492667850806) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322663) (lf 123159530176596) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 936845484885409804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580601) (lf 140750240579644) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 140200686117023) (lf 1044957718224109576) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 1062953975194419214) (lf 6510321749) (lf 6510321749)) (lf 3375377))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622626) (lf 94569274638376) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035271) (lf 78074452492296) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 2097342) (lf 15638257831) (lf 15638257831))) (node (node (lf 113259295359110) (lf 89620801880094) (lf 113259295359110) (lf 113259295359110)) (node (lf 35737416622121) (lf 109959484866606) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 9529573388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449747505) (lf 8560226090190170095654) (lf 7449747505) (lf 7449747505))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 1008906380411404342) (lf 12953526455) (lf 12953526455)) (node (lf 2023635) (lf 1044949469739221004) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 140753327603820) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368103) (lf 7527136356769936703512) (lf 1368103) (lf 1368103)) (node (lf 175926223011888) (lf 116011228626964) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843423) (lf 129752305074196) (lf 1843423) (lf 1843423)) (lf 3473695))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 8265006128515753967656) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 96766150443016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 17181868148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023082331209736) (lf 107214866432046) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12886352044) (lf 12214829110) (lf 12886352044) (lf 12886352044)) (node (lf 6510223437) (lf 12348489740) (lf 6510223437) (lf 6510223437)) (node (lf 16846315699) (lf 140750240432170) (lf 16846315699) (lf 16846315699))) (node (node (lf 1532059) (lf 6715326495137909162008) (lf 1532059) (lf 1532059)) (node (lf 105016045559979) (lf 1144016568390221882) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 97866064740366) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884832075870) (lf 1153055660864077932) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 26940786663461) (lf 6862945487022662680606) (lf 26940786663461) (lf 26940786663461)) (node (lf 1153027620231151792) (lf 1004406082002976804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564909264) (lf 114360350015526) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 10604216350) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670172896167502018) (lf 1071972721602969648) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 12752126000) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304812884139) (lf 927836089560449068) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 855775197792616456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 8707709969688055742500) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954846693886673028) (lf 13825761358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 123158724870216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 1071947978161569804) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 1153049059767681072) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014032031887) (lf 864774695634190360) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423172670715281452) (lf 954876379022393422) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 2056413) (lf 8560054940210190172174) (lf 2056413) (lf 2056413)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289417) (lf 864777998195752990) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 9126903816) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 130854232637496) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 900827138058944536) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 900822184887795758) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 936853185225162760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 7674638259462424887334) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 107214598537270) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680007) (lf 140749299908620) (lf 680007) (lf 680007)) (node (lf 17248755897) (lf 8707800054874742849596) (lf 17248755897) (lf 17248755897))) (node (node (lf 10773096719422698307588) (lf 6863008534118911098904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551833759) (lf 116010288283660) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369941) (lf 8560226076996030562318) (lf 8389369941) (lf 8389369941)) (lf 3490065))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 92367298609192) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 6493893499862860808200) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 17181474884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288457229) (lf 11275624488) (lf 3288457229) (lf 3288457229)) (node (lf 4362477615) (lf 113258019799086) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412365) (lf 792711602964119564) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047094321) (lf 1153051258119880742) (lf 7047094321) (lf 7047094321))) (node (node (lf 972878684850667668) (lf 1008916280780783688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526441) (lf 7527136375461634375738) (lf 12953526441) (lf 12953526441)) (node (lf 2023575) (lf 1062977062656868364) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 1153049061109858372) (lf 16846250171) (lf 16846250171))) (node (node (lf 88858040197222780681601030) (lf 864774699660869656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421873) (lf 14966718512) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 96768029491236) (lf 1843297) (lf 1843297)) (lf 3227941))) (node (node (node (lf 2751668233) (lf 3285391) (lf 2751668233) (lf 2751668233)) (node (lf 59927477723179) (lf 819749693805674540) (lf 59927477723179) (lf 59927477723179)) (node (lf 5302231115) (lf 12751798280) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 6494019616045590200356) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 10939760686) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 112162668904506) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 13959299084) (lf 6510223433) (lf 6510223433)) (node (lf 68727329300565) (lf 1153049059365027882) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12550627475) (lf 7526983234382605828120) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 9371864829330008408128) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777865) (lf 114358739402766) (lf 1777865) (lf 1777865)) (lf 141304358985919)) (node (node (lf 31339370061863) (lf 774706005648179230) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 140751649669156) (lf 581699) (lf 581699)) (node (lf 942183) (lf 17181229094) (lf 942183) (lf 942183)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 101716705222823) (lf 7084387480700872769566) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172895966150788) (lf 1004417078730031164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 130853695766576) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884133) (lf 12885426222) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 6789194527430081380360) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 1062953976670814244) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080563219) (lf 15033172003) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 116561923440716) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 936842186350477324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001717) (lf 936853188043735090) (lf 17249001717) (lf 17249001717))) (node (node (lf 999903581552459918) (lf 83571205586968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685107373) (lf 1144027563506499662) (lf 12685107373) (lf 12685107373)) (node (lf 1728715) (lf 7674638246268285353998) (lf 1728715) (lf 1728715)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3408207) (lf 4630618117) (lf 4630618117)) (node (lf 8560118005452542083208) (lf 8265060166213724373022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 792708304429219848) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 127555966140476) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 1144021517937393688) (lf 3154370575) (lf 3154370575)) (node (lf 61026049777679) (lf 102262903357486) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1098982771810795528) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407344877774) (lf 8560118003799113007142) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330573011789929414664) (lf 918841538850160698) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953558569) (lf 837769594571014198) (lf 35737953558569) (lf 35737953558569)) (node (lf 974919) (lf 140750105313292) (lf 974919) (lf 974919)) (node (lf 1108019664322756792) (lf 1153051259596275772) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10773348923200854310916) (lf 7084387477402337886232) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1144019871287689374) (lf 14161526796) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843421) (lf 8707908115977032499214) (lf 1843421) (lf 1843421)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1053936882281627786) (lf 109962437656616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 7674485120582419595272) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 134154378182736) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219407) (lf 11543085091) (lf 5436219407) (lf 5436219407)) (node (lf 401453) (lf 139646433460270) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 1044913185854963724) (lf 5436465225) (lf 5436465225)) (node (lf 1657385142991847472) (lf 7674638261661448142890) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1269787) (lf 116559172304980) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371810782835944980538) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 140753326931980) (lf 5973385289) (lf 5973385289)) (node (lf 68727329235005) (lf 1153049061915164752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 100616656707719) (lf 918817895189413912) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744817) (lf 14966980688) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457348688) (lf 127554355527716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162407))) (node (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 129751499767816) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 8707628904894762926116) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177395601554) (lf 12483264570) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 2097164) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443547861) (lf 7231952435987167510576) (lf 16443547861) (lf 16443547861))) (node (node (lf 12617728148) (lf 9371657641756916432920) (lf 12617728148) (lf 12617728148)) (node (lf 138001528610987) (lf 9371873836529263165504) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 134149948997646) (lf 1007709) (lf 1007709)) (lf 140204578824383)) (node (node (lf 57728185999399) (lf 918821190502826014) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1004399485335765034) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 103365502009386) (lf 1990885) (lf 1990885)) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 8264979101420431556638) (lf 101716705222821) (lf 101716705222821)) (node (lf 6912860231) (lf 130856045232238) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 114361155321906) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877965025450) (lf 14227767342) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1062963875027697860) (lf 855781794862481416) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307430383788) (lf 1153049058962374692) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268893319) (lf 1015875) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841239) (lf 116562057658446) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 140748897206284) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001657) (lf 1062953978012991544) (lf 17249001657) (lf 17249001657))) (node (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (node (lf 106115691405471) (lf 1004380791356112904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1153018271159943182) (lf 1663131) (lf 1663131)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 954849990743326750) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485861384) (lf 1044909887320064008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 13960200272) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955787) (lf 864780749256523806) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 1008911876090232878) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1153049057083326472) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976913) (lf 1071961176059789350) (lf 7449976913) (lf 7449976913))) (node (node (lf 84122774184073) (lf 900825489529700416) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405154423445192728) (lf 900819989354315830) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1777863) (lf 130854635290636) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 1044949475510779984) (lf 8523849851) (lf 8523849851))) (node (node (lf 1026915284316102818) (lf 8264979098121896673304) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222010417) (lf 17181696012) (lf 35738222010417) (lf 35738222010417)) (node (lf 794719) (lf 1153051256509267982) (lf 794719) (lf 794719)) (lf 3522841))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131685) (lf 123156577386536) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906121) (lf 855765302187819016) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 17181769832) (lf 15638241481) (lf 15638241481))) (node (node (lf 5436219401) (lf 376867) (lf 5436219401) (lf 5436219401)) (node (lf 532529) (lf 112162400469046) (lf 532529) (lf 532529)) (node (lf 663631) (lf 11006148620) (lf 663631) (lf 663631)) (node (lf 16577896691) (lf 8707709972986590625834) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644171) (lf 139651063988348) (lf 3959644171) (lf 3959644171)) (node (lf 67624059232299) (lf 927843786141843514) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973286937) (lf 90169483231246) (lf 5973286937) (lf 5973286937)) (node (lf 14020088513050138345532) (lf 1153051262549065832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035920284480454790) (lf 1008889887736987672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 141300197695665) (lf 2097363) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005191888) (lf 96768163708966) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162411))) (node (node (node (lf 110511187370117) (lf 3178869) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124849165) (lf 11543740460) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 855780697229885476) (lf 16846250155) (lf 16846250155))) (node (node (lf 1243006692703223812) (lf 12885426211) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772796967) (lf 113262583201856) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912791199944) (lf 104464610787340) (lf 114912791199944) (lf 114912791199944)) (node (lf 8523800679) (lf 8707709976285125509168) (lf 8523800679) (lf 8523800679))) (node (node (lf 120958896783508) (lf 94568200896536) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150619963546) (lf 8265060189303468556360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 7674584203072756809742) (lf 679963) (lf 679963)) (lf 9445881518900173848766)) (node (node (lf 57727649128485) (lf 100066161770526) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 950360688256548912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 127554758180906) (lf 1990887) (lf 1990887)) (lf 3391803))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 57728186064937) (lf 113260301500446) (lf 57728186064937) (lf 57728186064937)) (node (lf 125907571875973) (lf 1004417077924724784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 97868346441776) (lf 1990851) (lf 1990851))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915728511147) (lf 900814491796176940) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 1153011673687425032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 8781451909986754379812) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (node (lf 11437512781245968597014) (lf 112163608428616) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1745107) (lf 104464745021452) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 1071961176730878000) (lf 2023655) (lf 2023655))) (node (node (lf 1288081172555055126) (lf 9371720692151699734552) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 68723839311931) (lf 927853681746493516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 7674593210272011567118) (lf 1827037) (lf 1827037)) (lf 141304291655872))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 7600923336363444011038) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503843527) (lf 140753059438696) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 114361557975096) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167489029) (lf 107212584632344) (lf 5167489029) (lf 5167489029)) (node (lf 61026184060971) (lf 864791188308672558) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 8560136001704948105224) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 1153014974235623462) (lf 8523735087) (lf 8523735087))) (node (node (lf 12282224791) (lf 900827140072210486) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 14228095060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729159) (lf 1044931877552914444) (lf 729159) (lf 729159)) (node (lf 16443449529) (lf 7674728343549600366652) (lf 16443449529) (lf 16443449529))) (node (node (lf 1400995) (lf 123155503644696) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 140751649439752) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 1071961174449176590) (lf 6510321741) (lf 6510321741)) (lf 3408145))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 11274666024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 6051171642093026263048) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 114362363281476) (lf 16040911047) (lf 16040911047))) (node (node (lf 113260302033034) (lf 107212987924510) (lf 113260302033034) (lf 113260302033034)) (node (lf 3288719401) (lf 112158508154926) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092016033906830) (lf 738668406630367244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315726417) (lf 8707800042780114944038) (lf 7315726417) (lf 7315726417))) (node (node (lf 119309428007061) (lf 107215269625920) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107875993) (lf 9371954895824997842998) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 1062963868517138444) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 140753461821550) (lf 17114816747) (lf 17114816747))) (node (node (lf 30239724216359) (lf 7600923333064909127704) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926222979120) (lf 14161330214) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 6789194534027151147028) (lf 1827023) (lf 1827023)) (lf 3490079))) (node (node (node (lf 1677795335) (lf 3228009) (lf 1677795335) (lf 1677795335)) (node (lf 24741897609229) (lf 864783495753891880) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 97865662087176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 6494001601647080685604) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 105564055535662) (lf 1204243) (lf 1204243)) (node (lf 12886352040) (lf 139650191573046) (lf 12886352040) (lf 12886352040)) (node (lf 6510223437) (lf 12616957964) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 1153029268155433002) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 6862900447727854010392) (lf 10671579283) (lf 10671579283)) (node (lf 138001528627387) (lf 900825486912454720) (lf 138001528627387) (lf 138001528627387)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640414) (lf 1153055660998295662) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 31338833174565) (lf 756691607138664478) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 116011228758052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 843877) (lf 127554489745446) (lf 843877) (lf 843877)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 97318121824421) (lf 139648580960286) (lf 97318121824421) (lf 97318121824421)) (node (lf 7822338331541218279556) (lf 140752455073840) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 114361021104176) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 1144008871808827436) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 8560036922513145774088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 8781496945983028166692) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 13422788680) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 792726996127137804) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1153051258790969392) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 927825091356901400) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064114732) (lf 9371900865823608832078) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1810587) (lf 8781415869095107444750) (lf 1810587) (lf 1810587)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 9371810767442782191646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 738665108095467528) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 17181376568) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497675) (lf 918841536568459288) (lf 2080497675) (lf 2080497675)) (node (lf 25841409253391) (lf 918836583665713198) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1044939576282251272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773452495) (lf 8560081975002093977638) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301641) (lf 864793393975787578) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 17046683772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974931) (lf 140749836845068) (lf 974931) (lf 974931)) (node (lf 1153056760913527000) (lf 8781587031169715273788) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10773348923201055662114) (lf 8264961083723387158552) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 864796144299327646) (lf 122607358050316) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8389369933) (lf 8707800029585975410702) (lf 8389369933) (lf 8389369933)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 129204227498123) (lf 100066832859176) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455598217) (lf 6567680476157833232392) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 127557308317776) (lf 1908841) (lf 1908841))) (node (node (lf 5435940877) (lf 11274838056) (lf 5435940877) (lf 5435940877)) (node (lf 401455) (lf 1144030862041055278) (lf 401455) (lf 401455)) (node (lf 5436465229) (lf 846754799297871884) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 1153055656166457382) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7969822186296669536392) (lf 109964250021960) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 7600923351756606799930) (lf 12953526425) (lf 12953526425)) (node (lf 9076798002143725928598) (lf 1071984262045827084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1144052310303654074) (lf 1153051260133146692) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88859811120685952419553314) (lf 9371810764144247308312) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197744829) (lf 14161477688) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600517712) (lf 101166076067876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260709))) (node (node (node (lf 4899151881) (lf 3375473) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 107761266884616) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 6936741473815424745508) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 13087244334) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 663625) (lf 15570108428) (lf 663625) (lf 663625)) (node (lf 1675407238955417700) (lf 1153051258388316202) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12550627467) (lf 7600770210677578252312) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 7822347334334842257472) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 127552879132686) (lf 14564270233) (lf 14564270233)) (lf 141304358953199)) (node (node (lf 26940786663433) (lf 10603577374) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 140752454975524) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 96768432144426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 7379535385880762466334) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 1062972120223285308) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 134152230699056) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3359103) (lf 5033517067) (lf 5033517067)) (node (lf 846773498580123812) (lf 13422362670) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 130306155323589) (lf 6936768480020026228744) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233580) (lf 1071961175925571620) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3691241495) (lf 15033720928) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1044928579017981964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 140750240497714) (lf 16577896681) (lf 16577896681))) (node (node (lf 999903581552427150) (lf 1143997876691910680) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559213) (lf 1144030862041382996) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 8560081961807954444302) (lf 2056403) (lf 2056403)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123400) (lf 918821193724297246) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135164195684672269221896) (lf 846751500762972168) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9003074085041038983332) (lf 129754989428796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301854223) (lf 107212987285534) (lf 5301854223) (lf 5301854223)) (node (lf 11142049619144025096206) (lf 1144016568389681198) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 131405666967695) (lf 140750240153608) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017663182) (lf 1153022670817132582) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10330573028832560988180) (lf 1008913531397734458) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 9371783759039157452854) (lf 35737953558553) (lf 35737953558553)) (node (lf 581655) (lf 114361960628236) (lf 581655) (lf 581655)) (node (lf 1153056760108089528) (lf 936856487383924804) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 95119098552453) (lf 7379535382582227583000) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 14966833164) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 8781695092272004923406) (lf 14832804045) (lf 14832804045)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 8633913990596238000266) (lf 112161460944936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 8559928836122088685576) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 17181573200) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288440841) (lf 11544059948) (lf 3288440841) (lf 3288440841)) (node (lf 4362477609) (lf 102266795671606) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 1062927584632881164) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 8707655929791062081578) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 2080595987) (lf 116561319788628) (lf 2080595987) (lf 2080595987)) (node (lf 33539064487979) (lf 8265060181606887161914) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 140753461166092) (lf 5973385241) (lf 5973385241)) (node (lf 14020088513050675347548) (lf 1153051260938453072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005875314855) (lf 9371864807339775852568) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557171377) (lf 15839420524) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457315920) (lf 129753378816036) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211559))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538393350157) (lf 113261241024556) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 130851011411976) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 1153014974101405732) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 139650460008506) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 765702099425329164) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 8560118009296671146032) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14765211796) (lf 92369177608216) (lf 14765211796) (lf 14765211796)) (node (lf 7010609527555859234970) (lf 954868682440998976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761883) (lf 17181032462) (lf 761883) (lf 761883)) (lf 9445881521099734106334)) (node (node (lf 57727112241161) (lf 954849988058660894) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1004406082405629994) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 12752076842) (lf 1876163) (lf 1876163)) (lf 3211577)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 837756400431480862) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217785703672605851654) (lf 134154580115572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 129754318340146) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674276) (lf 15033172014) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815690) (lf 8560117987306438590472) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1957999) (lf 1153051257985663012) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 1597564) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 123159127523406) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 846773490995822604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248985321) (lf 1153035866164822072) (lf 17248985321) (lf 17248985321))) (node (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 140200686117051) (lf 1004392885984198664) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 7674692289463813898254) (lf 2056347) (lf 2056347)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 32438747488267) (lf 1008893186271871006) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912455614661) (lf 1062924286097981448) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 15570813032) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 878307491057238046) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416622125) (lf 105561438289966) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 1153051256106614792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976881) (lf 140750240399398) (lf 7449976881) (lf 7449976881))) (node (node (lf 101715094462613) (lf 918841539252813888) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511056563710617518104) (lf 918834387863830582) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2023641) (lf 17181425676) (lf 2023641) (lf 2023641)) (node (lf 8389615731) (lf 1062963874020294736) (lf 8389615731) (lf 8389615731))) (node (node (lf 8412490009117514285188) (lf 837753101896597528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187618913452080) (lf 950356287928270862) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 1153055654555844622) (lf 778319) (lf 778319)) (lf 3359007))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350187) (lf 11275305000) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769540) (lf 90169080578056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 130857722298476) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457404407816) (lf 1335342) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 106114751766697) (lf 113261912113206) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750395977) (lf 11140382732) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 1153024870108856362) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302683) (lf 6198817661073102192664) (lf 1302683) (lf 1302683)) (node (lf 11585104750433446281242) (lf 9371900854828492554298) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101272277) (lf 91268994875406) (lf 15101272277) (lf 15101272277)) (node (lf 14020088509751603462204) (lf 1153052362060709992) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8486322021408760414342) (lf 9371954879332323426328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118384) (lf 2097375) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 101166210285606) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195179))) (node (node (node (lf 110512261111941) (lf 3228021) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477723173) (lf 139649520484396) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 7674638258362913259556) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039678052057092) (lf 12886237248) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772698647) (lf 116561118134336) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329751244) (lf 936838887815544844) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800631) (lf 1153024870511509552) (lf 8523800631) (lf 8523800631))) (node (node (lf 14765490324) (lf 7379472332187444281368) (lf 14765490324) (lf 14765490324)) (node (lf 9224218816401005428890) (lf 918844283468480584) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 8560027918612425900046) (lf 1007691) (lf 1007691)) (lf 9408965512754617893054)) (node (node (lf 31338833158153) (lf 102265185058846) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 950362887279837232) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 129753781469226) (lf 1892547) (lf 1892547)) (lf 3178813))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 116558836432926) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 1044951123838697520) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 101166881374256) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577771) (lf 9371846803936382615596) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344237589254090412032012) (lf 6494001586253917896712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389500973) (lf 8560118002699601379364) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295441557) (lf 13691543628) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 113263120072776) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728707) (lf 936839987327189004) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 8707800048277673082928) (lf 2023607) (lf 2023607))) (node (node (lf 1288081172555055118) (lf 10200924184) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 68723570860077) (lf 1008918475039309900) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810643) (lf 8560036925811680657422) (lf 1810643) (lf 1810643)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 7822284265248361283614) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893165191) (lf 140753462091886) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 10939990040) (lf 5167751181) (lf 5167751181)) (node (lf 26941189316623) (lf 100063880069166) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 1153024867827154952) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974937) (lf 1062946276330831884) (lf 974937) (lf 974937)) (node (lf 17248887001) (lf 8560172059089269456956) (lf 17248887001) (lf 17248887001))) (node (node (lf 1466531) (lf 10201563160) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 122606552645644) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402717) (lf 140750240202766) (lf 8389402717) (lf 8389402717)) (lf 3440913))) (node (node (node (lf 882795696851320965) (lf 3359067) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 90068884532266470469812234) (lf 837761893560336424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128106595147913) (lf 6124958618387998687240) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015))) (node (node (lf 113260302033030) (lf 1144021518340046878) (lf 113260302033030) (lf 113260302033030)) (node (lf 3288719401) (lf 954876376337989678) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 747675606019325964) (lf 1712209) (lf 1712209)) (node (lf 7315726385) (lf 1153035864956862502) (lf 7315726385) (lf 7315726385))) (node (node (lf 828746454143238280) (lf 1144021520621748288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639145) (lf 1144014369366966326) (lf 12416639145) (lf 12416639145)) (node (lf 2023623) (lf 1071971067906097164) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 8707800059272789360708) (lf 17114816699) (lf 17114816699))) (node (node (lf 30239724199943) (lf 7822284261949826400280) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187618913452080) (lf 14161362986) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2089183) (lf 91270471270436) (lf 2089183) (lf 2089183)) (lf 3522847))) (node (node (node (lf 1677795333) (lf 3342697) (lf 1677795333) (lf 1677795333)) (node (lf 59926403964965) (lf 1144006672785571880) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443753096) (lf 101164197019656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 6789149506826970382372) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 107215269134382) (lf 3422724115) (lf 3422724115)) (node (lf 105564995944616) (lf 105565599039546) (lf 105564995944616) (lf 105564995944616)) (node (lf 663629) (lf 1556492) (lf 663629) (lf 663629)) (node (lf 2007157) (lf 8707800044979138199594) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 7084261376612771282968) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648939) (lf 7600977398250670227520) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843417) (lf 103363622961166) (lf 1843417) (lf 1843417)) (lf 14093884496544902529118)) (node (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620096901296) (lf 1044957720103157796) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 876645) (lf 129753513033766) (lf 876645) (lf 876645)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 6863008537417445982238) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 116011228872754) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 127555160834096) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 12214255662) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 1153012773199069192) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1153024869706203172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080579607) (lf 14228414548) (lf 2080579607) (lf 2080579607)) (node (lf 105015777091751) (lf 139651399532616) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 846770192460890124) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 1153052358302613552) (lf 17114783927) (lf 17114783927))) (node (node (lf 999886538786652302) (lf 954846689523777560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115557187757) (lf 1008919574550937678) (lf 106115557187757) (lf 106115557187757)) (node (lf 2056415) (lf 6936768483318561112078) (lf 2056415) (lf 2056415)) (lf 3326211))) (node (node (node (lf 4630585349) (lf 3539277) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 7527172388865490616350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 747672307484426248) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 12752224316) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 1008913529116033048) (lf 3154239499) (lf 3154239499)) (node (lf 61026049810471) (lf 954865381221548078) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1062953974791766024) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983758) (lf 1153018272770555942) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 31337759285257) (lf 878307492936286266) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 7822257256844736544822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 936852081955274764) (lf 679959) (lf 679959)) (node (lf 1153056760913526968) (lf 1153035866433257532) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88255274378863047984037892) (lf 819738703387082776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019871287689398) (lf 116011093688332) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305045) (lf 8781587005880947834894) (lf 15101305045) (lf 15101305045)) (lf 3178773))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 837764100167843978) (lf 102265856147496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906181) (lf 6936615357632695353352) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 129756331606096) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288457225) (lf 13087604776) (lf 3288457225) (lf 3288457225)) (node (lf 4362477613) (lf 123153624596526) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 104463134212108) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479536) (lf 6936768498711723900970) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 972878684850667656) (lf 112163273277516) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416524441) (lf 7822284280641524072506) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 140753058463756) (lf 1777753) (lf 1777753)) (node (lf 68727732084797) (lf 1153052359644790852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88859811084653856798556166) (lf 9371846792941266337816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691389105) (lf 1728702) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 103365099356196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309861))) (node (node (node (lf 4899282953) (lf 3408241) (lf 4899282953) (lf 4899282953)) (node (lf 33538393350181) (lf 102266124582956) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 114358336749576) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 855777398694952996) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 12214255651) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 116560715481146) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794705) (lf 15838576652) (lf 794705) (lf 794705)) (node (lf 1675403390463279188) (lf 1153052357899960362) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12684845205) (lf 8264852997332330070040) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276715) (lf 8265069192104676802624) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777817) (lf 129751902421006) (lf 1777817) (lf 1777817)) (lf 141304358953151)) (node (node (lf 57727649128487) (lf 864777994169073694) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630403) (lf 950356289538883622) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 97867943788586) (lf 1892581) (lf 1892581)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 7527109338470707314718) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 116011631624260) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 17181311024) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 13690830894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 7674638242969750470664) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 140750240383012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669479) (lf 13691224140) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1062942977795899404) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896633) (lf 1153035865762168882) (lf 16577896633) (lf 16577896633))) (node (node (lf 8191210140077751713934) (lf 100065759117336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565801365676) (lf 1144037459111149664) (lf 105565801365676) (lf 105565801365676)) (node (lf 1728667) (lf 8707655914397899292686) (lf 1728667) (lf 1728667)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034107016) (lf 8265069173412979130398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754491495030974873608) (lf 104462731542536) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449944167) (lf 130854501072956) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301985295) (lf 10940039198) (lf 5301985295) (lf 5301985295)) (node (lf 11142328842871013457934) (lf 927847081589604398) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 113813078204559) (lf 7674728314962298044424) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017630414) (lf 7674692302657953431590) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10330573028832560988168) (lf 107214866972730) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772715033) (lf 8265006136212335362102) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 127556100358156) (lf 974871) (lf 974871)) (node (lf 1153055660596461752) (lf 1044942878441013316) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 125905692598437) (lf 7527109335172172431384) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019321196298398) (lf 129757338238988) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810645) (lf 1153049057485979662) (lf 1810645) (lf 1810645)) (lf 3473689))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 1053944578863022218) (lf 113260972589096) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 8707502788712033533960) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 129757942218856) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435924489) (lf 11543273516) (lf 5435924489) (lf 5435924489)) (node (lf 4362477609) (lf 105565330604086) (lf 4362477609) (lf 4362477609)) (node (lf 6510223439) (lf 1071934784021839884) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 1153018273038991402) (lf 1990771) (lf 1990771))) (node (node (lf 2080595979) (lf 123158389555296) (lf 2080595979) (lf 2080595979)) (node (lf 67624059232307) (lf 918836586887086138) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510288969) (lf 140753863868428) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 1153052360450097232) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 819747502366670982) (lf 927825094444171288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 141300197728441) (lf 15973638254) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474257) (lf 17181212708) (lf 141302345474257) (lf 141302345474257)) (lf 3227943))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477755949) (lf 116559775957036) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 134149546344456) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 6789194542823244169252) (lf 16040943819) (lf 16040943819))) (node (node (lf 46730922074131) (lf 12483584058) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 109964048269376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556937) (lf 792723697592205324) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 9002839867066505691184) (lf 2023543) (lf 2023543))) (node (node (lf 120958896783508) (lf 756688308603781144) (lf 120958896783508) (lf 120958896783508)) (node (lf 9224227824150620029098) (lf 1008911877969543232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 680011) (lf 6493992582353198022670) (lf 680011) (lf 680011)) (lf 9445881521099733975230)) (node (node (lf 31339370061861) (lf 1008893184392413214) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412128261) (lf 140752455024682) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 107763548586026) (lf 1876131) (lf 1876131)) (lf 3277113)))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 9371783745845017919518) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 17181696190) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 130853829984306) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877965025444) (lf 1015854) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472097464516) (lf 855787292420702216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735147) (lf 9003083054849314373668) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671546515) (lf 17046986878) (lf 10671546515) (lf 10671546515)) (node (lf 135801968418983) (lf 13825441870) (lf 135801968418983) (lf 135801968418983)) (node (lf 8117540287063797563540) (lf 104465416192012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985273) (lf 1153051259327840312) (lf 17248985273) (lf 17248985273))) (node (node (lf 417827) (lf 112160387203096) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 950356287525617672) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 936853185627815950) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 9371954882630858309662) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595147973) (lf 1071931485486940168) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 15839248492) (lf 16040927463) (lf 16040927463))) (node (node (lf 86871016292486) (lf 918841536971112478) (lf 86871016292486) (lf 86871016292486)) (node (lf 3288719405) (lf 1144019866924613678) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 1153052355618258952) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944145) (lf 7674728331454972461094) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462601) (lf 927847087293972544) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405158271937216536) (lf 927841587118587958) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1777815) (lf 936856480001851404) (lf 1777815) (lf 1777815)) (node (lf 8389615675) (lf 140751448555600) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026913085091496068) (lf 9371783742546483036184) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187618913452080) (lf 1004417075643023374) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1040479) (lf 93468420816916) (lf 1040479) (lf 1040479)) (lf 3408159))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 139649252048936) (lf 26941055131661) (lf 26941055131661)) (node (lf 7969930299079227113608) (lf 91268592222216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 17181802604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023082331226124) (lf 548910) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105564995944616) (lf 116560447045686) (lf 105564995944616) (lf 105564995944616)) (node (lf 5436448841) (lf 11408850956) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 936853187506864170) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 711652307095502872) (lf 1269907) (lf 1269907)) (node (lf 11585104750433446215706) (lf 1008908579434659898) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564368585) (lf 93468018163726) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1153055660595642472) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981061849222) (lf 1143997876692549656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595545776) (lf 950356289404665892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214564942040) (lf 103365233573926) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3244331))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 819749698503360556) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 6789140484234552836104) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 8560081973902582349860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1243039678253408260) (lf 12885450816) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 65424767508519) (lf 123158187999296) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329751240) (lf 1062939679260966924) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986798647) (lf 936853187909517360) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 927851482723237960) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 8781388847497343172622) (lf 614427) (lf 614427)) (lf 17249067233)) (node (node (lf 57728185999397) (lf 105563719991326) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 1004406082808283184) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 130853293113386) (lf 1990891) (lf 1990891)) (lf 3195197))))))
set_option maxRecDepth 524288 in
private def p29251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222e2d9852091032234445875a90fb416c8304801a06a2252376c38d0dda2004440887ca157171c1d181910b3a1dda854c5bb02b2173c83dc84d112e043c83d50a78b8e0e8c7ba507da0fa1ef2852c4b50d65428e3a287430c1141be28487430dc91f163e2906f078542862e3874707521df2432c79f10ca194a290c5050a4114761fe851ca13f0454828509d8b4e16ec403884d11120f0c2e986c90eb5426e4079039030d42663108694a12f388c1dd8e0aa12b04947ba50938a0a1472848c85710a9423e07682ee9f033e0409a408b821e4142044c0890016022a846c747072d422e19a83c4a11314a42e8508786621cd2842c2cb0789420e39f83850eb142062b7814aa0ff1a943b150438b7e410a83ec897109941ee3de8184a0f317241cf81250321410e2e8884d112e1ef444a9042a07b15bc81e50478b7e411a83bc5b302ed1fc640987f0a0eb3ddc839c3c120e32154837c857101d20fe2e18567107d41b639d906b9eee4184834c84d20cf225c44a506582d217247bc8379023e0494179506387c61c7c1ee50618b7e1bf43b0505f874a04947bc505d8ab2174282dc895112e201c1e050478b4e40c4823888b0a4e223442785d0a0b304140808024a0af170c2d985dea0ab3e343ac5053911a222a828c5c102b2061241fc5b30f06177a411c43b107e2234411504f9f1a3dda826c56f20970d3481f50498a06154428a8f931eed411e2df873b20621d84822c88b111a2262821c1850a6e1d82820c7470e06171c3c0839d0eed40fe08c814a9f1b3e34445503d823a052a81dc0b501c140e642b87c4a06f1ef481ac897100d40ce08e870f065140c639d8758a05f04647bc469b8b861a6a816c5610e6106be01c81aea057157c2db851ea05316d41fe851ea04f19e43584ff98e8e1c3c3bb4649834619247fc50198346409c18b854d0c924062813c1a303b23e763828f9c81e317fc30180f105e91ee642b87b89feb190c7fa5025813a167a3fbc56b0a991f4e33982508bcb0f641cb41cb8ade1c0c399400183321fcc3fb888510d61f4c3e681cd0396179400081b09fcb069c7f247dd8cda0a72049c66b0562024c12247d58c86085c7f542ad809a0ab40cc87d5039e17942f481ad2022407a3eac1990fa61f5444288870f921f740d685e7203d408e02b854c900721ac40150218c7e1ac280fc093055a091280ec707203715ac3308732a033017c0ed5017821640562db8178a027026412950118fb61f22807c1a70dc60bca40dc84b1035403643087c8836706640d9500b834e17cc17947cb8f962204400838ca01318ec32946418c821822803c3cf05c940162118024a0070244054500187d2143c1fd4fff833218740d64ffd8abe15327fdc1990c2606ca7fcc05f03b93e76324854c8e6f010c7ce472f8e5e14f439b4865910221927fbc66d0d2905ae0b6816b00493fd602c81de9fe717fc35847878f0e00227f8c62d0d293dae0d08f6a8fcf125c248859e8f7722143f34795826e1e543dd47e98fd222043ef41bf8342189c0df4fef8c5a3fb60d081be88270fb4209487f80be153240cc63f0cc51e2e40c878b10fe1bba7f5c05903b53fa60eb81d9002a17e412b4fe78c6206ee0d081ba9fcb03b47e14861910a1f4a3ebc1a1008a18cc0df47898f121f5a3c8c5ed0f2221827f1c4b90b3d12ee1f7805b097619142144fe18d263f7e33786710b3d3f7633686b09fb7049c19641c1834218c436f81c1001e0bca7ecc7d5110e1f727e3c20d03423f640de85ef0be23f1a7ecc00b001a076c2fc82529faf19cc1294fd5834200340e04fd382c60de27e8c09104d20e2c12087db0ff93f3e0d081c09f9b1f9c44287f29f970fb4022863308213f260d0862703751f6e44287da9f8f076c00a8252894314fc196449b8942162424d48699f2e05ea346c68d015221a43d0c84b0f413f162db85209f871b7c17a41b9834206e27e0c1a1008a18cc0de4fbf91021f2a7dec67d013e095242ec78910ba17b27ddc0991f7319e4129469b8b5e15742ee46998d3217c434d4fb7833a013415681ce9f6b1e8c063c8970f7903160628015018d3ece0d3815f02c60bd27b1cf5f1ec61ae47b24fb182c23ebe04f859e9f5b026433982569f57170c282855d0a993ea60f781e319053e9e2e184f308e212fa7d2c15d031d3e262e28f88887f113c21f854c976b19e43594bb397662ed42a64fa386de0bdc2ff82569f4319ec1294f9f86fa1d2e3a587490c11119e0b3802488c3119c29d84609f3b0fb428d862f08253e660d08633038119de0598f988ceb19dc33a859e9f3711dc2cf867509893e664af80b712d93e5e0af816100493e562b6814e9f27213c7c8c88d107d3e3e0b380a09f1b2234427483988f213123c9c793107114c629b85310ec13e2e2e2841f08e213c425f4f89883e130a7c3c7470ef131966338c5f05f631927c2c7470dc60bd27c1cc87192607cc64c46b78cf2095a35ac6b70bf21ad27c0c7bd112e1eca7bfc70f07653df61a4856f029d3dee3b083778f8a215c44f4151849e094c0b1867b0cfa167a0a3c1510a7e051a1b5c36b013a09521bac3770b3a0dd27bcc16903213dde2dd85510b4617427bac15d03213dce08a81849ee3169427284869edf16ec27785590ba93db62d285bb09ca17362ac85cc9ed701040e04f6981da0bca7b3c199035d) (ReplayFast.packedGroup 6 0x458683485d0a2bf144c7c8884f0ba1457625590bd0ec5456e2898f91109e173a8acc79310ed455e2d990c2a2ab047c01251538e761d828a8c18f02d20eba8a7c6850da145362ac85d4a29714fc7d251498ad6198488bd11708c5451e1fa8e46a28b14e444d8766a287193439951418c5e103a89fc471097944f62b3913b8b66177289cc57f094d44de3098f66a26b173c7c98514a267047c07951318cea1aca3c6c78d103d44be3878776a25b18942074fdb83a63f6a7ccc0451f3144ae063884d0ba944a623584a4a22f151c39951138afa1d6a87bc6a50ec9437e35184a4a1531cec83f50498e0e1cca80fc33722253fa637387549fa300ec01f851e9f53049c7d1c0550a993e6e2039092912f16bc2ed488d82420092443c4cd0d0a121425288311051221608e90f6910716f488b47bd8b761ef243ac19d1fa105460d2815090d71bf486f48678ab242a242fc5a32091216e2e28f9a90af069c7d141af8c3e06ba424c1a51fd11f4e0d287d2908f066c80f45e585221792415c1ed1f51061e2e081868bab16ec2ea42e9833e0ba20e7c19b039d07360cd81cc848b06741224241833a0902123c19d048d090e0ce824287f30fa41fc43fb87d20fea0d6c1990359129e2de84a68a2b140c28a45118a0614422e9c5bb0ba51d862df8760830717040c141898b8206223b1c5bf0ec51d9e2df8766895b16f425644ab8b7a12aa252c5bd094912a62de84a8836306640d841ab833206aa3d5c8570f55209e42b8826902f221c40b47ff910e1ffa3d4c8750f5114e644185388fb3220c3ec478f911a1e3a402c88d1055160e44b85828ff3225c3fc47e1912e1f8220ec805083921164028866903b201440e47b190d61ec22f6c8850bd91e1e44287868bdb216c2f6481f90be17b22c1c8470b051e3e42485828a73211429c441d903e1072004c78f0011449e3a081591ef5449631d81d18336074283dc5bb20f506162e081848b9f16ec2e7451d8abe16d428e512382ba04640c847658b7e1d92878c56f21e140f61a4903ca11f069c847502f8b9240ba815c50520553fd60d18ff4812706740495013834a404a80ec34720393fae0d18fea9f4b17247d24fad834a3eb27e1c1a71f8544263238bb49f4306947d04f878b8e3e1a41cc5c510713e160d38f848d6f069435b440b87da102a208c3ed08211b9628486e486d706941b540f38a1603ca0dec1a1037907760d181dc83bf068c0ef424f834a093a2f0c5c30bc1177e2e185de8bbb170c2ee45db8b86176a0edc1a303b507660d181d883af068c0eb45238a0a148a28fc5050a3d11ee1f8847a881b0fb4206440f87da103a25fc5c5097d178e2e185e288530fbc2144257834a095a128c1a504a109560d2825484a7069412944c18b8a130225ec5c50979130e2e284c2898b1714262477d8b8e1df23bac5c70ee91de62e3877885eb069c17a42f7834e0bda179c1a705e50bbe0d382ee85e3069c1784f69834e3da27bec11d1ef906562e48194831f17240c741918b9206420c9c5c903251dde2e387768ef7171c3bd50d78aca4422837c3a521ad1c26384906e8fab068c3ea4fbd834a3ef27e3c2831f8d44860129059022e052288fc03f093144761c08178a23703d40ba41978b92065a7bac5c91ee944662dc8174a22f060c2bf84a6a22b005c0855113822217362ac85bb026e416c2e651118ab21e547bb510f88e212723cac79510b142562e383ab212944362e2841f0a99442e223854ca213170c2d884f70bb9441e16c86d2905b215c416481390262242882c6e70e5d440e08c8f788ba316ec2e851018b82043c0c250ff90020f1287ec801077d43ee40383c2904b220c41250f9a0b604c244ac8970b7e22543b04fe59fca1cca87bc7070ade38345e490b91ef943d63a09060a087410c879c5290a4e3dea878c70706921cd2877c50b0a99144e2818512a19b170486650ed90da1b4a425c7030e611e36004884b0f1941762e0905c9f7306947dc4ff9821e04d27b9c5c71ff121062e08f729027215c42047ad90261eb27ebc33912f520c644b8830827306947eb4131827214a409850eba0ce21b2874c7b51015439e294852706091476282851ca053141481450e590b220441e3487390ea21ca7ddc70f1f764282871c2c30789438640383c49f073ab41048f828fcb204c3f250df838a0c1286ec2b9113a1f8e43a87e2a137170416480b321360f0a86dd05310113eee3a383a702d23eec86b4f7b8b7e3dea86cc0f50265435e2e4812502d2065a86ac4710b3d42e6222854c864f16ec2d3873b21710c96192854b064d3dee7bd8184a1a7041c08e8563029543462c5858d06f1417e2e4905ea19f0e141e04ff9874e3fe2866c185219740dc1e250c9896a0312863c8010785431635c8754a1873e5c0ba47fb911a1fea3f5c8970fd5210e44b88430a714306384870d0c113f162828fc4a17f160483048119026204285ec89d106f21d441b50bb80da04da85cc76120d217427ddcfbb06f53de62e483a91ef141fe2df907ea16f0e641c883dca0f3057483c50b58a12167a859c06d18c542c639d9060a15f14d4099508980da04ca42ac5c910a941ee2ab84eb0b9d21561cd8f788f7b201c407889710ae1ef442a90890309417683d905c8f8f204c3e347ed91061fb2856c13520b721443dac8830f6940d638287010c11)) (q (ReplayFast.packedGroup 6 0x3962979c1070a3d4b4612b8294990f21cc4294c7b990e07ec0f7820718f5321e968820103d2321a968d2d118f94b869708e751a3609ec76e52e1a5c209a41318d02a5c34b8474752f1a5e23a241328d2ea5e309a41318cfca5df3b64689827b1ce14bb6679827b1bad4b6e97692db1a1e099c67c52db84da4b6a976cd311d16099476d52eba5d609a413d8e72a5d7345c1318cfea5d3006400d90c0a5cf0d5477151358aa244d2972c7ad10b148ae2a8922aa5c713cc2ed52e19a66099476e52df99be098c66d52dd9d1234bc1388ef8a5b709fc73652d99d06340c13c8e9ca5af08ec70152d5953a08ec57852d38cf20942968c1f51cc94b3e10e81b8a59b18b47b552cb8c5a06ea964c5af0aba177a386c7790ef61c3485152c78b4a173a962c5a509c6173a961c0bd01760092911c0cf1ae90fee91183faa583068c0d08230a57f010429152bd8082011428f52bb8bfa180435952b98be21aca95bc1df0e1a191c3be52b58b6e424a90cd2190ba14ace2d385a5162d47c6959868723e14ace58b92b18d1229ea957c3fd08bd4ab62d385cea557069c0d2837511ed4aa63e188370f82170405a84170a7215dc25352a782c605e2952c57d09494a8e17886e30dc21dda950c58b0b1a0dea94fcf9d03bd40a62af9028a4db16dc93642a7854e37a20bec5b7021205f294ec15d02f1468e1bd91a306e940567cb901488cf49ec0ca81930246119a94dc5b7253305740ba417382e616340be52978e7e1d6294ac5590ba14a4e78480d51a914a461c883e2a51f17cc178528d908a1f42945c5b902ed4a263a08894a50f3814704928586aa37b2941c16903254a0629f854908c5483e9078840a4ff09cc73751338dfa0c9a356c6ad07f105960b29132a4fb047c42a527b823e3dd293cc15d02ed49de25a84fca4eb11ac25452738d461d928aac12322a9437e26f846b082e437a5c6cb8d0d4e2b32855c53d0a7e42aa0c8c58d0b160e8c0c8927187461dda937c6850e7e1d6a90ed21d030549b60b1839102ed467620b919ca4d71d143be52699f7e1e7a933c68b0eb5499614a8fad053d497e92f926724ca3b3c13d8d0ca4cf096c138826f1a1d499613182651a39497e92f8e7919ee09a4735525fa4be33d413a8e6ca4c7096c139826f1db5498613182671df5497e12f825d19f149760748128a22b002c88a525b808249663188fcea4af1a947a25255801a00740854f81821e3e0488052538086104a8cec06d233911563b290690b9d110e22a84430a9949462d18514a49f137c411524d8b461544923524b89e21262924c4e31129491e37e8895912a173a922c5c90b8e0eda856d0ad1ed9490e0888134a4830fd4289523fa122173a91ec6e11ed148ee36f8f689f430de47d08374a47300341295237849618223f8c7f1114148d62b285dea4670e040bb52319986310c06a8d60a45f13bc2e9522d80fe0d1408e8f94a057058c8fd4403880604248154895912a2132915d07d242148a64288f76a44f00340415225a0a61d62911c81d0011488616686a50da5487e04c80248f230b3407040658f2201940044ff18ce63fc290ed1830955486e7bb9219a2f6213290bc3f10b3d485603780e0a42721643d680e0a423168c2e7520fa0fa3dda906c3770ec9431628790c4a4170b34904c0b301c1481e31f90a2a40b02cc0c4520382b221340638840a40319f404f8252a17f05640c347ef8fde1fb481c889b217d47fe0ac8741208547f6336860890971e04425481f903e206c1fc51f9801a47e28fdc74706f147e62dc8868a3ef198439a51f5816a060a8f9c5b90b3d47c63428a72a3df01ac888501f80d6407a8f6c3f903661ab640e87d08d571ab43558608a3d7059c05d818ea3d31a8c39d91e7a0ce1d8a8f2c4290a99478e08a9126a3c31cfc2c151dfa12217428eec11b0109224e3d68892a3b71d1c3be51d981ea05328ebc11d029d475620f84bca3a701cc08d8148a3a315f424551918d0a464424251cf9122473684885d2a39714f42a58148a393152c0a551c78b3612728e2c4172251470e2d1855109ba0fd48ad51c1a0fa173a8dfc7030ee91b9617686e48cbb19743044f478d0a0fd47a351bd8c66104a8ddc3f322bd46e67268de303d237428dbc54b029d46d641b8852a36704640a751b1823644828d7c6a3235b12ac25485350afe060a8d5c41f09f946a683388310e761a8c3b385330955469e41b889d0ec9208e1fa85a91046144a8d2c69d0ecd468e3718f688a2314444098754a28b16fc08886fd228945e68bc889ca34312948cfd0bd0ecd467608780b50266220e3da8882a33702f47d25199904a10ea8cbc5b302f106462a58190a32b105c05a8883104a10e2857c43b0872143c8575193891646462be8754a31f049438783ab0651192e0ea87110c9546363838734a31700fc04151898e1e0eac3be5187809e020a8c2c3a90e8e1dda8c1c8370f85460639d8766a2ff151c39a517d8afa1d9a8bdc0c720ce42fe85f8840912f157444b5179906e12a28bbc169032d45d601d80829f7302647dc48838f8220d444147938f2622428b3d16720c145ce29a8434a2e31a0436844b98cea12e423d516f8d4e02dc6d7516d88ea12628b5c03f081945a6239859e911b049c4465167913e40e40c45165818e21342e84f939f2614428b1c84d018e060a861c5b92185) (ReplayFast.packedGroup 6 0x1c2c17a542f86960b741f351bd808a46f2a16c06d18f150ae07b878ca85301047f654278be217cc3a6542581da0bd2a11c4270a994d4e0eb81d900ba3e728a0c55d111645049a95421889a3f44207541f8d12507616980a71a4d506e1e78e42a833027c12b4ffd88463ff2a0bc67304a912361ca8698891312242b8848ca71f4e3c447512d889644b2a0ac0ed0651504e0b1874706f5504605982cd01bd503e31586710d2550363398692a81717e434954098ce6095aa03c0410215488e63c92231c2d50163a88f5aa80702d42535401809e02029ffc3a1225d4ff67148dc3025e31ca090c325065a048417a422f845e4f5411b431d821e47d218dc31d063615329fdc2cd1321148e314862b0a454fe62f985ff0d254fde1608a9ca3c317048f053f588d6132c35492fd0ec94fce3168fcea7e309241bd46318c623fb29f7c0c708394fb621384c4a7d716dc2cf53e984763b5a9f3c39502e54f960368b3a894314f425053e38d16029c24553e1821e4812856c111215946ae23191ab08c14f7e05584c4a7bb18ac9294f9389ba0fd47c985cea7b71304262841f0a014f66314926ba61a49ac34953d78b8e1d1c7d7837aa7ab014c0ef539d8ac64e729e9c0b3030d4f4611d835ea79f15642d293cd9ff24f2e82d9294a79316040c353c782c60e4c0bc53c585961a9c1df86d3278721cc4065275877e436c3ab515989ce1a9c93a9159229d49d63539274a78316b41c28f2b21b60f0a9dfc00b001a02fa865c0b3219606229dec46b016a060c8c184a6a7770b5c1688a42a3a315cc8e853b98206042401253b78d0a1d5a9dac385070629ea9d9ce8124c23b529d8c16102f14ebe1f785070a994eb634486d0a36314fc8d844f9884e13e2079c11701e5472629e91c8a757162c2ce8174a753058423c80a0a74f069c0d1832aa74b150c28482f506553c5e7748f1706aa3cba2d4c5030b521e3a9d1c6a30eca42f493a51e182b24782461c8c3118a00929d0c11b00ea05229cfd0eb0da14e760838fc4a737159427a85dca73314ec2ee52418b5249025cdc0cb173549be2d6926ea49f154c9275167822a459a411c55310454c6e0ff931aa72f1bf487b51358b4644d2930c25b24c1107608a920487d70fac20e53898b8e4e229a8c62f26a14b8e2d892e286430174190531980a24c627c7c4791f1d4b3e01e92cea2db026412741af8b7245b20ccc199035d4e5637085ff0bf61acc371877ca2b715442d1915a90ab046442a53538aba4d4a952c6a3254a1d8a9c9c7c5030d4e4683d84e910a64e3e43986d49ffb14147fe452f818e170439f905102b214bc2c144b98b3e026c25c488788d616b4443538d82d2063a9c5c06d0f214e2628383ef0ade4e1e381854c9e570e149374ee79dce3c1c12e8f2aa70b16e40bc53838c0217d434a9370a47f48fc44853818ac24ad29b8c5b926e14dfe44c90530ea94bce2db92f2a6fb15742d79092a6f7159c9bcc5b10bbd4dde1a687030f023a42409c8130ead4dd63a6859ea6e70d342b7884aa6e30fb41f8849ea6c71ac426252f1843a06f263dc6a3016a36d2415cc7b26c620ac73481f919194a069408f94a5df4bc4977536fa57646fa9b6c76126d714dc0c2536980d617329b3c1a925b609f4975437186e2167a9adc70f26b54d962b884a8a5e7158c979536398f6326473f81e71d594d862b085b70a3d4d7e2b0851ea6bb15bc28383ef0e0e4d6e08e854ca6b30d34840522ba45606129abcfcf05ba3fb29aad30d0d2619bc3ba514f89ce453a9a9c5af0a3d4d4628d84108cbb195c32e475d85a64d323abc7570ae61d729a6c6870da14c762d9931c97c715cc2c0905c91db23ac4768608976f02dc51c4ba797c62ec45d3827d176d2f860d381a506f92e765ce8be0a5ff069412a8601004941b62d291fe982b43947bb4bf797ee09945dd4be98c8607625f3c21926992f8e5f1827f04f630525f1cbe305022fa25d1c5c70b861e125cecb9d174607e45f34b9d83f62e724dcc9b920da26fa604c46b0e764bfa5f0cbe117420804604534f8db2039c174534d8c86014c0ee534b8cd209125cec20717394d263518acaa68f191c0ec534580b2075a9a1c0b5156d4d0601d8084a67f014c0ed532f80a62efe32181da973717142e180d501b22e6c9978bbea3c71bf48f1532da01a4cb299ec5a723fd4cee39d9042a6730ecc194532b80964caa99bc21500a64cd632381daa667171c2e483b2a663012c0e8532f88b213fa996c04d05664cae31e81cea6531a3c30453279f6e3f64049532581321ada991c5d30baa15c429284a6a423154490853218b8a171c35a531f806206aa98ec5690bbd3a462b7873486070c0c0ff81fd19590c0e748820919010c06181853706014c6e0fd82011925021e2b5856f010d4c6609d925ca62f00b47b353158cda191c852531380623d9a988c6a90ec54c3e20b84d1094d0c862a587750eee191c19081dea61b19b43494f8f81763e3a985c4530c4a00fc20851178ad6445a984c6210c521cb2075c55709a2173a04bc0eb012e0092983c2ab05663aaa982c55725594c0e2ab85d4a6031d0483f52ff89ae1a8c97e87670a4e14cc2e791b509494bf644e889f106e424425285250b9d4bee08392f98b6e05d297bcd1d1cf209fc77d52f5807e1894229840e8d2f19cc31682890d2d396672e8e130d8e))) (q (q (ReplayFast.packedGroup 6 0x470627291c10839558e0ae839102f15586387877ca2fb12ac254853322f90bae1758309004a06d4118555f9ee61c3c12b867b0ee9467e0c481870a6a14dc2bf8581233e12b275dc1c51d7555763a38774aab7058c80b555980521834241955788620fe2aaac36f0d6d554e14493f2aaa3015c02d854d028a158488a554f85de0bc400b85fb03bd553607c9396aa970d347485549a18e42c2aa3c5670efe177a872c2db21ca48baaa2c6a31c25404e3399012aa87053c1ee954180a608540ed553f823a54f63838349274d195632d8655214543ce0ac874121e61752a93d067018e549aa9dc6a316a5530e0c481870a52530a8d6c831018e46b290ac2d5242950662d385d2a307136489cd139109a460aa07c5a729093e6e37985611f3544ae895808aa4a3154492846e58e161b92248c491281d49062a992408cfb19f4a0c50af8ab642ba442cbcb110954e62d3933aa5531354954501582fa4052832d4a520c93cae2d68f2aaa6f0b4c07055358a661d9aa99c4730cfd548e36f86f4a34b0b6432880e1087202ac20a8533234a1312a2ec0ad28b954662d38b0ca2ff14ec8bf536d82b2419c063874126d9500e19883c4a793031c9e49518a30702d426c95230baa15d42b88525030e460ca0153c981664f22a98c2c901660ae2a97cf77164954b6a458858aa5745eca8b5529a61600fc208862f0e65549e0c381890b0214c2a92c4eb2605548e26c85d322722132a90c16307264a2aa8fc3c32272201a912c581244a2022a8ec6512721546e14d8fef0529546683380c70a62481267cc27919f1545e42685d2aa2b107483e85d2aa27008c009810aa0b7416c09955118c521bd2a87c73b0eb5364e66880d51b254a963b28533254954368489474a79b1ecc3da80c710a24f32a85d0692621542621284beaa0f0cdc43553ed88e24fb2a7fc06b29fd5416277901eaa071a945f18763113e54068489039279b4a542ba91009ef7156408786fd24322f8c2ba8f7aa39b15649e640f9a39a227a034c06901f204caa7fc337026d44e641880c7016a06240c38535227153f60878188a9f71564a3a54f98b462c4aa7bd1ff165953d60648cb4a2cb16948b294caa3231b9c8c854f388ea028290bc507242d53c62d3875aa9df02d458f54ed89de1752a75c49f093611c427f50318b4e40c2a74c16302f5539e23884c0a8b7058ca2d54e58e7e524e2d394751f1a1d6aa42c73f0d0e524a86ac3832909147e2e290d48813102428f54e3883a2cd2523c41d148d46be05a91aea9c3107455054df9e5e1d447aa54dd883a2b4a8c8c3f32321536e34e86d0a9b3151c03054d7902e218a8d6c0b52359535611d82c11dad45c623884f1298e127434e9170a9a702cc9c554d18d0e533e16986d4a99b16e4348829f0c66127a88fd11f02f5532e0ac93d2a99301bc21c54c788e213c48ea54c580da038285ac6090e9642d2a61c5750b9d530638783a10ef5510ea218498a97f1a8c8d39128a7eb16949fa51b7820e051a29ec53d236d15e626f90df0d4611ac20b8835234215e429c54bd82c62f828e9c56323a6147c2048024a6a3010c9a854bb83a60182a5cc27f1c2152de4079091260552d63de83c2a9672c648e18b269f033e047fc85752795477e8ef880ea96301040dc54af98f2375c0f38deaa95b04540c454ab990e1b4aa54c0c720a1529e72a87711c75425e84b8e2ea94b069c0d28374a947010431854a180b20772a4cc62b0c52424a269c4d3082e02e4a4c549f8bf21a521b5c67306d5447e2dc859b223e3e5aa4ec59b02f1526e3018694a9331a9c90e54978fae127aa4ac6a7056d524e1c3875aa047016c811505d8b4e41729e6c5a7279946462d6919090f7045486645ed8bda21eaa48cfb501c1523e16480e0a91b13ac071548b90220f0aa44c2db078503ee3d780faa90f0e24a42c2cf078551161c08172a38b187c0d947c585a20f1a242c485288a1d520c2c7c50309132626491c4a9070cc4869548187fa4bcaa3fc7bd28f94e662d884f3273244faa3ec2cb07854e4e16d80b5272548261649208a8f741c4a3a547989e61772a3bc163270951d62d385d0a8e70b449a651d189621532345c68b014e47449335471a1362a72a37c5ad0eb615f4242546d90e6223a25dc4bb0a9951ae16b83c6894f11ac253546981662a72a31c0b516394e8638783a723b5100e2b6810708064e8497983ed28c5519e86d83bea8cb0e4c0b954639f2e4bea933c5ad0712499a4c6c0b3016a26329d6c2d1275951864158a42a8bf0b6c9e0447b8cfa11eaa2ec0b10f0d129e26784a6a8b70e4c0bb430b86161532445c55d111540161f79004a8b30e2453e5193900a414c8c954578f460382a2ac2490535514e169945185c63842a27c0a71aa55136315862108b9512e40583c4a8931ea4070544789ce029c344848a8a57170429553bd8e1e1dd2295c46b016a133c9de81830a561efe3c787bea88b0fcc373937c9f5f1cec39f8b5282a33ebc0a845a988d616a2524c2cb05ae2922440c8090b022202a21c59b02f5432e16490caa88320c4256543f85962a72a1ec6b7283250ee0b0859ea873164c262540b8bde502a9bac6050c020fc49ba447987e211e482c4fa982c2165c08e93a7275e3ea482c53638bfa0fbc30083f126c550de08e832ca86b0a1c34c5433809e02faa18c32d064a) (ReplayFast.packedGroup 6 0x16ac8ac86a70e7e2c6486b9529161e127c20b868109561e4c3ad4bfb8e0e42a4352889d0fc621cc15c86d3038619341958fc30e652fbe41f95d3098e16ccaea815d17de2b945478ad72c7e42a4352889d02f221cc1c9947314d92fbe08c8fa50ad2591c0a7804f207e05fc9ad883f0b665754891815d0b9205e4b24963f20b20d941b0839301360b8c2cf85430a12592c5f7960f05a22fe61658a6897df2fec5fc82fb17dd592eaf681deac9305742e485072b0e0d949ba5647907e574c2d995d5263a04647d2912302ba1ca41a7963f200e58c49a29421020a05040bc8393037220ac5288a5f148a4eec3528e12a84316cc94c5077907e574c08c8fa50156057447e953d11e242c4a1088a101ea2044840907706620d3c1c083bf05aa232aa10c4c70dfa42c444c889d1f2220dca10890b27461a8c48384ab21ae105c481542189e613d4483924112054d6e08385b30ad250840a5903f08124d6a874d0e9026146163819184ac671984b1956458e06406ab21c03d028d5236036948ca8971ed4a255641a73a1c7ca10563f8b66551cae747ab8f56203ab1ec52928e958ee2f7863f0dea1cb2b1cc56b2219579e2d284cb2bcd57d61c895f49dbb3b3c1e98edcab6716e4ad95637879a0f2c76b5635a362053ab19c56b08c958c625a86b4ac5f16e49e355b78b72527424f5557a5424a9a223c54d088e053a7dbc1a703460c922f5c6112aad0ba60b4874707520dea003c00700060bec17485eb03a1211e31e866b055e56da2f4c8610fb63edc2f488469b5336a46d54cbf997e3d742188f4e9b53314c2188da8ac5b1884349562b870a51f2b14c7852059589e38383490ade43c439886232a45589603f8f94aafb0b14abe5623858e1a9c15c519b8236466a87cd0f90ba1588627e851d09fd587e71f86b91c815876505838513f9586e93480a8ac33142417a5617870a2bbab0ac1191f49584e08e832d029e052c9a0c0532681584616c8a50ac1f0b3454952a9a552060ab06c5930141582e9dd82d314e1582604d80c2ac0333840648c62a7c716b49f14f019e023c1435c8f02a6b722dc45c9600917b171c9ad48bb82ba22f445d8f96ac0f046c7d15603ac06372ab02c26d1cd5527e2f7949eac0737b41328ce0ac03046c8ab55ff823a04641d65261878a033c09b4e8b81ea156c9214e798ac210423fbc6630e0e1fda736ce6d24c649847674e6d9cf23a2c1308e6ca80b041c0b953f1a80a3d7a8f6c03923d93f2610f8fc882d700940b593f0abfb0e8438790331f0a1dda90ec41709aa02d490e554baa96188c9b951ad89b646b27e6c33b1f9a56e2a6bd4d70ca550060a09400a01b00b4998900d1ecd05460b1836d02a157ee14692cea80300ec1139400a03340649a955f98c3209fc98951798d5202dc8bc8766abef1a8c26d873b229e21b4a9ac83120ce54d489455f58b664a72af9c559064d57c608e8328a8f316c4a3c50b7868242daaf7c39b07c157b62f786430dea1ccaa86d50d11211fee44c87fb27a157ae7c692c6abd3056482e53d18e7e0e1c9e855e78d5211ac97e93108ddf477c1e145ed8bda1bbaaf2d0712109578e8b48608abc313cca7355df80be076aaeec56720ad433e2d3855923be433aaedc34f2035576684f873f070a575e063909cabab1dfc98e55d38ad244eaae8d5831099573e1d79122ab9b04947ba55cb823601d47ca487d866a21f2ae4c80121e943ce879936d1099571e92a9115018516be2d78fd122815716310872e903f0fa440f4be780a611640449341210204745f355c38e061deaae0c7710d6956fe3128410ab7b1884996c2590d291e2e287878b2001406618a90188c9319240ee805d0a9945461eb8e1683634cb40d842aba2a20ed2153c2ab1c260a9c6b842abab7a0aac1598ddaab7b35841548d5cab7700540068084a5d7033467052dba5b64bac140826b19e956e636c82e8ab6f073c0018244ab6b38e472183cb1c2d433e19a90cea4870cd492145db8aca176a85dc55b217540162b69005004a01d422f55b3872a4a72ad8c84d20ce4c02ad7c8a122f947760a591dd028d50869ce92f30c5e041c2db8563028e508434d526d820e49b29d1c4cd274556b6ad591ab0a0156ae2b585670a0111de23b84c4ab53005c00e80c2ab4f1b043638f60aa370034a8d54bf899a52faad2c6a32b05546e04c951aab47139405395692b434b9406f559f9fde0a6c0dc4ea9858e3aa2acec119214d566e5708a9d2b33071452d5597ab2e3c2c35f8f08ab2f1b0c3608f52ab2b1b7c17855939c261dc470b559182b204540c1558f89ca13ac582558da4ca01047f78fed053617c4ac5c09904ad4bde00680c299f34bdc67c55898a5214d421c412d8ab614d40968438ab0f17240ae9216ab0b04140b955839062419c8be55818682434aabfd12324f20f2481f557d838a0ae22f1c5670bc5130625e84c1084e02faabdc56f0e6155e69af86f4aaef00f40df55759cee3a1c0f78e66aae705740c952f7aae64bdc13782711a614bdeab98d2704f64bdaab9c27d04fe09cc68e4cf9aae633e467b828125ed33e613b8cf8aae73a0467f82751d1547967ce91e4aae31bf4182556f8cf60942ab6c6dd284e1bd2ab5c2db22e155a62d284e50ba5559e4368877106242442e985d50ae2149425255658a0a142437a538b89da4e2aa62c4eb2989)) (q (ReplayFast.packedGroup 6 0x2c6c29386fd0b9e542c5474b1b89b222543b08551113a2b7c54d8a590fc61aa4abe4b1189b21aa48bc87650ae64bf252bc4cf09ae133c07582c3020e04647d280ab14ae2c2454d86a90592134441d95ae94af133c08c8fa501564844ad2884c89a31eb440883c514ae0382267c0eb0586041c07981191f4a02ac5838b1b15322c442688afb0592133a52bc33100c63e52268cb1101e6295c59082c3020e2c6c2d1855109a12c4607982c3121a242c0838b1b0b4615440758b0701ea2c4252bc0f30586243448581071636168c2a880eb160e03d452b8b11898e139458891bb020204140d7900494af03cc08c8fa505862a6489183a315f60b240838b1b01d62c1c05584cfa422216440887ad291e018ca018f9481d70b0c08380f302323e94055912301d62c6c54c84eb099e2c841d18afb242221643d6856f291e48540318a570fb30d3c0a744cf81e603ac16184eb1532041c58d85a30aae03d4891815d163e1cec8e1889516221bf42dc8add099e0e7c57d44d1a0f2215456e8aed0dfa4a22267d52505922164408911d078503ae1618107058a03d408c8fa5015603ac42687f91062419c987857f0afa133c42a90a709a22cb49888a9e89a341e468394b315ea2a84ad993d114f9133e2ab82c3020e0b14075884f1f22414c42c881102323e94055884d1062105c26884ab261e15f426780f51d561f643738515121e2c92755c1191f4a0b0c2ab84d1020e0b1405580eb109a20c4987857d10b2204420b84ab099e419c82f8eab165a491c5714eaba0be0b0c08380f51a0e2c0ca598aa12c5e0b24a2c83c29a0f42c49888a8e8fb32fbc89183af0ade0d2438387850e61133e26791030fb1243e28a87592c2e2bf23ecc6a715262a441c29488899f1a9c54f42c382324d6416142c58b461f62161c0f317de04647d2815d0b9215bc81e908102920d3c027890f058a2cac58e8aff14b6440c38182c301864d14acd817502e656ec2c385b9072e153458a84450882133c6838ebf1d56120c1488ec4858b0464840833101e605740ba81730b6e0e041628b1b20ea2bea162c1191f4a15bc0a480f302e60574840834f207a243c19885c9058a3b0c1c085a721c93b0e9a2804f018605d4add85870b722c5c5968a5d153e2b8c2728703038a15342228de2858b0464840834f1f4a05745288a93015605d416285b915f245645804bc5913a1f8cabe490fa07a04648408331069e3b0c08c9081069e40f40798bef1f4a2c7457f8a5b058602ac57086fd153a566c59486a921ba454a161c2c3153903ce5f7912302323e948cd80bb01e61d7c105890f122e245457090590dfa2ca439d91531132414c81f83af15fe2f1458a926728ca29e281fc11917de243c7d280bb2336245c48a905926b1243e10580f30232243c8408331069a0d3c761cbc51d861bf45478ad7149a2b6c87190712ad13b0e9598ec315ae2a4c5288b0115f2071439d915309ca226c44a87ed21cd3b0e76183c505920b545224ec3900e203c833909122a655a458b490f8ade243c10580f302323e9405d919b0b921bdc37e93af11e24162487c10701e604647d280bb23363b0c82c890f0aa20c9c48c4ec392221544193891c978b057488c47d98b4e2c9225dc5b7020e158cabf420b823254f408c8fa50176466c2e4903d26ba4162079c0f3041615b408c8fa5097602ec8cd90a7123e416482540f381e6082c2b681191f4a12ec05d919b160623f43ec40f3841615b408c8fa5097602ec8cd8bef01e6245459587d9a0b2052403d8703004a142c88640f38416107c2b681191f4a12ec05d919b224605742e487d920b240fc0a4807b00fe009428580f30a9a406418387030e362a8452f8ae5038a37aa3ecc20b0ada046448f88dd212a23c43ec8bc50292041c48785a32bca48ba5e2c8f1034615b403f88cb0e0607145e2910c8fb315b41988333029e01fc465420b82323e9425d8bef0156448c105891f122a240c46e83a309d623f4164856f26064e8c42c83310f5a053c031948e897704649c48920841704647d280bb23362fbc891815d20b241dc1d190950ade420425d814906621ca41a7934502ea05cc2d085b9070214041058aff15262bdc56b8a5109de07143288ec284172fbc84a806305b60efc405880f0fb24244105958f0ba5082e5858a5b2b36194410553a3a96e0f129adc38528f60f0a25dc1191f4a05742e4856f0e064eac0ba91bf0b0e12ea83bcb0f17de2cac08c84eb165a2a849828859102241dc581935b058a297c1a59080a6b7448c08c8fa517de2cac55084eb165a4c1442c881120ee2c0c42a80bb02e62bd45508395079a0f2c12793e914f941de164944507852fbeaea879317de2cb25fdcfa5003600840614bef8f26574c26385b302323e940558919123a2fbc5868bfb163e1a8c20b84ab106e22743b187650e821bf4579905f15c52fee2d981191f4a05748cd80bb20b205d25f7d0d727362c5c58f846b0d464e8c25486fd106e2b8c44e905f0ec61d045794793abaa4c740bf8793123e41dc487939d0e3e4d6a3c9c83f2ba6131c2d995d50ad204647d280ab02ba17240bf8bef069240f47be935d20be4d6c080804f20b202ec04d817907021e4c581960f17f62a4a3c9c7070f262a8454c82db23521a8cafb886d152e1b4486b86812a52127a3c9c70705962fec5938b2115ea) (q (ReplayFast.packedGroup 6 0x481c3bb47998b8e4d1c9a98595237d1e5e2cb8178881b010c20644c18ab2051608894fe827b051409e854c85bf06540c9854b0b3a49c20ecc1d9268a075c2fe800b08cd0776272901e80974ed4537402989820312013c04b004e09b40148cda825f159c2ee40298052009c13681c119d100a6013826d0096336c014802704da33b4013826d0d0209647e48b108053012c01381dd025e10c4014802704da098467095fb185504be013826d04c233840978029004e09b412c8ce707960b7a097c02704da012c097802f19b61e5c136821d18551e5e136826119c104be025802704c209b40978ce119b618ec1068cdc83bb09b466d412f83c2009c1368261009604bc61581dd19c10c266b08e131c163834ac9963083bb087466d412f825e218c40b86890bd504be30b865280531a047ca4027825e37c43cc8df70052012c6e4868104b2009c0ee821b17dd07767008617085606e40dd800b008200f466f85ef0c4e36fc63084831bf6143c3cd88150f7638043cb81f51bb2077417c8309269e37ba3cbca550a3a2962097c7990052012c6e4825906621e5c0dc81bb008200f43138dbf18c24a046fd8209025e25d23cbc04b1b921a04013804b1b921e5c6f982771bda1e6410e8029066245223cbc1e10f3237dc30b804b1b921a0412c87971f9257ec1068c612036337a3cdc03720011e660258dc9038309647cc40298096372412c80291f3237da014c04b1b9207043cb879b0436087c6fd8c6108620fcc3cc802919bd1e6e3cb804b1b9209643cd8fc91bf51e6e0258dc904b252c40e08c610096372412c8fc11bee10c46df8cdf090606e47f38e010a1e2c2458285b50f4d1e666df8c611be2051c097899c8f2f1a045f741c18d0207045f743f9807a06e20e0c04b1b9201c612c92ce8097099c13f8cde804f09647f3925b24b207840138045007a0fe458d90771f92083410d87991bfa370c72390051cae4ff46f3819d01220fa431d804b00e21e5c43087872662039c17c81c11c391e661368dbf1bee37ec6f88dd908625564097804b103a1e6c03843f983c2096466c8b1119de33a46158fc9041a086c30b8ced19ba338c218804b025e01c43cc88170d120fe27cacf9519ca337c1358ceea0ef31cc1368c60a09700f49784fb3a84a3ecc0ba503fa07e372413d8df2a07f09a41328dcea06f3f24397460b8bfe1bd2014c2591ed6182c31682591f9200a402081b903c2083480d826d1cae391c8028de70c76194c4318817014e0fe280dcdfd1bf637dc6ec9559086218eca6b50059cae10c47234f959f2a37f41348e349f2b0a041368df29d8b3b1466f825b19b53b16138825f1b913b0e5f78ebf84b21a62755c42b01052fbe5888b1b963609e41368dec963737f412f8e1096233384677826119bd295e9e990372109244eac490ba921f20c49b2483d8f8e22843e18837016a1a8c8be483ba7a60ddc83f48358ad61c1c1a391f6903f139c58a47e58a4e04da032c06700c91f668ba81748f4f011495f4535a2aa1532289c4ed241602cc3d187a7018e2094ac48188899f0d04387832c89574db41c290fa88db4f243d1920a829b041c2b1814c85ff15bc3ec40f3822a1bf495440dd82323e940558bef01e603ac58e8a9d01ba2bfc83c8855214e2b845788b2b0dfa1d043548767113a20dc3f1957d14b60d2cb128b0b05fb105c26a84aa81bb03ac5f780f3163a136c06e42c3a08a1d8a06ec0eb17de2ca45f780f301d62c7417f841b0a66149417e82c302323e9454e82c9020e2c8c48980f5015616ac2678b2b0d521cecac191790f4620f4235846d0a26145430d86e9103e00cc01780dc899f2fbc161810701d62c8c2d585330a4a14d417e8b0b02322a7416483b901ea440c84a8af115c20e1439f84cf077e201c40487eb1f22414c381890f0dce576cacd8304899f0cc41998f9500fe296a17fc0eb17de0bf458582c302323e9454e82c9020e2c8c0798b1d0156133c57882ff095620cc41d905310221f9415c8b290b560e1439f9083077e1344373833116561c0c84a901b2b350bfe5f780eb01e62c743538a9c85fb03ac5f782c302323e9454e82c9020e2c8c28180f3163a02ac20b855309aa133c5788b29070a1cfc2688b2b212a2b8435385bd095620d441d88110fca0efc15c82fd05fe14e2268c6a922b9133e881905f16562b8435486fd234e12aa075c2c3020e03ac2678b1b14ae440c2688af7152a2c2426c8ae924222164164881107860e1458644d19636133c161810702323e940558b1115362a4c26c921110b20b6c2684d0782324e22588cb1b099e0b0c08381191f4a02ac5888afd05921364268883b10b24c8a588ca57212a2c6c08c8fa50156133c26c921110b2341c56b82c301ea213c7c892510dce1c0c58895db14a12c4642687e11621341e16484d094af2c6c52b84cf01d60b0c08381191f4a02ac5938b0f160615442d184d91542173c16484d110b12c6e52b84cf01d60b0c08381191f4a02ac83c90a715ca2c9c5878aa10aa2168c26c85cf109a1f841a68f9500fe297c588c1c52c45295e26782c3020e04647d280ab14ae13645888afd15261aa4ae892109623133c26c80eb0586041c83c885516222c6c584924d15b12c6e42a9079099e0b0c08381191f4a0d347ca807f16220b1458d4b118afa1d045488ad50dfa2c4258dc4d90156) (ReplayFast.packedGroup 6 0x24e42b5845f08ba341c3308080a1c3172c27e890d09b2441c87087851ca945762b58462a20f008400d910698131694604511da0fa506245ac0b511694436010801b0232030c9c651078736030c94150438d461bf43b348e38b96243426c842b09fe1dec48680210036238c06192bb22dd39c6738877b11f1061e05c81869f2716d49af4e71ac5e4e0a688c7470b8e0fc4283816323e5260e010801b018641ba4a5c3412bf923a676c8ed304de39c245ac0b7116923463a088b38d4637da264d2c5236a1322452c125032920d612f8cf289a70564269477b914a24044598d11106a1dec3c0890d09b213fc72a477b9a221e0438185c7130615ac9d792bb0046006ca60877b074604a2460d5670da522be2b588e8906b344438189831166229448680130036250c4578781106a0e8c460856b11a20204474c34b23ed23462b583ed07de118c33088d100d632d2460c8b31a2222944a1890d130620d41d188af0026008400d8083129601b406188e9016e314241ac781115e1c0c2e388c102b220d434e94c1103a15ac4748b05129520d646088af021e056405a81830f8621cc41b8f9306860bf44a5856b106a1cd4468864d09b6441a7c9c8af1182043c0ac881d0ad648744a54e6f8aa23e4a688c90d114a22cc490891d122e13642d391ff01f222e4480907911e90c760ac831c92af16b44ab4bfb9a2239ec737825f19f5260e459890d130604645fd4983922e460c45c40f981f243d2463c7812b8522ce452883f120114ae087852a914b260c45488b3221a22942e1935d125522ce88688a52086231c4c188b32baa478c4ad48b385f2159c2e1881d0e06478c459510da086231c486838502b24e4a452c8a5122d410e452898306a6410c45790578ace172428385b302ba415c3bf9374a1e70ccca3550438b924d7468383b906a6573a463c90d114a23044c188a30b864d741dc83530c0217f4aea88c70d5e0ec43518e40914b443445c910d114a410c87989212712043482880c7109a3ddc1f692f312a943ce48684d721e5410e39f85a7223a22e40ac9043124144769c4810d11720e14872c73f2bae4142452d10d13062434451911d0b4e43940ac884d018e061c05c88a4a23b260c458510d9306443468388a8a21b260c1a9890d0c021814886873f0e9a03ac45995870b7222b4af388a4a21b17244c183530c0218144ad88b10e9a4d7449590f5113e424488685a12b0d443648690e589ae174a4bfc5ad12fd260e48e90e5121a248435182db1305440e3a086a30ec5439648e90e502b241748738916a1cb439445c50fb82b2483a872d0e5212a23d2872d0e721ca2472873c5670efe415a872d0cf122d438e2e185b302c6485a870c7032576428286ed5430659429e0598c42a1130894abb5077a6ce4b6a835c3a307c1347e38385c9024a4eba2cac5950b1e1532688cd1104e209947684d119a3e096c688501fab42173a80dd2e529892afe5b986a7157d37260878dc89f433f7c84c4887882e0fd44434eb9873e0e8c80d8eb9154203747d0501ba03620fc1cd839f07462acc5678ad3154e43d444f90911ede12ec4c9501b87462a8475c839b073e2a445478a9b0e8241aa802c0cb1855400600592f69fcf571c0ba4fc1881a05d27dad09128313e8654786fd2be6261a7cad4750a4e454a75cc83f15393ac62ac91329d4b4a3c7f642f39f42094c2ff82f29c8f02ac7d24e1d838a3ad47588ea51d7a0d541e48eb89c030cd48424dfb8d4654d26f9c2cb1bed2a2e0888a8a951b4f0c3684a8b80da156c19a944b026d2a1e16d898121c12a160f28ef4896312c435a4a8380c646aa540c34123ad29fe37e93f48fdf04543f7957093d745ec19a90e093d34db487d479389b61e4a4c0d06710621a8c26d92a48bc315847e24309861217844c08985907e29c24c0c5b32736575416d83b9151629d24bfc4cd0d0a1ceca8786a312fb54d444447938d4625f22f0c3092baa574c54384c70bc213cc54186a30f2627a44bec83d016a467a3c9ca850f260c222f0c83f14e20b6c5428dfb15010c264bf897d13022a042d8830913d2178454385670bba131c2798a7f150517864bf8981150216c4aa3430992fe178454183090d4e29a22f0c98512fe260454085b109e64e642f085dd0ee214fc7ba4309907e29c416d84db14d20b8c05b8308930b20fc538897f05b6260454085b10ace17742798a8b1505260e39d83851bed26064bf8a850d0a11f434c883f14e20b6ca28497f907e27ac86b897f14e216cc91a939b13020b6c4c195f70efe26124f5c83f13d52a2e53486b505c61a9c7094a7f821e02d441e818893d7435c34c85650b664e6c53882db14e637cc53882db0b6617742638a8b1c0229fc70e89eb021e02d40c49547107a2a3270eca8b212a2a3435a82e32a89380616d85b3066a0f1440390672a8e2a3435186fd0ec937ee34c8df29bef431c3b14df38d0a5142079c0b501e537be2ad9088910702d426a8417021e220c85d4b05821e02cc58281829bcb4af492c4dc98ab601b48ca4dc790fe47926e1c32b04324cba28ac5ab0a2936fe6f281ff1b8d33a6088950699b303d40b94b1b8bf61c44588c2f506512c167da938a8bd716948e0402f805e17aa40ec01b004604a49d748158ac21cd232ac7030ad6195439a47a79d6607ec75345158aa614523cdc7032b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3a1e77a81f91d0d134605b84d0a01b169c79584e3239d052608c81489fe32134ab44fd99eda043c8b14ed599ea3a0476a82651a4d3ea61e18807101e3e5683390911f29230612888c104a512e625c81969f3705643de83c09f070d2c32e872e92af0ea44ab4c4381a6036c6214f819c1a31bc06a8cea9eff12d427d4f798c2608047b34efb8cd60abc12243738122079c1328372887f189421f8e790a993b3e2dc910e9d8b009c6778dfd04ca3752759c5610a993ab639d916686230c442a6435786ae33aa753c62d05263daa738c6e7252d378617d8de09623261c5228337151d191e3a187470e1e0484a60864703b6005c0938b109297138caf5926e83ab07541964623a9321a4a1f2c56107ca1bcc396434186825302267cf8d0ea90f96312862321250d061a084cf129640cc1f280ed266e051a737c059253d39a628596189ccf1a149c78f2a9ccb4dac8a94e598b2e161c0ba428b85161f4a72bc3531f593926226916a9c3f40449a54e19896a57026ffc61d036537a621580888a0f18fc28485070c4247f2698c66d0d6533fe12e8d3084db33fc1368d0d04d63472136c28104da3b3a67fcd271daa09a477d4cf599ea09c413c825f1ce533d667a8cff04b6345a67ac26104e633d26f3c5ef0be21ac26efc50527d5376600d8021017d347e2a885ea96f7139c2778b7a896f17142a084b70b3d341e04c80be991b0eb49de83b2991316e424e4c7d802e007405f47dd8d62409c3ee4a878c7a4032542d011048d29fe7bf83ac86e719ac157837293071c1c38183b48e1719ac157809106e74cac7ec824486e30dcc1b846418e1619024adcec52c05255e0b491fa929f0b249e480b328ad253675c912291cf0b6c16688e692430b344904205807208123b2c55b0ec907762d281dc928f0e6c94842df87460b7a267c11d099d16be2ae85ae928b0e44af749438e06552a49ec5a51cdd21fe285887e90970084425493985123fc249bc5a512ad24d6336909888f74d8c264436b85160daa04fc09f08f524ce2da8f9a926316d48e945798b7e15e2497c5911f51249e33c943c924b136c8d749238ab242b2490c0b722b101a62aa8068921b15647c048e38a0e4dd2460c16d27ad21fe2a293a49097007c8fc47758ab23fe217ec767217a0bf232ad5d5153a238c1d08a8f11ba56744f688e120822a441a687810e06212c3ba8655153e2a542d3920320f5212e9bb88e30e060e84547887f20822a44ace89ed02b22374470856f069a212c32687812a96230435586f1241e2a6a460c69d1532135c46048e38f021c0caa5937711c223743cd487f85761e041a683e705a60e545344815a48a077c02e887e8f4f1c143218e908f1717bc2fd87050cae205437a47498f461ea4063885329851b960ac85a7070a52d2356c7490dc910262dc85b70825081630f86ad033107d61d78eb9076d07c6139827919b507be2da840883db186c3c541eb83d607b47c18205040632320f6c1eb19123a9c1038eb283d707ac0f881ed03de32720f8c1eb192607d477a41eb83d607cc0f88c9883c71e9c0f1957503d607cc73f47a791c61e9c0fb81ff1d59238e7338e65040a39a20f1c1e303d22a12305c5f10c15175e27784e713a1064e0d2800d004202642334167a2da059a0c5c18b22da064a1abce4f09063912154c619262d0a9e72c82a70d7a1b0472b42a79c221ae47074193854e062c0b3c19302ce093a153c18b07963ae48b692d3054d062e1c7818b0d6e4c940d2800d0042059c233818f07920f34154853f0a961cd2154c63f0746409a152c1252861062e142828b03163ae47058e410d7a38fa0c5c18b1bc2382c1548e408317062c70b8deb055239820c5c3cd11c60f44153818b073e0e6c1d185c9121a0d5c6f482a51bb23eb435e8de686af0aa41508bd71c5637fc7d6867d0132397412b85ff0cf6167c2d082f11c3e0bec56a8ae506ae1d8c44f90910d9239442e985d715c124361e882a7073e0e6c1d18ddb1c0e384c1578ded0132095c2ff82f11c0a0bec3528ae491c7377c70482a91c6d22c67308e550d76397a456cf790a964282455d27b05de38623b2c4d523391abe35487648993132435788b88ef751b4a8744c989921dec45688ab21ce24e2455c8ad11562482456c793121922ae26486010bfa1c0c3bf86b32ab913262648916907b136c41e46af8992245c47186af12421dfcaa3858b26dd1abe82b875f0ace347c48686010bfa443435788ab125623b445848ab85b6004c00d95f7115a435c04186a305b6136c1f68e4918ea248c4558431130243b2491c06d11da2492456c8ad124e23b619a8a8691c7238c41f85671a3e1dec48686010bfa17d4497892309b6251487187390e8e251c35790430d462274439875d14e258bc49e86930d0a3972471c4c9128613243bd9107126923162ac8e0120e24b1245fd5832a2d132e26585a50a4e14cc2e791b5225122d610281ff18f9132673884c90b9613f400d80210182243426c86010bea1a4c45a8dad09b244e445f86851189132673884c91262238c48686010c0a17f42fa895b129e260c4958a7f11d9132649888e3121a13642e583ed07de41043818d07214213f44a2894f11621a7416d85590992559c369894d0c9a15ac22e493191c61dec49b48e38b961dec48683ed00260fbc00d84fd21c224cc4718c091262) (ReplayFast.packedGroup 6 0x105c2bb41d58e22075225cc5c9097106de0db829e9ffb0af454e44f98a0a3ff427c854c89af1a8c26b4321864208ca802d23706f507b601b81ec925f05044974bff83422ffa522c3d522a1099e1338a448f2f161c3cb437f8e8e0dfa7bcc02d1ef1250e3c089429097005442542eba5820baa223c56d088d37262fd95ec97cf08645f3415187260542497c143125d07660d181d889ab13546e44dc78b86435ca3c8dc6819f48c4b0080cf2009450e0b6847521691abe05b86a9059251f43578df7100e14cc2be9440a27312cc2a6512f85b627a2687c3ef07e2343a79fc4b51e7d147e28f9130a18f431c3b048b385b622ca740c1690b923a027eac6a91fa93a063838e80a2531d2caf1511d8e0a40d43a5916890034e5c4009084a0331c1c2b0850520320ca2889c707068e58a2886c50529323f8280cc32f068e4062883c4bf09913a963428ea4a1ff1a3c9684fdf9fbe1a5287cd3c9154d43ce13f8ce4a1db165c0cb46afa18e1aba740ce8120dd438e90c8aa2a1c31c1caf84f9d9f3a0caa85ed397100251f22b9c3350ae5424e40483c2a11f13cc89f4f9d8a9a3e74aef5071a2861b52834c2db2a914186ae490f2a0af0b2c3774df38d4a1cec6f950558d4a37ca822d4491019408634893289fdf16c4279910e9fb342841d4854b22ed0dfe1d4816906fd3f5605b957c9f6b4154a3a46b38bf61aca770d0a3237d3b6e29494a89dab56645704ed1822a0612096cdef09da04b2359c5ff0d6527c68e189f09d4b138c36846cf8d0a1b3a05ed1eb017a0092743c06d09aa03825ebcbd70a993a0e368886d10de20c4829911309513a0625b854c9ceb046c0a74e73a08a4c021a0c3a1068139b616690e0971b1b1c7264ac7971a1a8c3528ac69cd71c0c98493549c4f4f6c27e4e1f89da54da17ec6a305f937f690194ec9bcb13bca8a4ddda6da2134a7685290a4e449a193c385064d36fe1a487072af5185630a922e99eb08ec67a4d7381aa381a68bd0692831343e26284c890fb3ed444844d789ae560a37dc7030ef91be6277875c8ae715641e0857310f9199ead88f6e8ae715cc8ef461585b654b22f6d0711edd0c9e39d85a70ab2411ca3a8327109a213c37c86fb20ce414c3b1950f0c2a199c2f64829a0c20cd487f409f813e0dc22bbd1a10aee4512242c6a30e7616b4342846b2a6a20a444484849727343c5c986a715a5343e352934899ff027c2cf41498ad2052225bc05b0a82167c25b960897ff069492f829511a92fd60f181eb007a3fba5f9cb0313362bfc5808eb115ad2ec626e9302975b156487c48e98b1a0df212dc8e9175a098c12d4bad9d1223a412e8e7c84b73b6412d8ef897530fbc1f884bd099116f673685bd1752097413b8e7297533a041358e6a8b7b39b4931827d276516a62de85a884db09b45ff8bad04d22fca136c26d17ea09d45d4426d84be09745d8426184da0984687825f19fd343e1308edb04ea345a130c27704f2098468748cb81ea243232ac655130d20ee41d88ca9acb0fd42444cf5804e37f20f8ccf503e237541388cee99eb372ca5c8ce094a733d45294d63849e45b404e818e9abf00f410781b89abb094412785f11fa935666f290929a1b096c1388d1a919f233c7414c7d8cda4082529ced514a609fcb024a5399ee099c68648cb919639ea522c0911c3e57e2467ced704ca34aa466cf0d04fe34aa465cf0304ce3b42464cd031d06097c73a483b90763a4c12d8ee09077098493f461da52632e21cfc2bb01b6033c6c9427385764b6413982711aa50e7672f83d91c210ad600783dc854b058c1bd41f383e636fc6ee41f383e6389c0f28dd283e707a40f98dcc847f13bc88e41c989de484c7b741c786ee4812072c4ef0da9025e8349396801f20fc152800f073a0e6416e8a45149a297c52e8a5b01ca169caa640358d4a4042007c39f054a0f2c1e98e8705ba0aec52288cf1196293c4f08159299602cc3e187a90fc620ec52f83a1149a04540078035277e31f406280e52416018c0b981c714b648ac52c81c912ea405ca698fd9012e294c52a84230ad613c495741c993c2293408a8a4f02b2296c915940514b1071e964931d0215039627684ef09ce294c8718a5a806b358c6b28d6706aa0bec15a400f948a293c4f0883b14be0e8452680b3119a232482b82ef05e2553caca801d001e039463e85ff0dae095c6af8d731aba356411e823f038e072401a8ea51ab500d630e80350f1920ee0ac883aa0af293c5228159211e0e8485e4839817620e2817d4a321121cba303c5f70c0e1bd21cfc2a51d720e8c1cf839b07a63a1c16e8a5f0d4a29347168e61268e37ac17d8e2105e23fce2fd8ff2854b0b7482b82a5148a441c4f0902f20be25d4526878314b63dbc4269067272e43b2883c2dd148a0a9482b82bb2c5e295452e868509ce4384876c78114bd43869e486a510da1b42807d37f215137861ba900f06f522ae2cd858d292d0a9682b8e8705ba29144658a4f054a293487089e103b2388c6f088aaa1c7435c52a50e181661e04ac88a5f0f8e22849cb42a5949e291415289e102b21e0485eca5f10771d0441d50ad89de48fa82bce87072a0f82323c647225d0a9693d8125032a0a9458d8fea8eef1c0c3bb50438b1616740bc50338d4a4e5c808d0eb229d3a1e1ed941a9cff16643b984c484073a1c0fe82031cfd)) (q (ReplayFast.packedGroup 6 0x4e9c05e818e9d872014829946e99ff0db467f4e71a35a21b26fbc5b3077f13cc09742ff877e05241c082ff14eb417c6f99069151d0bfe17f8f7d14e92cee35184db0eb92b7634291aa94eb0e040a483bf0726159c533ca6705b60e4c39d8381078637dc40388090d3a031c833905314ea279c9339479140529d68a985371cca06242ba80ab2a1e57848f84a6785b61cec1e18df7100e202435180c720a6281453a89a122021a1c2ba950e85ff0efc1c981630292159c2d98381200e4e6ca3c869923e2299c17f8fc105b6552456c8adb228e2b7a533d06918e6265c0368ad8877f05247618381077d22ce2d985c321ae05d42548eb32b8d12a602d84b7085217e42fd874c877f159c39d83bf28f22cec6b29055152d0efe2d9812f098e05742b3873b14ce41a44598707024a063c16d80ab077e37cc54c43bf8d46440c8f4889d100e21b44448837077e1b4c25483310c9a15c47388732916722cc56e50b38d5e41a456a5007a00e41a44fd50078f2641a456e4ec38292292e2b383811495391e502897f1405292e525947916761abc5018d65a912436c7954b3b95d65224342880920a646aa533cdf31521292e39d895911661abc502495993fa1e4c57646af85b612aa17fd39d020e1c7c0a341498d5e574c2d995d50ad22cec08c81492366448cb0a82ff020a040439496491c32292c4ac8a67017a0b5c5c990071c25292eaea91230292046417f96150ad246cc7be83b905b6401c1d79345072652c4709882b0d4a292a59dc6af2baa2cb47be83811c8e058c1c98a7b105f282c168882f078645ec403482f85a22ceca45882e9677574c2638793167e13d42798b3b25f62cf45a080a70d123592723cf7d141645ac5c0d12f16650f061e0880726da45ec5994ac3876638fa357c9a70d5e2b0c3bf856720be2e0419a8ae2970316cc09784c7072629ec168905f07020f1c405880d0f6a21cc7238b47022242ec5c090d727362e245c993ac9c8f201c83383b90b660e4c53d82d120be170c1c08b7f05c62f24631815127ca3b0c85e86fd28f249cc5654b7fa7361ad45bf4ac38d5e269c3bf8ac2970b51f454f4ac395862cb25bfcb9305c6384a5bec259072d2b0e0ae85b3070228c451a939b15e61d04a449055100e202c83387b50ec214dc561911b1bdd28e60868e46946b2d6c3a09055159528c64c0880729111abe3bf89a7249a2cb41c98a7b0b660e040978b7d0d5e28e4279939b0d3228d4518868900da31ca5beca7b05a20ee40878793030a52242ba857f10122014a238b7d05c642ca5becb7f09e64e6c5be4b7f970a435c5bf46af8d5e27e2926cb2d13d30e0416d8af30e8227a482a89f8a48f0b6c91b431186260c4291bc10f237542ce16790b2a42f16b4589520d81a603646144ccb81ae332a8a5c5b322961772792d3c91993201ca3e4ca19942335c06b8dae994303440648d4688cf119c68980d11991119e06480d71b110dc66508f24862f0a248094315862a0c5a177c5c70ee60dc2155c1a508ce0aac90b83ae81df03bc1774f259e52328c2188f249b1f48dc9068d8ea48b00f47f6523f84be34ba91cc5b92885441e1f783f1220d48de91b8ccc9b1f363c0668ef8a46f34740698d2ea44f0054913520d81b2032c6ce511f8b72447a6b3c05509892fa631495c4977f40fc67247f78076483202fc05f17d1190e6b38c6880bf190c5df805f0fed48d612c8252a39f152ca6c510b885614027d1c63f239d359e67280c91acd1c860288fa28c6300f431847158e2a1c848858088a46331a467280d71c6106ee0dd81b90be248e28e3c58d238d1fde02e87f69d6f4a9c75b4f2da1a24a9a793c5b92c5e3ade9d886b6994b3adc76c82af1e592dee2768b7a99433294793843319413296216842f19493e1ea5881728ef33e1cab78778a45753bc4fc4eb38a0a3aca816c6f12059485e1249154a42b17ecb1d484b9096548412b478b8f161cba1b8c371124d14d62e48534a42745547d2518d868e4632847d08f0a764b8a907c70706a1021e88a8086a41b4454040520781b231ba901c15f0215022604280890ade581a8fec7db108d103e215840ea007099480151f9807247e28fdd00324d24c4a8fccfbf2389400e0189002a3ef321c9624317862e15320edc5ef03b5412e316828f209517a62f487c9033147d612c93f2a3e746d414a51e58b1252728efc14102e5474e4d2833515c1473e25a8bb49493292453182c7157547062f89428a2f30964173467b8cf6562a5c8cb910d4a45e25c8cb910d4e2b428dfd1bf01664d0a8dfca25016e27ba8ddc159030946d633991af8cfa409412b40f181e2167a8d5c5ad2a1d2e1e511868514552a2654492b1170d2a2634386851511469e0138e3ea343287487a8a10a33b4df424a869aa32b17cc2ff869497df096424f8fbd17dd16a63a085a91132440a8a8c06d0ab620943da9150a307371c195427184e2373a879ce3521e6373a8bec25905c53f7ea4c8fdea2f31a8c56451759b92077a8b9c1870d5248328b7d3c915252da6343868916d145ae8f18af29b870d3408e87071502589c6e190f0a2d31a1457c4925907a1a8c8fa89250a6e20dc44e9180a2cf1a943518ab6a2c754ec5a650058e964012435c89b0fda21aa8acc3db1c7145468b98deea28b1a943518a988aef156c37e8576890b133424245778d46) (ReplayFast.packedGroup 6 0x1ccc3039156827f04fc38d871f0a9a30747348bc3182e303c36c81ec85cf15c4ae9814906ce13ec03f842b0f0616cc2e1816307261a6418482e727760fe45298363180233fa1b3c7830ebe15dc1b383b30d6a451472048b38ad21c1c87094311cd2371a41ec2db1c151346029887f2c0d123e2cf86e328490db6505912f12b10d9e2b884c90f061d7c2bb95d30b66170c0b1839309a21ad417180c50fb20d9c1da836d10790d9e0a4813b0282574c0b192fb0726435c2b485b30b861c1ca94836706c20d94195918317ce164c247849e86cf54fc383816321ae15a48709613065a3f6c1b38dc72c1a416241eca690d4a0b6c782448fa32a123ca88859f0a861cca1b6c2d10f5630042478ea70b3e0db45fd47d982c616cc0ba47ab85a21a1c78144d18aee13423b3d045078515de06e85718ece15dc2b88a4a8ecf15dc2b889e88aef15dc0a485b30a7a4e6c86b83811be62a5c4bf8a988aef16cc0a4853d273615c41c08a31146915c62bb85670ae20e4c1c08a668b53043c44045778ae213461c98a7b0292018c1c08a0b0f26134458f8df7162d15c61c08a75029216cc29e83930f0610ac18482d10ebe2dfa2a9c05100aa3eaa29ec15d0a7a006c3ec453d82ba1f64913800b0032013c909452b85c65072268c2d109ce029c1e187ab01c512de26d903a894b46a44364417a5fe294a187c1590b510a4e5a98b4b22c654d45a6428d9606129426d8afa82931dfc0a4883f051a105c149830f0b6604bc2ec84d12b9a04947d28e19160245a41c984d1024a3e943838381066212dc2d9812f098e05742e188e30a5612cc759854d1606142c43f8fc11b923fac0da8bd5052208dc3268af915ba223c4399221152514ae4418e5d221a3f9a268c38107262c045818faf15f22b74444906721621d8c3528aa4882f1dfc187828d107e05245808149107e45a441f8393082e0a441d98b64882f0e4c561431d9f5e2dac5168b5316e616b40ac852a861f20fc0a4828d0d3229c45b49452851b20fc14981490efe0c3c1c9856728f216cc09784c721ae0cc414684b711662c045818faf13362bec57b857715ad0a361c984c9051a2c0c2a982fd15f63ebc18e8a21082e13444f7431d907a0c745a489250eca054c88d43039f5e459c3b1889f20720c0c512808b16990c0e573831d13fd0a361c98331236e051c29e814f23ae041408d8bcd051a0a4418195bf093e11d447e963486070ec4198830314a245d4119430f907e05243bf85b3025e131c2b394790b862c0c5808a710d0e0e5c0b18381061e129639d868722ce1d74436886f1062419c82987672a1e14cc2b885ab094a2db2324c9cd1396259c4e28b3b0d4639c22a9cb7914561e4c5b842fd939a26cc3a082fc8a6f4c044f744b78ad246ca1dfc68705a60e72149c77f05250c3e7ef9452852720fc149839305c614dc324815d0b6605d441f8293061e05241c987290e3e159c25b869919c60efc92a91150186033a25bc39314e205742d98175096e0d8c5298f6b1bce0a9a25bc5b3138204ba187c6490526417c1c9853702ba16cc0ba883f025e1ca438d85670292170c891961502320d3c1b28e1905c6582c25b90070a9a0efc4418c0a852714dc3248729107e05241cb855305260a4455f830f2b992afe1d78b648aa720fc29b8729157e154c1a382e48aa716cc09783af0aa52afe29b86490e5216cc0978abf2b9a04947d28e19054d2afe41f85370c921ca42d9812f075e27064e095729107459c55f430f861e0d1c6b946498c920e4c29b883f0e520524441829305222f341a38b65061e35ce4158a5099c716cc2e1888b233a05bc8864c7b98c6383c1008dca979b0ec45b2ce0b19ce03546354883907e14dc3948649072616cc0978883068e0b9406789c1ac620a9a441c3b10aa738f46738c6b2c3e0324b188d6881e72bf45738ad715ee2bec2a9815901e519260a4883f0a6e1ca438d85b3025e29c416985670b86220c34c949f21ae13cc1cb816302ea4b348a38f7d069e0b9cb008a51105652845de8648910716cc0978a7105a60b8c7088b690d0e220c86b84f316f228ac5b88b65069e031435a8c7b0ca22992441cb690d0e28ac44189ca8a6f20fc0a489c1072614dc2f28c668a6f20fc7118537075e04943838e23107e14dc2d9812f1f4a38640a489c10ace170c7148c67050a0b9414681e1179a338c6f88dcd1c56153413386a709661a945b94537907e14dc0a4839313833ee453845379c4620fc1d942fd92ce27044e28d73016a14dc17e4d739366259c0ac896713822714351921c9107435c2798b6511062dc2633cc671ae6338a7dcc2e31f71451e4ff8af715f6220c4cd4fdf8a0a3f7a7dcc2d31c0d3a2e7dc928291031a1c1689487030a15d444042ff89da01b41718c9682930bfc2d9814907021dfc16d914702ba037409789a9098e45ec57a94891012202c82987b51e562c6486b88b3161e05d47458ae4a2f703744d483810726417c53e8ae502220cd41e388091016201482987b50d1642ec58c90d7161d451e17f877f05b60e04506917b228e2bd28bdc15923763b440878ae51efa26a28a3c1490efe0bfc2d9812f098e0b6c1c08393228e0efca8f8b20a28f29f43438b1921b71a64834c0a719dd401eb0a912307260d8ca588699268a294ca3048b38ace51e40ae81250e0e22cc0c74fc1824a))) (q (q (ReplayFast.packedGroup 6 0xcd460a43c186ba14a40898fcd06390db6827940e86cb169c7da431d8b4e0c721b1d211190e4d32199c5b90a3d0c76a869296861f1694053901e861355a47c6956909ca213c402868a85fb140c2d5878e85cf0eac45242c38b4e42b4a07429389da5342146ce0307b237b20b7c0271cbd052e969877882932a341e340f381e6577209fd18b093103ce3bf80f305ce590417395d30ad203cc09f85b30f0605242e1838102960a3427d829306c62c0c57c8b0115ba2224833816e852713ec0ae919b11c60cca146c14b05ce574c2b480f3027e16cc3c181490b860e0403f939b08b211141b28b0315f20a347d78add22ce0b0a146cb5116ea2dc41878a2a829703cc09f8783072629c45b48af90d32052a0b7d0b115ad052e1c9852a81e705bc3c1813f01e657544cd40f3827e16cc3c181490ace0a340798fd121ae0a4cae9939d25e6041c97d84f30e3e0fb40b0816302be47740a58931021a24b449d893f09a62392149c0f321ae16cc2b381491fa20a340bf816f027e1e0c1498083230e0bf40a0c0551f4d03ce146817f027e1e0c0a482e72ba613dc27983c1061204040a080f31605050609d8141076622ca184c783078204fc14682e72ba613cc0bf903d076246fc35a80c511063692173c16f027e1e0c4cd42938f0605bc09f828d02fe0e4c6fb864914e10a362b3816f027e16cc3c181490b860a341498505273a3f4497d87132c0e22ea149c1490f0604fc0b7828d052627fc3c19123075e574c27b85b32246585470c811902ba1e0c2798567027e170c383888309522f5a149c3810f0604fc0a4816f051a574c279839314e203741b68a2a851b0c244b3416f8efe16cc3c182e70ace05241fc8fd1051a043c0b7813f070210342d6868509ce11e47d7875b111222443dc82932736450407a8def15ed0a4e7d7817f063a4db4149447985ce103434283f90f06159c0b7813f0b66170c0b18393221a41a4538440d82de04fc3c18af887f30a340b782e7027e1e0c1c0830315f21a141fc839321b629c21fccfaf16061d6c444936d15cd0a363bf828d02de0b9c09f878307020fe45118b87145a46ac4449067081a14dc509440d870204fc3c1828d07f228b4173816f14462e1c8d5888f10e622444168485144a139c2d9855d02923f44095839314e20b4c9f1934d273611a434e8083230e359a1fcc78305ce16cc0a4816f025604fc29e939b16062be42428afa851b1dfc173816f060604ac09f85b30f0605241c089ff15f214f4097939b098e1a141468a7107263ebc5818afb0eb6459c4be43038b56485a0b7c12b027e16cc3c181490b860c243bf8567060614147e8893321ae020c8c38019003601542a98fa70e261c1c445816f223a0ec48df8d688607159c3bf814902560c243c1813f05ce2c0c1e0947906050f061c08783027e0b9c1c98df7051a29c21b6ca2d144e289434385ab0ef62cea184c5b321ae14f2173c783027e2c02133c08b15e904fe3bf82e70612099c2b4813f0b661e0c0a485c30702283457a82db02b23b449c98ae506c62c821b3cedb11110cce89183332a7e0eba1b2d615009e046489183af06920fe2199c11909f64a648f5905886131e0c1c9813f14fa2cb416d868706121a64a284309827e0b6c1738a0d04ce574c263814900c60e046fb8b21016a1d9a173c2672ba6131c0a480630702585416d80ab0ecd099e09f838105ce099c4d48a0d248e2bd2133c13f05ce0e4c1338381135228342d48a7c85cf099c17381490b6614f486b813f07022bd46b28b1885cf16cc13381490a7a435c215839306121a64168868707261e0ca284267965a04fe3af85b30f0605242e183810ae215a4ae98577027e51e49cd82e706c60ec41cb83670076050409d816f020e040420688e306660784039836505761794afd8285042a08ac1b687332ada099c9d4860720b1099e2e18f7f017e026c259859f176630645f28bf1178e306c157826686db1d7c2d985c311c615a4a3c85430a8e1bdc389863506da216c9d490350782454c44c905315ba241a1e0c8eb1e4a230a1b6c6f70a86170c05f809b0b3e1ce486343678ebe15c42bb813f029216cc2b4939b28f2574c2d78e4902ea166c0b08367029647242a4805106ca0ccc11580bf0e6613146f38ff32af10cce3af85710aee04fc17381490702170c3c185b30ad20d8c1b68a0b07822e041998a5c86db42cc4fe89fb20c227821b3c5710f060d3c17283658292170c2d985710ad215dc3c1875f027e0b9c1b183b110790d8e383811d2a7e40f41a484d108f205bc99c8e69091d0b9e3c1875f0aee0b9c1da83810ae215dc3c18393027e15a4a3c816305ce05243ec813b0d320b8cae985690ebe16cc2e1836314d21a941658f05180212c433a854d0e0a1ac21b1c7ab105d0b9e0a485710f0604fc1c987d9027605042b494790d3216cc9cd81632ba6170c383953f26ba0b8c173836106c60d9419580531abe416423c8a532752167c5348f7f0d4a0b2c60542e7829216cc9cd953f0e0e05040b185690b864384b09836900e611e45e7859e827f15dc2b895d30ad205242e1838106ce13ec03f807508b21114173813f028204ec1fc836d2166391a1fcc7070e661534ab281db10fd04fe17385712ba605241b384fb089a4bcc222845900ea01ec21584c90f061d7c2bb85690b8640f41d8813f2392) (ReplayFast.packedGroup 6 0xf9ca17938502e6003c29b91150fee075ca57438f838a1e041ca83e7001e171c16e894326ee4dccab2805f03b24d5c1c745cf8116173c0c447f1927e2a9a267c685099e4b123f6c39528091e565488de513f91e460398e74836f06dc492478d89de1e423bcc6a50f19173e55880b314350f466f28aa0879f0434902438f9bd6375c0f28e2c85bf1694a7c41fba50a38120ecc3952b0907161ca838f06860d341a581c503b256cc52e8a4f12ea293441f8a5b0b4e156427785cf0f2a213483390f514bd07660e2838f069629741a5883f14b60d0c1a6834b12ea0764af489e083b31564a3a884d018e298452389e2838b071441f8b2903f60714ad9834d06860cc44d382df03b22cf216fc34d03f656cc0e289a703ba2c5a0e2c1fb2b660e541c781c505be20fc1a183cf15c220fc1e88b2b0eef1fc454e43d1903e1e521e7c83f069a269216fc1c503f656cc41f834d06860e3c4dd8b31107e2d54273868505be2d843f88ab085bf0e8c3c090ab05be231c73592771ea907160fd95b306860cc40e283cf03b22b6a1e7c343069a265a0ecc7ab14721fb20e2c1fb127656cc1a6883f0bae1ddc1a58343072a0e3c3ca838f03b20f441e781c51d710766ab9882d07b607644c3877913523cfc92b482d9eea048cab9927b072a546c45488a7004a05cc01d8b648f2b0e8c3c082df2546231c99292771e2d1dde2d3834b06860e3c41695b3107e0d341c785d7136e0b643428777137e2624352939f272d1dde1ca83e382ba1e040c88178858f28745af8f7b16c507ee1a6883f06960d0c1c78331058e0f8c1e883cf0eee1e545a18a1103f62a9a3cac111038a1e545674777935e07144c943e3907e0d341a1838f06620f8c389886b0eee2cf45a18b33168e41b450847778eee28f45af91e3172d1dde08887948e27276c4de89711bba277a1f1c83f06960d341a18395071e0cc4463878125461ddc2c5859d0e8a4ec49c2817704ae4d1c07a83e310922b3c3898b4290930cc442443e3935e26f470e8992858f0f8c1e783d105b2385a0e2c2c703891fbe4c38de512c10f8e1ca838f10d6239441f834b069a0d0c198906307c61e0439587ef1f8a03d449888cb12b62b82465c9ad1196258a498c931128e24ee2d395049263266449889a48fdf0c0c49d899715c215643f785d1109a031c04589fa92770c0c49d9505128f2cac57891e3141124ee4d289b9126325846ee89a890d721ac472c3db1c85232e4d88ddd135521ae1ca93850b3a166c2c88173071e16e43cb834b299a50a48f9829e8f2b156403587951edd212650593cf162d1fbe4d58a61165e283c08791ee8b434b9c78a41c5838a16823c1c0ab0f5516867578849268e4d1476b8f0f0562366a27dc59b0b1a12620fccc7b03f231741038dd2871f20fc1c7416d82da00743c1438f871e0d0c27d834b2082296c5048b29153a2b84198886b165513ee2d0838f87360d2c83c84fb250649f40b1838f1bc21fbc4a3800f050624b4a0094ae9137354c3a88d568fdf0e6c0b1838f07b61fbc832858b02f11fbead9834b071e17cc47281728b430d0c198893b0fde168450888cb27cd1fb62d289308b431fbc49d834b208216844fc89e5148233a43f6889b272d168619893e7278e03d42d08775a7961dd24acc559115a3dec2d28b888fdf24ec3f7834d135d1fbe49d90410fde0d344b847ef86960cc41a6899312ee1fbc4ef48e5a852239249dc331127625649f380f512b747344fd4959927641041a5833127ce03d48e68a0d13da1fc44f0493b869a24ec4cb493fa7923fc249dc34d069625844ba834d20820cc44d4886b130d24c62729368925b0e3c0b947ef838a1fba3f8cce90fe242c2435c11510d642c20fdc0b30f5505ae0108015001a00740b541f998f607ec0fc8c708e27071438981c51d5111ee6ec847a924b529414d829f0492092c0da8609111a07520b5d4a502d523ae2ac810f0f2a4a52472c295053e092c34948cf8ab2043c82d9294919b2cf46f28ac48ecf1d9c56e48c984f23be2461c6e706c922ee45d89fc917f27f44fd84d1141922ee4f69301141922ce4b2895f260225ca456c5d1109a031c456921929b922b687c8b4680df01bc8d248ab883a2a42452c5d1109a031c45293c929c522968718ab4911726fca65899489d3280450689ed13c21a942744147a94618c40a345fd8bfa18043588ba888ab1a9422a478d978a4e5a26ec4dd2609136605b84d8815f02bc3c6487d9fca3e72274d07b09d21944a554699948a1a6217dce2d1c420bec6f5485b988234b41048d4e907b19f42cf482f98f2385c06a8cf2905b293ca828ad48f5701ac16c81c88f17018c0e447838492378226cc4d90d5222fa3bdc6a716410bce1798de08ef31ad44ba898713521a9475d476789c621f2389c3db1d790c3e272830e8d334564704468b915a3a2c17444d3859a134a33ac4cd1bf5192632b878a8c8f049ca5d46358e0240b2303c1251d01179600f91428b5f0e8432345778e0a37222b8c0f31c5d150e0798e088a7b07845fa4537851e22aa295c1e7150d147e16680e489f74d140eb812322ed134e05b949489a3458487a4337866e3ad2258c25912b6505c0f844a987b2256a139c25909521f4c13988cd25b112a64678d0d1191123e4448f95112111e6a80880f078510361e594d486cf420c1b3831c87f3)) (q (ReplayFast.packedGroup 6 0x449c3e388210f6622242938533114204cc3b18b0b164613b421a84390b564312014c395017a075c0b6810f001e41e401485cf0f8e228459590a9153900a600780292c5e2a749e4886d03f500d601a930082db003c014816d04ce2bc454e82c72601099e05e800f134a060e383839507bd05b601480bd0e0e003c0e28399047e4fec4c890a90d4a02cc44e889f0fc640e415c81c3079e0cb2014c00f017a0e540eb8b2a801f05b40c18267056a003c6ee83b6801f02f483c83950b724e140b993b102a6166c07a8559021e2f8ca8093cd2202227c09980c70ec6018c035884d0d3a003c2ea80cf098e00a215ad62f056a24fc54f42b5aa062b12133c16d03b22cb20c1c16d017a060c3af8267056a0f948ff83b687cb169416f958113a50ede5ab893f15650ad605e9079072a0f943894267817a58bc11f8993127e274a11fc399038a08fa0c1c16d017a0e5413381d7072a277cac083e5172a15440c14267817a07141cc904113be08fe85b82dd076d05b60ec85a702da4a54426823f04ce47fc9e48a9084cf169c94a884d018e099a11fc0bd0b4e0e641ca892d056a03d403588ce82db07642d380bd02da08fc8ff8337152108fe11f8f7d00c62a8422ac0b309de1d243c643e58e0e0f7e9c28173125e3df211fc23f11150f76383856f023a40f40808b1b21b905b605e8707072a07141cc816d07ba15bc08e83b7065a0754aa143dd89de506442693c9130d05b605e8399038a58bc38381d90b4e0f7415d82dd076e25e4277816d132a2754a0c8685109e2164429951d100a414c3d68873139e482c28f856b083e018c32687332322118a1eec1d9017a42dc4d443b78e0e15bc08e95811efa0cb42bb933e83b302f41ca81d7838a0e843c083df05ba16ba0dbc6ad036d060e5c48ad322ca2d8a05ec83f017905b64ea89951242276208cccd9248102f60b68ae102da0e541ee81d703062d1c55380bd135e0f943338b32817b2a9c35295b3167a24a449581d92c2a046482683b70202132c05e8b3e87cf0b343528ea487cb0e6c941878305690f760b683dd03ae2d0c50883e5167a1fc45a343e5968e58bc6ee8b3287bb05b40c18ae087a303d48a8418382da060c547833789de1cec68b907e83bb138c908418382da075c572416d82da2ca41ca81832b660cdc0b681dd216222744398777056a07ec75c4337830656cc0b681dd01ba27444c893fb2065060e0ee816d03060cda01ac2cd00690cde54e90b1058f227443981fb859a1a948a78b14830707740b68395270a054c858889f2072282408a9469030507760eb8b2b02db0e5416395b303f605b40eb8b2d066e3ae40ee8ac4866f1bf42ac92b3071d0b1e0b682c7141507ee0b681fb066e1bf44d383b7ab6607644a696150976413416f8101071e14942a8895512a62c4c96194bf17150e3e2778454866f05b40eb8b2c83f705b416381d7148225c427781fb2342227c84892110fda28ea0fdc6fd24da58bc51d82df13f2154422a416d866e3ac40b641dd83ba0ad20b6c3370ab205b416381d7072a071450695b328ea214442987b510e6130415a800f1d722bd458c8a5f0d0a0b344a5851f1c221934a0593f9045e0bc449c81fa866f0cdc37e838f2b6603ac4c383d1133d0e3e19b816d058e075c1ca85a7038a0edc1ee82b521620aec16e889d0fc621cc4f684e90d4a1de47ea914f015628147c58a02866f0b1c0eb8a0d01d626a20b6c3371d6205b219bc1d7058e05b42ac839528ea21443da84c1066e0ad20b6c2c702da0e541c785b7254d0e3e1ca962f07ca21541cd92830bae0ad4055838f0ef2263a1f2c6fd09de0e3c4fa8b1307a31a9487b82cd20210e3e39d86fd0b4e154444a416d83ae0b1c0e2816d128a28320b6c395038a0e3c1e9892d294a05b495385850b0e43447b486050e0226a40e281d90ade4164b039634871f0f7419bc39b14190b1e0eb838f066e0f442ac817f1bfa0b1a1e8c5a70ab257a44524337871e075cb1789590ab23dec19b438f83ae0e3c1e8916b16590f462d3817f0f2a47fc1e8438f871e269cb1781d724da0b7c46688ad09ca1544a958b94871f075c1c7962f1352261c49f899e871f169cb17926d071e154458984e52ad254ac42693ef15990e3e2d39219066f51d442680c729c10ad60e282b483af075c570839520821e040e2906b071e075c4d2870307ca15845048af1153a05645828b0b115e296c76a8799066d0f9682081d7038a0e543c0906b071e26943818af114122a745918159011615543e087b5028a296c4578b051615075e1c781c5072a1e04835904103ae265c29b8aa7142202cc3d583e683af0714381878103ae158439a839520d60e3c2e3881d208218d42db83e50fde15643248a0b1bfa2bca324c559038a0e543c0906b0e0641042d39475109a214406387b5103e051445b89e105ba192432e87f720423b8433c829a8fdf07143c0839520d60e3c4d385a70fdd075e1c781c5072a1e04835904103ae265c29b8b41166628442d184ef10cd14de2ac9475109a031c4fd808b15a9075e0e283950f0241ac381904103ae20b429b43e7838a003c1f3482d8ab20b7c2e8884d10a2031c3da81450fed207eaf488aa8fef1e5484f8a0313da278427282cd05ba22bc2808f088a6f075c1c781c5072a1e04835899f1346258468f898683af0e3c3c08395038a) (q (ReplayFast.packedGroup 6 0x21cca6d84c4853713241f883ef1292254403684ed1ede072442980ab10e61314883869d0a021b44340937084a71cec414402381064ff2010c00f04a60d9c41f86010c0a008c010874d0bfa0b8423d86612b0e16e4280402184a60082011c367001e008c14d87030f0242ac39a834b05c10a6e011815d0bea003c0098fcf04a60d9c17184c90b8a0fc430086050e9a377ca8986f502e60a6c1ea872e8047094c23d8021801e00ac00d80230042004c97f80270c0217d43c086951cbd094e8208391001e1804010847b04a60e6caab4367801e1804010836704a6003c01580130bea3f3c5294367801e18042fa86948537003c01580130c02008c01085f500361a5414d839107b2105a171c4c90b8a4d741f692f301ba0e84aea83671a220b8a1d0c0dd08f50e5e079919686cf245c47a8911121222e42a885eb11c10a6e300802104a60752130c261053600aa1a0c3b10f0a390a180c3892a910b8e47a89111172245c87d88f885bf0b7c2e9429d91c2239c00782c10055075614e9077005729ec53482e30b4e00ac1b3830114da075453e88d511b20bec538838106821b9c9ce8a770aa2415a1a0c2e30b4e00ac1b381d514fa235446c830114da0bec53880dd13ce0e04a3e922528fd0bee381856f07220d349b9937712861e04aca956505f61e6c3d38814860329ec01581d514fa0d9c1a0834914e20b8c2d3838121a629dc2a8830086831e041a0436786ce00ac1d083b9072d0e864bd81d514fa0d9c538878114f629bc0ea8a7d05c657a44f383a31c850d9e4bd82e3005629ec2d38381072229c42ac8301a0ae29a2015c02b01ba0e82025cddf24a900ae015897b13ce0b8c18083e100960d9c53b8f77109a031c536841d14d10d9e2db810729d229ba025c2e306a60f8c53b939d14f6012c37385a706cd0f8e17190fb14d90f8618084d905c629c482083a113ce29b4537940521f629da1d0c02b12f50c0626c802b06020e841a4897a87430e84538870305c629ec02585a7074e4e844bd89e70d3a0474917832d109a070c3f0953114d10e861d083430f020f82180c4d9060229c43c08e3886030b8c53d85a70c2900ae0ea8a7d06024104180802b02c60b8c538845114ee05e47bb85b910a621cc1f14451860200ac3cb83a728264e8433c85b711810f8e53d93a10d3a0b8c5398bf91d490c06537802b05c629ecaf484d9212a279a0cdc811211500ae0158a6c81fb066c0cf830080570b8c1f18a71005615647bb804990a21ed4260402b87c629c419a811105c6156453b85b7005605740bb80f508a204d2015c9e707c629c419a811105c615649e6890d026e00ac53d947520ba21340ab8155018e03f4a5687af0092234c46b87868983336492144518f6a214429343e389b211441f189e688a3114426082e289b3075453e445183aa410453e41d583aa279c1718a7b0b4e47fc537845109b229dc2db82e302c629ec2b085210dce48cc82344c194f657a4537445189b229dc083897b0982114417144c193ce07560ea817f0981075626c8a770b6e0754ab18a6f03aa41e417184e90cce29aa293d47514f513a61718559226629ea0eaca7b09b229dc2b08a7105c615642db85050e7651d44269067216213a437386f306ca012c46c88d514da0e9483781250156149c1a381d50e96181a293c2e30f56290a274c2e30b4e136453b856114e204ac2db875f0b96148407a84e92226290c7eb806b175913a6171855928ea213483390b114d91306260897a89b3136439d8a7a89b30b8c2a885a30ba22134833907f14d1133e2a885a3099d1146a818a6885c729e44c28a7909b205fc1dc84510b6603cc5fc82e31c164a9c1d944d994f216cc079929d13cd132e2d980f32539130606e89e688a3439c53c4447870a48da21ccdbd0ea236ea1f2c5a7070a3e6a1efc6e70ea241c21bbd31106ee467a1eec0f307521a2a1e7c807101e20c48489322876f1104228854c86c3041c93c432b8e2217ec196832b06c250921cad5971e1e3d743658f5685bb2fdc5f6427d85ba09f413d8cee85bb336c1408dd4858f11cc24e42b9906a380a15acdd71a1a56d213fc2811e19099e6708ce504de336a11fcf991ab107ee2548bbe83b340fc96f8bbe83af375c72f827f19e506de2ac92ac8307133433a86a310da1b3205ed0ff053d025e04b94ec80535244a7e400f907e003c05e90790052282a037d455111900a605e802920f2003c504402983b200a4007806f017a41e40c189ed0ab2169c2e8885310e641e41f38a02830741e4506406f83b200a400785590b4e17444269067017a41e4b1788ba8053003c05e907900de25bc01481830f0228cc51f89f7047e00d450d406f801e076403780bd20f206dc4b9896b12be071635283e710da21dc83390912302149c96241b783b202f483c847b001e01bc2778395038a15bcac0903d047e370c07a83dd07a606dc28081d7059a38320ebc9f313e227d20dbd03d2a7e04742b78707245a572c82c93b10b0a161c223887c80df02f40c1907912e6257c35282cd0e7613bc45185b90b4e0e540e2941909b22134428885910a625b483388250f5a21cc238917111664604368896907325484293868100de127c4ae935105ba06da0b6c10f240a022c55940298ade56046e1400f8052003c5944133826601b458541338e76043c578808b26da) (ReplayFast.packedGroup 6 0x4b4a31ac25923e118c612c916c8c13096492d460584b23eea300c2591ed517f612c8fbc8bf31a3c015428f851e00aa0dac1b500550a46148802a85130a240154283850600aa143c2870055092e125802a850b0a14015424d849a00aa0dec25903790b8612c82e0849f0964127425584b2095214fc29f00550a6614c802a8beb1a440154295852a00aa124c24900551796670827719dd151e29d85490a8e3e72171c86123f906ee0dd82e28baf19e415c432d8e0e10b419642fb85f64c042ba87fa85f739cca42401380260bea037c01300dd174600992c28557004c15545cf8026447a2dec0130e1914d600985348a6f004c909452780264012291c01322511486009902089d3004c81a44d980263e0a264c0130c811306009915485d7004c17544a9802642d2246c013218511ee00991b088a3004c9dc442d8026223220bc0132029103600986aa87e3004c89043ef802641621f6c01321810f8e00990a286d7004c434434b80263e5a16ec0131f3d0ae60098608804b004c012428d82e64b347cc95b682333e4408c428b8bee526a139c00f1f0d08ee3b88de683f7004c2dc85e482670e440078133213219cc139802b070208ec75381fa8477003c139837f0b7204cc84c8673079a00ac1c0817502a605740fd834b1bea03cc96a823b13fa2bcc82e8998847708ec54f89ed2bd2261a099c28b001e00ac09984a904e506de2b78732826704cc007827306fe16e41c8828d1f324fcc965862d1d4e0d2c7c9800b007a08d434a8175275619b4338815d0932131c007802b0d020b1415c81b715e653dc50541b785ba224484881b72422268a16ec3812a1e503c57a42b9879a558495b4133801e0dfc15c8f991d4e3e4c09942b9801e09cc14583cd051a2fec015413384e61e0400791952a220e441bf85b901e63e649f992cb1d4e0d2c01e914902ea05745948a09134a04cc595428b87220a2a139c391001e0ae4146827300550ae61468939001e00ac15c8e16851b003c8ca83d905ba544481b82dd001e4654a8883d9051a19cc84c872e85bb003c1bf85b505ba148c7c986951f3219cc14642dd86fe16d41ec800f00563a9c1b5856129323f7c34a867305b90dae753836b051b0f6415d800f005633cc6eb8265051903c673480f087c3375c1318e0287ab02749c2427d84fa43ca1d7ce31050233aa1cec5ff26c21bd21bfc48d001e47c41bf8e11001e0b4c01541678722003c0b3437f85760e7202fc21700bd0d2e753964327e50ad626d81f589ce13bc5c141b98e061c1c1d7418b831623f415a88f703720e0448c83890056180c0d281a10bee58bc0fa41b9856a23dc48c81b906fe22dc1a5891f0ece0cbc4838393ac5e00aa1bfc2b511ee24640d281a706fe247c6f988dc865f169c197434b8b4e08fc1c9802b065f220416885290ddd0b0616590fd21510ad60dc8919052f169c1c28614837306e448a42518e1e068c0d383ab024a0cba0dcd0e7037108fe3a394bc8373245448f84cb116e159c0dc913b2a7e229c2638793121613d4481806d08da23720dcc8f1099603cc48c90b1113e40e40dc41f58d2607520dcc8f1116e062c84f83b52555064614b85bd0055062e30185f7001e1a540c58191079a0f64007802b034a068441d4191801e062c0d083810056069415a418b801e00ac30181a5034217dc34a9076804708fc0b9823f284241e4007802b00462a7c5718b29047615640c58191074637d20c8d4211652057459691190e821bf458b92b32491062e00782510316358c2fc805d03bd008e11f9079001e00ac343802304a2059c145818b0bf20f249ea93fc8047003c015868720f2008c1d181f5079a1032011c013047e50840ae80dd001e00acab9927b1eea015c961853f0a9205d42dc848d09fa06445298f9903723f3c313834b08ba008a0c8c3d903221ad4458423f82ba03742e4800f0056012c160927b1eea042c29f85b7047e3f7c76242c1801e172406e815d009641e401583a303ea0b0411d9637001e41e41d181f50b9203740ae804b107e003c01583a3058208ec76e838707a9012e7de956f0096093a1eacb2d0cce2ca21d8c0f30b664a9a0cdc19b10b10e862f792b88313201c40780c7212258f40c4439b8026069490f436783c618c439942e3a596098214ec01301e60e5c0b981051f2d0a6e1c9802a83e3043c19a926129590086007802b00420f640eb4083a3ee3a92010c00f03e200aa009c01305c622a2009c0130b66551c0104029816600a2010c0130b6603cc26485c508f6057495388e2803710b465640138026155448b84ef29da216442987ad10e60084340829d01061b4400d869d1a1e02aca628904804300849b888e70107020c48486851239020e48b80130aaa53b4429887309de0fb407286d10c9a1a745d48d0f2b5a02ac3c54013922e00842ac94ed109e414c009937100361a04041894105b60a6a041c91d0b4e020a009c909123a24dc2ac94ed10a621cc42c87ad109e414c277801300420fb4342808312820b6c07286d10c9a1a7468780ab01c22a0c14d4083899217141f683f127021b9c3aa87390e7e377c0b188f8803713241f683f10b72492a009c021120215ac48285610ad60b6c14d82e30026006c04183ed00da13b41b395ab196e0fd44844367a6e21a0448b84ed00da0b6c26483f107de3ddc0e488530156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0404d8859102203e41e1409b8136009c00994750a520e0487280f9804e004c1c0832f05960a6c548409b804e004ca3a85291eee169c1c086e507860614404858120a61d64373939d15de0cbc14d40958e7e1b940ac85a70aa23ddc87d94e5063a213406387f90a5e414485f835d06be025408982a32b721fa49a5402782fe01942b080270e0616dc282815d0b920ee40c5929b05b603e404d815103261f1c5be82851c2d03e6084850508a214dc02d853481370b6c01385b702ba17241dc80f31f1e0514055809b1bbe1d1c356814b026a13bc07c86e72c4212741488e0c826b0e045488aed09de04d20a5d2b3061105160ae838129e64acc30a40f9870203e42d38b1f153e02dc09ac3cf28f903e61c085d3109e21648298811252e2e12013c17f00ca03740a589a9004e26640a285a707023ea4823848f0dce543c3408135132e1b2407c414b828a0e04a7d884f10b2414c408814b07860b2c550414b8a1a169c01383810ae640c4a8786e70d0204d447988ef064e2b5209ac5611f8a04249c083b916fa03cc1c091130fae04d414c82bb1f510516596802707022bcc3a09055153d009e06e81450536037401389a929f62164408905f15ca2a8415e908a804f0a6c0bf873b00ca009c82f82d10fd9009e2db85050b4e0a6c2e4838129f6213c829875b02a2009a0a2cb2d20be0fe209ac15d0b9219f46ef867b031e049415540af8a9606e47ba40238ac212ec05785b70316057400785c906fe1de407b8023077e2bca07bc10903dd02be0078999134e261c17d89a907461e040a5406580260d8c06e87c509ba01944cd8999001e0b0c4d3406589ba03743e2815d07020b142688065024a41e45738b0307563ddc0cb8b0110b202ac18e87ad0dce1eac528901d15264e2c57b406589a20b1426e80dd0f8a0db40b38b0305fa2a4c5808f7710a21ed40a28a51109e213438188fb11fe2b9c08885030b760e04a72831d0d021b9c37486eb015e2bdc2b596450cc21cb41988771222204d44a5868301ee2be42dc815b298e019457d86ff0836210a057c6eb0dd23ddc42c87ad10a21ed4412806d09d642bc0348def01ee143c21a84190c721a0c057938a85fb137406e87c51eee21443da814514a22b9c088838116020c7437383ca82b71cfc0ad82fd08d211bc24e84f115f50f2e58080dd0f8a05741c0927b12962be42dc817501ea042c09a8def008600ec198914915ed059e06e87c5058a062c00783cb15ea0e8c3c08703118e059c93890ab02de485498483e28797003c3e983cb1d720f3415f8e168fa7003c1c08167004e539472187811659134616284dd164e2bf41d187811c850b1626e87d315de2bf483c82c509a22b7a3e9c4dd0fa60db483c8ae7152656c47bb47d38b4603743e284d122662bca268c0dd0f8a13421b6cad715aa003c1b68ae289bb037426e87dd0f8a1f4c54d47dd8f8a1f4c164935b16491f4e1c085a305b61bba3e2c5510ab2268a26ec38115de3ddc42c881128fa2a421b1c0130fa60a6c3e2836307222c043ee8b0307521c0c8ed869d09b91f761c880dd0ebe03cc5f94363870203741b187dd0fc60af45478573130d1fb606e8301132d1f8e2d1855107021bba1fcc381134e15cc571436381ba0e041b189a715c60b441fc47dd81ba0e044d48ae5066a41d21b1c3a90e06476c34e82d106c51f161c08adf0722037414d8afd164a268c19a94fb10b220443e247d3a0be004a26ec2d306c713bc1b1401381e6282400989ff1416169c184c3810c2907769d0869d09de51ca009c01301e628241c889fd001e282c0ee958106da281a0eec0f3141225842ac839113fa003c50583810d0e53920a5c14b25ad004e50589fb070203cc504801312c207744ff833520e653ea0eec0f31412004c0ee8a0b0b4e25842ac84dc83bb0c2450580f31412004c4b0855920820b0c4fe401381e628241c0801313fe07743ee94811402549442c88110fa51f7600989ff061203cc5048a071eee2164408948714151be634e86f88027282c0098a0d0fba03cc50485a707020e449ce89fd0dce123c94b47dd81e6282450585a7140e154426ec391117d004e4fd818b00250c264fd80f31412003c4ff829b141627f486789610612280c26e885910220e043e9d47d13d913760798a0909ba281ca409525140113760798f7714110c2623e81dd81e6282450189fb07020c2400789ff0536282c4fe90cf12c20774427905324dd07760798a091416062c26e8a0108060774503430986fe280c0798a0913fe0c2450547c787521dac41e47c1873e364c0648d228f5f166c0ba47a78daa321c2ea479b8982063a3ccc0f323a62bfa12cc15d270906ee12c81ba8097096402543dd84b23fda145c25905150a3612c828c80df09641ee402b80de00aa05ec0bd00551e36932802a82d705ac015400f801e00aa179c25905e5052e12c814a8f170964a4f477984b23f7a17fc25905fd0aae155802a8eef3c9c015476784b22a223b1c25923291d36425802a8a4f149c01545218a4200aa09cc25902711d2e12c8d5c8e931f74015471384b2505a388c2591f411c3612c90128e03096449a46cd84b23f22356c25921191aae12c956e85d70bac0154695ab1a00aa348c25924011a3e12c92588d1754840154679a8b600aa33ac2592599197612c87d28c934f1c015464184b2) (ReplayFast.packedGroup 6 0x151c45e41138c5e54a4ab283b6821b004c0798065134a520c09a400181e6004c09a833100ca26940008b23020e0432000c00101ea03cc0098135066201944d2810d81360434840409b813603cc009802115fe0b6c0138a0907020a6c0a4409b81e6004c0108aff004e28241c0809a800303cc009802115fe009c504838100022b8408a811301e6004c0108aff05b6009c5048381029346ec578414581e6004c03289a5023a04d419890808003004c0798065134a047409a8331210203cc009802115fe0b6c2868135066201944d2856f031605c48eb806326160514000922d00ea11641f781af162a139c442835722f20a42000c01301e601944d2856f026a0cc40108aff23ae422403182db05f219340138a09161605240f0822b04320cec6ed8dcb0a2600020a4c01301e601944d2856f026a0cc48eb811d0cc64d0419541458c9a004c079865b0c422c2ca75924f162904d600980f3004e282409a8af102b2008457f838128e104d600980f300422bfc54e8145026a01944d2834916520a6c2b783810d0e0b0493a8b2b0dce0e9c9d090490e023c6a0a2c01301e6009c5048ae1022a008457f90cb15390196032801301e60084a1f8afe826b03cc009802115fe3ff414d41138536026e4408b2880cb03cc009802115fe0e040138a09246e2bc459485a90535009e00980f302262c740108aff01ba269409a879915c204441c08a9d05920ef440587b521762c2c20f880920a6009c14d8af11652026c795806300d62c5452d84f12c65009e079801300422bfc06e89a5026a1e64570811107022a7416483bd10161ed485d8b0b0ad642f4595870301e6004c1c0802115fe03744d2806502262c7454e813515c242f4595917d0f32044416483bd10161ed485d8b0b083e201c8338b2916fa1a1c01390a11e0612d4a2683dc826b004c0798a9d00422bfc1c08b29212a37cc595411381e6004c5948145100e004c079802115fe03744d282db09b601940558145101a1ea4070806b14b6037c0338e87161604d4578880920a63cac5be838111a22cac251815102962b840888a9d0fd61f8426d82db09a61a9c9e2823d0292183408988650151052e381812507560d1c80e814b0651054600980f300422bfc06e89a505b6136c03280ab01c201ac52d8e8716160e0409a8af111a22cac25183310f32463cb22814bab523f0a0a2c01301e6008457f813515e258ac54e413581e6004c26d802115fe0b6c03280ab07020a6c594868702662cac3a383a90e061df434e875d1d06243c436413389b6129459d409b802603cc0108aff01ba269408882db07020ef4404880b20a61ed404d41138dfe18ec182409b81e6004c0108aff01ba269485d8b0b026204dc07a8555164640a404d40658702004c079802115fe03744d282db1f4a04943cc83bd10161ed4086815d00ca018c098813701ea155497c8b2280cb004c079802115fe55cc7d2812515c20e0406e82db0f320ef44039067004e2bc44049053019e019404dcb151e562ca2032c0f30026008457f8fa501ba2694092879907020b6c1de880b0f6a2b84091815d031616e40ba80f524861554591917d08a20a14a79402781e6004c1d48b2921622caa010c01301e6003c594868700420f5c09983d927ee3842010ce43002603cc0078b2900421a1c72f4021879204ca009c09b0042009c0798113026a004c03285c90a0a158406e85b717e6181c1d2812506d2406209ac09b004e2c042d3813520f655a494a8f7715ee2be44cd948115f904d6013809b02262c0c8b7884c8227009c04d8b01004e026c5498113002600842d384ef1bca506456b8853274221cc34e875d0535044e013809b00422c0414d80dd13361564a3a885310e61c0c37c90a081370e4401040238382127a010c09b00460084089802716064cf458041138042008c04d802707021c0c580811315fa15444a58af90b7257a44cd856f004e2bf42a885030b4e0e04a3a831d29ca21343738681018e478484f846915ae127424f8349023a131c1f9873322b64c2c8ec4113804e044caf4899a8227169c013818b07024e7437392971122424483d840315ed03e62ac912a8043044c09980f906fe16e40104113801e0e0416986988043003c010816f038217f424f40f987ae04cc1ec837f0b72003c01081c117dd008e009809b004e0e04011800f01ba266c58085590e7e13bc4a580651ede0d9457c856110a21b9c95a851d1f8a0fcc1e88af68047008c5be40f7a03641ea04dca91004e2b9c0078af3004603e44cc82bf0166568c57580f715de154404d8f7681ef0d342b7818b020e03dca4091b723ba01cc24640238026008c03240f98ab22a440138ae715e6169c94a809b909a031c04d8af501f2107456a40f98f02062c1c0834327fe16bc39c87430e8a230c26c409ba0ce02568548af2804f009c0098381012a026c2d380f90dca11e41e186ef1332261c40481890f7a155c14d9053015602e42c0899d24ce26847c5899e81f3026c04a802700260e0419782cb0536261caf48a9081370254013801307022a7c4d3809b15e6022c0638cc88137009c009838105360af423c4095804e004c1c08095153e426c2ba8614812b009c00983b90702169c04d884d109e216406387f920a620441e180f906a6056439f90bf252e2df41af86e7012a0a8c9ce8a9a81f3)) (q (ReplayFast.packedGroup 6 0x40b940ad800207ba045c6f32739012e000817680930e241c18af2806f0b24004c04b001e2a4c0568a9d006e2a440248a8f0012433c54f400980922a3c01b8a91015a2a744c3800901ba2a5c4f680cb213e2a6c0639481109a549454a4049806e2a440568a9d0092261c06e89ed1bba05345504049806e2a44025800f152602b454e8049152a060454b900d153d012601b8a910096003c54980ad153a13bc2ac85d5109a031c04589ed024a057442c87ad10a21ed483382db00025314055819707562a840b9874101ea14c46f7403780922a3c0568a9d006e03dc82f89ec809302b454e80370096003c549855900022a7c02494fa81ef02b40f88a9c815b012c0078a93099627b4aee82db0efe2a8454f84ab07622a42037c001254d012e0258a97015a2a740048f6d109a21640638811057e27b403780fb152102b6056883f15260b3c0258a97014e00048be8d1c815b20fc07b8a928097012c000828d03b101a60dc817280970004025816300d2465c54e406980d20772025c0010cba1d2c0f7804b153a01a48be404b849e058400a874b0cba2e9c0c5829d0b66012c0bd406f815a2a7482f806f2bea2a3c5508a9305a60c0454f40ad81ba261c0b485c9000201a454982cf015a2a843a3825105d22a3c34883351bbe2a6c54f8389182902b60348a93059e03744c380ad152e55a4ad18859015620448378193151d02b606e89870b7201a454982cf09de3dbc426885910a620443d6887303262a3c83780ab298a135c54a956b153100de01b8a970013261c06e89ed2ad200244269527018e2a84a5680ac8303065454d948103010656065922900d200040b980f5130e156454987b524862a3c0c0c069130e16e454982db09de3dbc426885310e645c454c818109ae2a840a6909513d906064c38f6f109a419c05580b513da0494837819515220eac8818aa0820f000412c40fb80d2435454940cb81ba27b47bb884d018e00dc548936d213e2a84056c14d151d00de03481dd072500264c38037058a01a4549956910a621cc42c8811109e3e44402885109ca169405a80b1015a16ec46f88db0af615fc0ac815503022a440ee80fb28ba00243fe82f3020e2a6c2a8913524822a542b682d10916032c1e283c306620e343d383df0da218dc37b83eb0a710bce03481591522077427282f307e6456c54d85b70cf10bce0348159152207742bf956910a621cc4278f91100a13942d280b5153202ac9798a9b24822a5420f82d10916032c33c8589153e131434e914e85a31a1454f40fb814a3dc41f983f725e62a6a01bd569109e201446f88db058a15fc0aa80fb014a00dc7b842c5aad221340638841151e05345509539153d0536034814d152503eea2e80fa8587128c8a241f180d22a4c0ee8393152e3db442c881110a21ed44278805109a031c2d2810f0ab2000427281f1151e053454f8aa12676549c2bf86850916032486c8172857f01a40ee808b1521064e5498335078e03de1c48a9e80d30004007806913da3ae483c80dd02ba2a7c12c927b130e2a5c2ac92c5109e414ca078a9105e6064c6f04069801e01a45488ddd154219542ac82c3153d01a68208aa1001e0afc5478343153e1c1c16984ef11be236c2d386870e765064427885110a6414c3da88730eaa543c3ae94cf0dce0f7c350869f0c9a183c0a485610ad6261c54d8a95021e1ba407b8def00d202b4058942a857f3dec90d898724da2a6a0eec001152651dc54b956910b22044a438a9e829b0afc4298873029a0b6c54f8a9127421a740ee914f07262a5a15fc4ef1ede3ddca0c89a7164a041c81e414d89de0b6c0ac86e501f22a7c4d394cb08aa295c08e80c700c60cc4426814d2a5d0af60009042856f000471c42aba1d20f12151c5890f5d099608783c5219a201c405858120ce1ed43f28760804f0994013429f84ca47ea14dcfb706590a662f8839c84e7086c1394291ab3e09c208ac0d1022909461288604807300e48e2414b834a052a142c5b706c109c692f829484cf0c3491e423d869605e210cd3210665081ea52852683ef02e4354837683df33e414f41db8b1623a20dbc1b7245506e6130867524bd06dea778bb6835f19dc4c6895e8313329c660875119790616027839a8027004c0c28cc301b235820c2c0d325d505460868c6f02a20454625411381660ada086c113021905d60ba826704ea09c20bac2671c1209ec6e541718e260a220b7cd4504ee348a0b3c22b05c905460a8839f18dd056e5d08b9f0b3d05461cf920c829718fc2eb41498e0e06da0a0ce3119d609ec6e8413f85a616c4215812b08e213cc17f813f009e05020a3c6b72abd05161a781b6826b07dc64c411581a60334619411381a21f02086cd9301b6332a010c2030042080473b40278062009a04dcc270d823092032c5c523a1009e04890030f3e1e747df87db1ece179c1224021840e080a009ce0d19d6032c6b5400181e6004c0138a0900022b8408a809a8003000400980f300ca3df44d24001821a000400980f300ca269487880210ade04d419890490f0a044c916807514b6051c0a481db03e5044e0798013004205140b880f500ca26942b78135066204743838001209243c43c285c7021a044c5918b290dce0e04585814b0a2a1a04409414b81e6004c58584ed29d62c542808f468293171c2b795652a46) (ReplayFast.packedGroup 6 0xafe00082be8af7000494e4259800209620edc00103b515ce0008f2c83e300040f842a580020a922b4c001276106ee00081ba847f000411f43af80020eba08cc0010231152e00092868a8f0004a3b453d80022ffa29cc00123c900ae000802a850b000414240bd800202f229bc001282514c6000878c8a5f0004652416b800205aa294c0011b1d149e00087768a47000475b451d800248c228ac0010c85144e00085ce8a0700043a642078002081a148c00105211406000874889cb000479142618002098226ec00112ad096e000825a89b300049c242e980020ba226bc0012aad134e00095b689a30004aad44bb80021a52256c00129bd12ae0009096894b0004a5244a380022f82250c0011e2d12760008ee6891f00048d1448d80024a8220bc001082d11e6000902a88df000483244698002405a1b5c00106d50b7600082dc88ab00046ce4443800238da21ac0011d1d10ce0008e8c83ab00040ea442f8002373a0c8c001032110a60008c1288370004608441980023c821bdc00106f50de60008378881b000464f440380023ca21fcc0011df10fde0008d2e87d7000461a43e1800233921edc0011d110f660008ca287af000463443d580023c621e9c0011a390f460008c94879f0004666437d80020df21bac00106e90f360008ed88797000462743c980023cba1e3c0011e6105de000800f032a058c1df806902ed0efe000800f051a19d494541d995e2065e1c38b28832b01a40cb8001001e1a1c72f8e39051a06541df83e0832f01a40008797078e2f742dc8af3001e065c00481d919e90f1e007828d0c6a397a1dfc00107aa1c4a0ecc001032a07620b7c00102de2324697416f850205ba1a6cf0704ea3512197c475287509ce238950884e300047184209800209c20f4c00125c105e619a880082e7184c0f49008805f003c0178fc7069900be0008273001e0cbc017885b0502082465e402f801e00bc1408cf2827b00040b981790b0e04f21dec031226d0ee6215935085e7000471a426f80024b7400082f304de09d467e43b783160ae21d2c00125dd098e0008e991e5e098c77443a3800238ca1a6ceed0502346a043c03b010d0086010834c873f10c4775402f997a3d347ad8d53005e3b2a104c2091eb50e76110924487070e0c7ae8f5b0d7a3c2a1b6c00d06d90e4620691088707569c78686b90d8e3c3a1c0c7710f0a132c1da4325907e03ca090c3b302420c921bfc173240605e21bbc62904ed048636f81212b290db6305923484ef19cc996417784ee05da043c561010d022685c808886d32b9c1c38b008037006c6558f3508623cea00dc01b195210cc79b401b885e006a135c9cb14562ce45bb8f7b16f105d6769826b1df105c676982691a4501a609c800f000201a4000800f027209e40ba828d0b7205e4953816102e109e613c8e351c2209d4677427984f20a042f242799c1209e467243678b7212621b2d1bd21ae3f2a1b1c5c5227100be308802e86c33ebc3a08b5086bf35146a186b91a8d0d766b68d710d7235ba1a6cc9d263631fa0a4c34902910d0e0b185b90a450cee02d8443096610a214ec267239500ce019861709061a3214ac5b9093d09de13b827904ea000479942779aa609dc0fcc0011a6507be7798ef50862324a017c4310c7600bc32941e3852a46d40f7414f834206940c840f383f24c74aea84cb029e03cc14e800b00e6014c172961106761c644c18a510a7a078c7f68de71e010ceeaea814f01e60a74039961105ca014c03a805509960cec0fc85690b861c842c98bbd237e13146f3881906ce294214ec18b0539053e0c581f9029d03ce0c584cb03f25754079839702c60ecc84b82e500e601e41a5433b8b6603cc9d8943283f307e41a7833b06622974aea85b30012297c1608389070a1924527433b869e29440fcc1f901e6477a0fcd31d069e0b9439485b301e607e412c8fed276217c495382570521053e2b4814f02360a72179c2f31a4507c6ac281f084ab17c412a43339aea0334679427b9d3209ec6a4432f9e3e0a04696432d89ca038c3d488532ad10cae396920f0e5d00be4318817014e00ba17dc21b05f50ca61c28ae8864f20dc256431d80023bf2184c5970e420d2a182c0010a0a46f42cb93848143028401243018b2e0bfe2c382fd800205e212fcbc704be2ebc12e8baa84bf09a412f8bfc85f7087c39a42f39df209ec73e42d19db248fc77c42cf841222d2164c00100d10b16a3189f7016e28da127cd8d1b161afc6c44139801e093c1ec813903b109f61f7856f0f2104e609c827d051b3afc007427d801e093c1ec827c849f0f4c127828d07b209648fa800e851b469c007424f82721a5c7e383d307b60f6400782e1043a05cc164824f02021d2c300900b1e59093e12781730d220b1479686410c62389c14683af049e18c43488641051a389c727424f8b66093c1cb42c9801e0c942508a81058b0104076955b0e9504e61ec82bf001d008e348813900450afe2dc9385049f4a9c0b0824e851b131c15a8f8916f509fe390808084b301040b940618a7614fc030425182e64e1401d834a83e316e411e41dd8c5a01040de41978d221aac812824e832b19d40b941938bd600220c0c6010be63da209cc139001a554a0bdc00102e905de77e827f1a55053621690ef004903ee58f838515d903de40883c48197))) (q (q (ReplayFast.packedGroup 6 0x14f404381010276050c0c281bb0bce171c18482fd0b0e022400941bb837a183c0c04087819600ec18080870c1e06ea0c0c2910302032c09e803b0a7a40bc056867317d213a40f58bdd06021d620f5d02f015a2fa429e867309d200ec080813b2af63a440c295650e2a30345cd8bba830304f42d480cb007606041808707010e06ee13f8591052d04f60de853d0196033c09e85c902ba0bf426c858703d60a4404c81bb0302040408283ef0ba2554438d84fd056a18720ddc291027a033c065905f03dd04f60f580cf0522032c0dd813d06ee01bc2db91151a0d04f606780cb02020414148839b00b606ec1bb806f02c6161409e829d0d5615ca1bbc5312382562a0f5c0cf037a032c07a829103de01bc2db85b90376092c0f5828927ba502c9fc962d2a22445c1bb808b14aa29648e18a5a83d7033c1488b65019607bc03785b9037a02b412c81bf03d63fb20ddc1bb0e1a02b20f7c631097507ae06785ef1fd607ac05687d72946445c397808b0bce072c1d3875b03de1d7601b86348eb72934588863514aa25d44628a5a8ddf1bec2f342918522096410441dd815a3eb410441bd872e165c0de81630b66170c2ce81dd03c5095635684ab0dde35a20eec0cb04b2528c7f68259064a16cc319937d06fd06f60b18161019612c412c81dd037a0954130460f8e06179a1b4c60f0d0a182a000c4610002022a024c04906d10d9634d83648eb3021c13f474d9ad2032467344b98862022a1d5c15d07560b9c8c485d10a1612e2350c56f0d4215323a5c0ad281a082203bc07701151d26147849a8e7b1cec342900f00111ba638e82b6899f1cf437484ce85eb0eac2e480ed05ea39a47c293951fc646223a2c5e7056d1d0e0ae87418b6e0bf220fc41f01151c4eb1c808a85db1a1c17645658aca022a2edc5db01151c0626384df038d0b5eaec82d68dff2e448ad8ac689f7132c7f780c482cf171c8e384fb0bf20fb4193854c801f003c0b346f9801e4cca1b0c00f06c10e0600783808243003c0904369801e0da2135c00f04d504fe007813e815f003c0574341801e0d0237bc00f11051bce0078a488ddf003c8df46e5801e2da2357c00f19191ab60078a7e8d57003c4c146a1801e57fa34fc00f1f5d1a660078ba28d2b003c53142e5801e0b92348c00f16711a3e0078b668d1b003c57c468b801e288a341c00f15f519e60078ab68cef003c4e24675801e2d32331c00f144919760078b6e8cab003c5a74649801e271a321c00f16e119060078b768c73003c5ba4635801e294230ac00f14c9183e00789c28c17003c4e54609801e2722303c00f15cd18160078b4a8c03003c58045ed801e2bf22f5c00f1335179e00787848bcb003c5bc43b3801e0eca2ebc00f157917560078aa88b03003c55c457d801e2aea299c00f1549135e007898a895b003c5144447801e289a1f2c00f14250f0600789ee877f003c51543b5801e27fa1d8c00f07690e660078b028723003c5a9437b801e2d421bcc00f166d0dde0f08feb10550dc63a88e5e865312b47ac43278ad639e2176c38905e50b7e3e481aa852f161417e41f788c2022a03fc07f011502e60fb85810171061e86b808a817302e40fb818722e615f43e18533064d08e623881c7a3aa022a0e1c64f053d03ce316869281170e6407981c31616022c19a83290bda0f12079c0f30472071c1d49123133908e657480f3052e08e20cdc19b22990a5e58682970731071e50080f3038e08e68738b0a838f022c54a95191bc9022e0458ad88387439c079408b811603ce0798b0e82271a14179408b838e439c58682f907322c2c16b8ae90e8e4e840b183a706f61a7411c808b29f621343f0832902262a52045cb0b133a003c3878b0d07324e8434e83a70e8e058c1bc82ed06f608fc1a4943703860e4404582df072645f425542df86520e6427782df109a214c3f088731d4a54c4560432985b60e6216bc6e502b20e1439f83e505ae57a484e80c70ff20f0482841c7a12a2802079c1c7076203ca0e3cb0d1616071c4ce837729f5071e1b880f386522c341df84d701e60e640e38a1528be28ba0e3c399021e0b6c0e384471555173e0a9839681e7003c0798399136a1abc4b444d78ace51e4583879314010efe2658329961a0e64194800f0ebe1e1415b41c7838e42a21d6c0f50d150e660078af686e32c2c1b88b0d1eee0dde426906721522a521b8c16325f62c221b6c3851e560b2ca334351801e45f21a6c385056d0cae32884ed29910b7601e80ac851b3b242188ec084e709640df41e9801e0caa0ebc16305b907060078afe832b003c56b4181801e0d420b7c16f069a0bca0bbc2731fba539a09cc00f159e03cc4c94023804608241bb80ac804718240e0813902ee16d401141778c12070409c836d0d1d04e613087631f265442038c18b002a003492a836a80d3003c1d6402f976a0752007c069001e00bc0eb828d005e003c15f81e8805f05dc09c800f00e20adc36681c1032a058c1df8181047200ba0c0c1db09ae003c1cc81810195076e0ed806e800300041b845bb800248e20bac00102e909e6000827886ff00041bf417d800205f20a7c001029d078e00081e285a30004168425f8002097a136c00104d916c60009404847b000411e45af80023f4a128c00104a1050600081408b5300048ef4189800206220dcc0010371) (ReplayFast.packedGroup 6 0x20c0968b570092159ca448807130251e45ad40838ace0b4c033838907861a1c1a38809101a414c43987570dce412432682930cc100a63038029096219840418067068e463425890490dce0b6c0298af10ab24b144298873109e414c42680c70b4a179c5798685229e1d5434e80090e724f848c489fc80cf019c56a408380521984258806721ce021459a84e71546132c0418a0e810b00a423e8661068e12c4824870721ce16cc2e184cb02ae0fc420f845d0e6e049a041c15708da0fc420f82ce8053014c04187b30f6a031c4288bb115e2132c014816d143900a630380830f6a21445d88af1010a0b6c1a385670f6e21cc27086850daa1934014408580a6020c3da885117622bc487384e100da019c59a84cb141e11b4551408380a6181c2ad80fd15e22bcc16d808300da0cb405281c908fa442c042864f0d0a13840f08e0d18de393c10a904b1bc606c46e840fd8c0e2bcc042864d0ace03f41a38029a0921b9c87382db09c2014c036815309962ad40298029143d054e2d6873c81fb439c30384e100a601b40338b351546253c2658a0e810b1384029806d0ab6181c16d808501fa2bc4962832d10a2120c8cc40fd81fa181c09684e100a601b4559894f09962872096d0e716c5021616d84e100a601b42ad86d50f4e21b443b8af1018e209c04285b3087604b41f983f501ea132c02593611432054c88040fd8c0e1a142d684e100a601b42ad82db27221b54578886d10ee16cc87380c720ce209c042843b025a0fcc1fa80f50996012c9b08153143239945ae406780a6019c30380fd21ce10b416d82530996287a216c60701fa439c02982db16c644f44768a8b07e22d6a033c06701fa181a033c05300ce181a20ac4f70bb5049e72c804b0b3605842a684bf024e02fa1f4c56509ee1772167c0630115053638785c702990aae16682db0ba905fe238875c810b1ee4413891280e716ac28840539332014c1928af080a705fc4cc80eb13320b3c383834900e6014c02a943710fe1a82039c999059e01cc383811d0ade018c1f4956910b21eb41558105125e021417e808705fe161415d89fd0a9a12dc20f8aec85570fa4ab488590f5a214441280730e0e04742b78e5900c627f45278089096e2bb42e282ab0a990fa65758079831607c2039c18b00c601cc03f80792a4a13ac1a588590f5a0fa41fd8607142e482455643fb80e607c21f4d52510b21eb4428882509d60fa430392fb1432482455743e98aae24f41fa86e7087619340a4432b85ca021a167c9991efa05fe2e5817f0c0d0aae20a841f0aae0caa0cdc025085a50520bfc0fd15a9055e1d986b5059e39020aac4230a9903f657980fd15e2169c06e879481fb066c4cc40b1883e1172033c2db066a0f1440380c729fa02c43f580fd10161ed4404880510f6055c0aa857f0aea054c54589eb02fe0be43c98ff90556155403380d101920fa43c684f700d234d21f4c48b090e185c1f483fa8f2716cc88d478da1ce2d62261c41f09851e1607a80ca8337066c578478180c606020cdc2db09de066a3bfc50505391de633087778962107c045476180fa13023aec41f097d1be62d691928d431be4350433b8a920cea11ec5b9047909f61a7827c86131644184465f9b5207da07dc0fb0d0513fe0378fb283f3226c0fc41479ee6051a1f0c55107c10cbe2dc832e86c31d7c1b0442b8df2307a042c42b0109119621584fe881710ac205441188561042045c4650115117622e808a88bf117c04544f189e2022a225c44b01151136226808a87fb0ff404544018802022a227c44f01151116222808a88831104045443d887a022a03ec07d0115196632c808a87ff0ffc0454405880a022a32dc65f0115116e22d808a8ad7196c045445388a6022a22cc45901151126224808a88af115c045407580ea022a03dc07b0115157e2af808a8847108c04544218842022a258c56b0115053e99091308057053c01540bd896202f23adc53706fa0e9c7b4456d8ada32e2369c8790da51aa62a094388cc3198404544a7882a129a05cc6a9017100be698802e89ef13dc04547599a7a53d46d3474d8e9a30dc0668c508e9b034406b8cce8553367c69a80c9195505ce3a680c91b4635e46c18da102e60aa23a6ccfb1a0a34dc7bc8173a51a05ca185c30b1c251c56130839b019d0c2e63a80d519e10b4639b80ca84bb0c34185417185a205c413a825d1a251c366318f8101ae338230ec74d18d509ee13d83c8837b1c740de456d9ea610c47a444f5997a10c47a644b98a8a43b21afc0c906bd127669f8c391a86118623084b882eb05d424e406180c2473c399447ba21209821f8c4f501150b3e8a28af4840715bc23d942307e104d62b6808a804300841678203026a320a1bec16306f9006e00d81f68b474bb415b454382ba032c25dc03b08d1118e8ae808a87c3168c8af43d98c0e0f4e0e085eb01f20ed21e8c3e30bcd0a361468c8e879f06842dc825904790dde2dc82cb8a72126214ec5612046114214bc2a100110a46165838a83df19ccade41eb81a2035c1e741bb87b206ec22a41bd8e3e08ca0ddc0d101920fda0c0c35103010616231808a830309e4164870d019d050e2a180d507c104f63b485e68203040409e83f901ae0f4a09ec0db01aa0fda080c3d107b203641f5408985b21d72043c1810522032c09e803b037a)) (q (ReplayFast.packedGroup 6 0x50cc63c41318bc60adc09084ef03b2058c26c8ebf0ece397a096d1850045048672a80338006001c1d28df9025a019c09080330f921f6c09f8e25026246e499b8e510196024ca008d6a826304c409fc0330f921f6c090812d00ce000c00383a51ba237e40ff81e51c9a378c99b87d51ca2024c6b54033800e37440198e4500060e9401c4121825a001c6e8803318de04840fe81318e523892096c12d1c1a04c472894a7227a179a098c0071ba200cc7228003074a06643e487db1bf20b8c0498de31ad61f54090821505c904b6003800301bf0aec10440958a6e008a019c007000608240018007012a11f4019864d074a37446fc82bb05ca0784115821718de378c01682ad03561f243e782e30f42400c06f87ad0da5025601992f518de000c00383a51ba237e404a8ceb019235ac3ea8de306e6394431f94a70a0102560018007041100ce003800303aa18ac019809501ff494c0654095800609c46fc8007074a075467580911ba23934309803103661f243ed80ff012a4fe42db84fe81ff091c33286928067001c00181d51c9a00cc1d28bd117a6125c20083e91caa179c258870301fe38ec3b587e70726000c1388023012a069c1a540ff88461c840454033800e374430986510006001c1d28dd11bf20754675862b26261f343d8803308fa0a7a019c0071ba200c4207840b008600fc2868dc118de01b407f4007800637e4138800704d233aa003c007025a08740018df9051e393c3348ceb012209c406594a31ca61d4401987d71c8904b6003828f1c9e04b4726812106ca395435c8e51294e179a096c007043e09ca093c1db004504867268c6f08c23912003cf811c1a021c0018df9041e0a5c6f1400399d604846e8814100060a1c0338e0d002614c498f87cd10060d4c13882910011000e0908dd119d6393c056812d18de03246b581312bf204fc3e6880319d604b463780c91ad60484727814104e2032c29c8c8900060d5c3428043071a0d4c992958b1ca217c435c840f0cc23932001c0cb027e1f3c40d87a10f921eec43081211ba202b40968c6f19d603246b581310132393c30c8031028202a40a98de3000639341148e25000e386c07681271ca214ac17c88571c75049eaaa8e3a80071f3c40d813f02a6378c3d08121028233ac6e880310152000c3e48861015a04b463780c91ad604c472786b9224a394472a82f9024d054e06580f50a72322409080ad19d604b463780c91ad6026472781a500b2085c05f84511c9a132c589955907c22c5209fc12102670b94056413183ce08046f187d51c9904b609080ad05ca04840568e4f1ba233ac0f0822b042a57e47268de30f922184098863b1ad601340e882f9025904c67278121015a08ac7268e550d7239446e88ceb03c257e43e6880304e2050404c804f264a02fc1a9905f071a1d4472980cb057a0e0491d85ae824304c414182891c1a3e047278087044a0482096cd6b002604b41418131875e24e4727412d99d6023c6e8814100620a1c7278619019206cc63787cf0f4202a423e835725ea393435c8e511caa049e1c08e3a82431b245c640fd8b6615942ee40959bf20d5470d4085a742008a041cc2b240e318a039c7511cc501c636c86ec80cf0784043405386ea008a014c7072046191a011c053004600a40358a4e8053008c52780530c0e0ce40148af11ede21443da8785026100a6029860706720b5426590e713fa099457a402380a6008c5788f6f109a031c01489fd27c20022014c02902ba446403385b9068e01c4004805300462bc47b7884d20ce025457a407182ba0b9c17a918e805300a45754023855600a45758067010a439c1a3870700a6132c011806d09da0ecc0ab81211c1613cc10a8caa8047008c265807100e6021403390e7068e049a038c08500ce0d1c01180290c0a03f404184db09da01c433a4083810a03f401180290c0a132c8738067068e020c093c15700e313dc265818b0ace439c2d985c30e0e014c09584711fde107c24c85f51f4e022c1d9840107fa5594811851300e2066a041c05309960f94873839100da020a07ec0290c0a132c1f2856700a61934330871d09aa4b8c33a408580ce159c87383470e0e014c399866100da13b4265807307220f94041c46d0ba901ce33084ed00a601b426590e713fa2bd44a780088047019c1a3870700a60b4c0398af11ede21643d6802301fa020c2f3918d0e621984a4682810dd1020e029807315e2049c041808500cd049e1698781039103f6011805300e62bc47b788590f5a0b4c25880fd291a0a043a240238052020c5ab805300e62bc47b7885310e621643d684ef0ab20b4c03383470f4e1b44326869d0046179c5b1918d22fe1a8c2588b5b00da387c23893de804701cc169805315e213bc2ac87a70c9a00a40418b5700ce0d1c07e904906a2008a07ec08300a601cc5788f6f10b21eb403384b100da387c042cab3015602cc1738a1c8107014c0398af11ede2164408948700e6014c5788f6f10a621cc27794d10c9a0b4c9a6869d0b4e1a1c42790530ab2019c1a38083072202140249492810b2bc4029873923122f8c1f240838ebe0d842f391050ea901ce03383470052014c873856701060dec302869f0d0e021433a813f09e6198420f845d20920fcc1fe86e70caa1554039408586f6439c1c88133016a132c1f240838052) (q (ReplayFast.packedGroup 6 0x13c030821f020615a41084103802e040c1b542118996157c012842301160fc4062864701b301bc10a4061800a013e00391bd0c66011420787d7034201dc20b400781960f3c319804501b21f5c18291150a36145c1fe8007092a005c2348591057a041c26881a1009e0014141821b043e08341088060842b01a430e4211a192408ca9984e8809f041c0d0821d073a013c1848261042251e412a421188ca149c9f6400781b20f3c88a83fd09da001a107c1cf004507f6b0e83b483ef0d7c08a40d98c66011406c87d7034216c48de841103e201fc3c8821b0009072e39781cb0bcd079e1d4802283af1374011407380e60ada0d3c4370a4a10ea0a9c0c502a5048e1d681a681df0e9c01140db83ae008a020c03b0611000eab981f7004603bc26581e71eea048c07485490a7e448c0ae839b09b20af429c8543008601042378003230a17ec2f985490a7e036c813874b097a0b94885866080070af437784b508be13b400141f781de132c1a995730cf64c940f9c6ef1c8503be0f98023099603ba0f9cf75024a057424740ef86a6390c0f38f75024a152429f818b01de3e3c2608043008200ec10481d505ca07cc0c2801b020e442a0f9c18b0c4207cc336863f18fa0edc38e870883e7188432b83d10ddd079e7ba812301d2448c0ae95730186003423440538b42014a0edc1a1051607520ecc06d039f17ac1c289a6827f04fc0fb41a7958e0f845c8419d859a00220cdc1a7034a129401185a109c905560c585050e060a720a2c1450b6a066a0a2c5b50595046e29c8c88822b36bc6d586b91b59036609a85630821035e21086590309034e25a846481a30ea43b783a724ba1532066c03b1d5500b63308144804f046c0aa40138c3e47b2007c4ed09ce00b408a801301a6033401386bb0d7e03446a5800f1a4d034606882e519c103460f080d71a4a114c32d82251a4208240688cf681af07841a88215050e08ac6848d150c7a4c9a013c0cd01a634a41728351042a08740f0822b1a1634046a686c5055a35441438d188027131c016811509ce004c66b80d91b320b941a8821d03c208ac6bf8db50d8a184c6dc829f050e093a009c02d022a1b0c35d86bf002636cc0078d9680271afc36184c709da00b408a84e7004e0b94009402783c2009c6ca8453044a196c6c882091aee034613b8204804f07841a88215043a0a1c115824f1afa334c0138d86805b131c06b80d1021a328417283510d761afc0f08cd519a60a1c147821708ce3314663802d05c60b7a08ac1cf0d761afc0ec80cd022a30f461d82e506a20a1c147821703c2067461682ad185d076635f86bb1886139c6258c2918ae31541728351050e0a3c10b81e1033a31146238027855e009a0d8c1cf0d7e13b426184ef09b6310c5648b910362008c7ec82c5189631540e8c66105c9073e61f80cd18b106c61a984db09da130c27384ef039a073c32e868f0c86170c8a585b3082a0e1c33180b318b22e6462886bb0dee01a462b876b036246d40ce41cf86a60e140bd8b8f2296439c1d941b38cf20e1456541b189b6073462181b118960b940f081b2839b0fac06683ca8367310c27384db06aa06c46268c59189630a418c86bb188e315c157828f004e31120d8c0cd036e30fc1c282b10cf1067661880cd189104e6650806d033a0e144eb86a70271067633b86a709ad02de00480fb0d4e02dc6508c5883370c94065869b0333010c1bf417b8e9a0aa20b6c32502a6179c38186a10ef9054e35787588287442c27e84b1083e14d20a0c421011504fe276856c822f1a8c34140db830a13b4885856c800b036c0028939028100160438005027e0c2c0cc8bc91796036c1538117105e05ec04180cf0cc21c648859023079d045e0bd813f0616036c04380050106033c2e1882f0286050449c8279054e06640da86610e3a1c6432b8bc91c223854036833b0a9a408c3a8839b022e269a0a0c13f0616050406d8067010e0014164816d01aa0b6c0a98cdf19ba088c33082e318ce01b43f9833e8183408c060419981aa1af4677416d8592019c0b6417b810e050441787270e5608d20b6cded1bb61c2c670413f8106033c09f882e82af13a481141418106033c0a084b5262a11ea0a0c0cf00b2036c1e7808701b60844002830b0282054c067831716ca055c2a5812682af016418c940b03bd054e06a86c119d9050604380db04220a9a06dc0cf02f6082404c80db00b214c405f905f03be17bc0bd83930e95001600280db019e021c0028209013202b463183d7185609d4041931500b20c2c29880bf20be3fd43608c70800b05046158c6307ae09d40a9828918c202440ce81b50106019c111821118ce317c1dd82a1105e055c185863d0cd63bec3ef8789039e073400282f918ca05b463681990dae1b7c42e861b18ed06661eb82f106a621d20b6c4952259055e09f80ce82a731cc1308c630106033c0a98fa30d7a0c2a0a9cc7318c61b1c638414198e2318c0418c79019e1b04185813f9c322d9206dc087046208b4394882e8107048404180db0e1904c609081311c2e03646794131824204c472f86c51cb633cc06b800f18f104c609084ed09ce13bc2f184db027e2e0c20f8131051e0a1c6798dd71c06032c29c833301ae00c480184bd18f21e7c99b800f28023efc0f991371cb504fe09085b9020e33cc199856901ae) (ReplayFast.packedGroup 6 0x54006801d008a02b4172804d087a11341f984fd018a100424980210b8e163c990837f02da00b40918c268043007427e849301b2014c00a800d008a02b4172804d03aa113417e859d02c6249c0168152803b008402280530be2075400e806f2b150076010806f01b20ffc27e804500a602b4172800d002a0072010c0d907fe13f40228053015a0b940ea843d089a161c2c4858b019601742628de70c3a011402981d5001a005406c844b087a1134224877100ca05e41b7802080bb03641ff84fd0b8a17c400a844b089a1124022958b013202fc02c90230466099c35585ae809b11342c381f309e200b40628198801b039c00685090141003602280530c5e075406c844d098e0fcc05085fb0dba1b6c02680612b16095c0068161082613c488c821901ea1df437f8150809b1b7c36d86dd008a014c05682e5002a036421e844d089216bc02e83a70b8e01c4026854c80c3017400a862f008a014c05682e500e21dc40ea80d9089610f4034864b00c2095c073c5ff014318bc37a40618cfa069406c844b087a1134224800d0132093420480610a120ae2038c04500a607540d2862f01b2112c21e844d089201c433e8147001a0264204819900c101c60b184d905a101760228053015a0b9400a80d9089611241d885e72319013638f81bd00ba15dc0ef4021802a014c06c844b087a11342248045009a008405085c700e201a48248301062101c61a980e70ee2375430686b91d3e3a14219875100e1039e74e86b91d42432405d40a18bce0ec45f68beb06221cba010c04d002a014c01080d908961134224804501423a4c64086b90d8e1c0c74a8e7b0e664324172821302e502862f38e96809b184c02680d9002a03142788053089201140ea8099017e002c20985f104ae058c2b981d5013202fc06285c505fa161c050404d81ce0b9400a80530042036421e844d020613f42008493043600b4026875906a6047a016c5e70e0600b40a7411f834a01a4323823c8207039c172801500a603640228103003b13c4225843d089a11240ea867d098a1adc006801d0826379c03287590eda00b408580ca80cb171435680690ee239fc0cc806506220c82081c5c501ce0b94029802101b210f4226844906a601342f3870308f200b40658301222a0342026c2b7009a1f2c0d640e780a6020a00ac015020e13f200ac0d909e2005407f40bb9b0232140648d02809b06240fc80c9087100560ae80d90bee101400a85450a1617440c74015802a0364202862f089a014c225843d0892011411285f7056e12d42e880bb0706047c29a82e5009a040c1198323063e039a081c30d0626039e0018164809b17dc29a8f630b9239bc1198703069e00241b88102802b036427880530042112c21e844d0892011407f85f70c5e10140fb8217002a183c29a40158be617bc00a801d011a3e3c05d82491072077c17b823b0006055c0b98cb3193630dc6408c5b18a210346458fff0ea2067c0738031009a1f2448d8786842f17dc28585930ba212e411d84c483ef172438381250a9a16542c383ab0bcd014e24a821700a608c40ae85c5092a18ac28285b71fc1014e11684950c5607cc02980d9042e1714225844d0892011406593dd0a3208a42b481f7017e0b94811871b046508b606c8217092a18ac21e822c842b062c20b86470429014e029849504634f74065422d8d260806336847680a7014c10b80d9087a0802112ccf318f203246ba4201892a1d042cd82010989014e11280d9042e0b941438505089a0adc2e28495089610f4224804524ee08a411987430e8205840be816302be02fc02990230dc2097417b422980b2068c20b4225892a18ac022874a842f125427e420d8dde3d047a286b91e850806315930c80430364225844d008a078410b8211008a0364226844b173a00840f0843d08920b64100820c8437011424a81d48403301c5ef8201173d085e172882a84230784172420d862a4d4a0fbc231010d07ce28292531cb105f62ce816302ba1aba06cc0d908ca442c24a84930726041c0be419997722e940648bc082fb05f41d985e71c8505f602281d5034a1714065804302fa10442b484170a4e05549f6417d8be215a412b40d981b218ac24a840f02fa102a0bccd4f1b6e032465d40d981b20ee406541579a72368c0648cae82a332c469d80c91b4903662d9832501b2053a0a3c1a50d6e051c12b80690be216f20a7c1990195036602280d903aa132c27985b30726148c87383b300123904352877a81b315747e280430a0a16cc022840f03aa01bc06c4103934e1804596817915c5036687385f10b66170ca1391ae81431aac8114083808a02b2027c6b9088501163198045000e103c027828f0142112c97a808281430844027828f000e1a5c0d080450c6610248de8103081e1f5c986849101b202842118077098a13f40a840a18696028206cc55f0c4619bc98684170abe108c03b8057011601bc17e859102ba13e435681f280c3171c03482ef0c8e053432583e31f61013e02781a1008a18cc2048007237a040c207855f0fae0c140308283043e08341088157029e4ea420f80250c8e473c29a80d8829f068427e82b50116050463784230696053c0fb415782ae15ec06241578206157c2e2841f0ba2022c86484af082e0af433f81568423001c0228633081206843eb91bd081e))))) (q (q (q (ReplayFast.packedGroup 6 0xa2407c8499013a170c00b8507003e054a04ec16901f203040918011051216e405e8e57013a04340ce815b192e04f40d84169802216e407c849907e60304340864d00c6114c27681a7104a21c40ce86d481f303e409140c180220194091801104c2030464441558022087c17080a08247055409141658022166c24c415582ca05540f784ed0022126c1fe930b030105560ed81690c421d8c3c5835104be09b40aa416983aa1b3413041658022048c1698351180a300c0b2825b02ea068431387630f1605520b2c12306a200440f7816e82c719842118184816f0d4c05b40238eb6008a068c0d10045055e1be802282ab0d0c011404986a60122078c35301e1054e1a981e281f70d4c07d415186a610aa0a7c2a50045052e11f8022805700ac01140bd86a602f20a3c16b00450516103802282730d4cac5413385d2008a091c3930045047e2688022822b5574011411385d6008a081c3530c6103fe251802281f30d4c33e40e7891a008a06cc4790045035e837802281a7428401140c186a617f205dc747004502be0b48022811f0d4c12b406f82c6008a034c353076501662e39386807b4fc41e34021803213a43904011816a007401084f7064a01bc0088059007a17e4239829480b302d400e85f509a5004600c80111d5500f601084f7064a01bc6f481e1011e00f410e822b015e11f402c403d80de00f40348021064a16e42ae837e80d300840479378807b02d401d803d00d1023e03780210bb213a426c8041019501e6047961a80df008419284cb09e613dc2e185b9016a00740c580790bb2134c03780cb0ad20c042fa85f9004603d427480c10a2a016c107876500da429c0d940798a8e008419284cb09e613dc0628515285a083a034c5030411008605a801d0042062c03484d3051e021c03c800480d302d405781d50bf217d4065818b004213640348457007613a41844069804213c40348107018a31746ad80c919b501e603b825080d316e405a801d09a601bc2b494090352082403480b5003a134c2fc85f5057a1364065818b004213c423e82e503c2081479c84e90dde12c4017804101ad01a608385b900de008427882e500fa01a403c842300ee191a057c5b9016a0074269806f0ad2502203ec107018901e6083818b00f2131c12880af0a29011e03e804680f3062c0108029016a041c09a85b9003a136426981f100de165c2c885f50bf2108c013818509924ba41a0402980ea01e2010c029031600841fd832a804300a42dc80b5003a1194238849f031607c426c85970ad2041c2fc85f501a6179c01080ba81a7002c23285c507da080a05dc5b9016a0074238849f24460a3c14380bb2752036406983ef008e0daa069cc7d27d900a601480b50b7200742328471093e17e42fa85c5019600ec7558019084e01442748eb306fd016672d8dd71c06070c67940298052089401485b9016a13642b48107003a1194238849f004312d4002828f050e02fc02c8020805302d426c85970b7215a406582bd00de041c00e846508e2127c2e285e701ce034c0aa84b30dde00a404381dd036a0dfa014c28f00d20b9405f81d3068e00a4393823281cf16e428a806f020e131c05740d988fa05e4061864f0ca20a7c6a08431188102d61a880b481873b941cf8c90816b032c15f81b8815f008c1ec838500b6269c07c8b28804305f401040a1808a1d2204fc24b004501861d086b30c7e052c698806109350266137893902e1020e2c3859309310196041849a80c301140ea405d8c820f8431c405b86a607f201fc2490045007e63e863f0ed21dcc0cd83e2802f061c2658325003a13b400f80ab29ce06bc0368c6f030e0c9401f8eab002e0074056804500b618ac20381d50216140a02dc019007e0174208401f830e13b426583250b9600740228061003e016c44b908f0822031401f80430142115200fc0190346007c00881a5017e3aac6c48cd11af636bc6c2837318a50186315862509f6045202dc18709da132c2e1801d015a027c2dc94e7227e11c42a0805b084a02fc15c809902c20cbc0fd86e300ca018401140ad8b7217e4163409f8996031400e818709da115419285cb013e00fc02180a198a61f6409c8022813f051420840718e423aaa032c59f09521dac1d940619e2610641aa8ede80bb13a42a9404d949a25d419a8634804334f47a28cb51d7a3a5c1b98ee2803b017406c8449001a16cc2ef856907e213dc2e1844b087a1134022801d28420574001804303161e6c26080c300b20c042a680af0e36027c11982e50321007602e801d01b200342d983f109ee112c0228021009a06dc03080b3016a19e202ec00d0b6615a4022806f28120174104406187821a2c490866280bb036400684f70b660fc4037843d089a018200ec0d9001a16cc2b483f109ee10f42268045003a01bc02e806185ca132c06580c5042a4f7202ed409041100b61c28112803b036400685b307e2112c02284cb005a013400e81b700a70e14027c06f00450136062835c805b16cc010c52303a900761d1804f05e5005682f8022801b003402980450265003602280d9089a10f42258053001a0ff42db850503aa13f400a823304521d042e2859b0b3a058c49384c4802b03640068053089616dc1a3857b008a07542db82bd00de148c034820c801b036400e800d09e203fa006c0d900a6) (ReplayFast.packedGroup 6 0x64c0ca4073805216b40e0833101ba17ac0618043026e04440ca834705ce1e0c31a40438052139c031806d00d601cc31a80a70192047c021808b094e1a0a061c02906622eb4491806b032a0d1c31a409b80524e742f085eb01ea248c3ba8195212a0ed2039c8050d0a1be40f68488808b1c8406680ca806300c426583b4806300a434290e70732139c7368008803301cc00c80b71cbd006603c8019008a10d40188ea2808b0cc403c809b00e6006401e82bb1cbe023414380450c26035400e80c3019e078410981ad0f9221843ed82b700623bc47a88ecd108e17a47b28dbd0cda429206ac079003e3d6401883c8818701e406a8227042604fc14680f90186439c2808cbf055e002206ac0d501f204c206ac3250ace07a2018c0190062375a067c0cf01aa0c9409a810d01e5035606781e90a76118a018ccf3006200f40398e5f050e380a018c0311bfe1f3c3d087cd10061f243ed875300e600f4048900301aa0e1415d82e50012078410980db229e0b8c6f540db803e21b443b80c72122532c2e983b50996070206ac01f05760cc4123838b0cd61b4407b8878808b007c7af83c71d3630846118d4f1dd6011436a874f0ea600c400e886d10f237fc7a588110f9a1f3c40187a1200611fc2c18359078a0e2a022c01f1ea500f60ce8e16803301cc04d807901b6006401e8f0b0c5a0e746a780d51975006603c809b00e6036c00c862d073a001200cc0db008a0064365832901be13d4110808681bf07e406d801901e2088406f40f183f2006406780df81aa062206dc28f1cbd033e2d4845703d1026e04d807380f201ca04dce5f056e0264339864d01361d3c06783850052036c0e084e32ad2214c43986d501be088c04440db8052033c04c86710cde19b4339864d0b860c942d981cf01e2032c07a80db01f6060c873839881b700a438084a107e24b2403688230bd9033e046818b0c42026433980db010219bc0a783071ed2032a04dce6300f3032c38f809b0e4a1c5c0a185a300f2026c391871f019e089c09f95dd023d033e172809b8e2e1c8c38f872502a202dc314807d072a007404d809d8c5201c404095112aca062c14c85b7021202740b083090efe033a04dc09b1819054638f87231cbe385c3638e5a823f03e408f414385f6528a0a0c62900e102a605480812a2104f62d9804e827300dc352914f21d642a2097c62b092201f40e34123818e4f8208fc0f3003a107c231411b883e03ca086c41f0309041e1928056820703cc0904007800e050a07cc007221503ce00384fc8183001c1b440bf800e07d205ec00701e502de0038ebe816b001c18140ad800e1b92054c0072219028600393d8813b001c7f04099800e58b2047c00728690236003940a8107001c9354081800e4fe203ec007261901e6003873680e3001c3494069800e2c4a032c007133d01860038a0280af001c58a4055800e2c5a028c01f0241010e031806d0ef100be0038ebf05d900a6003868c803f001c26384ef09da139c07e8b14801b12c403b842302c60034045401b800e2c6200bc2b7070a04b2008d23b02ad003e15e80cb02ae03b408f40078022001c00f84ed001e08e403e4007816a00449908017000e02642f380210eda006c05082e5266e089c05a80110b7200a4065803b0006149c29c84d90ad2075424c8597053617d419380712632110402c402983160fea00dc0b5002201942fa853d002e02642f38007019600ec12884d900a201542cb8166800f001c01480ca800f005c05a80070022011409f8021003500a60038011005212c43bb8141005d00a602b80110052010c083836708e20312021c011008500a627680110052010e02184110c563b3c1d0405789da02d400885050b6a24cc2b0818b00ae1bc41dc811b093200a42fc852108ea11c4062900109d2191429a4057831615844998505002e4c8405a8007002202b4274872d027a0084197877f02f500a600380110cbe12740648c6e80431dc42f3401f80220482003c0070e52026200ccf11063a1d44786400b80d215c2003c011000e007c34c8079015a002c115801900ae114c0148083093616ec310803b0042020202bc22b0b7237a438e939d2616059426c401988b615bc6f4400b8022006402b81070016031202bc1bb03d6073200cc01f0b720044030910f0016539c0bb877102f5002e2dc801100f2443c3108471093202b400f8699020e13642cb8161017e002c00c8057084e13a421f406180fa004403c812300c202da03cc351000d007e091937b00f213bc00f8197056d007e03c84db09de4dec09182b7003e19741c28b8e803f001c0aa8011015a048c046807909da0b9409c81d502a2196c32c85b908e208e424c801f0d621004227818b0a0e0fb410c90230695023603c84ed09b613bc9bd8123002205fc32e834d171d01e600381550246004478e8e99011a36c4047821100f1023e0aa801104f501e6008847d1a9200c403c931e811b00440aa8e9908fa1f5476381e5013a02b46a48031263e1f3c3d0900301523ba4046808e813b040c1314007800e02660088130800f001c00bc5b9002204ba003c0c1000e004404c8017000e048c00884ef032e14a200bc6990182001c0f7825f0182188400383dd0b720044388815d018a08e42768098800f004400b8209000e0dda00bc53d018218842dc81230022)) (q (ReplayFast.packedGroup 6 0x252c87380f900ca023407581d90bd600240ce8c970016018c16684e31eda072442980ab10e60b9c36893d5260d008e0088023016e02b402482f28047002c01184e321ce021c015802900fd00ae873800b010e00fc080956920fa00aa01fc0f90cc2047a015c01100b6532c00440238016138c87383d30021005e005868509c61694427885320a621cc3aa83df29e1004e00580b700d5004600983990022439c0e04011802e02dc02b80bb0e06032c008802301de021406c80950106051c03980ed12721884315814927024454085803b00564cd441586348057044c11b4023802e015c0658081011a03d405b814b017600ac05e809900e6008c7b4803f03ae021c13e822f00320cc41df890d0c1500ae00b8081019602dc02b80bb013e008a008c0bb016e0504050809f01de0042013c0530da1005e2e580770196005c0f38002802f002c2e58079019603d402785b7008a107c25884e32ad2216442987ad10e6009c1df86390bae017490580b30aa20b34a088063061e120c00b864d0a3d009e0058079019655a44298873009e161c02284b1083e016415e85c50d0a33bc72f80a7004e022400282dd00564c62044c00b0962172c15d82e51d4a1984006869d01a21bea013c0cb096201640748703020a009c09d871503a2005a03bc077001501e600585cb09c6040a03bc0130bce17943428e5e80d70d44a0f4065833a3c1a022c00b0b960112025c15d03ce000c025405780260e62007c00f001500d607c811a802b04d403f8016802700542f585b1006a0c940e0800b09ce004c6ee9211109a419c980800b064a139c02b806504160f0201ac00b0026160401a863880d34244ab4402581f21c4c07940138016004c26f8015004a0c9430584d701821cec35282cd0da221b4833907e804b002c00984df002a1d7c2f3807700ca03e417c806b079200940f083451e3a0cf43fa87ff0715004e00980578016005402b83250c16135c490867680af1d7c2f3805680271d7c00985e700d2131c03b8065023a43c46df87070ad65594389406580ee01e4032864080f3002c2d280790bae1a4449f86fd077e0e3c14285510c7101e600585a50d0a1cec19b85332162226444f905321221d5490886e7273a160203bc00b002a182c26b81c50c1101a6005875f0026179c20f84b1002a01a43bb845d025e139c7aa806b00fe0302034c00b0cc219343af85e700d2138c035c2e501123c22034c00b0afa190437986a50e761b3c8f3886c804b02dc05685e71ea9005e045801d0309005600b84cb0016005c273875f0bce00940348125002a1c1c01a80570e8615f42c08559258e213c5ed81190e2501a6005802509ce01942ac92c710a621cc1f391330a65019600583790afa0b34819406190e6453a02bc00b09ce1d7c07981170d6a3d5a012c6410ab2009434880970bad009600b80150cce175a00bc00b002e015c03084e700ca1a1401286631cda19e2012c00b0b6657dc15d85690a7a032c1cb8005010e057c01d80770049018600b806080cb0efc32180b90bad0186079875f0bce04c202bc00b002e137c02b84650241015e005801700ae190c86f8837113a440c09e40578016156c2d6873b00ae043c341800b0b7e11ac86f8579106614b42e7878e80af002c3318c09058612b44438485088d005e1da800b0ebe043c00b8013083e179c09884c70962015c031845900c21a1439d8e5f00ca00643af85e700361cd405587071d5a0de2032c00b0b5a1a142ac92c70b9a213c19890531fd200c2030c00b0bce04ac320826b0b4a1734383908680af002c2f38c7900d604c42638057023e193433086150d2a1a142ac87a70576001200bc01700a9015e05b80ad1cbd0156005804589be00a607c8120802f043c2d980cb01ea37bc3d9936d009d004e1f880fc801f139c081400b80aa005c03080290016003c16b804e8017002c02b400f819603d4005800f00ca16dc034858d0b16161c2c2812b002e00a4017801f024203e4022801322b6015a022c0cb003e048407980f9083e179c258805901d21c0c0178079013610bc1c2814b05ca1984006811f025203440a380448137032c02c80e9280d01e606584bb0009003e01480371c2e0b94032812b001600a401b8e17026203e4017801d1c960adc1c2800e802f002c032812b005200bc01b801f0242007407c857b002e179c15b8e171c960e14172800f83c208146eb82590506003a00bc5890b0e007c09080f301f2107c00b84b100b2032c0018771031a1312005c029027a0e1487384cb00150196032810700ca00a401784ef0242007497980690aa2172c07c80370032032c07a810510be0f8437386eb039647b43268661037e10bc3a887a680a71a7406940318e66183c397401b84022fa40384019803200c438d80530036179c00480b501860cc404d836d006e01e4403880d018e21cc8a7869d010a034c570841d1411030e1988057013748bc42c881100f34214004407381020a1c011401ba1ce00c41988009027a0e141b682c10035014e00c872b006216dc0298019006200bc03c92b5003a141438d86990316105c390851c808b011401d84450299010e3428ec28063006403c80310bce1ca43958331005207042d684e7013617b4267855124222134427885110621ed403983b5019217ac061804311d5032601485510692) (ReplayFast.packedGroup 5 0x3400385e70e0600bc00e8e0700ce12ac0778699013a01343308030800f004400584e70bce1c0c003802f05ca0a1c02780cb012a161c0778033004600fa006c00b00220e1400b80370d0a3844172800b0022139c2f38703000e00bc34280331c7e2f5407c803f01de0094330800d00fe497406540178036002c00883850e06045434e8685006e453c43c88110052005c72f4029802200dca01401b801600441c2806f006e001c01786850262397c17e8bdb1c2e2f7401a80f9050e039c258812706360ec200bcbe900f9001e265800b002200dc9e0800b0022139c01b815d000e0204046801b0bce1c0c00b802f03ce04cc0a2804b0142000c047862b0c4216dc014833100623bfc07c84b08053004401b80191dee3714779850f1645001e00580110036179c381802f005a02bc05d81e7026603fc0a380030022002c2738037005e1a1460c8f031e7a001c14182e501f20074023401b82ba0e5c008834d002200ac34e802901e600d401b8017025a006c26280ab00720b9470b40398016004407c84b109ce00dc01785ad0d0a0064330803f231a01fc39780630dce03843d287a920a620343aa873b15a227747008b448037002c008802901e600d400b8685095e035cb0a80190036474c78f402b8016004427380370d0a1b4443790531e5604b40158f0d1e1e02347ee402b80160044342803709ce1b4443790531e5604b4014802f003a005c0158f4f1ec20a1c1478eef1aaa3a8405180390f921f6c1208139165500ae005812d0d0a379c03e8e5e8053002c00884e7006e00bc3428f0907923d541c2808d051e04b401485011ead00a6008800b09ce00bc01b8f090d0a3d546a480a501460a3c74c82871dd20f241c2866b048e1f7c7df82110355005e008800b005e16b434285cb09c6005c2f38037245e214c806887301ca1b440148f091eaa0a1c1478ee91a923a6433580a3014a2a147fd402980160044342803709c616b4917885310e61b4434e80e50c9a21643d68811201a05742e580170bce00bc01a80f901e6047c258883900c6038405580d70d52131423b8599054603fc01d8535078a1c14274833127aa2fa476582b30011009e09780b0802f0044005870309c616b43428037245e214c8068873004d004600890e700ad004602886010016005c17280f90cc20d4401f8227096200c437381c10b4a0044342873f0eaa01a44484023a632009200bc05721ce070400590e70b8e021c008802302ba1804342801901d6005c2a785570aa215643308649039e00c42db80a905e5005e00586010032004439f84e30e064b1c014819d0962005a014c00b0022138c01186010d0a))) (q (q (ReplayFast.packedGroup 4 0xbfc02c813b0195005626382e5002a005c031811e802f002c0008011006e005c19680e313b62b3c09187a28033120c7254017802200040058037065a28f2003c001141500163358093048e17040ac90bf06b61efa000c0010b66013c008945f00150006008800b005e1a1400282f3000e0674000864d0c42026403e86650ce619c400b801907f2399c36a83cd051e090c43783db0fbe47e402140198016138c26687011591005e0058685000a0bcc00080990ce219cc310807d033a001c00b84cd0e0202fa00bc41b08520fe402f852e80030044005819d000e1a1400282f3011a00bc00b801f07920fe41438019000255042978021083100660058011000a007c0ce83f30086424a00bc00b000e1a1400282f3002e137c27184cd0962009c56440178022002c00c819d000e1a1400282f3005e0f541fc8403050e0a3c1e683f707b602440ff83bd0f921f6c12082451e5619ac030888e800f00440058685000a0bcc00380710ce201f401a80f3098a02ac07c84b1006e131c0178017023e018c00c80310dce038444993b6802f03e4006c6610655001e0058685000a0bcc310862901f212c400c8030800b00640058011002e0e1400680070bce139c01b870300662f24012801b019604ec002401b8016004400b84e7006603e42588037070a) (ReplayFast.packedGroup 3 0x140ae8cf31c96396c05284830c22397c14782871bae3e3c89b87d1108a005473084b500fa063c11285f70ec1005631b8652800b002c000800d00a20fc420f80170bce006c00e8019011a00f4147828705ca140400a81e10146029415b8e4b1cb62f646eb8e031cc2120423f91370cd61f243ed8005048a1a94520401980a20fc400b85e71cbe002c679801b003a006200dc00b016e1a24a27401780260c04028800d07e2047c2e2841f002e032c01d87030962016413f9319068e412400d81a1034a180c0a081d480370034381805107e2047c20f8017019600ec258805901d2010423440178962062c03a807b0696)) (q (ReplayFast.packedGroup 2 0x1406280011ae100162658004801b439c002c00f0007004c001800d00a20fc4002841f0bce008438184b1003614e4262401b82ba01440c682ff06c5000e00280030195000600081b680233c94008401980022e4a005c4df0015005e00089de802b00044b8400d802200dc70b82e50016014400681e1003a) (q (ReplayFast.packedGroup 1 0x2001c00100aa0004005800500da000a002c3250b66005487380170022073c02740038006482c00340038f46031c9f080068003000c00680190d6a) (ReplayFast.packedGroup 0 0x2400184cb00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29251 : (runProg 6 (evenMask 217) (s29251,get4 s29251 0) p29251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h31 h56 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R (R Z5238 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1770,(R Z6462 u31 31),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1115,Z5473,Z1115,Z1115⟩,⟨Z1961,(R Z6785 u31 31),Z1961,Z1961⟩,⟨Z2734,Z7430,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4432 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1381 u31 31),(R (R (R Z5615 u26 26) u90 90) u126 126),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6943 u70 70),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7662 u31 31),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z735,Z4959,Z735,Z735⟩,⟨Z1519,(R Z5816 u126 126),Z1519,Z1519⟩,⟨(R u45 Z2311 45),(R Z7081 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,Z5268,Z1029,Z1029⟩,⟨(R u107 Z1818 107),(R Z6685 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3886,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1149,(R (R (R Z5520 u26 26) u87 87) u90 90),Z1149,Z1149⟩,⟨(R Z1995 u70 70),Z6849,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u56 Z2792 56),(R Z7487 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4468 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1403,(R (R Z5637 u26 26) u90 90),Z1403,Z1403⟩,⟨Z2204,(R Z6975 u70 70),Z2204,Z2204⟩,⟨(R u124 Z3092 124),(R Z7770 u31 31),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4984 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5984,Z1605,Z1605⟩,⟨Z2329,(R Z7147 u31 31),Z2329,Z2329⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,(R Z5312 u126 126),Z1063,Z1063⟩,⟨Z1867,(R (R Z6730 u64 64) u70 70),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R (R Z7374 u16 16) u31 31) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4236,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u56 Z1205 56),(R Z5551 u87 87),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2046,(R Z6883 u64 64),Z2046,Z2046⟩,⟨(R u56 Z2847 56),(R Z7551 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z605,Z4568,Z605,Z605⟩,⟨Z1445,(R Z5696 u126 126),Z1445,Z1445⟩,⟨(R u107 Z2232 107),(R (R Z7021 u64 64) u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),(R (R Z7811 u31 31) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z934 u90 90),Z5012,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z6166 u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7182 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1099,Z5352,Z1099,Z1099⟩,⟨Z1886,(R (R Z6766 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u124 Z2674 124),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4372 u26 26) u87 87) u90 90),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R Z5593 u26 26) u90 90),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u8 Z2062 8),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u113 Z2934 113),(R Z7608 u31 31),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4924 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1493,Z5746,Z1493,Z1493⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7056 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7850 u64 64),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z989,(R (R Z5195 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1674 u80 80),Z6304,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2485 u80 80),(R (R (R Z7312 u16 16) u31 31) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R (R Z5242 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1775,Z6476,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1128,Z5483,Z1128,Z1128⟩,⟨Z1966,Z6796,Z1966,Z1966⟩,⟨(R u56 Z2750 56),Z7455,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4440 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1388,(R (R Z5619 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6954 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7677 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4968 u87 87),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1534,(R Z5837 u126 126),Z1534,Z1534⟩,⟨(R u109 Z2315 109),Z7101,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1033,Z5272,Z1033,Z1033⟩,⟨Z1833,(R Z6713 u70 70),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z7358 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4072 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1155,(R Z5532 u87 87),Z1155,Z1155⟩,⟨Z2020,(R Z6856 u31 31),Z2020,Z2020⟩,⟨Z2807,(R Z7504 u31 31),Z2807,Z2807⟩⟩,⟨⟨Z559,(R Z4506 u126 126),Z559,Z559⟩,⟨Z1409,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1409,Z1409⟩,⟨(R u43 Z2214 43),(R Z6979 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3096 124),Z7782,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z883,(R (R Z4990 u26 26) u90 90),Z883,Z883⟩,⟨Z1614,(R Z6052 u70 70),Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z7152,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R Z5335 u87 87),Z1076,Z1076⟩,⟨Z1874,Z6735,Z1874,Z1874⟩,⟨(R u113 Z2617 113),(R (R Z7380 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4261 u26 26) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1209 8),(R Z5567 u87 87),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2050,(R Z6888 u70 70),Z2050,Z2050⟩,⟨(R u56 Z2856 56),(R Z7560 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4600,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1449 124),Z5708,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2239 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R Z7822 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z954,Z5016,Z954,Z954⟩,⟨Z1652,(R (R Z6246 u16 16) u80 80),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7294 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨Z156,Z3816,Z156,Z156⟩,⟨Z1103,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1103,Z1103⟩,⟨Z1890,(R (R Z6770 u16 16) u80 80),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z7406,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4404 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u26 26),(R (R Z5599 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u56 Z2066 56),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2952,(R Z7622 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z660 109),Z4928,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1499,(R Z5766 u126 126),Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R (R (R Z7060 u16 16) u31 31) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3239⟩,⟨⟨Z993,Z5213,Z993,Z993⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6336,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z5256 u126 126),Z1019,Z1019⟩,⟨Z1781,Z6578,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1136,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1136,Z1136⟩,⟨Z1975,(R Z6817 u64 64),Z1975,Z1975⟩,⟨Z2779,(R Z7463 u31 31),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4448 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1392,(R (R Z5625 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2176,(R (R Z6963 u31 31) u70 70),Z2176,Z2176⟩,⟨(R u107 Z3045 107),(R Z7687 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4974 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u78 Z1548 78),Z5846,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2321 109),Z7111,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z5283 u126 126),Z1038,Z1038⟩,⟨Z1853,(R Z6718 u70 70),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4116 u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1164,(R Z5537 u87 87),Z1164,Z1164⟩,⟨Z2028,(R Z6860 u31 31),Z2028,Z2028⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7521 u64 64),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4520,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,Z5658,Z1413,Z1413⟩,⟨(R u43 Z2221 43),(R Z7005 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3101 124),(R Z7790 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z907 u26 26),Z5001,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1621,(R Z6068 u70 70),Z1621,Z1621⟩,⟨(R u109 Z2357 109),(R Z7162 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1090 u87 87),(R (R Z5342 u26 26) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1878,(R Z6740 u31 31),Z1878,Z1878⟩,⟨(R u56 Z2647 56),(R (R Z7385 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u8 Z360 8),Z4296,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u56 Z1216 56),(R Z5580 u87 87),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2054,(R Z6895 u70 70),Z2054,Z2054⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7570 u31 31),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),Z4676,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1460 u90 90),(R Z5715 u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2243 43),(R Z7031 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3176,(R Z7832 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z960,Z5031,Z960,Z960⟩,⟨Z1658,(R (R Z6270 u16 16) u80 80),Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3496⟩⟩,⟨⟨⟨Z165,Z3828,Z165,Z165⟩,⟨Z1107,(R (R Z5433 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u109 Z1918 109),(R (R Z6774 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z7417,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4422 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1302 u90 90),(R (R Z5603 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R (R (R Z6929 u16 16) u70 70) u80 80),Z2076,Z2076⟩,⟨(R u124 Z2975 124),(R Z7632 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4935 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1506,(R Z5772 u126 126),Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3246⟩,⟨⟨Z997,(R Z5226 u87 87),Z997,Z997⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6370 u31 31),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z5262,Z1025,Z1025⟩,⟨(R u43 Z1793 43),(R Z6614 u31 31),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R (R (R Z7345 u16 16) u31 31) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u70 70),(R (R (R Z5514 u26 26) u87 87) u90 90),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1991 u70 70),Z6824,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7478 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4462 u26 26) u90 90) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,(R (R Z5631 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2199,(R Z6968 u70 70),Z2199,Z2199⟩,⟨(R u124 Z3083 124),Z7735,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4980 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,Z5958,Z1599,Z1599⟩,⟨(R u109 Z2325 109),Z7115,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z5296 u126 126),Z1042,Z1042⟩,⟨Z1862,(R Z6725 u70 70),Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,(R (R Z4204 u26 26) u90 90),Z320,Z320⟩,⟨(R Z1173 u31 31),(R Z5545 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2038,(R Z6873 u64 64),Z2038,Z2038⟩,⟨(R u56 Z2841 56),(R Z7538 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z591 u16 16),Z4552,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1430,(R Z5670 u126 126),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R Z7012 u31 31) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,(R (R Z7802 u31 31) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z930 u90 90),Z5006,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,(R (R Z6098 u64 64) u70 70),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7167,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5346 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1882,Z6745,Z1882,Z1882⟩,⟨Z2664,(R (R Z7389 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4320 u26 26) u90 90),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R Z5589 u26 26) u90 90),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u8 Z2058 8),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u49 Z2902 49),Z7599,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4730 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1474,Z5731,Z1474,Z1474⟩,⟨(R u43 Z2249 43),(R (R Z7037 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3181 u64 64),(R Z7842 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z5041,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1666,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1666,Z1666⟩,⟨Z2478,(R (R Z7307 u16 16) u80 80),Z2478,Z2478⟩,Z3510⟩⟩,⟨⟨⟨Z181,Z3832,Z181,Z181⟩,⟨Z1111,(R (R Z5438 u26 26) u90 90),Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7425,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z474,(R (R Z4428 u26 26) u90 90),Z474,Z474⟩,⟨Z1360,(R (R Z5609 u26 26) u90 90),Z1360,Z1360⟩,⟨(R Z2096 u120 120),(R Z6937 u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3011 43),Z7654,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4951,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1515,(R Z5788 u126 126),Z1515,Z1515⟩,⟨(R u45 Z2307 45),(R Z7074 u31 31),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3261⟩,⟨⟨Z1001,(R (R Z5233 u87 87) u126 126),Z1001,Z1001⟩,⟨Z1754,Z6450,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,(R (R Z5239 u26 26) u90 90),Z1006,Z1006⟩,⟨Z1772,Z6470,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3861,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1122,Z5474,Z1122,Z1122⟩,⟨Z1962,Z6788,Z1962,Z1962⟩,⟨(R u56 Z2736 56),(R Z7433 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4434 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1382 u31 31),(R (R Z5616 u26 26) u90 90),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6945 u64 64) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7663 u31 31),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4964 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1521,Z5818,Z1521,Z1521⟩,⟨(R u45 Z2312 45),(R Z7087 u31 31),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3653,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z5269,Z1030,Z1030⟩,⟨(R u107 Z1819 107),(R Z6687 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R (R (R Z7354 u16 16) u31 31) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z251 8),Z4056,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1151,(R Z5521 u87 87),Z1151,Z1151⟩,⟨Z1996,Z6850,Z1996,Z1996⟩,⟨(R u56 Z2795 56),(R Z7488 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4476,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1404,(R (R Z5638 u26 26) u90 90),Z1404,Z1404⟩,⟨Z2206,(R Z6976 u70 70),Z2206,Z2206⟩,⟨(R u124 Z3093 124),(R (R Z7775 u31 31) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4985 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,Z6012,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z7148 u31 31),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R (R Z5314 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1869,(R (R Z6732 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4246 u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1206,(R (R Z5557 u87 87) u126 126),Z1206,Z1206⟩,⟨Z2047,(R (R (R Z6885 u16 16) u70 70) u80 80),Z2047,Z2047⟩,⟨(R u56 Z2850 56),Z7552,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z606,Z4572,Z606,Z606⟩,⟨(R u124 Z1446 124),(R Z5700 u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2233 107),(R Z7022 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),(R (R Z7814 u31 31) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z936,Z5013,Z936,Z936⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z6202 u31 31),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7184 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1100,Z5377,Z1100,Z1100⟩,⟨Z1887,(R (R Z6767 u16 16) u80 80),Z1887,Z1887⟩,⟨(R Z2677 u120 120),(R (R (R Z7397 u16 16) u64 64) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4380 u87 87),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z5596 u26 26) u90 90) u126 126),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u56 Z2063 56),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2937 113),(R (R Z7611 u31 31) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4925,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1494,(R Z5752 u126 126),Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7851 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z990,Z5197,Z990,Z990⟩,⟨(R Z1675 u80 80),Z6316,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z7314 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1014,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1014,Z1014⟩,⟨Z1778,Z6482,Z1778,Z1778⟩,⟨Z2522,(R (R (R Z7335 u16 16) u31 31) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1130,(R Z5492 u126 126),Z1130,Z1130⟩,⟨Z1967,(R Z6798 u31 31),Z1967,Z1967⟩,⟨Z2754,Z7457,Z2754,Z2754⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4442 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1389,(R (R Z5620 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6956 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7681 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z764,(R Z4969 u87 87),Z764,Z764⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5841 u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2316 109),Z7102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1034,(R Z5275 u126 126),Z1034,Z1034⟩,⟨Z1837,(R (R (R Z6715 u16 16) u70 70) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7359 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨Z1158,(R Z5533 u87 87),Z1158,Z1158⟩,⟨Z2021,(R Z6857 u31 31),Z2021,Z2021⟩,⟨Z2827,Z7506,Z2827,Z2827⟩⟩,⟨⟨Z565,(R Z4508 u126 126),Z565,Z565⟩,⟨Z1410,(R (R Z5646 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u43 Z2216 43),(R (R Z6981 u64 64) u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3097 124),Z7783,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z904 u26 26),Z4991,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1617,(R Z6054 u70 70),Z1617,Z1617⟩,⟨(R u45 Z2335 45),Z7158,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R (R Z5338 u87 87) u126 126),Z1077,Z1077⟩,⟨Z1875,Z6736,Z1875,Z1875⟩,⟨Z2626,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4262 u26 26) u90 90),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u56 Z1210 56),(R (R Z5570 u87 87) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2051,(R Z6889 u70 70),Z2051,Z2051⟩,⟨(R u56 Z2859 56),(R Z7563 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4604,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1457 124),Z5709,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2240 107),(R Z7027 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R Z7826 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z957,(R Z5019 u126 126),Z957,Z957⟩,⟨Z1653,(R (R Z6248 u16 16) u80 80),Z1653,Z1653⟩,⟨Z2435,(R (R Z7295 u16 16) u80 80),Z2435,Z2435⟩,Z3491⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3823,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1104,(R Z5419 u87 87),Z1104,Z1104⟩,⟨(R u45 Z1892 45),(R (R (R Z6771 u16 16) u31 31) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4414 u87 87) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5600 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u8 Z2067 8),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2963,(R Z7626 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z663 109),Z4929,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,Z5767,Z1500,Z1500⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z7062 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3241⟩,⟨⟨Z994,(R Z5220 u126 126),Z994,Z994⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6346 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2496 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1020,Z5258,Z1020,Z1020⟩,⟨Z1782,Z6580,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1139,Z1139⟩,⟨Z1980,Z6819,Z1980,Z1980⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7464 u31 31),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4449 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,(R (R Z5626 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2177,(R Z6965 u70 70),Z2177,Z2177⟩,⟨(R u124 Z3079 124),(R Z7706 u31 31),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4977 u87 87) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u78 Z1553 78),(R Z5852 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2322 109),Z7112,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1039,Z5287,Z1039,Z1039⟩,⟨Z1856,(R Z6719 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4120,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1167,(R (R Z5540 u87 87) u126 126),Z1167,Z1167⟩,⟨Z2029,(R Z6861 u31 31),Z2029,Z2029⟩,⟨(R (R Z2836 u87 87) u120 120),Z7526,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4524,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1418,(R Z5661 u126 126),Z1418,Z1418⟩,⟨(R u43 Z2222 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3102 124),(R Z7793 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z908 u26 26),Z5002,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1622 u87 87),(R (R Z6070 u31 31) u70 70),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7163,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),(R (R Z5343 u26 26) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,Z6742,Z1879,Z1879⟩,⟨(R Z2652 u60 60),(R (R Z7386 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4317 u26 26) u90 90),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z5586 u87 87) u126 126),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u56 Z2055 56),(R Z6896 u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7572,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z618,(R Z4686 u126 126),Z618,Z618⟩,⟨Z1466,Z5716,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3177,(R Z7836 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z970,(R Z5034 u126 126),Z970,Z970⟩,⟨Z1660,(R (R Z6272 u16 16) u80 80),Z1660,Z1660⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1108,(R (R Z5435 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u109 Z1924 109),(R (R Z6775 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z7419,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R (R Z4423 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1304 u90 90),(R (R (R Z5606 u26 26) u90 90) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2077,Z2077⟩,⟨(R u124 Z2986 124),Z7645,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4936,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1507,Z5773,Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R (R Z7066 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3252⟩,⟨⟨Z998,(R Z5227 u87 87),Z998,Z998⟩,⟨Z1731,Z6404,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z5263,Z1026,Z1026⟩,⟨(R u43 Z1801 43),(R Z6618 u31 31),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u70 70),(R (R (R Z5515 u26 26) u87 87) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1992 u70 70),(R Z6831 u31 31),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7482 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4463 u26 26) u90 90) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1398,(R (R Z5632 u26 26) u90 90),Z1398,Z1398⟩,⟨Z2201,(R (R Z6970 u64 64) u70 70),Z2201,Z2201⟩,⟨(R u124 Z3085 124),(R Z7744 u31 31),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4981 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1601,Z5960,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R Z7117 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z5301 u126 126),Z1044,Z1044⟩,⟨Z1863,(R Z6726 u70 70),Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R (R Z7371 u16 16) u31 31) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z341,Z4214,Z341,Z341⟩,⟨Z1201,(R Z5546 u87 87),Z1201,Z1201⟩,⟨Z2041,(R Z6877 u64 64),Z2041,Z2041⟩,⟨(R u56 Z2843 56),(R Z7543 u31 31),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z593,Z4554,Z593,Z593⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5678 u126 126),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2228 107),(R (R Z7013 u31 31) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),(R Z7803 u31 31),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z931 u90 90),Z5007,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1636,(R (R Z6100 u64 64) u70 70),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1096,(R (R Z5347 u26 26) u90 90),Z1096,Z1096⟩,⟨Z1883,(R Z6756 u31 31),Z1883,Z1883⟩,⟨(R u124 Z2668 124),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z372 8),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z5590 u26 26) u90 90),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u56 (R u8 Z2059 8) 56),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨(R u113 Z2921 113),Z7601,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4732 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1475,(R Z5736 u126 126),Z1475,Z1475⟩,⟨(R u43 Z2251 43),(R (R Z7053 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3182 u64 64),(R Z7845 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),(R Z5049 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1669,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1669,Z1669⟩,⟨Z2482,(R (R Z7308 u16 16) u80 80),Z2482,Z2482⟩,Z3517⟩⟩,⟨⟨⟨Z182,Z3842,Z182,Z182⟩,⟨Z1112,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z7426 u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4429 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1362,(R (R Z5610 u26 26) u90 90),Z1362,Z1362⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R Z6938 u31 31) u70 70),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u43 Z3016 43),Z7656,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4953 u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1516,Z5791,Z1516,Z1516⟩,⟨(R u45 Z2308 45),Z7076,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3262⟩,⟨⟨Z1002,(R (R Z5235 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1755,Z6454,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1007,(R (R Z5240 u26 26) u90 90),Z1007,Z1007⟩,⟨Z1773,Z6472,Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1123,(R Z5479 u126 126),Z1123,Z1123⟩,⟨Z1964,(R Z6792 u64 64),Z1964,Z1964⟩,⟨(R u56 Z2748 56),Z7441,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4436 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1385 u31 31),(R (R Z5617 u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6951 u31 31) u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7664 u31 31),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4965,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1523,(R Z5821 u126 126),Z1523,Z1523⟩,⟨(R u109 Z2313 109),Z7089,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5270,Z1031,Z1031⟩,⟨(R u107 Z1827 107),(R Z6688 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z260 8),(R Z4068 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1152,(R Z5522 u87 87),Z1152,Z1152⟩,⟨Z2017,Z6851,Z2017,Z2017⟩,⟨(R u56 Z2796 56),(R Z7500 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4480,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1407,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1407,Z1407⟩,⟨(R u43 Z2212 43),(R Z6977 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3094 124),Z7776,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4986 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R Z6026 u64 64),Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z7149 u31 31),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1065,Z1065⟩,⟨Z1870,Z6733,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4248 u126 126),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u8 Z1207 8),(R (R Z5564 u87 87) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2048,(R Z6886 u70 70),Z2048,Z2048⟩,⟨(R u56 Z2852 56),Z7553,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z607,(R Z4584 u126 126),Z607,Z607⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨(R u107 Z2234 107),(R Z7023 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),(R (R Z7816 u31 31) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z941,Z5014,Z941,Z941⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z6238 u16 16) u80 80),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7228,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3795,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1101,(R Z5380 u126 126),Z1101,Z1101⟩,⟨Z1888,(R (R Z6768 u16 16) u80 80),Z1888,Z1888⟩,⟨Z2681,Z7399,Z2681,Z2681⟩⟩,⟨⟨Z406,(R Z4382 u87 87),Z406,Z406⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R Z5597 u26 26) u90 90),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u8 Z2064 8),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2942,(R Z7617 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),Z4926,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1496,(R Z5759 u126 126),Z1496,Z1496⟩,⟨(R u107 Z2273 107),(R (R Z7058 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7852 u64 64),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z991,(R Z5206 u126 126),Z991,Z991⟩,⟨(R Z1676 u80 80),(R Z6318 u31 31),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2490 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R (R Z5246 u26 26) u90 90),Z1016,Z1016⟩,⟨Z1779,(R Z6492 u64 64),Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1132,(R Z5508 u126 126),Z1132,Z1132⟩,⟨Z1969,Z6801,Z1969,Z1969⟩,⟨Z2759,Z7458,Z2759,Z2759⟩⟩,⟨⟨Z512,(R (R Z4444 u26 26) u90 90),Z512,Z512⟩,⟨Z1390,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1390,Z1390⟩,⟨Z2155,(R Z6959 u70 70),Z2155,Z2155⟩,⟨(R u107 Z3042 107),(R Z7684 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z767,(R Z4972 u87 87),Z767,Z767⟩,⟨(R (R Z1544 u14 14) u26 26),Z5842,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2317 109),Z7104,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,Z5276,Z1036,Z1036⟩,⟨Z1849,(R Z6716 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z302 8),Z4092,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1160,(R Z5534 u87 87),Z1160,Z1160⟩,⟨Z2022,(R Z6858 u31 31),Z2022,Z2022⟩,⟨Z2830,Z7507,Z2830,Z2830⟩⟩,⟨⟨Z573,Z4514,Z573,Z573⟩,⟨Z1411,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2217 43),(R (R Z7000 u64 64) u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3099 124),Z7784,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z905 u26 26),Z4997,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1619 u87 87),(R Z6056 u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2337 45),Z7159,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1078,(R (R Z5340 u26 26) u90 90),Z1078,Z1078⟩,⟨Z1876,Z6737,Z1876,Z1876⟩,⟨Z2628,(R (R Z7383 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4263 u26 26) u90 90),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5576 u87 87),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u56 Z2052 56),(R Z6892 u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7566 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z615,(R Z4616 u126 126),Z615,Z615⟩,⟨(R u124 Z1458 124),Z5710,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2241 107),(R Z7028 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3153 u126 126),(R Z7829 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z958,Z5020,Z958,Z958⟩,⟨Z1655,(R (R Z6254 u16 16) u80 80),Z1655,Z1655⟩,⟨(R Z2456 u64 64),(R (R Z7297 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3493⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3826,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1105,(R (R Z5431 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u45 Z1904 45),(R (R Z6772 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),Z7414,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4416 u87 87) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5601 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u56 (R u8 Z2068 8) 56),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z7629 u64 64),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4930,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1501,Z5768,Z1501,Z1501⟩,⟨(R u107 Z2277 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3242⟩,⟨⟨Z995,(R (R (R Z5222 u26 26) u87 87) u90 90),Z995,Z995⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6348 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,Z5259,Z1021,Z1021⟩,⟨Z1784,Z6588,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z5512 u26 26) u87 87) u90 90),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1981,Z6820,Z1981,Z1981⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7465 u31 31),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4450 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1394,(R (R Z5627 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2178,(R Z6966 u70 70),Z2178,Z2178⟩,⟨(R u124 Z3080 124),(R (R Z7711 u31 31) u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4978 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u78 Z1559 78),(R Z5862 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2323 109),Z7113,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1040,(R Z5290 u126 126),Z1040,Z1040⟩,⟨Z1859,(R Z6722 u70 70),Z1859,Z1859⟩,⟨Z2574,(R (R Z7366 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),(R Z4200 u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1169 u31 31),(R Z5541 u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2032,(R (R Z6862 u31 31) u64 64),Z2032,Z2032⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7530 u64 64),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4536,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z5662,Z1419,Z1419⟩,⟨(R u43 Z2223 43),(R (R Z7010 u31 31) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3103 124),(R Z7797 u31 31),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z921,Z5003,Z921,Z921⟩,⟨(R Z1623 u87 87),(R (R Z6072 u31 31) u70 70),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),Z7164,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1093,(R (R Z5344 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1880,Z6743,Z1880,Z1880⟩,⟨(R u124 Z2662 124),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4318 u26 26) u90 90),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1218 8),(R (R Z5587 u26 26) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2056 8),(R Z6897 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7574,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4688 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1471,Z5727,Z1471,Z1471⟩,⟨(R u43 Z2246 43),(R (R Z7035 u64 64) u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3179 u64 64),(R Z7839 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z971,Z5035,Z971,Z971⟩,⟨Z1662,(R (R Z6278 u16 16) u80 80),Z1662,Z1662⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,⟨Z1109,(R (R Z5436 u26 26) u90 90),Z1109,Z1109⟩,⟨(R u109 Z1925 109),(R (R Z6776 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z7422 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,(R (R Z4424 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1305 u90 90),(R (R Z5607 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,(R Z6933 u70 70),Z2080,Z2080⟩,⟨(R (R Z2997 u90 90) u126 126),Z7647,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4939 u26 26) u90 90),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1513,(R Z5777 u126 126),Z1513,Z1513⟩,⟨(R u45 Z2301 45),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3258⟩,⟨⟨Z999,(R Z5229 u87 87),Z999,Z999⟩,⟨Z1742,Z6416,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R Z5266 u126 126),Z1027,Z1027⟩,⟨Z1807,(R Z6622 u31 31),Z1807,Z1807⟩,⟨(R u49 Z2531 49),(R (R Z7349 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1146 u70 70),(R (R (R Z5516 u26 26) u87 87) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1993 u70 70),Z6843,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2787,(R Z7485 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,(R (R Z5633 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2202,(R Z6973 u70 70),Z2202,Z2202⟩,⟨(R u124 Z3089 124),(R Z7758 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4982 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1602,Z5972,Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z7139,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5305 u126 126),Z1056,Z1056⟩,⟨Z1864,(R Z6727 u70 70),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R (R (R Z7372 u16 16) u31 31) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,Z4216,Z344,Z344⟩,⟨Z1203,(R (R Z5549 u87 87) u126 126),Z1203,Z1203⟩,⟨Z2043,(R Z6880 u64 64),Z2043,Z2043⟩,⟨(R u56 Z2844 56),(R (R Z7545 u31 31) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z594,Z4560,Z594,Z594⟩,⟨(R Z1438 u60 60),(R Z5685 u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2229 107),(R (R (R Z7015 u31 31) u64 64) u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3111 45),(R Z7804 u31 31),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z932,(R Z5010 u126 126),Z932,Z932⟩,⟨(R (R Z1646 u16 16) u31 31),Z6122,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7172 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1097,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1097,Z1097⟩,⟨Z1884,(R (R Z6764 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u124 Z2669 124),(R (R Z7392 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z376 8),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1238,(R (R Z5591 u26 26) u90 90),Z1238,Z1238⟩,⟨Z2060,(R (R (R Z6918 u16 16) u70 70) u80 80),Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z7604 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4921,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1489 u31 31),Z5742,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2269 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3184 u64 64),(R Z7847 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z986,Z5050,Z986,Z986⟩,⟨(R Z1672 u80 80),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R Z2483 u80 80),(R (R Z7310 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3519⟩⟩,⟨⟨⟨Z183,Z3845,Z183,Z183⟩,⟨Z1113,(R (R Z5442 u26 26) u90 90),Z1113,Z1113⟩,⟨Z1943,Z6781,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z7428,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4430 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1368,(R (R Z5611 u26 26) u90 90),Z1368,Z1368⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6940 u70 70),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u43 Z3018 43),(R Z7659 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4957,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1517,(R Z5794 u126 126),Z1517,Z1517⟩,⟨(R u45 Z2309 45),Z7077,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3263⟩,⟨⟨Z1003,(R (R Z5236 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1768,Z6458,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R (R Z5241 u26 26) u90 90),Z1008,Z1008⟩,⟨Z1774,Z6474,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1125,Z5480,Z1125,Z1125⟩,⟨Z1965,Z6794,Z1965,Z1965⟩,⟨(R u56 Z2749 56),Z7448,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4438 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1387,(R (R Z5618 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6953 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7674,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z4966 u26 26) u87 87) u90 90),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1528,(R Z5830 u126 126),Z1528,Z1528⟩,⟨(R u109 Z2314 109),Z7090,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3658,Z35,Z35⟩,⟨Z1032,Z5271,Z1032,Z1032⟩,⟨(R u107 Z1828 107),(R Z6708 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4070 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1154,(R (R Z5530 u87 87) u126 126),Z1154,Z1154⟩,⟨Z2018,(R Z6855 u64 64),Z2018,Z2018⟩,⟨(R u56 Z2797 56),Z7502,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4484,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1408,(R (R Z5642 u26 26) u90 90),Z1408,Z1408⟩,⟨(R u43 Z2213 43),(R Z6978 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3095 124),Z7777,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4989 u26 26) u90 90) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z6044 u70 70),Z1611,Z1611⟩,⟨(R u45 Z2332 45),(R (R Z7151 u31 31) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3394⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3733,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1067,(R Z5329 u87 87),Z1067,Z1067⟩,⟨Z1873,Z6734,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z7379 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4252,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u56 Z1208 56),(R Z5566 u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2049,(R Z6887 u70 70),Z2049,Z2049⟩,⟨(R u56 Z2853 56),(R Z7556 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4588,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1448 124),(R Z5707 u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2238 107),(R Z7024 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),Z7819,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z953,Z5015,Z953,Z953⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6242 u16 16) u80 80),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7293 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3800,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1102,(R Z5417 u126 126),Z1102,Z1102⟩,⟨Z1889,(R (R Z6769 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z7401,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4384 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5598 u26 26) u90 90),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 (R u8 Z2065 8) 56),(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),Z4927,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1497,Z5761,Z1497,Z1497⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7059 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3237 u31 31)⟩,⟨⟨Z992,(R (R Z5209 u26 26) u90 90),Z992,Z992⟩,⟨(R Z1677 u80 80),Z6332,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2491 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5247,Z1018,Z1018⟩,⟨Z1780,(R Z6502 u31 31),Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1134,Z1134⟩,⟨Z1972,(R Z6805 u64 64),Z1972,Z1972⟩,⟨Z2770,(R Z7460 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4446 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1391,(R (R Z5624 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2175,(R Z6962 u70 70),Z2175,Z2175⟩,⟨(R u107 Z3044 107),(R Z7686 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4973 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1547,(R Z5845 u126 126),Z1547,Z1547⟩,⟨(R u109 Z2320 109),Z7109,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,Z5277,Z1037,Z1037⟩,⟨Z1850,(R Z6717 u70 70),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R (R Z7362 u16 16) u31 31) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z303 8),Z4104,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1161,(R Z5536 u87 87),Z1161,Z1161⟩,⟨Z2026,(R Z6859 u31 31),Z2026,Z2026⟩,⟨(R Z2834 u120 120),(R Z7511 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨Z1412,Z5657,Z1412,Z1412⟩,⟨(R u43 Z2218 43),(R Z7003 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3100 124),(R Z7786 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z906,(R Z5000 u126 126),Z906,Z906⟩,⟨(R Z1620 u87 87),(R Z6066 u70 70),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2356 109),Z7160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1089 u87 87),(R (R Z5341 u26 26) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1877,Z6739,Z1877,Z1877⟩,⟨(R u56 Z2640 56),(R (R Z7384 u16 16) u80 80),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4264 u26 26) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1215 8),(R (R Z5579 u87 87) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2053 8),(R (R Z6893 u31 31) u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7569,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4644 u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1459 124),Z5711,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2242,(R (R Z7030 u64 64) u70 70),Z2242,Z2242⟩,⟨Z3165,(R Z7831 u64 64),Z3165,Z3165⟩⟩,⟨⟨Z959,Z5028,Z959,Z959⟩,⟨Z1656,(R (R (R Z6262 u16 16) u31 31) u80 80),Z1656,Z1656⟩,⟨(R Z2457 u16 16),(R (R Z7298 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3827,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1106,(R (R Z5432 u26 26) u90 90),Z1106,Z1106⟩,⟨(R u45 Z1905 45),(R (R Z6773 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R Z7415 u31 31),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4421 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u90 90),(R (R Z5602 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 (R u8 Z2069 8) 56),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7631 u64 64),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u78 Z703 78),Z4932,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1503,Z5769,Z1503,Z1503⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7064 u16 16) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3244⟩,⟨⟨Z996,(R Z5225 u87 87),Z996,Z996⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6354,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z5260,Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R Z6602 u31 31),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1143,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1143,Z1143⟩,⟨Z1986,Z6823,Z1986,Z1986⟩,⟨(R Z2783 u120 120),(R (R Z7467 u31 31) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4452 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1395,(R (R (R Z5630 u26 26) u90 90) u126 126),Z1395,Z1395⟩,⟨Z2196,(R Z6967 u70 70),Z2196,Z2196⟩,⟨(R u124 Z3082 124),(R Z7722 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z776,(R (R Z4979 u26 26) u90 90),Z776,Z776⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5868 u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2324 109),Z7114,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1041,Z5293,Z1041,Z1041⟩,⟨Z1860,(R (R Z6723 u31 31) u70 70),Z1860,Z1860⟩,⟨(R u49 Z2576 49),(R (R Z7367 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4202 u26 26) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1172 u31 31),(R Z5544 u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2035,Z6863,Z2035,Z2035⟩,⟨(R (R Z2838 u87 87) u120 120),Z7533,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4548 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1421,Z5667,Z1421,Z1421⟩,⟨(R u43 Z2224 43),(R (R Z7011 u31 31) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3104 124),(R Z7798 u31 31),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z922,Z5004,Z922,Z922⟩,⟨(R Z1624 u87 87),(R Z6088 u70 70),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7166 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1094 u87 87),(R (R Z5345 u26 26) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1881,Z6744,Z1881,Z1881⟩,⟨(R u124 Z2663 124),(R (R Z7388 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4319 u26 26) u90 90),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u56 Z1219 56),(R (R Z5588 u26 26) u90 90),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2057 56),(R Z6898 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2893,(R Z7577 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z633 45),(R Z4704 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1473,(R Z5730 u126 126),Z1473,Z1473⟩,⟨(R u43 Z2247 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3180 u64 64),(R Z7841 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),(R Z5040 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1664,(R (R Z6282 u16 16) u80 80),Z1664,Z1664⟩,⟨Z2475,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2475,Z2475⟩,Z3501⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,⟨Z1110,(R (R Z5437 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u109 Z1930 109),(R (R Z6777 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z7424,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z463,(R (R Z4426 u26 26) u90 90),Z463,Z463⟩,⟨Z1306,(R (R Z5608 u26 26) u90 90),Z1306,Z1306⟩,⟨Z2086,(R Z6934 u70 70),Z2086,Z2086⟩,⟨Z2999,Z7650,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4950 u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1514,(R Z5781 u126 126),Z1514,Z1514⟩,⟨(R u45 Z2306 45),Z7070,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3260⟩,⟨⟨Z1000,(R Z5230 u87 87),Z1000,Z1000⟩,⟨Z1749,(R Z6448 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1028,Z5267,Z1028,Z1028⟩,⟨(R u107 Z1815 107),(R (R Z6628 u31 31) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R Z7350 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1147 u70 70),(R (R (R (R Z5519 u26 26) u87 87) u90 90) u126 126),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1994 u70 70),(R Z6848 u31 31),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u56 Z2789 56),Z7486,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4466 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1401,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1401,Z1401⟩,⟨Z2203,(R (R Z6974 u31 31) u70 70),Z2203,Z2203⟩,⟨(R u124 Z3091 124),(R Z7765 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4983 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5982,Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R Z7146 u31 31),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1057,Z5306,Z1057,Z1057⟩,⟨Z1866,(R Z6728 u70 70),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R (R Z7373 u16 16) u31 31) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4224,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u8 Z1204 8),(R Z5550 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2044,(R Z6882 u64 64),Z2044,Z2044⟩,⟨(R u56 Z2846 56),Z7546,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z599,Z4562,Z599,Z599⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5691 u126 126),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2230 107),(R Z7016 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3115 45),(R (R Z7807 u31 31) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z933 u90 90),Z5011,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1647 u31 31) u64 64),Z6148,(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7175 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,(R (R Z5351 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1885,(R (R Z6765 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2670,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4371 u26 26) u87 87) u90 90),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5592 u26 26) u90 90),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2061 56),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),(R Z7606 u31 31),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4923 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1490 u31 31),(R Z5745 u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2270 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R Z7848 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z988 u87 87),(R Z5056 u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1673,Z6302,Z1673,Z1673⟩,⟨(R Z2484 u80 80),(R (R Z7311 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3521⟩⟩,⟨⟨⟨Z187,Z3847,Z187,Z187⟩,⟨Z1114,(R Z5452 u126 126),Z1114,Z1114⟩,⟨Z1950,Z6783,Z1950,Z1950⟩,⟨Z2731,Z7429,Z2731,Z2731⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4431 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1369,(R (R Z5612 u26 26) u90 90),Z1369,Z1369⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6942 u70 70),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u43 Z3019 43),(R Z7661 u31 31),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z724,Z4958,Z724,Z724⟩,⟨Z1518,(R Z5800 u126 126),Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z7079,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z1004,(R (R Z5237 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1769,Z6460,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29251 ok29251)
