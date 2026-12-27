import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s24767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024264971190307) (lf 57349) (lf 57349)) (node (lf 1071961176731369614) (lf 9298167929425630068808) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2056415) (lf 140754468946164)) (node (node (lf 13624270987) (lf 900814493675225112) (lf 13624270987) (lf 13624270987)) (node (lf 1564735) (lf 1044957718224109576) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 3408153)) (node (node (lf 711652314142883974) (lf 8855301933377975222302) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7047028807) (lf 1004399485335765034) (lf 7047028807) (lf 7047028807)) (lf 139104127393965) (lf 3539287)) (node (node (lf 12416589991) (lf 1144030865128407124) (lf 12416589991) (lf 12416589991)) (node (lf 696403) (lf 1153018271562596372) (lf 696403) (lf 696403)) (lf 139104933028083) (lf 900827138461597726))) (node (node (node (lf 7158066364012550996100) (lf 1144026466477916236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1378164161560985618) (lf 9150539935839179931724) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1827023) (lf 9445881521099197104318)) (node (node (lf 113810124955787) (lf 9298023787849274884120) (lf 113810124955787) (lf 113810124955787)) (node (lf 35738356260913) (lf 1099000914021089292) (lf 35738356260913) (lf 35738356260913)) (lf 66528037642313) (lf 3211559)) (node (node (lf 10738630796) (lf 9150512888952648220702) (lf 10738630796) (lf 10738630796)) (node (lf 13758980235) (lf 140751649718314) (lf 13758980235) (lf 13758980235)) (lf 17114734831) (lf 3342701)) (node (node (lf 828759099600830600) (lf 9150485886046581620800) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 729111) (lf 1062950677867495480) (lf 729111) (lf 729111)) (lf 9298276040563618513108) (lf 109962706837576))) (node (node (node (lf 13221798021) (lf 1144030864524427348) (lf 13221798021) (lf 13221798021)) (node (lf 134152365310100) (lf 9371900865823608832078) (lf 134152365310100) (lf 134152365310100)) (lf 1925349) (lf 141304224686305)) (node (node (lf 401417) (lf 9371864807339775852568) (lf 401417) (lf 401417)) (node (lf 565315) (lf 1004410478975811604) (lf 565315) (lf 565315)) (lf 16175145161) (lf 3424567)) (node (node (lf 15100813471) (lf 927847087897952320) (lf 15100813471) (lf 15100813471)) (node (lf 129756131049612) (lf 1071979319209607224) (lf 129756131049612) (lf 129756131049612)) (lf 7584194665) (lf 3416479)) (node (node (lf 1925291) (lf 8855392024062220468288) (lf 1925291) (lf 1925291)) (node (lf 1630359) (lf 8781695110963702595632) (lf 1630359) (lf 1630359)) (lf 13872496543862660726840) (lf 138550008840259))) (node (node (node (lf 4899151881) (lf 1135043458626453624) (lf 4899151881) (lf 4899151881)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (lf 7315726437) (lf 3260675)) (node (node (lf 10268876933) (lf 9372026936926361485336) (lf 10268876933) (lf 10268876933)) (node (lf 8412670172896167502018) (lf 1004393987374891044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727060930637) (lf 3227973)) (node (node (lf 1466531) (lf 954875282731991116) (lf 1466531) (lf 1466531)) (node (lf 6510207049) (lf 6493893499862860808200) (lf 6510207049) (lf 6510207049)) (lf 1153054011731804336) (lf 918823944382414872)) (node (node (lf 12819243151) (lf 9150503904843137646664) (lf 12819243151) (lf 12819243151)) (node (lf 14564368537) (lf 1153055660595642472) (lf 14564368537) (lf 14564368537)) (lf 8523833459) (lf 1144019869408149568)))) (node (node (node (node (lf 155659) (lf 954875282128011340) (lf 155659) (lf 155659)) (node (lf 167133284139057) (lf 9372026963314640552008) (lf 167133284139057) (lf 167133284139057)) (lf 137453853360330) (lf 2089087)) (node (node (lf 1207006482449645572) (lf 1008900884732313624) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8523341855) (lf 1004384090159480844) (lf 8523341855) (lf 8523341855)) (lf 7047274535) (lf 3359007)) (node (node (lf 10330573011789929414664) (lf 8855337962174994251806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7047028745) (lf 116009885728810) (lf 7047028745) (lf 7047028745)) (lf 9298240007368015970476) (lf 3408225)) (node (node (lf 15637880999) (lf 1144037462198173792) (lf 15637880999) (lf 15637880999)) (node (lf 1728659) (lf 792727003643379754) (lf 1728659) (lf 1728659)) (lf 16980549875) (lf 1008895937332641822))) (node (node (node (lf 2483134469) (lf 1080977173353726030) (lf 2483134469) (lf 2483134469)) (node (lf 12416606373) (lf 9150593979034708475980) (lf 12416606373) (lf 12416606373)) (lf 1585320401457348696) (lf 141304359002353)) (node (node (lf 13892706439) (lf 7822320290746845429784) (lf 13892706439) (lf 13892706439)) (node (lf 1441187619047669808) (lf 950352989393338382) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 136905372803303) (lf 3162411)) (node (node (lf 10738630796) (lf 8855392005370522796062) (lf 10738630796) (lf 10738630796)) (node (lf 1679437) (lf 122607358148656) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 3277173)) (node (node (lf 1044936280432230536) (lf 7822338327135587500096) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1777875) (lf 17181179964) (lf 1777875) (lf 1777875)) (lf 1040503) (lf 116559776604244))) (node (node (node (lf 4764852231) (lf 1080987063388209219) (lf 4764852231) (lf 4764852231)) (node (lf 11437512784544570687510) (lf 9298276019115222040654) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1925351) (lf 141303956250817)) (node (node (lf 12013723795) (lf 9298086838244058185752) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 122606687879206) (lf 1663171) (lf 1663171)) (lf 7449960491) (lf 3178813)) (node (node (lf 12953329817) (lf 1116998272247857216) (lf 12953329817) (lf 12953329817)) (node (lf 7449731087) (lf 17181696060) (lf 7449731087) (lf 7449731087)) (lf 132507192107241) (lf 3408255)) (node (node (lf 130304007577741) (lf 9150593972437638709312) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973385289) (lf 1153052358302613552) (lf 5973385289) (lf 5973385289)) (lf 141303956283577) (lf 900825489529700416))) (node (node (node (lf 13490004103) (lf 774706007527112728) (lf 13490004103) (lf 13490004103)) (node (lf 16711688377) (lf 9372063014101892137072) (lf 16711688377) (lf 16711688377)) (lf 7852630117) (lf 3326211)) (node (node (lf 1220741) (lf 864785697058848798) (lf 1220741) (lf 1220741)) (node (lf 8412670172895966150788) (lf 1004403882979688484) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057873101) (lf 3293511)) (node (node (lf 1315106069256880132) (lf 1135019267827138636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 925775) (lf 1153022668803866632) (lf 925775) (lf 925775)) (lf 16846332147) (lf 1008889885857701912)) (node (node (lf 11476983951) (lf 8265069196502723313736) (lf 11476983951) (lf 11476983951)) (lf 16711885001) (lf 16980599019) (lf 927851487487967304)))) (node (node (node (node (lf 1335429) (lf 1080976071694614604) (lf 1335429) (lf 1335429)) (node (lf 1581233) (lf 7822347340931912024140) (lf 1581233) (lf 1581233)) (lf 6241820749) (lf 14093884494345342271550)) (node (node (lf 13758472325) (lf 1144008873553674264) (lf 13758472325) (lf 13758472325)) (node (lf 12953575583) (lf 1004399483322499084) (lf 12953575583) (lf 12953575583)) (lf 15638257831) (lf 3522847)) (node (node (lf 101715631349897) (lf 7600977379558972555294) (lf 101715631349897) (lf 101715631349897)) (node (lf 972888033719779464) (lf 1004410480452206634) (lf 972888033719779464) (lf 972888033719779464)) (lf 69826572574799) (lf 3539297)) (node (node (lf 15637815461) (lf 1135043457082949752) (lf 15637815461) (lf 15637815461)) (node (lf 102762089264516544363790356) (lf 855780696961564720) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980582645) (lf 1116982328389730334))) (node (node (node (lf 9463472261) (lf 1144027568137027662) (lf 9463472261) (lf 9463472261)) (node (lf 16443138213) (lf 9298239989218691383372) (lf 16443138213) (lf 16443138213)) (lf 1153045214564909216) (lf 141304358969569)) (node (node (lf 3288457229) (lf 9298059816646293913624) (lf 3288457229) (lf 3288457229)) (node (lf 141300197695649) (lf 122605076447246) (lf 141300197695649) (lf 141300197695649)) (lf 15638257865) (lf 3178801)) (node (node (lf 10551960982613777399822) (lf 9298167906335885885470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928551661581) (lf 1062972119417978928) (lf 59928551661581) (lf 59928551661581)) (lf 17114718415) (lf 3424633)) (node (node (lf 1342130965958639626) (lf 9298077853035035983936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1777815) (lf 1071986464424575084) (lf 1777815) (lf 1777815)) (lf 17114783987) (lf 123156845822019))) (node (node (node (lf 11208302727) (lf 1135030264486920288) (lf 11208302727) (lf 11208302727)) (node (lf 1515577) (lf 9371954912317672259668) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 9482770506747171700928)) (node (node (lf 46730922074117) (lf 9150539907251877609496) (lf 46730922074117) (lf 46730922074117)) (node (lf 97926681079912863791333380) (lf 122607895838776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726059) (lf 3350935)) (node (node (lf 1008911880453079192) (lf 927851485944463432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 999912930287337614) (lf 1062977070374420584) (lf 999912930287337614) (lf 999912930287337614)) (lf 141303419347177) (lf 113262784528419)) (node (node (lf 8707655931444491223180) (lf 9298239982621621616704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8120967257) (lf 9002893914660080746552) (lf 8120967257) (lf 8120967257)) (lf 9445854497302812229816) (lf 927848738507571264))) (node (node (node (lf 13490135177) (lf 7600770210677578252312) (lf 13490135177) (lf 13490135177)) (node (lf 12752142506) (lf 1004379691844468744) (lf 12752142506) (lf 12752142506)) (lf 6778560549) (lf 3293453)) (node (node (lf 2080579607) (lf 1080958479173025822) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 1071979317867429924) (lf 13893181639) (lf 13893181639)) (lf 139104396091621) (lf 3375445)) (node (node (lf 15369347237) (lf 1080977171810222158) (lf 15369347237) (lf 15369347237)) (node (lf 7584096333) (lf 140748226920460) (lf 7584096333) (lf 7584096333)) (lf 9224480056519836713138) (lf 1116999920173121560)) (node (node (lf 16040419471) (lf 9371873840927309676616) (lf 16040419471) (lf 16040419471)) (lf 761883) (lf 2089211) (lf 1008916280780783688)))) (node (node (node (node (lf 1335431) (lf 1117004865827602499) (lf 1335431) (lf 1335431)) (node (lf 16174686381) (lf 9298086866831360507980) (lf 16174686381) (lf 16174686381)) (lf 778319) (lf 141304358887615)) (node (node (lf 2080497675) (lf 7822284261949826400280) (lf 2080497675) (lf 2080497675)) (node (lf 17114325151) (lf 950363984375562252) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3260709)) (node (node (lf 7969822190145161560200) (lf 9150503881753393463326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1044953874296242312) (lf 1071972721200316458) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 140203907735783) (lf 3211625)) (node (node (lf 12416589961) (lf 7600959383852160712768) (lf 12416589961) (lf 12416589961)) (node (lf 972894631594852500) (lf 1071953479075741744) (lf 972894631594852500) (lf 972894631594852500)) (lf 139104664461525) (lf 1144003926154002462))) (node (node (node (lf 10000375941) (lf 1117009266760155220) (lf 10000375941) (lf 10000375941)) (node (lf 16443023509) (lf 9372081008709192351820) (lf 16443023509) (lf 16443023509)) (lf 942181) (lf 141304358772929)) (node (node (lf 401423) (lf 8265060162915189489688) (lf 401423) (lf 401423)) (node (lf 1153027620231119008) (lf 140752454795278) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16712016101) (lf 3195187)) (node (node (lf 999903581619609742) (lf 9372026940224896368670) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 130305886871693) (lf 140752455073840) (lf 130305886871693) (lf 130305886871693)) (lf 7584211053) (lf 3187075)) (node (node (lf 15772000427) (lf 8855365002464456196160) (lf 15772000427) (lf 15772000427)) (node (lf 1827015) (lf 9002839860469435924516) (lf 1827015) (lf 1827015)) (lf 66528306077753) (lf 136350985904248))) (node (node (node (lf 7305658333200028598407) (lf 1117024662070427760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524816023577) (lf 9372081013107238862932) (lf 66524816023577) (lf 66524816023577)) (lf 1990819) (lf 9482761497348356702400)) (node (node (lf 10268876947) (lf 9298167903037351002136) (lf 10268876947) (lf 10268876947)) (node (lf 125907840344261) (lf 17181179987) (lf 125907840344261) (lf 125907840344261)) (lf 15772246187) (lf 3506497)) (node (node (lf 417827) (lf 1117002670294368328) (lf 417827) (lf 417827)) (node (lf 5302231113) (lf 140753462091886) (lf 5302231113) (lf 5302231113)) (lf 1153054011731837160) (lf 94568201084952)) (node (node (lf 12819243179) (lf 7600977402648716738632) (lf 12819243179) (lf 12819243179)) (node (lf 8120901657) (lf 1153051259730493502) (lf 8120901657) (lf 8120901657)) (lf 2056315) (lf 1008913531800387648))) (node (node (node (lf 9597722763) (lf 9150296712871999160344) (lf 9597722763) (lf 9597722763)) (node (lf 137451705614506) (lf 1004396184519131144) (lf 137451705614506) (lf 137451705614506)) (lf 16443613413) (lf 3277077)) (node (node (lf 10671562903) (lf 7379562407478526738462) (lf 10671562903) (lf 10671562903)) (node (lf 13893165191) (lf 1044957720237375526) (lf 13893165191) (lf 13893165191)) (lf 139104396091565) (lf 3539285)) (node (node (lf 1892519) (lf 1008922876307046484) (lf 1892519) (lf 1892519)) (node (lf 794697) (lf 855771899660582926) (lf 794697) (lf 794697)) (lf 68727597867093) (lf 1144021517937393688)) (node (node (lf 16040583311) (lf 9298113886230101524552) (lf 16040583311) (lf 16040583311)) (lf 1007643) (lf 68727329366077) (lf 1117002666804314179))))) (node (node (node (node (node (lf 90117) (lf 1144024264971190339) (lf 90117) (lf 90117)) (node (lf 1071961176731336846) (lf 9371954905720602493000) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1728715) (lf 140754468946156)) (node (node (lf 13624500363) (lf 918828892184739864) (lf 13624500363) (lf 13624500363)) (node (lf 4362592287) (lf 1062972116733624328) (lf 4362592287) (lf 4362592287)) (lf 15369543845) (lf 3424537)) (node (node (lf 1253401) (lf 7600959365160463040542) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 950357389318963242) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007368016167116) (lf 3391835)) (node (node (lf 11879637129) (lf 1080987067414872160) (lf 11879637129) (lf 11879637129)) (node (lf 1745107) (lf 792723705108496420) (lf 1745107) (lf 1745107)) (lf 136905641320661) (lf 918823944785068062))) (node (node (node (lf 1089541) (lf 1144026468625399884) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 9298113888429124780108) (lf 1466515) (lf 1466515)) (lf 2089183) (lf 9445881518900173848766)) (node (node (lf 13892706443) (lf 9371810764144247308312) (lf 13892706443) (lf 13892706443)) (node (lf 35738356228145) (lf 140752454778892) (lf 35738356228145) (lf 35738356228145)) (lf 13282196226605860044900) (lf 3227943)) (node (node (lf 1310868) (lf 9298086841542593069086) (lf 1310868) (lf 1310868)) (node (lf 15772278987) (lf 140752455024682) (lf 15772278987) (lf 15772278987)) (lf 16175194319) (lf 3285391)) (node (node (lf 1044936280432230564) (lf 9298059838636526469184) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 974919) (lf 1098979474886524984) (lf 974919) (lf 974919)) (lf 2023543) (lf 109964250415176))) (node (node (node (lf 1006706695) (lf 1144030866671910996) (lf 1006706695) (lf 1006706695)) (node (lf 134152767963284) (lf 8855446074954330406990) (lf 134152767963284) (lf 134152767963284)) (lf 1990885) (lf 141304224686273)) (node (node (lf 3422724115) (lf 7822347312344609701912) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 1044957719029415956) (lf 581699) (lf 581699)) (lf 16712016073) (lf 3506487)) (node (node (lf 106113677910169) (lf 954868685662224448) (lf 106113677910169) (lf 106113677910169)) (node (lf 1062962225558880396) (lf 140752455139384) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129722695729) (lf 3506557)) (node (node (lf 97318390292621) (lf 9298113881832055013440) (lf 97318390292621) (lf 97318390292621)) (node (lf 2023575) (lf 1153049059767681072) (lf 2023575) (lf 2023575)) (lf 13872496542763149099064) (lf 138551552737404))) (node (node (node (lf 9740205143286557491204) (lf 1144050655733727352) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515673) (lf 9372063005305799114848) (lf 1515673) (lf 1515673)) (lf 7852597349) (lf 3285391)) (node (node (lf 1253525) (lf 9298275989428408090648) (lf 1253525) (lf 1253525)) (node (lf 7822338331541218279556) (lf 950352990869733412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13429788193594314408036) (lf 3293509)) (node (node (lf 1351717) (lf 1008918478260535372) (lf 1351717) (lf 1351717)) (node (lf 647241) (lf 792721504474628104) (lf 647241) (lf 647241)) (lf 1153054011597586608) (lf 918841536568459288)) (node (node (lf 16040583345) (lf 9298077857433082495048) (lf 16040583345) (lf 16040583345)) (node (lf 15101272265) (lf 1153055660864077932) (lf 15101272265) (lf 15101272265)) (lf 8523833451) (lf 1144021520621748288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875284275494988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450157) (lf 9298276015816687157320) (lf 1450157) (lf 1450157)) (lf 6510321749) (lf 14093884496544902529118)) (node (node (lf 11610988683) (lf 1080958478770372632) (lf 11610988683) (lf 11610988683)) (node (lf 1581247) (lf 122606285062156) (lf 1581247) (lf 1581247)) (lf 7449927719) (lf 3408159)) (node (node (lf 10330573028832560988180) (lf 9150485867354883948574) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 119310502109321) (lf 122606955495466) (lf 119310502109321) (lf 119310502109321)) (lf 9298226494919463764140) (lf 3440993)) (node (node (lf 15637733513) (lf 1117024660526923888) (lf 15637733513) (lf 15637733513)) (node (lf 1744981) (lf 140748898172970) (lf 1744981) (lf 1744981)) (lf 16443662549) (lf 1008913529518686238))) (node (node (node (lf 2483200005) (lf 1117005968225271886) (lf 2483200005) (lf 2483200005)) (node (lf 12416606357) (lf 9298167931624653324364) (lf 12416606357) (lf 12416606357)) (lf 141302345441441) (lf 141304359002337)) (node (node (lf 13892837519) (lf 8265042148516679974936) (lf 13892837519) (lf 13892837519)) (node (lf 106115691389089) (lf 1004399483456716814) (lf 106115691389089) (lf 106115691389089)) (lf 16175145191) (lf 3195179)) (node (node (lf 1302559) (lf 9371900839435329765406) (lf 1302559) (lf 1302559)) (node (lf 59928551710789) (lf 1004407182319927344) (lf 59928551710789) (lf 59928551710789)) (lf 140203773452495) (lf 3252619)) (node (node (lf 1044936280432214152) (lf 8265060184905422045248) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1827033) (lf 140750240350270) (lf 1827033) (lf 1827033)) (lf 16712130803) (lf 116561320181844))) (node (node (node (lf 4765048839) (lf 1080987068958376032) (lf 4765048839) (lf 4765048839)) (node (lf 11437512781245633052694) (lf 9372062995410194464846) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1990887) (lf 141303956119745)) (node (node (lf 945853788350218387) (lf 9371873814539030609944) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1613893) (lf 116009886548010) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3195197)) (node (node (lf 15100813465) (lf 1135012670757371968) (lf 15100813465) (lf 15100813465)) (node (lf 113813078204559) (lf 140752455188542) (lf 113813078204559) (lf 113813078204559)) (lf 141303419363565) (lf 3441023)) (node (node (lf 130303739076749) (lf 9298167925027583557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901717) (lf 1153055656837546032) (lf 8120901717) (lf 8120901717)) (lf 141303956185273) (lf 900827140743299136))) (node (node (node (lf 10268778629) (lf 7084261376612771282968) (lf 10268778629) (lf 10268778629)) (node (lf 16711622809) (lf 9372081028500401651824) (lf 16711622809) (lf 16711622809)) (lf 7315693605) (lf 3350935)) (node (node (lf 14295408773) (lf 900814494077878302) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 122606552842276) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 3342663)) (node (node (lf 1417381) (lf 1144026467081896012) (lf 1417381) (lf 1417381)) (node (lf 6510190665) (lf 1153029265873731592) (lf 6510190665) (lf 6510190665)) (lf 16443662515) (lf 1008913529116033048)) (node (node (lf 16040419495) (lf 8855365006862502707272) (lf 16040419495) (lf 16040419495)) (lf 14564270233) (lf 2072827) (lf 954873083104755784)))) (node (node (node (node (lf 1597573) (lf 1080976073842098252) (lf 1597573) (lf 1597573)) (node (lf 1974449) (lf 8265069198701746569292) (lf 1974449) (lf 1974449)) (lf 8389369941) (lf 141304358985975)) (node (node (lf 13758734477) (lf 7379562404179991855128) (lf 13758734477) (lf 13758734477)) (node (lf 17114341567) (lf 1004400582834143244) (lf 17114341567) (lf 17114341567)) (lf 16040911015) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 7822338308443889827870) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1044945627757707400) (lf 1044951123436044330) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140203907735787) (lf 3195235)) (node (node (lf 12416491657) (lf 1144050656337707128) (lf 12416491657) (lf 12416491657)) (node (lf 102762974726248130400632852) (lf 882802294725836848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641205973) (lf 1116999920575774750))) (node (node (node (lf 10000343173) (lf 1008922875703066708) (lf 10000343173) (lf 10000343173)) (node (lf 16443138197) (lf 9372026965513663807564) (lf 16443138197) (lf 16443138197)) (lf 140752589668512) (lf 141304358969537)) (node (node (lf 122893) (lf 9371846792941266337816) (lf 122893) (lf 122893)) (node (lf 141300197630113) (lf 1004407180038225934) (lf 141300197630113) (lf 141300197630113)) (lf 136905372803301) (lf 3211569)) (node (node (lf 10551960982613777367054) (lf 9371954882630858309662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344827939107644646129676) (lf 1071979318672736304) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9372026984762366017742) (lf 3449251)) (node (node (lf 1342130965958639626) (lf 9371864829330008408128) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1728711) (lf 1099008062188847212) (lf 1728711) (lf 1728711)) (lf 17114783975) (lf 123158389948512))) (node (node (node (lf 13355786375) (lf 1144037461594194016) (lf 13355786375) (lf 13355786375)) (node (lf 4362543129) (lf 9150666041026793046100) (lf 4362543129) (lf 4362543129)) (lf 1925315) (lf 9482770506747171569856)) (node (node (lf 1243006692703223812) (lf 9298113859841822457880) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97926681115941660810297348) (lf 14966587452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846282987) (lf 3375425)) (node (node (lf 303139) (lf 954873083708735560) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 1071984269629177960) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 132507057856689) (lf 734173610880778264)) (node (node (lf 1062946280693907596) (lf 9372026958916594040896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510288921) (lf 1153029269094957112) (lf 6510288921) (lf 6510288921)) (lf 9187586568371679461560) (lf 954868685058244672))) (node (node (node (lf 900803497552822404) (lf 7822131139562495524888) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16778772658) (lf 1004380791356112904) (lf 16778772658) (lf 16778772658)) (lf 15906709733) (lf 3178773)) (node (node (lf 204823) (lf 1116987276192055326) (lf 204823) (lf 204823)) (node (lf 15503794375) (lf 140752454975524) (lf 15503794375) (lf 15503794375)) (lf 132507057823949) (lf 3391829)) (node (node (lf 1368103) (lf 1117005968829251662) (lf 1368103) (lf 1368103)) (node (lf 794701) (lf 6494019602851450667020) (lf 794701) (lf 794701)) (lf 2007157) (lf 1134996726496591896)) (node (node (lf 12819161231) (lf 8265096218100487585864) (lf 12819161231) (lf 12819161231)) (lf 1007699) (lf 2056435) (lf 1080973874818842696)))) (node (node (node (node (lf 1597575) (lf 1117004870861127756) (lf 1597575) (lf 1597575)) (node (lf 132504104607917) (lf 9371873843126332932172) (lf 132504104607917) (lf 132504104607917)) (lf 1040479) (lf 140204578824383)) (node (node (lf 2080497671) (lf 8265006119719660945432) (lf 2080497671) (lf 2080497671)) (node (lf 17114325151) (lf 1004407179904008204) (lf 17114325151) (lf 17114325151)) (lf 66528037642343) (lf 3309861)) (node (node (lf 2080595987) (lf 9298077834343338311710) (lf 2080595987) (lf 2080595987)) (node (lf 1663051) (lf 1071979318270083114) (lf 1663051) (lf 1663051)) (lf 132507192058063) (lf 3309929)) (node (node (lf 15637881009) (lf 7822320312737077985344) (lf 15637881009) (lf 15637881009)) (node (lf 1098997070630109332) (lf 140749300826160) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980549861) (lf 1144021518340046878))) (node (node (node (lf 11074117765) (lf 1117009268907638868) (lf 11074117765) (lf 11074117765)) (node (lf 101167016476820) (lf 8855392031758801862734) (lf 101167016476820) (lf 101167016476820)) (lf 876647) (lf 141304224751857)) (node (node (lf 3288440841) (lf 8855355973274968883224) (lf 3288440841) (lf 3288440841)) (node (lf 1153027620231053472) (lf 950352989795991572) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15638241481) (lf 3227955)) (node (node (lf 999903581552427150) (lf 9298275992726942973982) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 130305886822541) (lf 1004410480989077554) (lf 130305886822541) (lf 130305886822541)) (lf 7584211049) (lf 3219847)) (node (node (lf 11611234443) (lf 9150512907644345892928) (lf 11611234443) (lf 11611234443)) (node (lf 2023647) (lf 8707718983484380266544) (lf 2023647) (lf 2023647)) (lf 13872496543863466164312) (lf 136352529481848))) (node (node (node (lf 1122313) (lf 1135039060579942512) (lf 1122313) (lf 1122313)) (node (lf 1405189058732695576) (lf 9150666047623862812768) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 1597603) (lf 3162371)) (node (node (lf 10268876947) (lf 9371954879332323426328) (lf 10268876947) (lf 10268876947)) (node (lf 117111478853765) (lf 17181597856) (lf 117111478853765) (lf 117111478853765)) (lf 9224444023324234301610) (lf 3522881)) (node (node (lf 1351843) (lf 1135017068803883080) (lf 1351843) (lf 1351843)) (node (lf 6510207053) (lf 5239505895649074839560) (lf 6510207053) (lf 6510207053)) (lf 9445818464107210014896) (lf 107213927677976)) (node (node (lf 11879669903) (lf 7822338331533634011208) (lf 11879669903) (lf 11879669903)) (node (lf 15101272277) (lf 1153055658179723332) (lf 15101272277) (lf 15101272277)) (lf 8523849851) (lf 1080971125838446656))) (node (node (node (lf 11476770955) (lf 9297870665461944008728) (lf 11476770955) (lf 11476770955)) (node (lf 21206925373) (lf 1004399483054063624) (lf 21206925373) (lf 21206925373)) (lf 15906676933) (lf 3293461)) (node (node (lf 10268893319) (lf 7527136360068471586846) (lf 10268893319) (lf 10268893319)) (node (lf 1646665) (lf 1071979318001647654) (lf 1646665) (lf 1646665)) (lf 132507057627309) (lf 3359063)) (node (node (lf 11879637157) (lf 1080980470345105492) (lf 11879637157) (lf 11879637157)) (node (lf 925769) (lf 140748226936846) (lf 925769) (lf 925769)) (lf 66528306045013) (lf 94568940027934)) (node (node (lf 855780697633505422) (lf 9371900862525073948744) (lf 855780697633505422) (lf 855780697633505422)) (lf 104576584825608356753915930) (lf 14020088513050675347548) (lf 1117002671837872200))))) (node (node (node (node (node (lf 155653) (lf 1144024269602144328) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 9150666034429723279432) (lf 1450033) (lf 1450033)) (lf 2056403) (lf 139105000128748)) (node (node (lf 909820592747806859) (lf 927836091439497240) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8523358271) (lf 1071979315988381704) (lf 8523358271) (lf 8523358271)) (lf 7449944167) (lf 3490073)) (node (node (lf 31337759285257) (lf 7822320294045380313118) (lf 31337759285257) (lf 31337759285257)) (node (lf 7047028805) (lf 950360687853895722) (lf 7047028805) (lf 7047028805)) (lf 9298240007368016167084) (lf 3318163)) (node (node (lf 15637815463) (lf 1117015864433901664) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 140748495519780) (lf 1728707) (lf 1728707)) (lf 16712114419) (lf 927848736225869854))) (node (node (node (lf 1409359877) (lf 954876383787122766) (lf 1409359877) (lf 1409359877)) (node (lf 1990835) (lf 9371900864724097204300) (lf 1990835) (lf 1990835)) (lf 1826975) (lf 9408965512754617893054)) (node (node (lf 10671480967) (lf 7527172385566955733016) (lf 10671480967) (lf 10671480967)) (node (lf 35738222010417) (lf 122606285078542) (lf 35738222010417) (lf 35738222010417)) (lf 13282160193960349040712) (lf 3309863)) (node (node (lf 1310860) (lf 9371873817837565493278) (lf 1310860) (lf 1310860)) (node (lf 13893197963) (lf 950360688256548912) (lf 13893197963) (lf 13893197963)) (lf 140203773485263) (lf 3482023)) (node (node (lf 1044931881714614408) (lf 9371846814931498893376) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 974871) (lf 140749837697080) (lf 974871) (lf 974871)) (lf 8523817079) (lf 112163273670732))) (node (node (node (lf 2617319431) (lf 1080987063388209187) (lf 2617319431) (lf 2617319431)) (node (lf 4228325427) (lf 9371954909019137376334) (lf 4228325427) (lf 4228325427)) (lf 1876163) (lf 141304224555201)) (node (node (lf 10134659219) (lf 8265069170114444247064) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 1062972117538930708) (lf 1614019) (lf 1614019)) (lf 9150666052579048063176) (lf 3522871)) (node (node (lf 123705863954585) (lf 1008911881190768704) (lf 123705863954585) (lf 123705863954585)) (node (lf 129756131000460) (lf 122608297689148) (lf 129756131000460) (lf 129756131000460)) (lf 7584194609) (lf 3359103)) (node (node (lf 130303739125925) (lf 9371900858127027437632) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002143725928598) (lf 8781713125362212110384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303956300021) (lf 139649520787582))) (node (node (node (lf 10268778631) (lf 1144050657881211000) (lf 10268778631) (lf 10268778631)) (node (lf 2039993) (lf 9372081019704308629600) (lf 2039993) (lf 2039993)) (lf 7047258181) (lf 3293443)) (node (node (lf 14295441557) (lf 9372062965723380514840) (lf 14295441557) (lf 14295441557)) (node (lf 8412634141899923931268) (lf 1004396186398179364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429788193594314358860) (lf 3342661)) (node (node (lf 160531180961796) (lf 1080976072298594380) (lf 160531180961796) (lf 160531180961796)) (node (lf 7584096335) (lf 882793497022201864) (lf 7584096335) (lf 7584096335)) (lf 7852679219) (lf 927848735823216664)) (node (node (lf 16040468623) (lf 9371864833728054919240) (lf 16040468623) (lf 16040468623)) (lf 16711950553) (lf 17114833147) (lf 918844288233209928)))) (node (node (node (node (lf 1106053) (lf 1008918477656555596) (lf 1106053) (lf 1106053)) (node (lf 12953460909) (lf 9372062992111659581512) (lf 12953460909) (lf 12953460909)) (lf 6510321741) (lf 14093884496544902398014)) (node (node (lf 13758472331) (lf 1116987275789402136) (lf 13758472331) (lf 13758472331)) (node (lf 12953575583) (lf 1004392886252634124) (lf 12953575583) (lf 12953575583)) (lf 6912794663) (lf 3440927)) (node (node (lf 10330573028832560988168) (lf 9298059819944828796958) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595131529) (lf 950363986388828202) (lf 128106595131529) (lf 128106595131529)) (lf 9298240007367613317292) (lf 3490145)) (node (node (lf 12416589989) (lf 1135039059036438640) (lf 12416589989) (lf 12416589989)) (node (lf 64327135043605) (lf 828759099197292592) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028069) (lf 1080953531370700830))) (node (node (node (lf 4630683653) (lf 1117005970372755534) (lf 4630683653) (lf 4630683653)) (node (lf 16443187379) (lf 9371954907919625748556) (lf 16443187379) (lf 16443187379)) (lf 140752589668568) (lf 141304359002305)) (node (node (lf 927828394254614662) (lf 8855337958876459368472) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 141300197744817) (lf 950360685974847502) (lf 141300197744817) (lf 141300197744817)) (lf 136904835915977) (lf 3244331)) (node (node (lf 10551960965571011592206) (lf 8855446048566051340318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7315497029) (lf 950367285326413872) (lf 7315497029) (lf 7315497029)) (lf 17114718439) (lf 3375481)) (node (node (lf 163830118498314) (lf 8855355995265201438784) (lf 163830118498314) (lf 163830118498314)) (node (lf 1777863) (lf 140750643003460) (lf 1777863) (lf 1777863)) (lf 17114800375) (lf 123156845821987))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 11437512784544570589206) (lf 9372081009808703979598) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 1892547) (lf 141303419248833)) (node (node (lf 1220629) (lf 8265096191712208519192) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 122606956314666) (lf 46734412161093) (lf 46734412161093)) (lf 16846266603) (lf 3244349)) (node (node (lf 15101075617) (lf 1144019870012129344) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717199) (lf 1062972120760156228) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107185) (lf 3506559)) (node (node (lf 792728653582860428) (lf 9371954901322555981888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973385241) (lf 1098979471933276216) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812360920) (lf 918839888039215168))) (node (node (node (lf 110511187370117) (lf 7379409281792660979736) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819259563) (lf 9372081032898448162936) (lf 12819259563) (lf 12819259563)) (lf 7852564549) (lf 3547567)) (node (node (lf 1745045) (lf 954857689606422558) (lf 1745045) (lf 1745045)) (node (lf 5302198343) (lf 1004407181514620964) (lf 5302198343) (lf 5302198343)) (lf 139104127639757) (lf 3457357)) (node (node (lf 1351813) (lf 954876382243618894) (lf 1351813) (lf 1351813)) (node (lf 7583932489) (lf 1153055654153191432) (lf 7583932489) (lf 7583932489)) (lf 16577880243) (lf 1080953530968047640)) (node (node (lf 12819193999) (lf 9150512912042392404040) (lf 12819193999) (lf 12819193999)) (lf 16711884953) (lf 17114816755) (lf 954873085252239432)))) (node (node (node (node (lf 1138823) (lf 1117004865827602467) (lf 1138823) (lf 1138823)) (node (lf 16174817457) (lf 8855365009061525962828) (lf 16174817457) (lf 16174817457)) (lf 8389369933) (lf 141304358985967)) (node (node (lf 918828891447050372) (lf 7527136356769936703512) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564831) (lf 1004403881369075724) (lf 1564831) (lf 1564831)) (lf 16577781927) (lf 3195173)) (node (node (lf 7969822190145161576596) (lf 8265060166213724373022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560262138234951729288) (lf 1044957720505810986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192090831) (lf 3228003)) (node (node (lf 15637880997) (lf 1144052855360962684) (lf 15637880997) (lf 15637880997)) (node (lf 134704470204565) (lf 1044931881311469616) (lf 134704470204565) (lf 134704470204565)) (lf 16712114405) (lf 1134996726899245086))) (node (node (node (lf 11074084997) (lf 1008922877850550356) (lf 11074084997) (lf 11074084997)) (node (lf 12416491669) (lf 9298276018015710412876) (lf 12416491669) (lf 12416491669)) (lf 843877) (lf 141304358904033)) (node (node (lf 3288457225) (lf 7600977376260437671960) (lf 3288457225) (lf 3288457225)) (node (lf 869299194036617376) (lf 1044957718626762766) (lf 869299194036617376) (lf 869299194036617376)) (lf 16175145189) (lf 3244337)) (node (node (lf 999887088878010510) (lf 9150666011339979096094) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 130305886871749) (lf 1099000916437008432) (lf 130305886871749) (lf 130305886871749)) (lf 1974385) (lf 3506553)) (node (node (lf 1417387) (lf 7822347334334842257472) (lf 1417387) (lf 1417387)) (node (lf 2023635) (lf 140753327358060) (lf 2023635) (lf 2023635)) (lf 1144050661371822310) (lf 131952939393136))) (node (node (node (lf 10134610055) (lf 1144037463741677664) (lf 10134610055) (lf 10134610055)) (node (lf 8120705081) (lf 9298239993616737894484) (lf 8120705081) (lf 8120705081)) (lf 1925283) (lf 9482770506746634698944)) (node (node (lf 1243039678052057092) (lf 9371900836136794882072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 97926681115943859833552900) (lf 122608298491966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943819) (lf 3408193)) (node (node (lf 319523) (lf 1008916279237279816) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 1099005867393450088) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 141303419347121) (lf 94568200822808)) (node (node (lf 1062944631225090188) (lf 9298276011418640646208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901705) (lf 1153049060304551992) (lf 8120901705) (lf 8120901705)) (lf 9445854497302006923448) (lf 954870336271843392))) (node (node (node (lf 1138699) (lf 8264852997332330070040) (lf 1138699) (lf 1138699)) (node (lf 16778772650) (lf 1004384089891045384) (lf 16778772650) (lf 16778772650)) (lf 16443580645) (lf 3195157)) (node (node (lf 253975) (lf 1135001674701570078) (lf 253975) (lf 253975)) (node (lf 13490512007) (lf 950352991003951142) (lf 13490512007) (lf 13490512007)) (lf 132507057823917) (lf 3473749)) (node (node (lf 1324114368157466630) (lf 1135020367338766414) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 925773) (lf 1153018271025725452) (lf 925773) (lf 925773)) (lf 68727597867123) (lf 1135014318682636312)) (node (node (lf 16040583335) (lf 8855392028460266979400) (lf 16040583335) (lf 16040583335)) (lf 679963) (lf 2056427) (lf 1117002666804314147)))) (node (node (node (node (lf 1597579) (lf 1135019267223158860) (lf 1597579) (lf 1597579)) (node (lf 16174817457) (lf 8265096220299510841420) (lf 16174817457) (lf 16174817457)) (lf 778271) (lf 9445881521099734106334)) (node (node (lf 5301854223) (lf 8855301930079440338968) (lf 5301854223) (lf 5301854223)) (node (lf 1581121) (lf 1004410478438940684) (lf 1581121) (lf 1581121)) (lf 66527500755017) (lf 3326245)) (node (node (lf 2080595979) (lf 9371864810638310735902) (lf 2080595979) (lf 2080595979)) (node (lf 13893214411) (lf 1098994318964588586) (lf 13893214411) (lf 13893214411)) (lf 16175194343) (lf 3342697)) (node (node (lf 15637815433) (lf 8265042170506912530496) (lf 15637815433) (lf 15637815433)) (node (lf 1098995421161226388) (lf 101165807665208) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980549845) (lf 105564660326464))) (node (node (node (lf 13221601413) (lf 1135023665269669972) (lf 13221601413) (lf 13221601413)) (node (lf 134152768077988) (lf 9150539936938691559502) (lf 134152768077988) (lf 134152768077988)) (lf 106994141370981130044981282) (lf 141304224751841)) (node (node (lf 106505) (lf 9150503878454858579992) (lf 106505) (lf 106505)) (node (lf 1153027619828400288) (lf 1004396185324437524) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 136905372803273) (lf 3309875)) (node (node (lf 10805829785) (lf 900825490133680192) (lf 10805829785) (lf 10805829785)) (node (lf 129756131049668) (lf 122607895019576) (lf 129756131049668) (lf 129756131049668)) (lf 62129856913457) (lf 3375485)) (node (node (lf 15772000427) (lf 9371873836529263165504) (lf 15772000427) (lf 15772000427)) (node (lf 1826967) (lf 1153029268558086192) (lf 1826967) (lf 1826967)) (lf 13872496543863466164280) (lf 138550008840227))) (node (node (node (lf 1677795335) (lf 1144046259834699888) (lf 1677795335) (lf 1677795335)) (node (lf 1581241) (lf 9298240000213807661152) (lf 1581241) (lf 1581241)) (lf 8929278100447367282850) (lf 3227907)) (node (node (lf 1220755) (lf 9150666008041444212760) (lf 1220755) (lf 1220755)) (node (lf 125907571875973) (lf 17181179999) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 3547567)) (node (node (lf 1368227) (lf 1144024268058640456) (lf 1368227) (lf 1368227)) (node (lf 7583948877) (lf 6493884492663606050824) (lf 7583948877) (lf 7583948877)) (lf 1085498367919587504) (lf 900809545872900120)) (node (node (lf 16040468651) (lf 8265060189303468556360) (lf 16040468651) (lf 16040468651)) (node (lf 14564368585) (lf 8781713156148537688168) (lf 14564368585) (lf 14564368585)) (lf 8389615731) (lf 1116999922857476160))) (node (node (node (lf 13624254603) (lf 9371657641756916432920) (lf 13624254603) (lf 13624254603)) (node (lf 173731159212093) (lf 122604673794056) (lf 173731159212093) (lf 173731159212093)) (lf 15906676901) (lf 3326229)) (node (node (lf 10671546515) (lf 7600923336363444011038) (lf 10671546515) (lf 10671546515)) (node (lf 57729259987013) (lf 140752454991910) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590605) (lf 3424599)) (node (node (lf 12416508069) (lf 1117009267364134996) (lf 12416508069) (lf 12416508069)) (node (lf 925793) (lf 8781505941087655018510) (lf 925793) (lf 925793)) (lf 13724936103172250681444) (lf 107213927727134)) (node (node (lf 1071961176731369638) (lf 8855446071655795523656) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1827027) (lf 14020088513050675216444) (lf 1135017068199903304))))) (node (node (node (node (node (lf 90119) (lf 927853686511222860) (lf 90119) (lf 90119)) (node (lf 7583834161) (lf 9298239987019668127816) (lf 7583834161) (lf 7583834161)) (lf 2056395) (lf 140754468897004)) (node (node (lf 1155085) (lf 954857689203769368) (lf 1155085) (lf 1155085)) (node (lf 69823350956063) (lf 1099000913752653832) (lf 69823350956063) (lf 69823350956063)) (lf 7047274567) (lf 3522841)) (node (node (lf 10330428896601853558792) (lf 8265042151815214858270) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729259970569) (lf 1004403883382341674) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 3375457)) (node (node (lf 12416508041) (lf 1135030262943416416) (lf 12416508041) (lf 12416508041)) (node (lf 1990867) (lf 140748629737510) (lf 1990867) (lf 1990867)) (lf 139104664576213) (lf 954870333990141982))) (node (node (node (lf 2483101701) (lf 1008919579315667022) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 8855446073854818779212) (lf 16308920467) (lf 16308920467)) (lf 1843297) (lf 141304359002361)) (node (node (lf 113810124955783) (lf 7600959361861928157208) (lf 113810124955783) (lf 113810124955783)) (node (lf 1441187619047702584) (lf 1004392886386851854) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 13282196222757368004680) (lf 3326247)) (node (node (lf 1212556) (lf 8265096195010743402526) (lf 1212556) (lf 1212556)) (node (lf 8634004080183119200394) (lf 1004403883784994864) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718443) (lf 3178869)) (node (node (lf 1044936279761125512) (lf 7600977398250670227520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 103367511432038938879508502) (lf 104464342564924) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 991351) (lf 113262785298510))) (node (node (node (lf 2617368583) (lf 1080987066810892384) (lf 2617368583) (lf 2617368583)) (node (lf 3825623079) (lf 9372026966613175435342) (lf 3825623079) (lf 3825623079)) (lf 1876131) (lf 141303956250849)) (node (node (lf 12013707411) (lf 9150512885654113337368) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 122606553661476) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3309881)) (node (node (lf 123708011454623) (lf 1080969475228827712) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695823) (lf 130856849883196) (lf 1695823) (lf 1695823)) (lf 7584161841) (lf 3383707)) (node (node (lf 130303739125901) (lf 8855446067257749012544) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510288981) (lf 1153051258790969392) (lf 6510288981) (lf 6510288981)) (lf 141303956283625) (lf 139651064365182))) (node (node (node (lf 110511187370119) (lf 1144052856904466556) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622809) (lf 9298276037806919712880) (lf 16711622809) (lf 16711622809)) (lf 7047258149) (lf 3318163)) (node (node (lf 10268876933) (lf 9372080980121890029592) (lf 10268876933) (lf 10268876933)) (node (lf 8412670170696942895236) (lf 1004399484933111844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091627) (lf 3211591)) (node (node (lf 160535408844834) (lf 1117004869317623884) (lf 160535408844834) (lf 160535408844834)) (node (lf 794703) (lf 140748226887688) (lf 794703) (lf 794703)) (lf 16577896691) (lf 1008889885857439768)) (node (node (lf 12819194023) (lf 7822347338732888768584) (lf 12819194023) (lf 12819194023)) (lf 15101272217) (lf 16980599027) (lf 927851485340483656)))) (node (node (node (node (lf 1138821) (lf 1008918479804039244) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 9372081006510169096264) (lf 16174686381) (lf 16174686381)) (lf 8389402717) (lf 14093884496544365527102)) (node (node (lf 11610988677) (lf 1135001674298916888) (lf 11610988677) (lf 11610988677)) (node (lf 17114341567) (lf 950352989259120652) (lf 17114341567) (lf 17114341567)) (lf 16040927463) (lf 3490079)) (node (node (lf 10330573028832560971784) (lf 9371846796239801221150) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1044953874296258756) (lf 950367284923760682) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1957999) (lf 3514795)) (node (node (lf 11879620745) (lf 1144046258291196016) (lf 11879620745) (lf 11879620745)) (node (lf 102762974726248130400632900) (lf 96767761154096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028053) (lf 1080971123556745246))) (node (node (node (lf 4630814725) (lf 1135020368882270286) (lf 4630814725) (lf 4630814725)) (node (lf 12013838485) (lf 9150666036628746534988) (lf 12013838485) (lf 12013838485)) (lf 123709958062240) (lf 141304358969585)) (node (node (lf 1006739465) (lf 9150485864056349065240) (lf 1006739465) (lf 1006739465)) (node (lf 141300197744801) (lf 1004403881503293454) (lf 141300197744801) (lf 141300197744801)) (lf 16712016103) (lf 3260715)) (node (node (lf 10551960982613777399830) (lf 9150593953745941037086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5167947789) (lf 1004410480854859824) (lf 5167947789) (lf 5167947789)) (lf 16040911055) (lf 3408249)) (node (node (lf 163834346430498) (lf 9150503900445091135552) (lf 163834346430498) (lf 163834346430498)) (node (lf 2023641) (lf 140753058922600) (lf 2023641) (lf 2023641)) (lf 16712130791) (lf 123156846370912))) (node (node (node (lf 10134560903) (lf 1135030262339436640) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544167936022) (lf 8855446078252865290324) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1892515) (lf 9482770506747171700960)) (node (node (lf 46730922074131) (lf 8855392002071987912728) (lf 46730922074131) (lf 46730922074131)) (node (lf 46734412128261) (lf 122607358967856) (lf 46734412128261) (lf 46734412128261)) (lf 15906726091) (lf 3277117)) (node (node (lf 123708011454617) (lf 918844286689706056) (lf 123708011454617) (lf 123708011454617)) (node (lf 1071978770998051014) (lf 1099000917779185732) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 141303419363561) (lf 3539327)) (node (node (lf 1062946280693907620) (lf 9150666030031676768320) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288969) (lf 1153025970560024632) (lf 6510288969) (lf 6510288969)) (lf 9445854497302812360888) (lf 918841539252813888))) (node (node (node (lf 13490004101) (lf 7526983234382605828120) (lf 13490004101) (lf 13490004101)) (node (lf 16845889715) (lf 116009886015530) (lf 16845889715) (lf 16845889715)) (lf 7852564517) (lf 3293449)) (node (node (lf 14295408773) (lf 1008900885134966814) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 1062972118612672548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104127639725) (lf 3490125)) (node (node (lf 1876133) (lf 1008919577772163150) (lf 1876133) (lf 1876133)) (node (lf 630857) (lf 6493893502061884063756) (lf 630857) (lf 630857)) (lf 16846315699) (lf 1080971123154092056)) (node (node (lf 16040583339) (lf 9298086864632337252424) (lf 16040583339) (lf 16040583339)) (lf 1007709) (lf 17114816747) (lf 1008916278633300040)))) (node (node (node (node (lf 1204359) (lf 1117004868713644108) (lf 1204359) (lf 1204359)) (node (lf 12953460909) (lf 9150512914241415659596) (lf 12953460909) (lf 12953460909)) (lf 794719) (lf 141304358985919)) (node (node (lf 1171471) (lf 7600923333064909127704) (lf 1171471) (lf 1171471)) (node (lf 2089151) (lf 122604942229516) (lf 2089151) (lf 2089151)) (lf 9076870068535266164902) (lf 3227941)) (node (node (lf 7969822186296669536392) (lf 8855355976573503766558) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1044953874296258696) (lf 1062965521945559082) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194347) (lf 3178857)) (node (node (lf 15637717129) (lf 7527172407557188288576) (lf 15637717129) (lf 15637717129)) (node (lf 1098997070630109380) (lf 1062946279820984368) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16712114389) (lf 1135014319085289502))) (node (node (node (lf 13221568645) (lf 1080980471888609364) (lf 13221568645) (lf 13221568645)) (node (lf 16443187349) (lf 9372062994310682837068) (lf 16443187349) (lf 16443187349)) (lf 876645) (lf 141304358904001)) (node (node (lf 122889) (lf 7822338305145354944536) (lf 122889) (lf 122889)) (node (lf 1153027620231119024) (lf 1071979316391034894) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136904835899593) (lf 3260721)) (node (node (lf 999903581619609750) (lf 9298239963929923944478) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 112713566560397) (lf 140751649767472) (lf 112713566560397) (lf 112713566560397)) (lf 62129856946281) (lf 3539321)) (node (node (lf 11611234443) (lf 8265069192104676802624) (lf 11611234443) (lf 11611234443)) (node (lf 1728663) (lf 140753461575790) (lf 1728663) (lf 1728663)) (lf 2039929) (lf 131954482970736))) (node (node (node (lf 11208351879) (lf 1117024659922944112) (lf 11208351879) (lf 11208351879)) (node (lf 8120639513) (lf 9372026969911710318676) (lf 8120639513) (lf 8120639513)) (lf 1990851) (lf 9482770504547611443392)) (node (node (lf 1243039678253408260) (lf 8855446045267516456984) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 117111747322053) (lf 130856850292846) (lf 117111747322053) (lf 117111747322053)) (lf 16040943787) (lf 3440961)) (node (node (lf 352291) (lf 1080973873275338824) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 1099008066416705644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419314353) (lf 94568939978776)) (node (node (lf 1062946280693858444) (lf 9372081002112122585152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973286937) (lf 1153055657374416952) (lf 5973286937) (lf 5973286937)) (lf 9445854496202495295672) (lf 1008911880586788928))) (node (node (node (lf 2885804043) (lf 8855148807692109463576) (lf 2885804043) (lf 2885804043)) (node (lf 16778674346) (lf 950352988990685192) (lf 16778674346) (lf 16778674346)) (lf 15638241477) (lf 3227925)) (node (node (lf 10268893331) (lf 1144008873956327454) (lf 10268893331) (lf 10268893331)) (node (lf 15503843527) (lf 1004399485067329574) (lf 15503843527) (lf 15503843527)) (lf 139104396091597) (lf 3490133)) (node (node (lf 1368199) (lf 1144027566593523790) (lf 1368199) (lf 1368199)) (node (lf 7584096329) (lf 792721504877281294) (lf 7584096329) (lf 7584096329)) (lf 66528306159701) (lf 1144003925751349272)) (node (node (lf 16040386703) (lf 9150539933640156676168) (lf 16040386703) (lf 16040386703)) (lf 1007691) (lf 2072701) (lf 1117002669690388552)))) (node (node (node (node (lf 1597587) (lf 1135019269370642508) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 8855392030659290234956) (lf 1466419) (lf 1466419)) (lf 1843423) (lf 9445881521099733975230)) (node (node (lf 10671480971) (lf 9150449835259330035736) (lf 10671480971) (lf 10671480971)) (node (lf 35738356260921) (lf 1044957718492545036) (lf 35738356260921) (lf 35738356260921)) (lf 66527500738633) (lf 3162407)) (node (node (lf 10805747853) (lf 8265069173412979130398) (lf 10805747853) (lf 10805747853)) (node (lf 15772262603) (lf 1099000916034355242) (lf 15772262603) (lf 15772262603)) (lf 140203907735759) (lf 3260781)) (node (node (lf 15637880969) (lf 8855337980866691924032) (lf 15637880969) (lf 15637880969)) (node (lf 974937) (lf 855785095008075832) (lf 974937) (lf 974937)) (lf 16443547861) (lf 107215270019136))) (node (node (node (lf 13221666949) (lf 1135023667417153620) (lf 13221666949) (lf 13221666949)) (node (lf 134152768077972) (lf 9298113889528636407886) (lf 134152768077972) (lf 134152768077972)) (lf 1892581) (lf 141304224751809)) (node (node (lf 401421) (lf 9298077831044803428376) (lf 401421) (lf 401421)) (node (lf 1597507) (lf 1004399483859370004) (lf 1597507) (lf 1597507)) (lf 16712081641) (lf 3359031)) (node (node (lf 12953329823) (lf 918839888643194944) (lf 12953329823) (lf 12953329823)) (node (lf 112713499443340) (lf 1004407182856798264) (lf 112713499443340) (lf 112713499443340)) (lf 7584210993) (lf 3391869)) (node (node (lf 1400971) (lf 8265096213702441074752) (lf 1400971) (lf 1400971)) (node (lf 2023623) (lf 8707908134668730171440) (lf 2023623) (lf 2023623)) (lf 13872496543863466033208) (lf 138550009159804))) (node (node (node (lf 1677795333) (lf 1135043456478969976) (lf 1677795333) (lf 1677795333)) (node (lf 12953526425) (lf 9372026976508780085344) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 3252619)) (node (node (lf 14295408787) (lf 9298239960631389061144) (lf 14295408787) (lf 14295408787)) (node (lf 125908377247941) (lf 17181696160) (lf 125908377247941) (lf 125908377247941)) (lf 68727060930661) (lf 3195205)) (node (node (lf 1400995) (lf 927853684967718988) (lf 1400995) (lf 1400995)) (node (lf 647245) (lf 720654014831771656) (lf 647245) (lf 647245)) (lf 1153054011731837104) (lf 900827138058944536)) (node (node (lf 12819243175) (lf 8855355999663247949896) (lf 12819243175) (lf 12819243175)) (node (lf 16711885013) (lf 1153052362060709992) (lf 16711885013) (lf 16711885013)) (lf 8389615723) (lf 1135014321366990912))) (node (node (node (lf 11476787339) (lf 864785696656195608) (lf 11476787339) (lf 11476787339)) (node (lf 21207416893) (lf 1004407179635572744) (lf 21207416893) (lf 21207416893)) (lf 16443547845) (lf 3375385)) (node (node (lf 10671546503) (lf 8265006123018195828766) (lf 10671546503) (lf 10671546503)) (node (lf 40136939708425) (lf 950356289807319082) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590573) (lf 3490135)) (node (node (lf 11208532105) (lf 1135023665873649748) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1153055654555844622) (lf 1728595) (lf 1728595)) (lf 13724936103172250566740) (lf 878307491057238046)) (node (node (lf 1071953479747289230) (lf 9150593976835685220424) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1827019) (lf 141304224719085) (lf 1135017070347386952))))))
set_option maxRecDepth 524288 in
private def p24767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa2698c63b194d34be02d831697f3106c5fc4d2987b234a2692cd250b7d339e2b9860081df03bc6734d2d863a1022695c5210cb132b620b840f0bb632b229bc4130a6d34a60858c510b7d14de2ed85a507020f2c2bc853697f32fe40974d0d884618b46864d27870215e41c94c778b3a0e6a379c12f18ee0aa229bc3930de61bdc3a0870f0e5e1d243a185bb0c1614dc2fd4d2598361cba641c41707a2103c6414c3d870630f2691c293056934861c082cd071d347e3a386be9a3b1cbc2df4d1b8a4e344a342c4170e5a1cd43a3870f0d121a1409980b7021934666728d17846e048a68accab0e591bee3a386fb074d344e2d885b308b9344610f82489a1f0fe464e4ce1870603941f0839a885b107c1f1842c8dbb176c67046db8dba1b6a686c5e50c3d342e030810c9a1316743004119883a0a2408c4d078a3e0bc418e834e995b183465684289a0b087c12b82489a0719142184d01884a0a6409b4cff8c5610c267ec3d50942170267dc3870811332e1c18cca99f301f40104cf7813e008267ac5db193933c62128cf08233176c08c8be699e70eec1e18cf1851a04da64dcc9b01e21c4409786918dba1a42677c2490d831ccc3604ced8e161a0e399868299d713845f14ce98b5e16ac22e411982323272673c0df004133962f5860099c7092414a821f04e51c3636986d90e8e1c3c344870d025e0fc42144c99850a32646524c7598ea1d1266ec42519b9338665287450e8e337e33f8ca302152fbe21280f9052a2fba66ec295026d336e2128c71852a31c266cc51f069d32e665c868899af17bc2f6845c99ab0e1c2f6857099a7108c2f882990c4933461c1839a872f0b5c1cb4b91973e0a945c84ccf87060e5a666c70f0e19332e072839a99930f340854bfb97f6042a663c423053633162908622990312cc6404cc38a4e14b422e4cc18b0a165422e4cbf8a42187265ec5130a32117265dc3ed022932e63a38706996f052c0914c89879a0e0464446c58dba1b1263ec41f029631f265ac3e9097a1752645cc8b0de532ce07b80fb0041323e20f83e5191d32c614582b8995f176c5f48c9d195b1c1c655c7470e8932a62f58ca789ee180a652c41b0b520a143064ca3819a048a650c0e30245327e0728122993b106c2d482890c19323e0a68c8e99370f4c2144c998e8a1d1c36982a6992f038406c8020992b107c63e4c93883e10c2648c2f1062d306660c85fc8e7f1d0439f4c8f8c9610c2646c381078e0e4c60e8be899171d043a44c898726042c37987410d01321e14b861e990b17c42d684230c660a3c30f4c7d87ca31f2641c5fd0852306660c873e990316b421184a908ba17bc289861c98ff0e0c2c984d508b916362c0858d08b91a3e387868e98fb18f42184c7b8b7e31e6386870f0e6931de3448c758e8e1b4a639c5db0bf931c607c81368a13107c2844169805e05a2637c3dd073131b616b839898d709641ec810c98d306e422e4c518e6a1aae38786848d3f00e4010469798a21a5a0d8c4c9036110d602381530d3e05d421a843b02ce31940d8469f82a61a7c35087390e761a4c3558167086e06c2613c3ad075e309a367c7230d9d06c603b81b098cf0fa426185d298cb1aa434946e38e0a1b8a631c6a30d250ce619c840898c30cdc20444c78a6e131a62fc2f500413176160838d05a506b603b81ac98b713240d744e382a611bc0b344c7898e138a0d6c1530359316629a850298af0f741e24c21805205960a981648baf00fc61045438a8608222e7c5cf075e175a62ac28b04e1314e0ab81ac8cb7196c00546778cee314639586cc989f0b242044c49890a14f425142e980760b1419d82e90a1603b42ce8c48989b0b1419d82e898970b04236838d05a9312616282e9187a120a623c33508113116150827a8d0f0434336c66d0d0d1c7e16282e88cc71c7c33186cf04f91ca639187288e430a9413d466b8cd61c82351c7390d3d197e32f86a29887140c26684cf08113106350873b0d55120e162804109060b9233dc2c50082120c17346678cce19ea354c7390d5130fe35086b98e761ae2338c7050ce130f61ee839a8dc31cac37047158e561a5a286c65f0e2a10f2284c3db085d110628484410a1930ee0ab804702e930e63a38688986f30dc61c89df06be27aa61cc37506d2276261bc37b06de0d8c50a4c35808a12240ba4c3381061022618c56b08ea1682617c081081130b62d285c118570aa4614c7310e661b5a613c41f08561874203834e984b107c1c183db0789304e20f83e50c8e10c2597c41f18252cb62108c0a95372cbc59683c495332a6454d83c4984709dc18cc5f50be61172189c319075a0c4a610c2c5072a11fc17444d589aa134c2044c1f87d6045a60ec70918371d043794c198e821c2260bc32506ad069e0ad815d034d305621082f118270c741a84c118bd6303e0da8274981b107c605c2f106a93026178841f06a1301e2f88620980b107c2164c038bd61812600c31d06792ffe0f8827497fb10741ec80f104b204cc0868bfb8d121d1c33f4bf98c1a0466347870f0e99044e08c83b102252fde23a84c489db13b427e845c97eb13bc27f845c97e701c418a4bf187b2095c2df4bef827a04da5f6c28317cd2fae1e183af00e2038c131811697d3105c1e3840b08512f9e07a812e80fb01f420441af82ae06ba5f2c15302d1) (q (ReplayFast.packedGroup 6 0xf6c63b48e990fe1a2e03083d90ce712846284345864205044748d5f07c610b4339894318da0e5c16b811f068919ce216862b129a0e0443f80f11b0225241ec8d9507f20fbc2ec8be70d161a3460d86d10d06365c6a68d8f00b619ca6d9c3db180936be1918515069d35fe03d82709abf36bc49e83211afe360c4a58d5f07b636ca6dac5db0b4a182a6d9c87f12920f64030894b128636c62bc8d9e9abf21fc0308d8312920f646af8d9e9b5f21fc1908d7f1b0625240a088e912960f8c2168d5f0c6a25346d6c5db1b57327468a8bf09b53306c1c74d959a0e025c6ca4c519b1e31446a64da7806601ca6d2c375127d368e336874e9aff0c840a088e9128e252c1bd837506d224f449f8941085a0c741788c15069e025c6bf887f01e218c44a685db1a0d368603c81269b3f363c6288bf08e870f341c080f1083a169c5f8872d0e5e1bec60d82eb0e860e3a6cac41d193a16a4683874b013a1bac4a082eb165d36163788cab19e9341e1448d8519390c864a2832106f224f23cfc6831b1d0c864a283211b291e762d2860c8643362468389450f3a1e7c19089431b3b102c27b887f07a61e743cf836712820c74178834f067a146c21482d90bd21c2460d8d969aa315cc6a8434d89aa0d341934d4d84ae35326cdc2f106a136661ee8c769b2f0b2c1c8838f019a15cc093833b0c09341e4a28d071b2b0dcc49f4d93859a30726c8c6d10e65341e6c489451296103c43f83d306f20d9c49e89411a0e0c74178894d069e176c28784290e0e32ac386432189820b5c1ee83210625363e079825702190c86636806f00d2047c1904d8d8b4a32b26c5c43d0e3136264a2837d128d361e01b82e29b0b1d3434781329b070f943238c049b030f9431e8c049aff14c43284d7d819a049a6bdc52306a53076205857917d230741c74d7998361c242144d7781da16826bac0fd004135ce2d28d718bb618326b7c29b1a6934761d881348e4b0fa426187250629323623f82e499130c741a74c81879a15e420983931912306c1d28d1c98ff0f9421742ff8b4e0f341c0857908262fc4396872f0df6306c17f838e8e8303f4065473b873a120c121473986061bea339c49909420c4c49e465b8cb619ca399c57917e11cc62f2861e8e57179430e4725877e174a391c16f02da1c7a190c33f01be0c84010471d85e20c3a389c05307891c3e16f8cce8e1b16a430547058ae613742fd45838b0631fa381c3ed19011c0620b870c85d3072c17446ff881632320b4c47102d1131e23084c682631074098422182b208820bac15502e906ce0ab81b285a30b0416842d385820b4a16ac2c105a9059e0a9816687270e041c9438f87020e3a306c41b0c1904b620e812c82671074099460f8836183a305c41b0c151ba638786e88cbb1cac32e443d8e7610f236fc73b0dbd1b2e39d86ca8ceb1cec33a46958e761a52376c7250dd91bae39986ea8da31ccc39843fb8e820fea334c6d10cd11bf6368871c8dcb1b4437242ef8e0a0bba337c7050cdd19e639186788cb71ce432d443d8e2610f21fdc70307f50e9e38083a68dd71bf41d346e98dfe0e9a177c6e905dd1b9e37382ee8cd31bac177400b8cd2002a330c6610015197632e800a9adb03d4097c41d025d0e5e1ee83969ad704f407c81368c23106c3084bf18b4e2fc25f6c41d17d931be1c18c6e99ff108c67f4d03883e340a625c02d189506c60ab81b0980f108c6034c178842305a170c2c505c10b9e16282e68ae30e1c2b840cb8712032a219c41f08650e761c1839c87330e0c1cc432785920c9a171c2c505c50b9616282e486a310841a8435388420d4a1a7c421069d0d56210835486af10841ab46258846189230ec4230c3918862118620826b109409a4137884a04da09cc4250271187e211861e8c47108c3114d6987c610ba69ac5e51a6933562d88cd48277109409d4cc588460a04662439b87be0e6a6b3c0f3021535961f485910ba2173c30085af096e17a21cdc38301da0e6a683c4231a0d0e6e2cb839a8d0f0f4c3438be89ac70c741a046878d0e1c422e6c63b0b22173430084f10bd1358668a85be9abf15e44a18d5d870635721a2c5ff068935762b980ed0735356e079824c89cf13c427386029ab315cc6724c77870603b463b44e789ce344a278c4f10b36181a6abc05b0e870b2c188442f883e10ba377c7430e1e1bba37bc6f70e8535562d6862f190d32062d682670ba217542c28c80990f108c2f88c868853105c2144d53883a03c40974c7598ea0aa26a8c0cd19a117a62f485e708b9302e2918c0a9a9f18a42f28cbe8e8f170439687458e8e106c3a2860c997f108c65f46bb8e561aea6a6c5a70b81351e1f08d46981710940558c0a87230e041c84431884a0f9c0a284308de710743794d4b8996344a344c6890e8e1cb42e04d3387be34ca6a4c5ad0ba1199600587050cc934e62f58d389937107464d4d478b3a332a6a2c0f1021534e614b8d3897cf10741448be69a870e0406683929a0f0d9c1b989411a0e24fa66cc2f119b11bde38786f69a8317ac087c5910c01041e08783a1020d34fe320842c98e3107c0a28c709a73108c69c4d3d9a3e1b4a69dc6830dad34ce1c18d32872f0e0c1cb4c6d870631b269cc6290a4218822e6c5af0952173269bc59b0c0934d621186270b5a187a699c58f07351afe35f87470da6) (ReplayFast.packedGroup 6 0x180c31087b504ba153415b47b7806e1c7a3dac7b50f6e35222efc5df0c5a1794301847908460a3c60382751a1a132c0af83b5189e344a3ddce29064204fc3dd88871112223c70a88688f7738a46ff8321027e1eec4bc898711de26244c285db0af236aa3ddce291bfe0c8409f8d9111da1eec47a4d919c5237fc6fb812d1b2225fc4be89810b4e387a6c8c0f1064238743dd89951322095c2d382891c1e1a1c126805b00c2084c0b9895b098209740d447bb86422fa4383870b1b221eea714cdff064204b47144e2b8a42188a714ce291c4e222a714ce291c4e260a714ce291c4e25ea714ce1d1c4f18dc1478e218a42301a70ec98d13161cce3998c7998f22fa270accaf112137fe6fb812d1c260c8409f8dff1c420c8470a8e1c9c4b192465a4dff91de23d46ff88f10b5232b43248281042a388e13082b69c4325fc4bc89810b52387e1448cac9c3b260c70dc64904c2386270ace150642192413483211c33084c70bc28b056d38564c78caf1319384e6428320997332e45f4412d864205340964e11895e17a26b2c63f1a81341625c85ce825b0df4096867386f625522fec3c3027517760308672887b335c30e412d864210f4096837d11120ebc2fe89891a0a0aac15885dc8bfb0a3c686412d887a0fa46fb832106fa22244bc8987130a04fc47780f10af20bec5f88d9f0e5a1cbc61c80b7025910f621e832104ba17f41be88891312341609f88ef01e21ebc3d985a9051217ac7078d050c0215cc6b2898517cf2fc46d5872d07f230e45f34d058bd60abc31f82731a0a2612707c6c30d821a3c706c74b11d1382e68787069c1316942df4e078212016c0d04e0382de068a6afc4b1097611723ddccab1872264c4748e008bfb09742fe87b30f5e357a2fec5fd0eae1d6c6af45fd8bfa1eec3d587a91abd1eee3168be90e161b447038bf10f761ee46afc28f1a93177c2f2862d0c0611e46868d4b0c4117f62b985df8c5a179430045dd99ca17ac26fc22d04e5126e23c84cb08b910f621e837d12f110f61908df704ba10f4447898717d21c2c3688707195630e424d84df027e23d45f888e91322381c4ca44df827e23d45f888e9132218cc4ca449b930e2fa409f88f50ae61c1c6558c3911d2265426f8d491322084424d44df856618cc4c8849b8e161b4412b85a71a9a12646fc443d864237dc17d85fd111204fc43487590eaa0c846578891087a3214446443d81ea2fa438586d10e0e30e43848417070215e460e85a7025a16ec37d809d0136119424d86e709be17742ef843c8e8717c413945fd88260c846fb825d1c060df409f88ef1abe17f43a189848bfb0c8409f88ef1abe0bec70285ad131233d42fe87489abf15cc2bc8d5f1309368e6d1810c9c0f16b4702c4c30ba9380e2098df706420df409f80f311de380c4c48633130a15e43a1cd9f00b61d0a701c5db1a0e025c04e896f182a0dd44b14e01827e23ca096c12d07f2137a6ffc13f11ed37f60e082749bf702744bb4df98e161a0c3838d1f01e6042c08680cd00b608fc0d4821f02e6092a370c211056d17f62ed84df8e7e306c209838f072617f42fd802d04f6138426f86cd0dc20b426fbcdf7110e0f4c4bc4df7879a0f1c4444df58dca1a725c0cbbd071a2e02295c4bf0b9d1496295852508b937ce23d82e4928f028409a4321928e0c840914df18dd21cd249ec0f519ea16a4375874a864324f40a583209bdf0be40548b2e8a1b143436646918d221cda6f6cccd0851044e13181129bd717c43124de99296049a6f3c2f1069d379603280fb1b11378e01e82e29bc30f0c08a4ddf88fe0b9a6eec3ed097e09ac2ea4d799af20e4a6bdc2e708f60d024a2c13b014b027c05280209283025c18e8d7a927b250449e83791289376e31785ad0ba9189e31385e51bb316b430e4dd7875a0f0408b4d718b5235c26eac1970485374e25c845c9b130fb4135811692830c844a28d8900e225026e8c23b1862090a4a0c4c106420fac18b82f106ce25026e4c1eb037e06840b680209b5314b4293858c928f038c190493f80a2068a43fc3bf06ad0c86190887f128e24fc6cec641086524fe6e4893e92870e0c2048399024200f419b8db6927f25144a1887f128e0de41b9893d1b3a24fa4a6cd250725251e6e88946929700f417249498dee17ea43fc94b064221fc4a483cd07a6250c2848944929337444a383211ba625142848d69182610bc2198943127a25241d6863508260dbc1b18579129a24fc4a085db0b4a0c741a7850f0a96182c19e8749059636a26e9c37906e60d9c49e893f12820bc418e8523069d3746190837d06f625146b4893c9b9f03b40914dcd814e04d26e4c0ed1b9132766558c9c9b970ec466e4dc98642048a6e3c6cf0cc10d0e20383429b8b03b409345d1809a01ca2cbc59704ca17426e1c29b1b8317c430f4dbf8e9603cc3754dbd8bd610226d2c5eb0c0618042048479099e141a6a1c5731a850e961d285be868b0d1418a4d5f8986173a1a2c3bf0ba90c861908d5f1b4a0d12278c6411b6634fc27b8ca709e2101c1a0833d007a0b9a6d2c6411b6634fc49e836f06c624fc4a084f7063a0d0419e803d05ce11fc3034345928e0d146d24c5187b231426ddc3f90c1936e60df82749b6f01f404a4d978cfe343e61c8cab11d3343c5f343458642251c6af8d8112920d14474893c9b2b))) (q (q (ReplayFast.packedGroup 6 0x260d9800901a90016237846708e210e421b845f0046000c0028027005600fc0d986ad0d7609f45608b4f0466088459d427d86760b940e185d716aa3a7c54341c394ea0c3456141b182a61ad435887150d5205a40b281670006009c015845f086e119c237846b0362071c0d9803f96222af458f833b072a00fa0d8ca8316a101de0038205091605ac0eb8a97039a01dc29a8e4503861ad438a81650362059a0e1c423083e10941048aa3053a0a943298a951516099c0a84077952e0ee41dd83bd0756070c0b380770d2a1acc13e82a104da2a6213ec53f0411070e211841f08ce11bc54f8aa11546171c2ff864e836311bc5508467153e11c454e8027005629c45468a8880ef059c34c869d0d9e1ca437e8aa315262a5c211841f00ee2a8411e8565036217dc2be85b70cae0a7413e41b18846107c32782610ca901de211841f0bfe193c2db85c718922a7a003c3b907760ef41d5843b000e01dc0e181d91531001e21d848b02d62a445958ae9039e2c0454d86930d461aa40038b3303ea07e457b84351555001e26481b103662aac00381f30d922bda574c43b16562a4424581c7166211ac0b38ae58d261a8c0f681e703de2aac57b8b33158b011c3644abf80a2008221dc4010502303a03bc48b02d6082c54881cf16022a6c34986a30d52316c59981af18a610ec003807702ea2aac0fb8af69537054c1dc83bb077a0eac0b4816509c62a6c0158b350676175c55f4a8395062b145ab8b4d151b0e5475346b7808e05d2245c16b151a06d435b848b15e22b943578205039d1abe24784210846132c2a485328917122c10686af15da3af45634ae18cbe05d2357c50f0842109414086ae8917122c5708ae584162b9a570c50f0842109410286af840207f403c80570159122e572848b0d5e2b9a245c1df1876122c57046af95ca13240d786a90d621abc3678aeb0846107c10281cf15d2082413e85350bee19545794ae98846107c1528ae915e6172c2a886568d93122c0ba46b782d606d45728a8d1d6e2bbc0e48eb901262b1c08f86b705622bca35bc29d15ce2bac12184791d7a2bb415b8c450bfe1b2436786a90d6e316c1048af10a6a3aa275ec2af15e53ae60b58a8d15de3ae40b58aef0846107c2128ac715e6054413386531d7713e432b4eb98392022c5738421084a068c0bb80ad01722a9a75bc4dd0416073a61dc1df03c607845708af1154e30ec62081b09d6b011c24481749d6701e4758c04d01593abe1f38c929d5b03d41448e0f049d141e23e81c50a0e190c2854eab829204a2754c4cb0a05146e28d82f7069d0b7e18e84f305be0cf2753c30d08ee00dc1734ea5829635a2751c093024d3a8625c85d29d3f00dc23b830d05c9141e268847d038a141a74ec0e507313a6e0af816104e113f627e86028dc309743704e998bca180a74bc217056d053e0a78d029d2b01940104e9387b6324a748c37306fa22ea747c30f033e0c42746c13f02493a2e2608c909d13029c05080208e370b0c24382ef0e3612926c5cd8b09493a1e0ae815b034938ce07a85a707a20a247198e859c1610a232dc0251aa604cc1fa811d0236010c37580d50586196a6a8cd1308ba14b430e4d1b8da21a0c6a84c6d87ba0e5c6368573019a346a741c15502b2092a70fc3d9021535461ec8bf11aa2042a68dc5a71c3d33de5fa860281d703f468d8137027203ac07f8cf69d0306d40e7460b8bb616fc68a860a9cff0f0409d4e7d87ba31b273dc4cf064d39e61ee83169cef032c0104e75807200f41cc4e739a26188a68dc13701fa0ec407f813902420e6403c803d0041187e30f8d1b0c4139c61e984289cdf129437e869c9adb0ec41e08314997332e46b64c7998f22fc2736c09702e607fa653c643194d39ae0f8813a9cd316a46564d79881635e2733c5a90491399609f81229cc737d41684e61851a04e207ec0fd026d31ee63d84289cbf14043014e5d8cde1c6a72dc5731a51396627c86029caf06d41384e55880e18826bac0ff1ae9394e03081069ca30f2c1ea88a89c9f085c220479f87b21e7a692c5791a49393605581389c970b34692cd25071d39262d38e289c8f17bc3124e4589f2075a71fc3d11c7d390e27c81ce97f703c45fd8d52807f00fc38f4e4187de10a271fc3cb07b2233271ec411072535266a483509c770f1c1e683c9115535260fc834e88eb11d46a44e3989ee13e404a4e378b4a38a271ac2cd07211bde37b8c729ac3176c6b0860c9c670fc41f78bf89c630a2c6074e2f836a09da716c21703ad1b16362874e9c530f2c712c5790826253270fc0f31a5133be2d48cef0e9531be14180f50e020a9a16dc2db01d631ba70ec355075a301270ac4bd04c238942e783bf0b2a0c5c3dbc7b7061d380627b833c9bff15e42df4df987d212f4187400f801e01ca6fbc42d110101fe03f80209b2301a40104d4988e6181a686c0ab06ad1eee1088df88d0b095c640412d86420534096454d8a461582096c12d06421eec6fb854d0d0a260c3dac6430bd63522342c13f0d0a221c4348c4f11211a1609f8d0d11da26044bd80f10b520a2432187b512fa095c3428d590b7d34366b2813f1a1a3804478864317d2339438585730da22fc2686c5eb1a1a190c6a4cce5051609cc1168e189a1b263c627ce0b17d11ed631f859104c214aa316c28b04e51536149862d0bca) (ReplayFast.packedGroup 6 0x335231bc13d0245087610e8637056d050e0a18cf08c4316cc2d88cd7197a1882541c38318ad0d36204808181020d3253fc243047615ac2d04a7d858a29ee076839894eb2e4414f82a1171929ce32482bc94e30a2c15a494984be0ad2403c7490e7e17ea3f4c2c505920cf2394c3db199d1c561628556886b15e421a46af88420d82354c21d05790d8616483851b790d6e26986a906c20d6c1b587e886c3201c1b087e48d530b141648e008aaf0f8474e451d8bca108c28bc2c9070a1022269c2c5058e37e2257c16b042e06aa247c7cf059a1f52245c2591c3d117e0b5823c887318bc6ec4435882625241c94401836a073c118827087fb163c6724395895e374a1a4c48f09a61172174c09d026506c61f783f9193506160a4812c830738cc4c3403f807a11ec62640098a3a145c22e40078a22027455b4003800a000c1904005853a2a14002839515be001c5428005007e002456f8395053a29c42ab8a73030a07640f08434807f1aa45694009950a001456f8395053a06440048a7114e6155a004ca85000a0e5456f829d000f084c0044005800a0ff400d8a85007e000c2108425015a29ec1a4809d0ef900160c18a85007e001422f848b053a100420f83bd084a0eac03d827702a210e408b807105d206c40fa86af0a96001c0d143fd87fa2a1414e8439150629f21fec401077705840af8276869310843d342e98a1e060c542803f000a122c21083fd083e0eac1dd855d0e2a057c03d84d103ce07b40d481a314f600c423e82e90692047c71c872914ea2a0c1cc8a7d104a209c657882e8e2b00fc2878a850916100413b871500f229ec0ff834902e6087c394843b14eb108420f8425123e0de448147298842108c20f8a4506f227c238ac40104ee088c10f8161150a00fc53e8421084a006c056850f0842108c2128a7b03fe0d240b988310f0a10ee2d48eac8777060c542803f08be122c14e800308020ffc53a8551096a12ac3028589077609dc38a816108ba007400982c514fd0eee14e8a85007e117c53a8401030615443028589095612d425f80050842108c20f842502be07040f6845d14f60d244168827106238cc3c24183853a2a1401f845f00120eac1dd841f0846195c2e983bd084a054421c8dd51b1100fe542848b053a107c1de84250756054421c8117007e063c0c182430426002439481d908752a16131826509160a742008423083e10940a88d1702462b7c01c822b0cae194c13b860500f638e20aac15518692a0e1de822301952a0638082a894ff0cf404a4435954a2b245668435158d10ee14e841f077a10941d5843902a2045c0c7824300122bf455c8b23086a2bca004c43b0011001e118800694fb122c14e841f077a10941d5843902a2045c0188e9494e70eec211841f075615542ff8a728d531aa456a4005800a2d1459582a5167d29ee5578ab1054a2aaa53cc1ed04ed29d6211841f0ca612fc32a4a738ba6195a245c48b0249001e20083bb0846107c1d58605000d122e14e848a8e531ca45a54a71880218142abc3bb0846107c1d586530caa155c2e9472996860a7c5a4471588020ffc28b84da8d5f1abc2a780088d9302744da46bb845e047c0e646b580a201340ff445f88be2d221dcc08b0041082604e8aa4816308a413940038006021c1dc820d016207be0b581cc81630ee41068003036e08240b5825d01622b9c5958ae5184102c605886b503dd02c6210842501622acc05d80ad009a29fa35ac1ed055e1ad20f7c2b5158e07b40f381ef18422a9456486b115ad1ad60588ab884130a040db83b9041a000c0b5825d0d6a082457380b1154d1ad6210842503d23ac40d042098006308434a86b30772083412e816b010e38b414e86b503d61aec0598aab156a2adc29e82088d77062c35d8aab017629ca35dc0b1015e29ea35ac1a30d5e080a358cc63158900160028b29053e2c9a354c29f15a115f60bc81a28773000c04383b9091710e4093445f96860a9459c443b8846107c2ff86548873107c212843781c605421dcc003010e04921cacad3159e0a9456841c3879e3a120d8cb4716660a945a04077808a1b22003c5d30ca5000e00380c1000500262008423083e195432b85910c09000e0018007040a122c0b581b5039e07340048b1b150a00fc55b843515f6062c5a9846702ce01dc349403f884210947594009884210943578009162a2a0401f8eb3156900fe357843515f200fc35880778d5206b2004c46702ce1a4c34a86a90d66002453c8a7d00ee06b453940778a8e082415081f914fd002621084251d66119c0b386950d6600242a38208807f132c210842303ee124c299853500120822001c1b50005002600480b91561002614e841f084a0a9405c8aa5155e04440a8400585420a8c59e40038916001c03b820502d6073c00286930d361aa43718003018200fc01784710362070c17d830d0011070e0e182d10a7e070c210841f06c60de452184fb1425070e210841f00470dcc1af836f13d1002662d8b0b14f22c5429f8209054a067c5834003800a00f419d847b05ca0bec060830d000500160b2800502cd000e23d803d06760b9401184c9189a1a4c34c86a90cf206cc001800901da070a011c0c100450c36233853d090a39bc0b3427d8a7a1214252403f98b62c42004c03d06763134172838b0012008e53c830d1629)) (q (ReplayFast.packedGroup 6 0x6f4694c14d024506f612e81bd167b084470b4807900e35ca292c3ab081106f612e85b70bee341c327842307060ca409182af0e76167c2c58b3d0be21d0c59d8275081205840de82c9064e344c2924b3d87060ca459e4d1788f211ec1ce4d11888611442814b3d8be22cec13a8b3d024d2e8612b8ba09a0f0a740958535118a053464ec64d04ba1aa2493c3cb07aa27ca462c113118a236c1b98926968f126402d84ae924f033443a85a704ae03cc4938c9d1261249e12b85a7019a38a4076892691b70dcc462811311b6341c5a388d89a0f044c46288db01ea169c06683d904ae389c66c8c9d14c9236e06684151a0e389c46d8cf50e92306c0768e3f1a4e2332683c0f50b4e033412b8e2901da387c3418c9b1c4e294266cc28915f9335612b80f51a512d1e3218b47046e386264ecd290ae62d1a626cc8114a12e466b98c8b1a4d23160898373118a2e443da8930972321d41948b9104ba31325c8ca9d00b6018448384c1095e23ba462c5a706e6044c5c88e2711b6231446c8643168e2a1c2b98e3f19361b442df82511c31231610a828b0bb62a6404b809d118a148c10081b5111119de13d802d0ced2e465c88e2701ea32743da8a649723389c5c84b31987a2cc25c8cb9104ba38625c8c0f517220a2467a874b18f60ac40914b9182460abc15882b3172132f623c85a097230ca40938b91048605ac4c44b918ae62a7402d8061140613042578b90993b0a2464d825d18f5326e3468e0c98f7095c2d386d10d822fc4124857318b7087c11f4c5785f20d5a626c5730af21cec4934c49836a07f2560cac106aa3116054802098771b046884675870238f41c786fb01860b3c025848d01a619d43734c35844609da619c1cf01292fce5f981aa983b39d455e46218c4238aa60bc4eb08b92fce49f8072972306ac0b682311afe025215dc21505752d5e12e82b496ab0a4c15c4b53851610025a8c16b1d01087612e821c969f090c0b5812c968f190c672411382262d1c1b98847109604fc5a6ce6501d23a341468a9f826e04e403c8a9e87730ee41904b4b823609ec33bc67701a52d2636882eb0b7612645f9411382262d1e1b989c6968b03345a0c15102452ce61ee8d1a95d73664283c03f06250fee1d78dc08227141c59c8113125a05241b58aeb1211044e0718149082a097c1b98a5f193e33d45278749079615e460d838f059a044c4fe432b8e7e306c20a83cb0af20e3c19583fa96732ce45a04b438b4a31ea5a0c92d10ee141c20a832907b210a4399870b12521b440768bf10ae6097439d4b3986e6235c28382570b4e03c41ec8845083a2ce452f82890bb633d457e8dab0e961d342bc86830d1e196c5494b3984ae2ce406680ed1902293a59cc28f0be209cc112828f0be209cc10f827506522ce41c18b3b024e2cfe5768b3d8be20e0c211840909b20c9c04a8e750a620ebc6f54b3984ae169c07883d9108e212c52785791b622ad45f8805b13fa1cb468f825d049605cc10881c11abe06a226ac40909aa2ce259dc4230be230cc13a4b398a620c9a39dc73b19a12cd610b82b486570cac2fd4b3384ae351239dc3dd0e7514962928dea8f7712643dd45078a0e2cca12fc28f0be209d40a480e304be2b4c15a81dd1bd52cce1b98a5c9663120c1ce45079652141a595c15b04752ca60a48ca08a0f2ca443b892d081a0ca41ec84290e161b4434185eb01e6095c2834b299652177c595837314bd141e5f88a951526387c2b9849900b60334672860502460abc15882b304ea141c0d54b2b8bd603c42d282571c1e0a24124821f0c592ca62ef88d7164f38cc4704b2399da39c2094cde302520b8a58fc3e319212bee576841f0c562bea583cc1116360a0410f82a91a7a092257bcc3919562bda39bc28301e2096454e8bf10e5a1cdc61c86db160d2c6e2f58e2e962b03c412c82870e8a35cc3a5874d0d061a3c588cc6b016a04ca585c0f104b21b0c68f86ab0d1e1b4c6358b07826602d41544b018c561794301860109de13fc2c48d5095fb03cc0858bfb0cfe0fe464e4afb852e36941da8dc08e8b169414382a90de61b4c1fc874495f30f8c178830f062e00dc6c84af7850e2bce3ce83f91aa504c661c8cab02620fe43ce4a7b87b629ea578c3d904b21702577cdfb11ed1cc6315873095db0a5c2f88c0e95d7038c0894ae9811e04a6074812895cf022c0924ae5858e0e141e24ad78aae0f846468cca95ab088c07b80ca95a70ebc6f04acf81f60162566c32501092b2618b8311158f11dc38f45c3852e321c6958dea87f70e0420883fa8b7b16f41cf85c29587148c6f34435879610d2560c0a3182d2af60df81b50129044e0388112822b038c131811495730a5409c469f8246037434f8124956f148c5964ab38246049401c8ab2956b10541668d24956717ac6088275156306fc04a4aaf8ae62a9a555c3ad085d2a9e1ed8aa581da3342551c41b19561bec1f9879c9543104471a4a9f81fe0314010460b8b4a182a54ec3d91b3d2a6e1e78d92953303d468347038c5e1c0a257c25d095d141e2688506952f0f1c60e4a9587b23532549c3d91b1d165e1ef85968cd30b0c33446e785861b9a177c2c305dd2a462ed8ca4951b0f647284169884633620a9c15302d114de20d8536828703e40a14a8b87b60e62544c14b1d5d053e1f3814e950f17ac6844a85844a) (ReplayFast.packedGroup 6 0x29c471f88cd070215e42d38255050603d42df894d1a4a1cb40168c390df604bc09980498092046c08e86610cf2034a579c5a7127f09542df46b99112055e019812b0b6e055c35c8b1b15da2d041198c031d76339235cc1570d7217ac12c80f1006604ac49f829704e6087c2d3828304921b0c3558b4509152afe32d86d6927f0a0c2d380f10cb6326c4c4465b84b21b4434186c1152a2fc42458c6b049209342b280c30cb5055e35c825901e20a0c0ab85a7127e0a5c3a18ab5843e2a0e5858248927f169c12c80f107b229941fb86770d52383c57e872d0cfe1594061824d152a31ac32dc221187e05520abc6b9050600cc09585b7150629c40da8aed0ca605445c581570cb624fc5284a8384b203c42db87ad0f5e1ecc2d3865b131217c414b85c30e8609d41d785b10b66087c0e0845d04921b0c68f86ab0e5a122c5f880cd0af220cc4bc4a7f81da20ca49fc5790e6d1bd6121847914fd1ae612b803306521bd42f586b90d771a944e646b98b4e03c41ec82890d52326c7078afd0d76030c3688683049a26fc2e085bf021a05542bb86a10d720882314c5e509cf18a42738d4e918b166c2c48cc28deb03c401983291396169c49f88c5139a176c35486f51b5523162d387d90fae16dc2f882970b861d0c13a83af077e16c42d9821f0382117412488c50d8603343558e1e94e305446e746f5843e1bd249fc03313961f643eb85b705020a244e685f10e86170c13a8225075e0efc2d981c108ba231406680ed190226fa462c5a7139610543ec87d707b220cc4df8db11a4a2ad402d82cb133a357c18a48338b3e334237ac5730af226fc0768b3104811a9657683208ccb1994352465b84b203c41ec841d0b4a0a1c2ed860d0cee1d2c3a6872d0cfe1a3c2df8c6b021615e432d46ed8b3213fc30246bb8b4a03c41ec86770e5a19fc2df810b0ae603342ee86048cef30e46558af280672ca401944df98e6046c33b41e783ce068a21ac149193d00ce0de803285630974108814d0c8a0af2019c25d00650aae2f5843505620aac26f8ce4886b048c115843484f70be40104033842200cc538827b053a0a2c608812c8d53383c14482488d2f16fc3968c39195636ec6a9403380661a5c10689868d2f00cc14e812b11b6261c29a85b71c2e2bb432745dd873a30f468b8de889a32fcc03481aa84f70974194827b0ae603b439d427b84f612460a68dce88bf02a402c444187b633446468a8a84f703b413d44358bd618b21fdc2f515050ace0ad815f039909ee14e812b11b614d41c18033065216dc09182b310a2213c46c83f707b2177454e8423051e17c43a18a0100b6102413a822504ba084461e84d9046209ea159c2b305622a1a1fbc8d917ce299213dc1ab1abe09ea159c59d0e7509ee0d581a109222fda019c1bd0065071631c828f07f6324a0dec25d029a0a2c462403380661aa42bc8835106623342b981bd0566138429a85f7053a0ca42db825d04f6071412e8ba084f703a406e8441042e117c0b582710d7606ec26880210a0611cc49f4271857a0ad4147864e838b047c0e24033837a1aa4019814d056613841388bb306521054159853509c20974138814d019a17dc14e8441042e0af415a86390502201c0928087007e072c13d8abf0796349c21a86f518360fdc376872f06660b346b48b9084f72ee45e68bd104f61a5c0a942ad8796349a138c2b301d208cc0a685b70bee049419485351a2213845eb821715620ab41384bd7829a09745384abf84ae2352340c25d118900ce0de8681023e1aa414e8033038b04b40b58e2c806706f415986a90d022f5c12e811f0a6a17dc19485b70882085c618864f055e17c43a1827502c2031c0e284d10376140c2228473034606ac0198abe9863085c12e82b702d6117c13681cc97af047c29a85f7053a0ca42db8d11047238b40964ba38be209d2340c1bd0566138429a85f706522e8c5eb86810b6e17dc29a864f04ba085c6914bd784ba17dc15e8e4f17c52e8e354825d037a0acc27085350bee0ca42db8d1117460a3c4624ba38bee16dc3278bb497232fc44594b5588f6133c28148c584220ad2354c0ed03791a062208bb28567097414e812b118a053435482b30c72085c15e42b381da0a7409588c5029a1aa45c882b30d0203345d18b550af2295c66c88ce974703b414e812b118a05343548b910566033420a8d069723193410d82bc8d5303b4340829d025623143548b910c722e8c5eb825711152e4606680ed0d520acc4458b910af2295c12b8cd89723033407686a91116095c5c84ba38af225ea5aac29d025623140a68ba28d030a7409588c5029a08dc5aa85b70bee03b411b82390ae60a7409588c5029a03341948c311a221a0466a4d0784ae233c4708d851a4d2e462d38e29119e36b452b4681882a083415982b5039e0a040f386811a0e233c5c888e09a0f03c47034cd58b4e335444546818cfe1a046558c1b1ae6349c52b4c31846e1aa614e812b118a053432686a8900f176c4034b558c722d525a7c1cb08810ace1e583d9119d06f669481bc855b0ab45da41bd84ba0acc09181bd053a2d3a59ec16b04850ace12e8b3d0b6e06f42fb83291a0e3444091829d0c9e0abc159812d0be21d0c13a8161046230c411181bb14fe075c222808f004224fe49f84ae9a7b11fc695c03d0e3d34466888cbc837b)))) (q (q (ReplayFast.packedGroup 6 0xe841cf83cb04aa15946a38a508acb351c2b289788ebb137c3ae82550ebf0a0c2d385bf11361b441038c9b14bd1d7609783eb09be169c14180710982324449f86bb8e5a30e46188a4501ea0ba226fc329006604bc26f86bb0d4a351c4df83cb0702038c09385b7139a1cdc2b98d3d0b4a0fac20e80f519362d24375473781c6049c0018d470bd60fac6728c030cae154427c803f06260c3c03683b31b6d19d61268249013a19d235dc03306de267226fc0330d4a137a2afcbeb0b85137e01989cb082a04bc081841d139a176c67a874918361cfc2af89bf079615e419582ad09be0e3a2afc0331396273414485b70ca604bc07186bb07d610543ec87d7199620cc2b9858b100e137427089c70642083c004855e8d7700cc4e58415025e0ca44ce83d50dde26fc1668579071e1bc46558cf50d751bbe07183e115ae39d409342e188f60b822b2c7370d5104be019812f05de04c42b2836f0dde179469f875f0eba139a377c32915f51b262b9889a8b7b166c2c4845c8acb159409882ef0ee6095437786c9040e16f2364c5a50d911dce177813106de34fc2f58ce711011b2607a86c90d511bbe47082071122169c07a8b068d931cdc445456582620bbc4508d3f06de224a098c13105de1594576888e82631b2417785650262237c10388e70dab09542dec0f50e8904c636482550aca0bbc09888e70ed216f2348c16b158104c6364856505de1a442de88d307960a1c2d283290a460dbc4588c0d012e04c439685c10932223c4a684f50f6d1a4617785650ee61dd419480ed17ae0b6c0938abd0dde16f61af88c88acb1b241778565138616f42bc869106ea233a348c57906521ae446a86d507c6130438e87b708f625322dec5b70b7a15941f18c050ca20bbc5768690913730ac2df469186ea222a2dec9c30d92159417786b90b7a095434886d586be348c461469191aa232c1e5809d0506169c07a85bf0d2204ca2dec5650d72270c36482ef0506095420a85bd1a0e228c3a5874f09ba1b4436d889a8b7b0f8c46a83cb1122353415486d50dae306c368838f1a5216f26a6c3e3040a13040b581b50e3a253401f81cc9a470f2c69149c3955e159416d8383083e0ca44e18d4c9aa317c459d827509b313641934d4d9a9a16dc3288db29a9b35342b286c905de1ae412a835f1196341c3a5874d0e9e1b4434786db1aa1353655785651b6616dc16d8383083e0ca46a68651138703b42f889c29a9b159436484151a9a228c26e84c11299354614385a50b7e0aa41d080b90265226e2de82a90932081444d4d4d8aca0bbc3b4877707c629f444881b50ddd34be18c84089a530b2c24c871c8acb1b241778565151a0dbc4548d2311662bb44404d238af210544518d070e92306c196838e9a23221c57688d49a0f0a1c6b94ac18432075a451c287100d1b2617786c911430dd444e46c985de228436486b91146176c56086b91146148c6068c6b812e2a62560c8971133027454c46ef85b62b0c2918407186a2b02199c5fb0dde0cca364c2ef1142105444983d518be228c2b28899059a15e46c2838e8acb0ca45eb42ef8d92159417d82ee8acb15943648c5f0be20ca414b8c6b0e86189410f85a3150709640788283150531ae2988c3698bf18d45c8c2971c412ad61ed8cd08e6f087c58d46bd87c60bc418842ef85de1cda2b2c6c9156a0bec62f82ef84b203c41ec841d0b4e0a0c32d8b9116161a34126824917da04cc023856507ea046c04e80b5044231ac62886bd0cfe122417786fa98bf1cdc3644bd182e2073a5dcc2c718bd2ad63648bf70d9209640788ab50e8a2bdc33f80c118d52ad6364825901e22ee45e88c111636169c1408ab497a3263c3208bd119c9339e3208e5897731b245dc8bf7840e2e425dcc6c901e20ca45eb8bb90b4e2fdc5d9c28717652fde1b78a0e977309640788b150e6e15e42d389fb14ae0a0c5c8806116162ff4102824d1302025c04e8173036a07fc2918a409767196c64d46c98d4a1b224e1c12715da36da353c1750cd21a9a364c37504ae2fdc1f180f107b2107467386c90702270c69f89d30b4a2eca4e1c6c908220e041f180f107b210742d389c31767326c36886831a0e1baa4e1c3e313ae15e41c083d9177216fc1758df08d9303c44e089c51a7e16944e185db19362a645d986c89a0f0bac2e0810d093234ba673cbf707b22a9c2b985a70b7e1b4464d80f107b2169c2df87350d56043402d83e313a61304648835f13792fde352837504ae2fda66ac16b06412fde1ec8bf706de267c4d286410b4a33942b98c738b7e30c63688c9a97ef0ca45eb8bf7184f0dbc4d14bf797ee15e41b78dad13492fde07883d9133627140308be79b2e04325ebc0ed024e11061ed8e7508812f462b987368f6f0bc41f187b7163d2f3623d8473061d2ee61ec85bf0e5e1cd460d86ab071e355c0864bb387b21b4434185c1021a126402d8b1e972309640788b909743081c5034b918b4e0a0c5a2c65b16631b5c154469784b20f642d282870d2d2b061788ac0929b084c44dc5230ab91da631a851f0866309c60247678a46303235cc6350859055e10784c10ab904be019812b02ae226c09788d90d7229c4466841104aa04ac53888cd1682033471f85eb0b6e169c4a6857319ce300c27c8aed0cad198627c8c02825f055c3b487670066226c20e812b082a) (q (ReplayFast.packedGroup 6 0x1c2c36885a704ae2c8a232c0a318890bf620783d10702349c54b86fb005a119424382fd094a0b4436fc6df0e310c7e2f8828f04ea0c7c5fd83831b8a2cec59f431f851e1d0c11285f10776108c5fd8383175610242cf82c9063d1b2e36586a097f7052414e8aed02592c8e54a87bb84ba1eea18fc31f16452eae1c18dc501da31841ce4ba9863a379a5d3c4210a362e3a16fc2df1a5d2e7e18e851b08420bc46d78b8f09e60b646004b8f88ba0c6467d42d786ce0de45268a0f063a0b5c73e811f067d05a618e8168971738cc5194b69876e03ec67c4b4985ee0f12592cdb900412c8e68989c2962b095c68d8c9a961711ec38f4b07822626b20d6cba5035a2e6a3aec72d0eba1cd256bcbfb1a8a0fc45914ad5873232346684ad39bda1b623a3c5a50e8d2b16276860481b7036c56a4ac181ea0a0c099475d995633343ae4ab1852e2e7a452c0331149236614b8cff075e1cc2151c29f05462e3a466c0ef1879230e04b8c148abf29d45d344e384a21702264c47b08f2333a1fbc0e31d5506ce0d9873483b335cc645893e836733344a641af809a00820c1c3cb1bfd04c60dd81cc80933284024409982d606d40d18551039d012602480f504aa02642af829d026204940c188bf0126223a0c1c3d915ee337a04cc55f050e182414e85b70ca62eac0c18b9b03b2078c0f081df17162edc5bd8b87099202645628c410365060e2db855f0c120a74329818304c62e940d6c2a51751060e024855f035e182414e82870b6e194c5d5818302d606d45c28b8b09c631940d641af8c1238cc1fb41ad835e06b42648b7b03f22eda3aece410f391aee6bd833e8abf09542af842700921aec0198a39024a024c4ca46bb85060a5c5cf812304561d0a2afc0490d762994024828304aa328446c8b0b0abd1aee024829d0b6e0ab43298255174a1aec5f48dcf14b11aee38586bb04c6239a2bac0e30ae91ba60188ab0855b0a0c12a85f1052e0f44139821f1065012615686e91a0e1d34666894d162a328402446e999421ba2110c3d10ee61c2c36887071a3e30e42d38255044115d656985c284430a0c07a883311422fb412685c1026615d408d80470912088461f81748dd30ab4374804904b21d740918dcf019a3132024c0491b9e23323aec0f104b20a0c09180cd1c3e19fc68f855e8dd31ba46e780491a211ba61e887730e161a0c12c8ca31a891aee07886ba8583373c46742ad99420ab2024c57908260f2c1c0841d0b4e095414180f515e63494714872d058200b461c8d1f0df62fb40998e8300910ab63748d070e961a0c156825901e2328c70f42ad8dd20ab43ae8509024a024c443475d8dd20ab42138dcf0eb90ab668387491836104c65182ac8ebb00cc45b46e98dd21d7421783ad1ad2142421986351186096456089fb050601845fe8097013a2cbc52048c3824a024c448475d8dd20a742db875d0ca210ca3aecdcf11861d72541c2830551230e2d38a83043e23223aecad7118635a43ae4afb824603347244ad7919e048c528c5a704aa2912461c53111851ba652886e9118209642848a251583328c6404a51800a294431a8adb0ed2324c1d785f10c3a0494204851300fa0c9a528c6e904aa29446e780f1024603346408e1f143e1a0c14186d7155b081c1544a518b4e373c45b8123148b033471449c3998637aa403c3d1050e16940788af703621c1c4038bf8929b0f443b9493f88260ab2493c2d70aad234e1d9840891930a5c3a148c395563222419c5a701ea20ca451c31f09b7070426d483384921b0c666868f10652286579872d0e6a30e4666883397da201e1f884288faf024c092477589f6024c1a04773881e10a23afc63508651d761b4837b114d0e961d083a48e6f0a1c65646e9884e00ca35dc5a70506196a33ac3d104aa31ba097c2cd0dd1026e1318b3c806704bc019805982963282019c12f006615cc670809b0d76016226fc263047d026e26f825500b200cc26f836f0135157e14b855e81370a5c04d40338066016426f812f020619d457683290dde25e233ac28304aa169c1e584111c9619d2019c03304aa137a374c3cb08220e3a373c5f1052e37ac13a81dd1b9119d607a85a7083a0f2c20885bf0e5a1cbc61c8d1f183619d4099409b81ea0a0c2d3841d07020f2c2bc855f0d86347c34786e90da61cb409982a70b82027404d827f090e1b2c373455f81ea169c39b403380b2137c09780330b6e2bb43ae8207130634e42af475d81ea0a0c2d3829705521b4c68f87378492087c3a146bb95da25e22b2c8331a250fee6a8840880b301641fd836f14050fee26f825509be0a1c2d28059025e00cc19485b70aca15cc071800507f6049c2f586011806195c27c855504c6090c0b68e391b6e01e459280b9155915962d2812f06521bbc4938c72892b01c47454059825e0fac26f85650b4e0a0c02c85731996038c1fd8a650af229421fdc2550ae60fec2ed8d070e9e1b6c54c80b905510fee07a86a9043e09040b5898680b3137c09783eb0b6e1cdc42a885301c6001456a82550d7626241e5835f14a2291416d8ccb0b160bc4093808b0042019c07d80a907f6016424a85b48e6f137c12a84df0b6e00cc2b28653025e1aec1d0874500e2098c0608b688d770a0c2d383eb0ebe16fc0388e8b0d7515960978033065216dc2b285730e6d159626f812f0eba) (ReplayFast.packedGroup 6 0x38c751451b97d21dcc41d8839147a0f3c28d45c581ca1c5475189730f720b7a13dc2150292109c329827b09b70e6c1a3c34713ae29645f480f505061c1c1b38c39149a2504099434786ce343c3838be9107a20fc51f8b9f06f227e21a0c96d063a1a4213dc2150292109c32984db0bb2101c2fa839b068e171439b80f505060d045f48707187204cc3ba80970256036c07182671066049c046809115de0d44163827a868321044218a41174e13cc1a04737881e32bc7428a99079e025c3ba869192da366c4a945c5838626f43f187e1173e0de44d241c3881e171465787d30faa2e7c0e14347842a0524213865307361a442b280e31d460a0c07a8347025626045f4870718722bbc099469189d20c8226dc2150292109c329839b09b5171665789b489b713a446a84db07da036c00180e304ce20cc1218517024e02340488b690042045c03381970ba6168c2e283670b921cdc4bb45c9879e0f1c4f345c586ce26d465789bc8387070c4cd44db8b8a171c2e484da89d3024c27d869089b70fb406d800301c616542c28833024e145c004808d01222da4010811700a601441e284970806330427484da91ab148c27148d389863242468c2971bd5232e1ca81aa87fb18fc1fe475d99da0422370c37d14a51a2633a8a6c842b1a2410a46cd87a6094c63746898256109c14e81508b3f19fc3418c390e161a22156cc1503ca2ea210ac2150256109c0a88aed025a17c4147827503821d0c11283bb0846145c07682ad1756167c46a46a5999a1a3c344ce7107e2354a10ac2150256109c0a88d650bd6329c023868906fa29a2344c12b084e05446b283ab008e19d462788d08ceb0f4c0788e8507e20fbc14485dd8b522fe210ac12b084e054410a85dd073608440968093036a07ba2eec28b084e1b822b2c5db11310856095842702a2011c10a451b973e0b7c4fb45158bea145427144e781e204ca10ac21505163a6c28d856509ce0d9c2ee451b8a46146c27145dd9492231c2ddc3d30ee5139e10a828b0aca1c1c61c8cab09ce148c47483671495139e10a828b0aca3a6c2dd84e70a37101c644851b058e0c64279833d08ee15722ddc2150516159427184e68acb192471144e786ce29244638a4b081e0f4c74244e388420c744698c8887c30f443ae42cf97a60c1c5ea406d84c6232a023c2cf05ae01b436680030bd610dc27183bb06c2139c2fb804707a20f82023c0470d12287a271c4370bee0f441f084e28773098c03884c10771138e2fb84e3008f011c5f444e39c66289221bc0ed0b3a177460142cf85ae1a9416743b987d635b408b42cf85ae01b446d8d47138a1b3459180e3024e036c2f583bb00060d8427182cf086e2c8c4e284e30776019c1dc44e397d21c2c36885a707a210dc1f584e2859f2c8c6a38003059e10de1b585ba859f0fac56483b300fa2ee2036c06d05ae109c0958436855b0ebc53e856480db0b5c366806d059e0ab41108e330d1229aa167c427160e1a941b88b2280db1b3403682ad07a2088416783e1881a10a4023c3d104aa0a0c02386748657095454142cf9c6628e2036c06d05ae1a92036c2d70d9a04ac213815107c2036c093812b084e0b5c0a886cd07a22b843848c1b0e0e347c081841d16462c9c03685d9138a2a5c49f8579059e0cac5a58c82938b38cc4e2406d9646169c1e883bb0642303c0da808f01160a0413b8cad043e1f8c4e28021153603d412480fb04a201b2593ce3313ad2c8e71989b289c700f401883110626375c24c84e28b7738cc4d243e187c216ec2f88127052e307413a45bb87a216ec570c773085210344d845bb8e161b442db84270ca633842c585730b3e1c541e885a70b7e16ec128849910660024190820f0ac1010602082e6959f14040ea43418682024c4c049c397d20df452a48e786f20df44cf483382c22caa380c0e3024d01b638089a500da307a380c9a50fc21f8c60f806700411b3616b83d1084e04ac41988e68d1309541e880f505061c0415486750442169c023842907e2151c3448bec808f169c07a87070e1630e468f86d1026609342e0827f008e122457086cc91cf0b5c46d80e31d460c8246dc2d7084e04ac0a8448b81e2122a1c7c40b071d23561dd89c2914305dc567483384aa0a0c45088330ae6087c0a880e309bd232e0388c1e85af38cc16b47bb8c8632a218fc4c1061d0bf618e835285af109c0a4829d02560c7c29a88db05ae0bf432187bb195223023ddc5df05fb0b5c2138149053a04ac18f853511b60bf471388c085fb0b5c2138149053a04ac18f853511b6107459387790eee239c2d380f505fa235416f836711950b7e1c18421063a146c16f42fd87a21dcc38586d10e12306c383857905f91ed62108d2c85fb0bf42dd42d7863e1ed459380f1084e052414e812b063e14d446d83d105ae28e41bc82570e661dcc4f287bb14490b5e59182d6890f108418e851b180213cc2748b8e85af2c9c1e882d70e161b442438bf085af2fa416b8a58964f389c18f47bb96721c2a18fc7bb06fa052418f8b268f77109c0a4829d02560df446d831f171638cc3dd46e18c9e1b823ddc5a707a20de412b8a0918da295c5f4870b0da22fc454a85730f752fee73e8397019a396a46ace3311a92cfe71988e696470f443b9870b0da22fc41e884870ee50eae2f5859d18ee0eac5d544878ae6))) (q (q (ReplayFast.packedGroup 6 0x2bc441c84990ae6300c61e85068e6f25ac3b387371042247409180cd1942230424586830dae0caa3b3c767147208141038a3309f22d4239bc7671472208448e8047145a1cdc1038a3315d717ac67347379042247457588c101e21d9c51c85eb181e0a0439b4c918b4e196a575c047029628b2411c4f90e1d20864108141145a0df41bc8367146627946058a1a9043208c4108123024a00e406e80a5026a35d4045896a8ecf1d9c5758a248ecf32443b3805914591d9e110891d19321d9c64f88c0993304f4648c76711812bae1e5857915d628b45f48c8d8e161b445794aeb8ece016446047678bee0a743b3891d136632344608c91028228b4575894c9923323446083d904b2373c51285a719463892646c13d00b2327c5168a250367169c12a81b303052bae38586830da226cc1ec8af3152a2a4c4e283790ae6126402d80cd13ca30f451287331472049c5758c028ecf28e41108a2d0ece27945eb8061072e28923b3c0490296230407885a70506196c34686d715820cac04b809d040e286c3b38a329907194452344e381e6138a639c20b03990d161f4834498df37d40a9439f873e0432090cda700e600c40904c6d81ca18da632c3cb189b15e42d28d60988b14043874c418af235e261fc6310b5a3702083cd3b020d30c62d68dc2842b395410a4bed89862fb2615c1471a05307e1128d5e983b18fc6584c11812e301e29882fc8c4f36a43134a4d827a2932303c0e101b20292239c5910c0e18042398e110b9d30060238dce953f00e414a8a9e97ff03c412c874495372a6c0914b318d062cc25fccba903f23052595c28d16550cfe049833e97db0fa418b4bd58be20a6413a4bd3827a04d25e1c04700652eae14d80ab0c4a101c73f8356974f03ec6e64b9f84ca14aa23cc8ef05021df43bd8b9f050a11e447b4b9f9b2a0a0409683210c8a346415c4b9d84aa32625c5c16102be09e25b4c9ad120200cc4e7448f891e1f2a30ac0f716d11356211861509a918b6316812296cb140460146df87da09ac70242d3804a118c183838d05a61b7c2534b55828e398230ec5e5084a050467f862b07520ebc1d8861d069a04d2595c14716552d2e1e98cac88c303a4230812496730a3409f82b88c5b18fc2f58ce5046618b215dc29105752cae0918e8d164f03a42304b23852204fc15a4b0787a23632574c14b00912afe132816b072a068a39bc5a7157e0caa398c5ad0c62321a23cc7370c5617ac30184790e62352c6034ae181ea2c6c10f86a895430a546084a9b81d2049414a8460952f0f9431e8a469507191c5234a7987ca291e0a08c9287ef05241fb8a4715d2022c6594a758382328252cc29b1ad5293607c8a4781c6099c65d4a418c76350219cc5eb024a0ce43874a3f81e6095c0854a3d84a6326251dc5fd0c49157e1f285cc88e7165423985ce8547157c53a82a31739252e68b839d19a20cec1ee894a93af11dc17346b188ee34aa2b6c6b117c9159e2b3856d048127161298d6693870f5c685497785223932094c32907160b340948b64928303a404781268d5316a435440d38186034a49ec2f30629236e1458b3491ab0a646e08c07078639aa461c53f0a762f0a3bac31d0ee9118608f8a9e8613118424483090a82129243fc2990be2108c1fd48638be22ffc6694843827e373a420c4250a2d20f62bc869690730f6412c85be8f730f9460247378bca18ac30047158b520932387c5eb0c051b8610780090ab5188e0a08d688bbb1c2c2d280f3050a196a2e2c14d1925164e0a081368b1f17c430e458d87ca18c464945599a2a2a4228dc5ad0c5e377221bc59307be1c3a1d5c3ab086d0e3e1e3838e866b0cd45aa451587922a82271c2571a3512ce1f48e1485ff03cc17f448784ae31b21cbc3cb1b610d0620d893c842b21fc31141c38b1e0e5a0e0c1c3042a108c1b085eb07760a5c0e082730a5a17ac46282251589070621183610bd60eec14b82750c4a07042d885b31a2613b469b427b852e34d210ac4e3038617ac1dd82150292011c2438d3104f60d0421087b506c20e1c29785290b1a2b12243c5eb0776109c25984210f6a0d841c384870cae180c29784ec890f0c742f583bb09ee1454243860508fe2e9a279c0f50bb9138e0e1821509e609ec2f58d3109c60d0628d8be906ce0d0228dc70706ce343c1be8a4689e7070c10a80470bd6138c259c4b30e0e2fa41bc836713da249c51e44b386ce343c52543a194f209ca13dc0e51a65070e0e184b3008e08540a4827b074216b426dc53111a112ce0e1827b06fa0d9c57689708743109c32c85f106ce0e84348897287431ed41da8c8684f7070c6aa81c3008e17c413d836715da25ca13dc51f09c5070e10a8047038609ec10a80e31d460d1e1be898e84f70d9c13d83470736343c38389c2868f0e6c65785db06820df41bc89f511862a621a0c37d147509ee13d837d14cd09ee13d8e0b17d21b8213dc0e5124e3a8c7058773079e25620e1c36704f6070c10a8149008e218442f8a4905be0d1a13dc2150386052426d41c384f6011c0e18367074213a44bb8515063a1f143e38ba7096613cc1a043a190ca218c5258487063a14545d384f308ee0d062918558838708540a4804706ce146c1cd81c309d20a1c2ed8e0b17d21dcc1d0839f079e18343a6868f0266025c1a0451b86ce1714705851a8d23) (ReplayFast.packedGroup 6 0xcc6c0888c822b0c84141811514f205a4320838f1a9e17761d78c0482d316dc2138169131e18ac216895700c20d8c5fe8c1112e104562ee863d022917762ee8d41131634fc4ac45dd81ea094c14183d7138611ce33f8c3901722b0219cc32108e60c842ee862b050603d419c8207065637dc313cc910dad177612a85a7050603d4103832b0e8a1b5c32d889088e7081c07a828308e6094c1eb82a90da6343c6c0899312b218ac21644738eb61d5c446863d0bba094423945dd8eae1d6c14182a90da63394687862711210f5e03083d704a6157e598810c88f30ac40208479029a0c840a5886900c203cc1eb8253021a1a0c36b855f11e2081c34582a911e60a041428d3511ed157e0a5886900c21df43bd86410baa157c47945d59ab22a7223cc04108f236044794479856211e42e7c14b10d111e61588041029a095c1ec81030b4e2b942138321040e0e9c47b862b0bca11e43648600874f095c07985a7050a2d12158cca105610ce62d38255040e33f4614832a8563010464a82b1111a21a465883390c8a1904315832111161d7c4484339884e325444680331106107c56d83388563163417d8c9500c20ac44798c511b3a32ca158cd9d0b1a325415888d9074d0ac62c6859705620c822cbc0f11a1e094c29543a793262244345898e871f109c019896b085a25741bd8ca9131d0d161038bfe862b0eec5924169931600cc4b241158c82262a021c0cd0915010602088f5022a223c07987c10f7a0c544c383d30cea26540b48991068a167c1cd897f17d232e4383811b023a30e40998c850642094c36689c5021a09fc0688042868b05a44c8804111ea04544478315130e19d44ca82831c2505a608a804102d10c5602081150baa05a44c842cf852a2f3a138c0f30b4e2a5439c8a928083045444780f30f861efc138898707a60b3c4c8839b12fe2fa4384870b18361a0c132859707d2130c1d385730b2a16146bc838f019a0b2c732832104a60104086805b062a24f41a283bf08ba195414d8cc31c8d165e138898706f2256a1d3c115111e130c63385cf0b5a0e9c14e80410ca90e9e190812d19e50b3e08a888f04e2261c1bc895b059e25fc2438596859f04544478271130e0de44ad82570b4e0f4c20b80f307020e2c5f486870e0e016c37d82eb022a223c12b80f30e161a0c70f80cd0da22a5424c82cf132a1774180c12d02450b3e18b8299075e0ec416742718f420c840a08115111e17544c8825707b2169c079858d13861a2c030867f0cda26346288cab0c9609c418083a684e30fcc56c8ca504e1192e20d8add04e318d44ca4115822a2fbc47a4115822a01644c38be90e0e30e46878995052e097c1908ac1013a25d42988deb0b5a09c208ac059130e04542cbc37312d109c64c8821d808e328208ac97f022a249c4ad411580b20de44c340f981f204520b4c169132a223c47a821d0cea261a10ec169132a223c47a8b3307b603c458a416982d208744a8864a843b05a4190828f0b6e23d44c3804704ba0874108827082d3223c47a829d1766165c53c81688b2f096407885971386265457b867e97670c844c3880706f205a60b489949667223c47a8a79064204b42c68c9d0d16263253cc5a501e22eca0b4c28302d1192e2c6859786f6317c4c6452b8cfe270a167c86302750a4607a8e0f0e2901062ea89870c9616b43178cc500822fa414840418e221b6c38586830c9618bc2d682530baa261c1e982a9040a03cc086805b097e09942958597035632d42ca8041059e256a3d1c4bf04ca06a2325c9950baa261c33a88f50baa261c1b389751816148c055895b05fa0dac4b440438086371a2eac5d51b0626322eacc8f0642081c32582650ba9192e325814b111e050447a8c8f064216b44ca8625850a1e8a2eac64b191e0c84103814111ea052c44783e514f2175431889950c4a1e8e68786d30f4529e6261837b12b5192e3258c131319192e1bd858c8c4b0a0461f89950c4a192c14283208c4b0a0461f89950c4a29e447a828712a118961f28c9282d3256c0788169187204cc04b809d12ea17c414b85310c4a30342d6898713220f4c2cf8b33129f011c651416992b61b4c4a7898706fa0dcc1b3898d02d225a24a7c95b0b1a2544129894e92a30534190494f8552081c35c898c8ebf081c12a87448c7303e45e9458d80b235a42c689570ebe35a44ae858d12ae220431c8321129e256412c83d9086610bc28486410762254c4ad8c4d00920a042c988ea8dbb03cc36e494f9ad2163460989568b1b35a444086390642081c4a788eb0b1a25745ff89508b1b35a44a788eb0c720c842c6895911b2012255ccd0105320f0c4318138929f35a44a7495198fe25624a7cab901560da44a847a384a60aa20aacc6302a915de2bd85771b1518e66b486388f431efc3e18b2a8c731e843d18639165623aa31ccc8f12b232744ab894f12b610cc31c895d0246033429b8dcf12a5253e2138c8f12b200cc4a7841f1a0619141d48338996723c447984a111d52b964788d3f11d516be0ae815b03450ee61dc8954895316bc25485d4803f006c00f810115c90a461cd897e81d704fc14880ea996303d4434416982d225d2653cced1389318601e8c611b6d31760168c5c8e4f1a8c3934c99883e108c32b4c3d807a0b9461e871e904300dc6f94767894e39740314507824e)) (q (ReplayFast.packedGroup 6 0x109c01982e9025609a42db821d0be2115c22680050b6a107c00f83e300160d84222814d058a0b242298c9d0fae141419e4007800a0ba409582690b6e002c22b801d088a006c00382090fbe1f6410e86690be216843ea8579015a02745bf8651063e0d8c3e54209800e0014174812b04d208240248033101e05441ad87008413001c00282e904d200cc57482e9025608742f882690b6e19a420f800b08ae113410485b5003e0f8c19f836186c61f9219fc2c505920cfa104c00505d209a43e1875b0f8e20f43d54007800a0ba41348007064208843e1400784d216dc002842705d204ac005801d0036011c056809d16f62bb4329400585d204ac134800b003a006c003800509e2145c3ec8361008e02b410445178c861eec16b87a517862b7c1b042d78bd638c2003c00705d204ac005801d003602b41048360800f147416b85eb000e0874425400788a6113429982d7000e17dc134800b0a2e144442a841f0ef1145e41285b719320d8216bc2e9008e09a2003c2e904d20b5c0038453089a177c29985590a2e053442a4559829a212a28bc5170015001e229844d0bbe14cc174812b04d2002c00e801b0c8a0d8416b8855109602b4003439d87c61712174c7650f4e0ba421282690ee21dac1b08851073a04fc67883b10b4e095c53e8835148a0ba4732839d8ee21e9c174842506c2214413487650ed60f643ec82590b4e1e1c1ce883503061cb46558a910ede21521cec42506c22144162839d108215cc2f88af30ab221523c3c76b0b4e1f6412c8851019a38a407688348eff15e4305477185d21dc40a087be8ee30ba40a08cdd05d11d961748cdb027a0ba21ccc5a701e61bea11ccccf04720e6232dc285160d14de3b287ec85d30ba400583670f15145e288882485d3107c3c9866905d21dfc1348787079608742f8879b04aa1e82174c41f04d219a40a683610f0e048c0e28797079603343cd81d90b4a14dc1408e250f1e094432d426985d209a428b800b0ee2360c1b4878e85d30ba428b877100161ef43dc864706d21f6a3dcc5170f721dc23dec771191e145a174c5170ee21cc428b877100160ba4278836906c6216c26987fe8ef30d8443342e98ee2145c00582e900b21de4129828301ea02741b18133100a30e426986d3155a2172174ca910e9a1a3c14180f505d2002a28bc7a70a2e215414b87a70a2e21542f88c0f0f65145e3d382690f16002c229801d089a006c30487bd104e14cc28b809d015a0a245be45178f4e145c14587d8904f1dc43d385171c361f623dec7a70a2e1f643b8800b0a22386c42545178f4e09a4005878b000a159442842698f4e145c1348bef0ed509a613487a70a2e10943b8836110a21ef415f8855050a16a412980f315221d2c36087b3052a092410f8e568f7b1e9c28b800b06d2212a3b7caed0f65145e0a082690ee2002c1b4876f07ca145c523476f8016336c1b48c950ede304c42d476f8c120a742ed8c130ede1ef412980f31956337c1cd83cd106d09a63b88269191e209c0058453089a11143ed8141192a1f7c10e85f10fc614cc28883210fae1f3c28184e11761209e1f28a8284d31e9c3ec813f0f4e1dc43d9826911b520965ac83608b1f16b4317858e8fa3176c54c47bd90ba32943ed47a786ce002a3c9c3610f2d1c36288870c8ee31e9c00587710f7a025c04e8b550f251ef63b8828b0f4e08742f88865029a007400d87bd015a1f0609b87bf876210ba3decb550f260a245bc47718f4e1ef43b8800b0fba08742ec85f110ca107c1b088610cd220ec1e688990f26050412986dc8f4f1e9c00547bd801601643d3c36710991e162bc88348ef720dc2bc885a8ecb15e43ff475f8f1600cc407475184a6270a394c5790fa919a61ed8a7c863f0b1416383e3063d0a4e1498e968a2f18c4323885c86b7024c3d942bf8b5a18bc663400b80161ca2155c5f1043b107c28b400b86b6002c278882e80170aac3e8821d0eca1dec41283cd07021d7c3a882bf0f4e1e14143811905220d0457e859702360474246804b0cd2034400547a78ef6209415587d1043a1d941ad83cd0ebe050436e47a1850a31323bdc2c514f60d6a3afc21d0eca0aac12987d086b70aac3e886c910620d6c417821d0eca209c1e9864a8e731c1c6558a9086b70aac3e88005800a0d8210ec21d00b2209a10ec35b105a2fbc10e878486b70d6c394c8310d93108c2f8851686b70d6c41782c50aae20941e382ab0fa2192e1428e6885571b2441782ab104e13c620f836085570aac2b98739104a1ca43b2864b18f220b2155c7290eca192c41682570d9220bc6728645104e0d8415584f115a11ce636483ab105d1ca6364882f0bbe20c4325882d0286053c3c28e33104d1b2636488270c9620b42788dcf0d92209c325882d09e2328c325882d104a1b2441386cd87a23102364c5f70c9620b41628457088a05340e28123106203346bb85a50e52209471481d90a6e094414088290cb7193415c435b86b60df4414464b8c963594417464b873620946478827190a20c43258caf0f09192e130813f11b61e9a278c2d7027e1e1223cc4f5182d0f5e1408e68822b010408a8141083e17ac1b0812502460eec54f438f81e60f5a19cc1411b96324a158c25304aa22320b4c28501e6270c551867e822b0ac40a68479056201040a58339084e045444584f11106) (ReplayFast.packedGroup 6 0xac1528b05045209da015c02b004e3354571402b9576009c571802907060edc1d4829d04ba2c140158231163a00b40228063161e0e3423680510396022408b8886811300a40138ae302b606bc0cb817f15522c4c57a85b91d6a1c9c2bf40519576009c571802b046200b4202805080c7009c5718231163a00a4584802515fe0e0c391803f06522c5c23485450cc61392022c04516090146302816b008101160128aff004e2b8c0ad8029020a29dc0d780b9155100b658e825d160a0a740148b09004e2b8c1c185f9162e072c0168103025a2b2a016c029004e2b8c58485f9162e0e0c01f8b0f071a00b459085f701ae19f433386e50d8e312c12d83290b722d3c2a88b12805709745828b03048a0112014c0510056009c571825d02fe00a40934051804a02ea022cacb01122c32015c02515fe2c240138ae3024e08d458282a519a900960138ae3004a05ec0c68af5160a08c41238b02804b009c5718b1d004a05ec0c6802995ea2c140138ae3048e08bc5814025804e2b8c012818d160900960148a77157600940138ae3070604140bd819115ea2c4c022848908c616e41698b0f0cf60bec3b34029804e063c571402780522c14013819900562aec02881630f2e0732015c029160a009c0618aa90056018c58981650d261a8c75a818715e9030e013805100522c140b183b30752030c565811102aa07340188e8f0ba105560148b050332009a061c029160a009c0618b1d00560e0c01b8ddf05f606640318b1308ce2bfc0b2869d02aa1bf457a827d08d5035601b8b0a818700ac0318b1308ce2f940138029160a030c58780d515ea06640aac0631626122401380370d3a1bf434986a300a2058c1c18aff0d6e2aa40aa82e705f6151c0694155888e11ec0d781d081ab009c01481871609034e23384890949030e028802b00c62c4c2338be50d361b8c34986a3004e00a4582816309b20bec0cc818715ea122435b8aa90186174401881cc818700a45828027030e0664031816309e22b2a031c0270052067c5824027804e29dc0608afe804f29dc013805100522c140cd818102ca2c4c57a869d0dfa0c2405e8b1703922a3a028c029160a01440c08af503362c4c0618a7700c611bc013815517c9030e028802903322c12031c0631639014657f8029160a09945848029160a097419082a1161a2c842028051163218640318b1d018617dc30281150a96195a061cb21008219442fc854b162d018e0148b05080a08b413b405180a22c4c2338029160a059c34e86fd0cd61a6433c8b2114de14f4242830d0946098c0c48573046e08b455d8b030056018c061804101a6035417f8a9c83132c24582840507062c740c480410bf22c5c13b822b024e0c14253418987aa29bc202837f070617dc30281150312222c4bd898301e62fa4343870706060e620c4c2fb070613dc1708305161d018e2fb85ff098e2c5a028cb09164200a458285cb00a22bd40cf825d14ee0c8401382a1161a018c58c80770d421a540b240638a9e186432886570bee0452028c02903122c12014c06315ea077c028802881130abc590405195fe02240288aa8811302d40c58a7680a307cc3c9402983be2bfc58482a51626119c0b386950d6600a42a18b16805300a40288aca80530e0c0178029161e00fc547405183be2bfc1c18051007e02fc547405180c62bd42b68a7700a2077c57f8b091626119c0b3869b0ce20a940ae8163070a0e0c1c48b0f09262a3c0e6812d00d6008419780750111124e08f8abb060a077c57f846702ce1a6c371806315ea05741c38385061a136458c8b1d0926126a2b6c1df04a2058c02d81aa894f00fc58741df80c62bd40ef879281772bfc54780bb14ed11ae0fb8b1880c71e4c1c1806308e211ac2338b0f162e2c4c01f8ea70f4a2a3a031c79300c607843d08b090d321b3c25340638f422c2434c86cf00c6129e3908afe80c71e840318b0f005e2aa42b68b1903c61e4a031c69d0dfa1e4c0318a8f0f4e1e941c383831d4e2c4c244866f05f6129425385410b6e16e45908b17163a17fc65e466f88060e0c33747a78f2600dc3d2ca77015e02ec55481e115fd19be35d82e280c71a7437e869b0cde0e0c01e87a716263a9c4eb8a7705f6009c02280630f491e9e1c1803f162e00f42448541094a128c17d85b91bbe2c723d2c79715751e863d0838308e211ac5878b17007e308454747a197ca00ac0148abb151e1e5e08f8aca8f27101413a41af80620e141c48079035d14961d485248f1f1d944d9478786f20df44ef4785870610223bcc3c91a411dc64ce89a1008e23e23b7c37506fa27723b2c737146d1b2661687368d530dbc4cf412f8af204ba321c29910c514ce2098532878700bc1e1461387b228fa2e2c06511410b5623882d48b6b04f45d344d988da3172024c5f70091020620180808107020c26c4099842602622acc0f318f5134600684d08a670f2c69244b38c9212ca28ec3d315ad145e07a86a885ab00bc16a44f1834604440d24063820a018a1e1c4711cc6054a1b0c03d007e0cec73c8df286b72e045e54137884a10241db813685d33a4446b8375117109a65db85391769085668083c319a508261058b50803f0a6c29880ab042a2eac3098a3a80171e14428400782d63742002c007000a0ba4005801f0d920d9c428856510a9007e02c82e904d2))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc01988ba826f17c414c8215026e020409c446d917e00cc43d43a385d60e8c23683168a7b106c2d48dbf152114b668a883885ab0f2c2bc841305a9147e05c80bf16b502f605e8b6e8943128443544ff82821f0227bc1411a3a10ba279caab06a913c64d0836f135d13b6045811f1ced0c360e386e8858f20cc6604015858e0b24186400f802a003a15cc4ff057113961ba8a2c89b3179472f44c9809e1c4a1a1c3430c0512261bd876e8693179c23a8348826b35d409a44679aea04ea21ec11f088105d61d683af092e10f2069c2fb05c90006233848901a61c5c38c86a30d2a05d40008be4898f0dcc3c343fb8be20fea252c4a510d912ce246804b02e912ae28f858e894f0a0c14489cc894b229445744a3945a00cc53144a1912a00cc44f449b806629a224ac041130613844b14493851213ca234c31908d1120e271874a856f086c32482b688df086c539417f82e605fa236c49915e108660b5821903490ffe2d382550b810aee15d815509da300c46283ff0b7911ae2d38255113506260bc818888d331a413a446381e6189a148c289052100a62ca802887ff17d44514309858e0c2208bc5f3022d02061ff808084e30f6413844619d361182094c2fb025106860d088ca88630ef430a439987b20e62202cbb9062d05a61ec816887cf083c624437f9aea0dfa1e7c2230e810c262228457061105fe5c580b1096a05fa0d4c2c7059206a2028c0510c3d07d62d7800903ea380a1ceca8507270a4c468438d99822e7a1c2c207035d0dfe14a8b8b12890d5e3da85f5063233a45a4434d9a3e338a197c3830992310a186c35100090c0e181823c861300241648d0d000902262f585ab044a02220a1c25302850c0e6a1823a83df082c0f742ff82d606d463942e1852a303a0d0c15d02b6068216ac6f707250b4e31a8c0485771624542425b8432096a157c2af19a50ae639584ef1a250abe14c85fc834f30643b940118032004403981a6852714c40028cc284fb05e466b4279928e029c010425b89ea12d42b142118bee0842123c3a90f690916142838e8473009c0e7419b8336300a114c63305250806203860083fb101c71841df80d606820d4c3570009066e11881ce816306a405881a4833306d45ea414f815608020a1c28507a60a9c0ef8a3c81f30f4c6528253033203cc3a586830182043206bc143029e202c40480d7169a244a06bc0d7144208a451280f91c66287206bc0d7028726a40a782451226202c4048a9a81af09840a780d7183a288a06bc0f9143a035c3838773079e276c259823881af035c45b8143122608a46878a2481af09840a78229144a03e450e83d303361c1c65581fd1226035c31f86491446287c2ed870d12ee28420cdc0f9143a1dcc0cd41fd8452289407c86751439077e1f78ad283373594511414f92c208a451280f9143a066c4d4813f029e244a0cdc229144a16a407c8a1d048a0a144898295154235ac5118b4b116d053e33a8149116d051654c843b012e05cc0fd40f9829e244c0a080f9029e091c48940f9829e244c405880901f22cac4d440f9828a288c51280f91442016445b819b03a103e6512814f1226095431189db07aa077c45b83e701f1077e0a286dd1445053e4b081df135205340ef89a9028f097446d4145828e244c0ef89a903fa051c48981df1352053c50f8d3f13b619140a288b700c217520a7c1471226077c4d48145116e053c4ed868b03fb323c510414f828e244c0ef89a90c8a0e720a3c1fd028a22dc12d8a2507b2169413c814f143e190469f89db00c2051c4d48c51050a05a424c838f05da08142a68a10828f053c50f8641028e0aea13cc14504ae22da0a7c25b144a051445b837b13b60f8c61589a9040e0e9a0a2c25b144a053c4d48245122610c40a282850c7a19045108a1f04aa081c6b489db07aa1284364425b8bbe26a4122861d1225091e14c85f1084a05042c9821502720edc1a6424583be28741148a25050e202c40486751c6616a445b8a2107da09142e68a23195a0f3c4ed8367092a2842122c1df143a08a45128e33144219d445b829d143e0ddc4ed826b17d6319c36f85910ca908a6576896083bf08a450f81df1b062882114c2451442077e0ef8228848b0914114c229144909161438d0f0da609145118c7d116e094c556424580b222dc11ac20703a108a611a88b7048a28841148bf7143d09161228d55143d09161be8731143908d602c8a1d046a28846aa823986fa287a11ac80b101208841be8a230c52287a0efca79116e1b541038a1f12c22bac0ef8a22845308a450e8c5f14f22892114c807008e28940248a23052e2aca108caeb022907f654b8a2083bf052c02441d18bb606be14281988337304c1038a1e833332941298c748323120c11c418f98de0b520c6c15f02c231520c5c5eb04ed062600481fc830f0b1c164834f00090606111827282ff12ac22e417b88221de20b3c3e11c11002629180050011059627c8e8082c708441478b5682ab14b42d988d0822f08942b84111885e10cc1f28650820b17c413c40d7851a0ae2061c2990e8502ee05d80b901822d7a05dcb63016e2dda044c5810ae1018e113857080a317b42f78cc31ce501162648502805b1abc002402b850a31d46b8402984ca3a82013c2430bfe1bd2012c0250f2e00a2012cb09004a2bfc0138ae3080a) (q (ReplayFast.packedGroup 6 0x45410d823513010ad614688ed045e0ad4443821b130207cc4bc85970b190ad60f9805912f10a360f9897900b207cc4bc822f02820a344be8c1312f6086c103858d13020914443428d845e07cc4bc814102461eac3d48125164e0a04066858d022a086c4c085db0f3a1d2c34180e3110e0964729422f864207cc4bc8c8f12fa05342c68c9d12f601643458886843707cc4bc821b064207160a681c4843707cc4bc8059110e07d44768c5f0e6225ec5fb897c83eb050455c41f383e623b4117813d110e0f4c10d832101e6094c0fa89810b520a1407c83ef0bb210a41a6870683eb07d42f881f311da0a6410d8321045e04f4443825301e60f4c3d587730e0e1c2c68f8683021a016c061821f044a0a3415f897d0b4e092c0bfc5b3042605fa146c1f311da030c1128bd511aa17dc10d837912a6109c3d486590b5a0fa42c9422f83e623b43d587a91535086e0f988ed0f56085e09f820d851a118409141f383e6260433a888703fb32840e081f986e6035a0f9c5f103e607e44bd402987da00a41ce41f383e625f43d587a9087218bc2898519071907e60f9897d0b5a136c1b2896c83e707cc0fc804702c507e60f98321044207d60208d3906fa25ea0f9ce33130106362a3818c83cf024c56741a991862f242a38bde834f069c5df85391781069e2a0853b1789063629f854517b905262ed81a6828f17a467b400785ae001a0a2c4c7091227f41b78a268263023c08f8ad4809f022c027400784ba001c0a688da800f18140988147000e29944988e310bb20512003c605000e09740a482b70c92086c12e81f9097e05ac2c281f50b5e068c2ad81f302f213ac0d4838c8293001c0988149042e063448a892d0f161e24106825d0516236c0da81fd1cae16cc112822304522504045811f06ba008448f80a906a614bc2348cc102e2090a0c6c5db028b08340a24149800e04c40a3885310aa083414581b51cae16cc11282230452250404582b4828b0a2c0da8e57043e0512098c6050262063400381490c9217b20a4c37d126d04c60c68007026218142ed85a902920f4c5a582810ee61c2439f863f081e097410681b5045e395a0a4c39b04ba0af423781e702920f1c43942bd8bde085e049820d051606d41148e5682631814003818d028e1e643cd83f7073624ac1e3840f04ba1dcc384821702d6306c1818223047224741b5890f098612bc268806f0042022c098423981260bfa0f3c25d07ae0ada0c6c23903ce08340a38007031a0a2c71881b51cae16cc2f98223045219d44a0808b10ce0ad60108177157d08e620781e7041a097446d828b1c6206d472b85d91ce21c2439f822f8452047c2f34229845e049a0f3c00704ba17fc46d85ed0292192417441478452001e3028239028e2bb4003892f14c62984076825d1d4628a439d84150ae6176c687873d07cd001e57680070472051c0f380ed057a0ad21f3c5fb09ba08345a942bd87a61dcc384873f081e097410b816b1c6206d42ec85c4856b21e42ff86148473181411c8aed028e097415a82bd12661e24498878b08020a0410685ed1c6206d472b864f0be637144a082230b72022c010817707cd10066b9874b01da156215ec2b501e6095c57682390b4e051c15e862114ca2fec687852b14010af615a823915da128a15acaed0472001c43a80330c06191211ccaed028e0af415a823906f22434243837312350ad612b825d008e2e94327821b056a0a04651851c857b0f445768147000e0af430d8663043603b443e85db081e09746e28ea30e761dcc1458401036a1c240e5873f0b89198e1be88768c3730040a3423987a208e2302c25d0c09128e12b828b0bda395c327821f09d218642514605841a2c8a0a3c25d028e05ac10482ff023e1bd211cc7730e161b443418238857b186c43d4239952a2d1c54941e78c0a24ea003c149193e0834071814904ba252415e816b0472001c0f3423d8486031c11e46458c9e17b612e85ec84530974114463f84ba2cd2251c4a3126518ce206840b01ad189e0a6864d1d2518864988033145517be1b985ee8c3f0f2c3bf457f8afe239230ec931145600cc530461b967e238a30cc0f5051233bc67a461586e622f2302c68911c5180e27488b88bff07043eb45fd87a603c43ae8e708beb162c54245ef86fa245a2f6c28b1d2d179e0b585c584861c140e7422f845e07320b6c0a90b89039e073816c8b2b165412145c585f217122eac281019a07622e6c3671371172e0b0844702b611642d0823c8b830e0c3da45bd91a207745ea45b98a962f44004416d82da090a2b8c0cd18b5085610a857117a903e614280f88adb095c2b64165841e0592184c45b06110d5e210835682d309540b441f5842607d2052c0ab000a02922d9c5f51bf916ae1ee84e283f319245cf41e183c207e42ae446d84ca165468241218c5e16b4132846d097e32fc2ca8ddb0c42186c090439d8b5a0e4c2c2839c834f103c0d3459380520e4a236c62f173d10660bc81a4866315cc2bc8ce111d909f61bc8373132d06de5ba8bc706622ef20bac41905da0e62090c27d02e9014e23688e2809f06dc566400f809e014c612400d801a006c090400d8242003c0068019009a04d22c7c52303fd16061ba837b132d15fe43e8033118115c60f881388adb169c6ad454f8af2035a2a1c54311b9041614b81048a87) (ReplayFast.packedGroup 6 0x264c1f2838f0552257436986d718721a0c560810d15de016c46940b580f600ec4c98025040e360c4c7407b804a01ec12c80c302fe04540a58579016905fe012814b007604541468afa818701ec12c8025022a052c03ec28518c901ee0128115029616dc03d805900fa0a1c1588c6480fb1d6c0a58115009621a409185d508c101ee01d802500eb0164448404b8282173a01dc04b004a01ec01d832100ea18d40fa807d022a052c2bc88f1016b0a0c1cb8bf104361cb405a8c3909cd01f6012811500f6052c01d832104b217c41dd821d079615e40fa807d0b4e0e5c103837b0a66226c02d88eb05960a0418985b3183e09ca03ec03b0642081c012803b00f60c84141821a80f7009401d832100ea18d431881f500b22234479898b040e03c42f8807b052e09cc10f828305521b4c68f8369049225cc2d184da80f70ac41904075804a1774643404b804a01640fa88690e6200ec190802500b20a0c08a888d0562052c2bc85a70796226c62f8207111500ee0e2802580962224594804b111201d407187010076009203ac04b17de2222025c04b00f62624147807511de04fc10a407580f626246428985053a040c03a812d00f901d603d8989190a261401989630be217044b78363090e2552025c103064201d402588ee80fb373c2ef812303e60104066868480f7012c477810300ea0c840ed8c9b0512040c03a8321073603b44c2825d0ab1012e079807b027e030c190898504a60e6c0bf81f304f635041c083cd131218ec20d82850b52260c1038369048a0aa43698d1f0df60934025848d0d4d01ee106832104a6030c4c2817f00fa09ec31d89891306081c03d420d8f6608320edc12d03070a2c340417f8736040c3d9817f064204b4106417f873607cc1e680f30082094c0bf8983057e262454885db050a16a43a581af0d061b04102810d049a016c0b987a282ff14d40c1817f0ce5060e14e865500f905fe3d787b305322e8c2d6864302760f0414c85f103020fa41ce814d096e0b7418740c382fe010406181f30706210c19081830082030c0f988430642095c2db80f31306076c4aa806113862a7433f857319562a9454883af0b8626220edc383090e0f74605887f05ae26220bfc29502fd060e103868b074e25544c48487003e21fa0bfc7b30bd61ebc0c0827504e608942d9814d01d2049c048803d0062258c1b789551abe35b409d81e903b602c2061c0f30b4e095c2db838b020632041cb8183019a016c3968d1f19560c042fb87b3053a2a444c48299018617c45d1821f044a2354125817f0cb1077e2f584250f0a03bc1938091024d01d603a81df0506222412987af0f6609ec314898513062ab4141846280eb04ac14e80750081077e14e812b1312077c020888914f2261406888890b220f3413282530a2e15c466c407591de0c8403a898502a2012203ac8ef0642222412981df00ea26220fdc2650972380a0efc32111de22243d687b1019e29e40f9839b130903461cd81f2819f176c1e6838104a60a4429e8cd902322a64025848d019e034408e86650d6d01f61908c311312094c1428265059d01d6132807480f703cc14281af048a0aa42ed89550dae01046cc8683024607cc0668cc880eb0a7409580750506054455840758b5a1ebc014403b812200ec01e855703e601d44c4807b12c501d64b1841101c62fbc4778033130a099c11d8243043e15cc2c8807480f701ec52c88ee80f7038c3d98033130a099c0aa8297048616cc16340758082343c21d85db0e7a05cc2fd81df04261252012c8ef01ea1074001832101b61ebc3d982bd043e0b4c4c485a91936145c21d825502e626141cd8de503e600841c08075011a01ec6d0896303f610c403e806d004a255462983c90d5a1bac32f84b283f709bc0fd821306ea260a169c0db0f5e1ecc2f8843100da25542f887b3052e0c540b6836312dd0af606d832104c6137c11d8481057a23244c442bd8ae6343c39686f10e7a0af44c2803315e6258c1e583d503e639f44aa42bd8ae61ebc3d9839b0b2237940f980410042176c209808d0bf6258c38f849502f60ee215ac6770cfe122a0d0cbe903e5050e13285ad073a2344293844302de068203bc3d31cd203cc12981430e2a043413f86cb00ed08be0e18040843704541ec814b0af211aa0a6c1bf06fd052e0a581f28087341c34b874b0ae61a0c0218ab4829705340a58c9e829b0ad42c68141029a0c8415a858d043604541ed886911d608bc35c82d7051908be15a821b11d610b40a681150bee16dc1178650829b0ad40a6858c856b0dec1ed82b504360adc16988f0856b086c15a828d0a110ad610d82b5057a0f6c08a82b711e2189c19082d789062a4215ec869056f050428442b5843604542fb83db0b6e14d43458869190603ae3ad875701d50a360a088f68437086c24883208437086c08a8049029616dc0958427045e224412c80330eca1f141ed8a7d0506118c2718aad0d1a263c27382df15dd08be1ed8a7d0be2055414b83bb0b6617d453f845c843703d408a8d070e9e1b6c19581151a0e1d343478287026602743a586830436012410383db084e29f4019814b1106222c3ab82df1109086e14380f116222ffa0f9c1f312f2086c4c0822f051a23b415a814b110e0adc53c897c856f07cc4bc82b71b0625ea15bc1f312f208bc15a814b110e))) (q (q (ReplayFast.packedGroup 6 0x262a036c0410052009403680eb0052010403d809500ea2234012842704c615d204ac07504be2232020c06d00f601d401280470082058c19040418be20eec0128047044201040918125007200b469c837d06ce222c4b88297156603642328c0680db01ec2f883bb005201d4012877d10d223cc12f8321012a010469c88f106ee038c06d88eb00da01c45f5826301f61b9a04ac02507a225341988c8c805301ec2d680750be20eec04a802910d1025601285ad06ce025453a8d5509b6257c1b88970812b136c442407b807601d444880e30246009401d88f70382025203ac075018617c4012842700f6040c058815108460c8414b81550e86087c07383af0b4616b42d880fd0082048c5598233005a2b1207ec25301e600941e987730e0e1c2c68f86830492271414180cd11e6250c39981f281cf01d42f8829704ea1d0c012842700f6040c0588151064237ac0ee82a30456048a058c07500f60c8401283d3003e0a6c0028bd50b663a6c46a81bf016203f43218cd30276119c1db80ff03be039c0f980cd194e2fa207ec29b1d36007c00283b5057621fa058c07517aa235414d8e9b0b6617c400f800500f60c8412980f3004a0f4c21380410ee61c2c341810d00b603f432c85c30a42344c15781e9096a084c05840fd81e600941e9807b0642094c02087730e161a0c086807505363a6c00f80050b5a16f402d814281cf049c04884d4818705840af810480eb01ec01d802500ea02561b9896a80eb00ec1908253004a03cc1bc895d00ea264c1e98095024e033408586830e162fa43b9822f03e5025601d807513260c84129802501e60de44ae83e90f8a0f4c0818427011a024404a80410ee61c2c34189c5021a033402d8123098605441e78404812b00ec01280f306f225741f481c303e61a1c02d84c304ca16442e983bf17d901d6190825301e600ec01283d3082e02540f9838117d21ccc34387070e16010402d83990da21a0c0018a95138a09c424c80cd12ba0e8c1d480750625025601d802506f2257424383730e6d01ee14e802507a6040c01d807b012a04fc09688f70bbe321402088f30ee60de438585ab11d5025604a80e70bbe030a073c07b00761f1c10b88f68187039c020409580f6009401d8095132623dc1308b390c920d1a04acc85051e0854479407b853a040c01d802500f604b402381c1012a0e6c4c940958706108c14783fb1676136c6e28095075e39d203dcca301860104073802507a61dcc3858683081e00ec6a285fd04a2058c4c9807b00b600941e987730e12306c207803b07221bfc16585730e4a01844ae40e7804a048c06686cd00f5030e0788103007600942ef80c30c5a048c4c980cd04ae387c34180ed0e160682061c5df053a00ec012812d008e0ff44c940758bd6030a01dc03b03e600941cd807501ce011c075c1c106e6259a073c03b00f7373c0f94075807607cc03d8321086a009403a803b03e60e6c47983d101d601043b9870b10d216ac03a80e7004903ae03a803b03e600946cc80e786f223aa03dc03b03e603b403a8025084e0a7403d80411a8e2d0203dc02500ea00ec0f9839b0cb623ca03ac03b03e6009403d80e706420e6c636888d07a201d2073c07b007607cc63680ea80f700941e9803b03e6210c190802500eb0eac3258040807700ec1908025009601d46508025078e102c2148707195600ec190828500f635c4020407b8bd60eec03d80e3024e00b408a803b064204f401283c7081610a438586d11d0a23ac0368263086203f4073411586f2009207ec5730b222bcc47940b588163a1203dc07b00eb01d401d8321050a00941e3840b08521c4436d870719562a440208ca50bc2178c38586d1016a1d643aa82b1111a0a9c1ff849f04fe1274286407580760c841428025078e102c21487110db61c1c65585a90c2232942f18a910eb21d5438586d101fa0ac444683ff00ea16fa07ec041004a02d6520837d111501ee012803b00960c8203bc16f0b2901d655684850aed012e1e3840b08521c2c34187071956347c14285a900ee184201dc38b053a06140c14025804a00ec0de8320807703f401d807b016a01d40258025022a25640a5897305e2176c2918c6b06a9052e025802500ea159408a403b816a01ec14e803b004a04542fb865101fa10b44ac40fd809601ec05a802500b222342cb8074816b009403a804b016a03f402c81151b06222c1b488850eae1d6c1f282870bb6107c0a5831d1bde05fc2d981c509ba0cf46b1803d011a00841c481db06ae2e3c1e0852f1911076e02c82d906f622020e2c5b3063a016444587570eb6107c1bd888105e22ea4156852f17762f345c7417f863a1d5c3ad812b08362fe46a48cb111020f0417583b30926326c2d4835707ea1bac21b83c903e5052e02c888b06ea220a07ec0251b06081c02c888a816b009408a80750bb6012c1c281150bb6360c05a8253052206bc54c859702e6081404b8957073607ec60a84c30f6d030e6308126816b0e1444c89708097009403a807b016a05044798d830282012c08a85db070a23c205ac02500ea01ec06180b5052a13fa05ac58d016a21a4103824481a303f405281388187016401240b591e6304c47840758076009403a802500761f143e380b511ee0a3454d40b580f600ec4c980d104a60f3405a803b050603c4095802500f6) (ReplayFast.packedGroup 6 0x44e049823b1ac501fe543839b0cad007e594805900fe007c32b407f951235040b6814d022633945f782ad1942011c49c825517de15cc03f8373122d0ab65348bef126a2a1c6278a52822726b408989ce829b038c12e401f829a007a085c10b003d013e027801e85571bb400f41318262007a114c229003d0a8e2e2801e853b16e400f4217842e007a14dc4d9003d086610c801e851f198400f428d85fe007a145c823003d0a26170801e8413082400f419b8336007a12dc25b003d06660cc801e82cb059400f427f9282007a13dcb3d003d077e0ef801e84f3311400f42738fae007a0eac1d5003d09c6624801e84df13a400f42619cae007a04cc099003d055e0ab801e84bf2c6c00f41b7836e007a12ecea3003d052e0a5801e849b13bc00f41cb8396007a0e4c1c9003d071e0e3801e811f023c00f41b98372007a045c08b003d05ae0b5801e849713ac00f420f841e007a124c4fb003d075e0eb801e848b13d400f417182e2007a0e6c1cd003d06ee0dd801e8477140400f4147828e007a11cc16102b6038c133823a84170a540e1416d816205b403d8a5e82db05b446b820b125a007c4e3823904a62b8211cc16d11ae082c49689c7108a212452e8a7914b60e6c0678a4e8417007c0b688d7138e082c06680ed149e0f344e2867f19562a445508a5c841708e400f8941108e049c0458295041508e600f8941108e029406e83ce83df029409a41b59542007a0b6cbef125a007c42380db047229742ed8a99012e027452181b5009e05b40f7808f004108e6496801f01c6053400f8a5b00663a8c513422f8d7e08ae1428e6683cf079c00f40e18162240204dc5730136007a06cc0e101b202920a6c0e30b22026a002c0050299051e0028146843b0014232421b800a3a22090c0050241085e00284ec842b00141a4420d800a0b1a09ac0050269082e00284668413001415c41fb800a09e20fac00519d107ce002894480a3001402841df800a11e20eec0051ae9076e00288cc83ab001437041d3800a23120e7c005171d071600282de8387001459341bf800a2be20dec0050d3d06de0028b00836300141ca41a1800a1c0a0c3c0050bd106160028cc08307001464b40ef800a03ba0bfc0050b0505be0028d1282cf001418c4163800a308a0a5c00517e9050e002845c80430014010413b9ae61b142b6412f836a007a096c005077a0edc02a8c2f004104561f685d282170014254847881fb03fc07e835f06ce289a07fc36906ea0df450940fd94860dcc50a40eb89f2007a03fc3d1050e059a03ace43003d01b62ff801e8093149421740418566007a016c1cf003d00a62f583ba803b2b9c00f401b96ca007a00acc0f003d004e0a08122801700140af807e800f0f4c078828304a6167c0864005805a001409680070cd201d2003c0eb0612001453e83dd0cd204b4058802901fa02c400282c50aae19a4003812d0052054453e83dd009203fa003c015000a29f433483dd109a0de43fd4005800a004c003800b085a00b400a85370ff5004e002806d06f6042a002c00b000e2a24009801b085a01cc222844d00da0054262800508ae00b42d082c517c22db45ed83070fe6081c00f820b1795001e0368005053a00b400a86510556002a002c02d000a02c43ef40058162001400a87290fb900160028041000e045405887ce800f0ca4003801d016204ba00ec445005a114c281800b000a0b1400982c9003a1af460487b7030e07940f88095032e30ca097c7cb06da1f6a003c00b002a00143b481870a1e04ec003864d0fba1f543f187cb1b6a322c097400782760ca422b8015088a00b42d082c508a62f6c1968be30a16001c247413b863e002e00282c90162002c096813b0f9e0dac3e58ac3005a02c409d87df002a1f743ea8579025a1f3c22b84450b42114c281865919d61f6a09dc005008204b400a802d0162115c22285a1058a114c28186590276042c4098bdb065a2f8a09dc015016200b432c844508ae168409f813b040e2f2a09dc13f002a02c40168659088a04b422985030276050c2708207178d050e00a854f103504ee0968015005a02c422b84450b420b14229883f103e01b4281865910b6081c09d813f8416007a09dc35b036e047c5cd412d80da04562298445005a04543f4400b80161fa4016806d088a002c2298115867e1412005c0290612203c00a884d005a002c42880b108ae11142d084531096140c32c8cea821700b400a877b10b104160a08124805300543af884c802b00a408280eb000a00542558854802b041400a8029016203ac26987f10fb20c242cb878a820b360c075402981d6134c058802901fb0de43e54029802a00a407e80eb09a60c2407fc3790f0100a601480eb09a60de440240fd850e1a940d8874d0c1e143c0c34015802a00140758d830ed6007c3ba83730ec503ae073844508a6007c01682390a05039e104801e8163001c00f4029888a115c22d802880f72bb400f4015803e1a4400a807b030d02560e9801e8127024c00f407b83ca07c4002852301c6114c222816b0136073c2c8850280eb21441b9881e80db0014020c523030d00ee0ea801e805316b41c9401f80ea00ec01480410052296400f402587a232344a6401f80ea00a4012801f06ce2212020c7c70f8a224431c86070c6d00a603d8029004a01040368d3906fa)) (q (ReplayFast.packedGroup 6 0x29e05381668107020c73d802c820f041c15440cf81e20a1c15486f30da61b5c1fc8cab0d060e7c30640a581ea029203fcd9500fd02f60498130800b057c00240a7889e062203bc26500ed013e051804e810f05842b5814280fb023c10b4053879a021c12986190586056406740098422360c0048a8900a60ce403e887b085a2434030893b0b4a0a140b4838f18a20bb410284990a9a248a029c05300120a2a029c07d001210b419c8a8904de109c6c180530b2e278c0198a0a814b02941fa83f30925029620d85a90dd6326a03ec009151210b403e809987ca12fc2368b9f04ca1614008810b03a9021e08c83f50a7901f60438009085a01f40528009151209bc2cb836f1179021e004842d00fa029419c826f06de246203ec5f7001210b419c8a8904de109c03e803317ae04dc06b407d80122a2419c842d04de021c03e8099151201f40e882a11ae61e7c3a540998bb62a2404c81ae80fb01f4053409985420a946328099014f2f5c4394099817a01842b98aa71209021e2ed8b9c801304bc02c84270012021c0198641001a026413f879506de0d7c48681d9124502662138009010e00cc006809902761d4c43980a705b607641af88708277176c04383d904b20a146b987470e961264341813b152605cc02d82188133021c03ec25500f9021e02c86470c820034043800904de109c04c885f00a6165c505827f03b20d7c5244099841e09fc0c88251051a039c0b5809901161544125824509a205740bc802102c6089c0a14191810e191c10785db037e029430c82911532087c0b98097013a09dc55b81ff105606420eccab7158608742038c34837f021c323820f0bb6165c1488a99057a05cc04b858e810f191c320800d001224ec1b78086832317cc14e40bd8b4a14b46b9400980b20034137800901ae190432380bd1232246c437825900f902f6137800901ae19043238427017a04de143813702af0954632413794f2014a05ec26f0012035c3208647102a28d445e8819019d0026320864704de0f6c05e82b71d4a0b6c09b8a35117a205c48c8a7f154e162c00485db1b8a2af41078a9904a639b41484137817a3a9415b86410c8e09bc21381371236014c5578696826f02f475282b707b609bc09b82d710dd04de2ed80bd1d4a0f6c13780430ec229fc553858b041e095454c8291012e05cc004812f03fd02f609780a787b609bc0c880ed0882083c0e64087814a360c00680a70bb62b0c18d8ab7014602a42918d8304de246420a879107c6130474581570e3a06fc26e82cb01aa037c0ed81270ae6021c19940a784de24641af8920814b003413780a51512360c21380a712150296006826f084e191c48580a5196e029e25280a717ae27da053c7f90fea033a052c26f0c8e003421380ed01c627dc25287f512161fe4067400d820a004c00681411826188c05287f70072037409b81ee814b02f400682b70162029c00981050072188c0ec87eb01490766528801282eb306c3978af28253076416a829f1c6d02f600683390c82004c08280390c461ff4052c0dd014a13da006c00d0672004c06e8641020a09bc27b80bd06de207205ec03904360dbc1b18a18801b0adc19c86350c8202c40538013020a03340a08c1304de04a41e4800d0af224fc37c8c1b0cda1cbc63880bd0b96094470483a513861dda05ec0cd03860a040ec836f0ec90036094862300260504071800d017a004c06e810500720504609826f09ee086c1b78816817b004c0718141182609bc05e8363142d04de0458104825305041378dcf06de035a05ec359118e018409440a78282304c13780a70c4613c2053c013019a05046098105017a17dc053838b026e076471b828104a2172c0e141378026033405e80a7127e1bc41c0862304de04dc4d989970ed201644d38175112904de3118013020a00e40538141026e0b04166808b04261f844de81dd026a03740fd42138c4609bc00981050072029c1c582e3028218d43b48059042600345b542c1934a1da44cc41378c4605041378359026e2692053c013020a188c13782b701ae1f4c4cd8359136a13dc03c80a701d102f619c862304de190405e42139332018444b4189889610fc1098188857b2264463426b88b2168412040bd984e26c2059c0bd016609ac5b040bd816e02f2074c0e901ba0082005c0dd01d2002a135c0c10a3d04561358114816702e40598b5c817b030405e414f8a46053a15dc37306ea05b215cc1a70b990ac61be83791211069e1be8369136d05fe1ef817f19a105261e88148831b06340d342ad892e050a105c20b00f6238213cc517043e097a105c27905720ab41058877016222741d588cf1a1e1cb462781510c7a237415883cb15e615cc00d4279857622b413c836f117509e613c82b885770ab4105887705760704216816c85770ae4156820b10ee22ec5e18d4111b90ae605882ad04160ae40a8842704ca0a3404985428573237c156820b10ee04641f88d0f0e7a176c09f816b051a04bc08f82a2855b0ae413988bb041621dc058860902da10341568e85078e01fc46742ad841621dc0b682ad11bd0ae613988bb041621dc6b488ad0246033468786f10a2a0b02158c54304171db4158816d0026082c0824247848e10ba158c2b10567024c14642b186e622ea157c74b0d8208aa156cdcf195e233a0a6c5911805) (ReplayFast.packedGroup 6 0x1f24294852f039e02ac59783ad05d63014328843713360e041e68340815702c44d280a11346176c0098c6b11f10286089808d8162008c1378369133d004e058800d133e1f2408280130072050406e808d132e028400e81348143086c1ae8022811b02c43e4808c81230a5408c4089825202240488be90e0e30e46558bef02ad0246023809118da29344fb40918122039412e86ee8123053c0944089811204a41d58bef029d022630480a7003e00a4023812908160f1c05080e30156099c2c8814d0112090c126847d012102ae742890a814302840904047808e0df409440478b6e04a40558047044203e2055c1830c12010c00f4047816202ac0c185b70c1204a4329890d140e011c1078263035902ae0c185b7025603e431c80ab024204a20c1c129010a010c0c1880706fa082a0c1c043056204a207cc0b10c1204a402186571212060c50385db018a27d463680f90415060e021812907a2182400f8ce5041615cc12c8e09050a0f82090c365004500461cd80a70252060c0c58011057e22cc4fd825301e61a1c02d8051897e09940b581da8023060c008890d00a212ac4874011850612fc1328011024222cc00380c103f5062e09480a703060e6c04285a9050a06640c58e688333243433a88b083172d2c1e388a8810b0a5474d829505120984203822304fe02140df418381c6099c11c81a1149a0e6c0c1890f141e27ec1418cb9081e2fa41fc87090e7e04bc107816b0545060e526839b029e2fa43838c391956055e54888e91219053e0fe8904814f010c69c8a410279010e02185b700f606d40a440a18c7216d431b80a10305010e0ab80a7008616dc03d8149052a083c097814e814f02c42db807b0ffa194c0a4825b014d055e2db812b00f605260588149027a04a40c5815702a2196c486828f0cb624341e8857315e61cd46668be91a8e24120abc65b121a049404981568317052409e8e33025105d60368157824a048c01c8abd031608cc14741498252243c1b9806d0ec904f60948a0d027a242c1b380231c161fdc5f4837313ee07144f0413d8fee039c12280a6825302c44ce807b0252241c09e81b514010516142825301e608ba09ec0b1133a01ec0948907052a2fbc4558a030276087c130413b9522094c07982ae8253280c09d88ab025227fc09e8d7d01d904a609d88ab140604a4500839b00a627ca094c129012629040a2413b851a04ec4ff813d8066024c4ee413b81c6036c14687ef1bca04de04781368253280c1cd89f3020638ec1298d7d19b103b614382b480a3010c485802300a20d9c48340518e62243c1b480091211010e021805101da24142bc8025120d03b602880430162241c5388ce10ae60092062c5790189014605880430b6e17dc0cc865300a204a45018285115609641ec8d7318ca1d2c3a789f301da1b4436d81271c120a9c2b985f912960a545ec412986ce008a062cb0707a2103c0a4829f168501466b5828118da01444f98157140501466b5828118da014458389fa80a3095409e8afa8087010c02880c500460964482812900f6243a094c0090c3e144448440c584b2008c00980cd018a39244fd800906d227d2062c013019a041401c814104b239243f580c480a3016454688a910da15e400980cd02ea24fa021c04300b20adc4364043816209641ec83db0b6e17dc011804300a21944523890f121214446ae860a80a30adc004890e8087107c2f8878501da049c5458123066e10f2011c217016204ec4f6805113de008c4f48059114e26640948903107a010c4f3412981620144304813b1332008c4f480090ca227b44f7801302820334749812913cd04ee01189e90276240c0a08c7e827702c44cc802313d20164453873113e200244f580d9840e1892028c02313d201446c089ec80a302c401189e900b2229c06c890301e2266412c87e70066276413789eb040e1d144f885eb052e18ac27e805081b302c401189e900b2229c4cc82590fce00340828013023227ac0668281155a1b5c34186128047036401189e681b302c44cc813b114e03644f683d1082e0e045f487070e161b443418af307fe2a4c1cc857b00ba0df438d413b84262fbc48140d98426240c3f3813b114e18e406c8636827702c409d839b13ce266410989031ade012c4f8413b82760e6c4f785c90ee602c44f789990e0e32ac5488216827702c44f689ef1332008c0d989e68047109c09d802313b1084e03d89f1042619d445342138426085e03d89f0842729d437786330b923a12085c253021507ee07a83d304a62a020fbc0f30ea107be2b78569048107ae04581a38376073204fc1a303d600b2042c08b013e06ec04240a7852a04bc0538288822b301418e83db0d7502460d881f502290236046809103dd019606d806483e702c432841f183e200b20eec0590415069e1da81a68093047c02441db841e06aa0ecc1f7170d075600e80ef0245045e08b81428387161c2cc8142834f0ecc1c382ac83030ae40d3816c800b0a540c0800504e906fe0ee81f28273099413d412d843a315c01040c5825a0314680412d8be20a64680812d027106464d3809d11f505860b0826a8313081c105416989ae132c016416784ca20ca0acc119020904ee076825c80cb0194010413781160082098c0e30de904660e1801282170a1415486d30db232ac6668e411949)))) (q (q (q (ReplayFast.packedGroup 6 0x9da0a6c4c3000500a6107816b034600a20a5c03702960b946c385eb0555052e0a580371b321c7c2cd8c02829703546cc8820825b082c129825700f9045e1ba8369142e22d408a891117fe0412032c1b90071012625f820f0b5e04bc073816b00ca092c2be804881fb009c31a86471495031e1f5800280d70be422f406582e209140164049830a07d408b40479736151c5d74039807200b422884550892077c023841f084203f2023c1cd011e07ac224845508a200b40ef84cf099a149401c824d02d2102419783b3071204dc09686b50a4a2b2461b403981260732014c06b00c9005600e8123024a00e4023825f0466300c73d84f30bd600a4097801504be14bc0f1819b044a052a023c125024617ac0244039807217ac01483a1018e08cc60181c90396087402380488293339460180eb010d0516049823b03ad03ee07d813680d301a4001413d85e2000a09ac3e3000504ae2168002804f04bc0b58027041e00b2058c0b1032104a60588b6880ff02c403f41218162060208ec0b10941046e05884a6823302c4354411581621e3a088c0b102a1042e05889b2820b02c44d34101816223ea076c0b1135d032e05889ac819302c44d540bd81621f3205ac0b1137502be05889b8815702c447e40a9816226da053c0b1137d028e05889d0814302c44e5409981622752048c0b1136102360588652811302c432a40878162195a041c0b111fd01f605889ce80f302c44e4407381622702031c0b113a5017e05889cc809b162c0a14027809a009c2a885491c3a10cc0978553039a047c07580a91b6630146c183b100be04dc111807c809b009c2a885491c3a028c054815b039600d60748126804f01342aa802702d60222013c0350aaa009c03c8e8700c610ac09180a901d1018e01a800d00b2152c031834f080615540e58e87004e071c122841f085e047c039844b0ace0f1402a81010192058a039c1cb0832077a031c0350aaa072c743802705ee077c1a583b3075a107c204842f023e07ba013c035163e152c2aa835506a613cc17c82f7080e3a1c1df83c1075a072c122824b0c8e077c05e811f026e009c0318237010e032a01ac0350062020c2a5808d00b201ca046c0350106152c122824b04de0c340e58b2d0f6e379c2848407023e252c046808704ed02362aa857d045a0e82041c083006b00d4026c20f0a9900d6122826f0aaa152c020808d006a01640398b2d0f6e379c026832501de049a039c0730ba20be41aa408d8aaa022609781cc810707242a640718626000a02fc44702b6058202ecbaf060a2eb2021c071000500460aa812f0021008e6f380028037079c118801a802705ac0d54011841e05ac0ef802c800700440118003002601ec50440138026040c021805d0c8e0262021c04304de109c0018c5f121e00cc4f2405d800601ec50640138086008c0018011084e0164459820b0e6209bc252401180f6004c02180230006282400881488087008c001801300ba0a64504800d00850176011800300263a6c0ac82890be22824021c04300222832011c07b0045011e0f580828047000c02380cd04ba008a023c01300060df409480591166011c14180f304a6200c40082070552041c37986d30dae017c02e811b023a118c61c86830cba04fc0978a0d1582271435683e5015e0f3462989fb171202f45b9404780060df4094890f028209cc011c37513c9001605881510249000e0018ca11b9e0234454800510da008c0948e3b0169008e023820b011217ac0018427192a129412383690045001600180890246049401c8004811b021404480a10006048c0668dcf00260234076809113ea281464a804b02510246048808d81120284009808d121102860098211014d0236103808c8123036400940898162022400180470c120442044c0031b9e0224094809100261ce45f485bb1151011e3048047002502260448012812318240098091008f002402380110279024604881290006004c6e789f9078e2e84044810b11610246009805911622e8404886251219024600181250ffa0242001c121022a000c0558013014204141cd8d811742046402989f48233004c10380028143021405041158026045400181190243004c0048011015504660c48012820b000c00980090282081c484400381620464001808502a1000e0558119020a14d4058827f1b02000c132813f02d6039c1468bf3023e024c25c82431886171c59b41198026045602c8088820b004c0828009028203e43128908820b02ac009812901120e6c00889f504160f3408540f980120772055c0850026028402c80ab001228141058a79121102ae0588085014209fc02c84270c1214d405584a506d2024c011811502261942055c013010a081c0558625121502ae1d38012814302c4009808902a10236009825f043e0512002c5eb0009004e042807b0162004c09488e70162269447c80130252023405081c10246033405580b111f2004c094839b189e266a055c0b11346004c09489a10d9a373c4cd40a18162004c13e8128811b290405888f9002604a43b88174802702c40468997002623e402c8893014202c40468d830b02267a050c2ef1341023604680a10a6232241df84da814302c405089a3134a176c046801311f202ac63582fc815702c413780a1134a268c046831d002623e402c8893083e) (ReplayFast.packedGroup 6 0x1201fc02d007e0732038c03d01e501ae2ce8108809715840d480068007012c03481770005017606f812680af07d40b781f280ab01f40654047800e0aec1be880c8027098c021801280631904095402f827e05ac03281390b0a08340d8857c803f009c003401d826a00340908009180a249401980fc803309bc0f94017811e024c094801f003a006400b401f803e04a4049800705760df440680c9005e081c0cf8193172a2e0c29d854107862e645cb8b9308f6052c754401d803e04a4000801d02b6057c03a80c302a100be049808f0252007c00b808b017600bc03f8071006204f40ea80ad007e0784068403180e2000c1b0817d03e201b2017c093011e04a400f80170116001c15d837d06d203245098207027a00bc0388b9506c215045cb402f832a2e0c1e18123172603bc5634017802e012c03480bb00ae000c03f800706fa0da415d821d1425000e0018071034a014c391401f8252024c00f802f00fe01a400382bb01760df41b4805500ae01ac509402f803e04a4049807f000e0aec1be880d0039007e0b581ab008604a4049801f000e0aec1be80c91172081c1298b8c803f16bc0d58069026e007c0e3809f00d9007e11e8093005a01d41258dcf01ba1bd406a801b003e0612000c433016e2e6c06080b9017e2d9c5bd8b710062024c0178baf008e04ec00381cb04b615845c2805d00020762017cb9b01822d9c0cb819f1d3e2e140d68bad02a611c4017869b0dc60494168807f057504961b783790191002e00581cc816f033c0928269176a15045d7819d16ce02dc0f28b7a824b0724092405d81a601720aac02d067607320a8c2650119053e2f885eb011904ee0238563000d04b603f8006825304d4217406d831a1574003401f80da007a090c63502550466051814b0005018e1bc806281f7039409340f781ee03ea089c7230b2a1c7a070c00700fa0382028c051000d043e09e8355021b148c003410988fe0292081cd39000d03ce04980d281c304f405140cf841e001a00fc01f0145032e00d813d0005001e0428006818b04f41a8401d803a06f2057c7370215029617d82e680070c5c00140a3861e000a04ac311000501fe260800280fb12f4001406f80de000a03bc4b1000501ce25d800280db12b400140678616000a031c0670005014e1ee800280970bd4001401f85e6000a00dc3e90005001e03d8006802b08cc0a74007856600542138007127228cc24d804b00b605ac00a80590416018400182650986018a003c01f000e006c209801500b2082c12983cd050a014c548813b18ca1d2410f893502d6306c1328302800f005402c820b084e012c030800300b6001c49b8a310066299c13284c302d6018e09f81aa8097007c00a80590416094c00f801500b2082c00d83cd000e012c0318937152203cc6d14063879a03c45f3404b803e005402580590416006c1e6893901e211cc086404b803e005402c820b00360f34031804b1271018e00f801500b2082c00380cf03a224da025c0f10506157a00fc063000e028c2ed80e1003e012c54c8097013a3054057404b803e018c070801b002a109c00381290146130c2ed804b00b62c7c44c80ae8097016410583cd0716130c0788c9b15321a0c04e8109015e033403b87b6803f007c08c80ca803f018c00380a30bb6038400a80590416006c1e68a99014a025c04e82eb165e02ba00dc01f003601ca00fc015000e007c00d8a5714aa016410585db035e176c05c8a98803f24a400dc39b000e00540f98db2802b05b400d804b07a61dcc3838cab00da00545488938802b01b400f801b02da012c08180150442294c01cc1111b9d007e00d816d00960f4c3b987091836005401c801b02da012c1e98015003e08841418e6914d1007e00d8015003e05b2025c01b002a05b4036804b1272196c49a404b841605b41108a75009501b600a816d01c2018c719807c8073038403e894f127d007e49c80c51269006e00a800702da299c49b8e3314d500560b68015003624e40038937073624a439c8be8803705b40038089025e11b4073806d02d604fc01c8502802b018c0b6800701460e6c0398caf01c1001e2f58007002a006c213813f02d60514094401b8c7a043a00ac16d06e6032c0898120800f005400d807b003e082c03f828304a604bc003816d0c7a29a401984630e6e0aa4049823b040a0252003c253050603c41e98a810182001a03fc07b003e006c00a807f02da18f4096827880ff007c10586750029012e15d8a2e8037339400d801f0096109c088812302a2012c213801b003e044403f8573019a175c37f8bad0e1e072c5c28373031d054602584270036007c002407f822209ca025c0150036007c105816d00961644534842d0416165c001404b8ae616dc34b8033022a024c216823b0686371413f8dde803715cc00a829b0b12166c2c8801b02da012c03f8033102101fe0e981508097215c0db401b8bca342414d801b10ae0a4c0a8401b87a218cc6468428802b01ec00d80150a1e24e449a85a501c2007c105825901e60a14308874b1876097a00dc0e1003e082c49c807f1252012c6c0816c802b24e4070801f041601fc494804b02da0a1407989350b4a09643c6846304be04bc154821f0036088c102822b002a08a43618d1f023e04dc355872d0d6a07dc283800282a3082474c414f825e)) (q (ReplayFast.packedGroup 5 0xe6c053874b0d82306c2d480f501c6099c00f8573047e087c12781730266025c04e80a9019e0434101826d03fd007e159800700d6017c02680a1019205ec01c856501510056159800700d6017c02680a11ae21d243a6868f0736029c60d80f501921c8c07182670226090c01b857302f604cc02a809d01510046159801106e60402002c55719c211fc002401186e60acc03d810b002a01340088090802b0acc03d810b1c6603b2008c7d1012e02c41bc810e80130124004400d821a000a004c011000e0444004808d00010026003811100ba1c3c003814f00ce005409140078566109c0068059007e001c08e80f9008a15fa003c2b3000e109c00f8045007a012c0198363015e00c40048090809700f401f804b0012015c04c404b856600f4022803f022a29b41b78030807b001c1af82b3008a00fc00f8007013a1f4408a401f856600fc006801f0202246400480af020601c401e891b00c236cc03c401f86be001e159800d003e109c02580ab12220dbc003404b807e007c03e80b5001201b4025407d8566007c2138033020a002402280ae8097012c5254079872e035a024c2650091004e067812d0025007600e80828023030c008401d8566007406440398036038200ec03300f1004601c80110b622342003c01d000d01c6090800680ab015400340478a6a011a014c029000d00c6018800680db03f400340498092001a035c51b000d0046008800680130024003400d801a001a033c28f000d0176075800680af0844003405382ca001a026ca41000d012e5c88006808b317c00340418a6a0cd201fcd83000d00f631a80068073148400340358a6a07ca013c5350111006629a8086802f04d404a400580e20012001c13f0005003e6d9800f00d60064069400f80ee01fc0e181f28007005c1388295002e000c0b5803f037601f4032800f009a00f4049871e801f05ac01f815f00fa00dc75380a50e3e01b40d3806701260514124800f083e301402b84c90069003e036804b0112108c30b8c468007005c03e816b00ca07ac045809f0006024c0388e9f0296014c0368045038e07fc35a80ad004e00e2001c08b006e05ac0f5807d00ca010402e8021001e3a7c0698002801f01040b581d700fa051412480051b66015c007409f81160394093807d00e2010a045c017011501360b581d7009a0732045c07d02d601940d2812f005a07340aa807100a601fc63b8044809b071c0f680b2802f05ac00b803d006e07340f480b2802f005c093816b03d605740bb80e8802f01f4038804d023e005a026c07d01261c7c0b5815d00ca30f40bc804c80fb11ec23b806c80eb30f4093400581f6) (ReplayFast.packedGroup 4 0x1c09a8119000201dc039814100b2360400480c50646050c006819f0b1209ea006c00505660dec003813502320004039814100b236040048017001a0314191813f0166047c04786b1001e01d2006c00505660dec003816b026a0464000807300ee061c0a080591b02002420f800d0046004409f8168802333ec0a1400d800a0acc1bd8007002e02040014009856600141b48375020a081c08b4007800a0acc02380ff00020dec004800d018e001a006c2b3027a046423a800d0b1201dc0a3400d8402180410a802280130014159837b01fe04f40044001800a0acc1bd8001025203fc09e807b004e002600c801b029a0462003c1b5022100160428009001a012400880070bee004c002826302d604c407340118022013400a40118566036c0718007109e18746f28051026e00a2006c07b00120acc00f800d06e6004400e8115009a28e2008c2b30736351c08a8e3314690036008801f06e60acc1108367004a155c1cd800d142d0096159801d004a045200fc01f004b036c11c80e3024e04dc07b80e300c6362200fc01f002a0acc48d836b0025007e00f801101c6026c012401f85660dcc48c40158206001c00a8148803b0acc62781f8802b014c118825e8023001c0088083003a01ac08d8015000e01ac02f804d014235c43a4874d0d1e))) (q (q (ReplayFast.packedGroup 3 0x301401a805900020024005800505660dec1ba8369116a05340658069009e0994074802e801700141598007000205041ba800b123608d4002400b81b20012004c00505660dec223815b02be11540238c59026a00ec602811f02ce00d2003c2b3000a00041bd8375000e050402c8d81022a002409e800b017a1d843c18345102d002e00282b3000e0dec09a811900ee01cc006819d032e01940a1858905660014000800b023e001c1bd8135023200340cf827a80170acc002800f06f6001c09a8119001a065c034819d0016049a007c0050002001c1bd800d00d201bc0a080591b020024062832500420374159800506f6) (ReplayFast.packedGroup 2 0xdd40018105027a001c0488001028204040858135180a00d40a680a302d61f4404b813f025e0314020802c80070014159800706f604d4602803500b200040a0841f00120da41ba82070016230450d891d027a03c40a680cb0146016c12982830abe041c1e680cd0006035c297817e80170014003837b026a)) (q (ReplayFast.packedGroup 1 0xacc1be8375000e000406484e51456081c0018a2904aa00aa001c00505660dd41be80c9040e03fc1bd814d0196010c0e888b880030acc002837b06d2) (ReplayFast.packedGroup 0 0x7b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24767 : (runProg 6 (evenMask 217) (s24767,get4 s24767 0) p24767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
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
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h40 h64 h78 h84 h87 h90 h93 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u94 := (R u93 (R u90 (R u78 Z1551 78) 90) 93)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1198 87),Z5809,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 Z2320 109),(R (R Z3207 u94 94) u110 110)⟩,⟨⟨(R u65 Z233 65),(R Z4957 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1572,Z6012,Z1572,Z1572⟩,(R u113 Z2557 113),Z3433⟩,⟨⟨(R Z559 u91 91),Z5273,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u40 Z1843 40),Z6404,(R u40 Z1843 40),(R u40 Z1843 40)⟩,Z2780,Z3724⟩,⟨⟨(R u84 Z1020 84),(R Z5498 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7237 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2973,Z4220⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4646,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5825,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u109 (R u107 Z2419 107) 109),Z3261⟩,⟨⟨Z341,Z5019,Z341,Z341⟩,⟨Z1627,Z6096,Z1627,Z1627⟩,Z2645,Z3500⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),Z5295,(R (R u78 (R Z719 u77 77) 78) u110 110),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨(R u109 Z1925 109),(R Z6446 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2822 87),Z3817⟩,⟨⟨(R u84 Z1036 84),Z5758,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u43 Z2214 43),(R Z7358 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2993,(R Z4334 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5842,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2507 113),Z3304⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z5035,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6208,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u84 Z2673 84),Z3575⟩,⟨⟨(R u78 Z807 78),(R Z5466 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R Z1993 u104 104) u110 110),Z6560,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,(R u40 Z2852 40),Z3875⟩,⟨⟨(R u93 (R u87 Z1083 87) 93),Z5775,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u107 Z2239 107),Z7679,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3077 u64 64),(R Z4363 u22 22)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4724,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1452 90),Z5866,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u49 Z2523 49),Z3323⟩,⟨⟨(R u78 Z496 78),Z5053,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1778,Z6296,Z1778,Z1778⟩,Z2748,Z3635⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5482 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u40 Z2054 40),Z6736,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R Z2891 u104 104),Z4090⟩,⟨⟨(R u87 Z1182 87),Z5793,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2272 107),(R Z7848 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3117 45),Z4586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4626,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),Z5813,(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3211⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4961 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u27 Z1591 27),Z6036,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2579 49),Z3460⟩,⟨⟨(R Z587 u16 16),Z5281,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u40 Z1856 40),(R Z6414 u94 94),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2784,Z3759⟩,⟨⟨(R u84 Z1024 84),(R Z5502 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u90 Z2979 90),Z4234⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4660,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1335 90),Z5829,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R (R Z2458 u16 16) u64 64),Z3292⟩,⟨⟨(R u87 Z345 87),Z5023,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6118,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2659,Z3517⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5299,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1943,(R Z6460 u94 94),Z1943,Z1943⟩,(R u87 Z2829 87),Z3847⟩,⟨⟨(R u84 Z1040 84),Z5762,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z2226 107),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 (R u27 Z3018 27) 43),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4695,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1383 27),Z5850,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2511 113),Z3308⟩,⟨⟨(R u65 Z446 65),Z5040,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6240 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2694 49),Z3598⟩,⟨⟨(R u78 Z815 78),(R Z5470 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u40 Z2006 40),(R (R Z6600 u64 64) u94 94),(R u40 Z2006 40),(R u40 Z2006 40)⟩,Z2867,Z3882⟩,⟨⟨Z1137,Z5780,Z1137,Z1137⟩,⟨(R u43 Z2244 43),(R Z7686 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3091,Z4554⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4922 u22 22),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1457 84),Z5870,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u49 Z2527 49),Z3327⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5212 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1782,Z6312,Z1782,Z1782⟩,Z2763,Z3649⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5486 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z6847 u64 64),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,(R u113 Z2924 113),Z4103⟩,⟨⟨(R u87 Z1186 87),Z5797,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2276 107),(R u109 Z3139 109),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4634,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5817,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R u45 Z2334 45),(R Z3236 u64 64)⟩,⟨⟨(R u78 Z291 78),(R Z4965 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1606 87),Z6056,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2605 113),Z3467⟩,⟨⟨Z608,Z5285,Z608,Z608⟩,⟨(R Z1885 u104 104),Z6424,(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2795,Z3764⟩,⟨⟨(R u84 Z1028 84),(R Z5506 u22 22),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z2177,(R Z7335 u16 16),Z2177,Z2177⟩,(R u90 Z2985 90),Z4242⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1342 90),Z5833,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R Z2484 u110 110),Z3296⟩,⟨⟨(R u8 Z356 8),Z5027,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1670,(R Z6136 u94 94),Z1670,Z1670⟩,(R u84 Z2664 84),Z3545⟩,⟨⟨(R Z748 u16 16),Z5305,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1962,Z6480,Z1962,Z1962⟩,(R u87 Z2833 87),Z3860⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5766,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z2230 107),(R Z7392 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107),(R Z4351 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,Z5856,Z1413,Z1413⟩,(R u113 Z2515 113),Z3312⟩,⟨⟨Z474,Z5044,Z474,Z474⟩,⟨Z1754,(R Z6256 u16 16),Z1754,Z1754⟩,(R u113 Z2714 113),Z3613⟩,⟨⟨(R Z828 u72 72),(R Z5474 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z2044 u104 104),Z6676,(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2877,Z3946⟩,⟨⟨Z1144,Z5784,Z1144,Z1144⟩,⟨(R u43 Z2248 43),Z7752,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3101,Z4564⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4930,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u93 (R Z1513 u77 77) 93) u94 94),Z5956,(R (R u93 (R Z1513 u77 77) 93) u94 94),(R (R u93 (R Z1513 u77 77) 93) u94 94)⟩,(R u49 Z2532 49),Z3378⟩,⟨⟨(R u43 Z519 43),(R Z5218 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),Z6340,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2771,Z3707⟩,⟨⟨(R u90 Z927 90),(R Z5490 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u40 Z2063 40),(R (R Z6931 u16 16) u64 64),(R u40 Z2063 40),(R u40 Z2063 40)⟩,Z2942,Z4112⟩,⟨⟨(R u87 Z1190 87),Z5801,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2301 45),(R u109 (R u93 Z3147 93) 109),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1240 84),Z5821,(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R u45 (R u43 Z2393 43) 45),Z3246⟩,⟨⟨(R u8 Z302 8),Z5015,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1614 93),Z6070,(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2628,Z3493⟩,⟨⟨Z617,Z5289,Z617,Z617⟩,⟨(R Z1889 u104 104),Z6438,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2818,Z3794⟩,⟨⟨(R u84 Z1032 84),Z5754,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z2203 u110 110),(R Z7340 u16 16),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z2989,Z4250⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1353 90),Z5837,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2492 49),Z3300⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z5031,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1674 u94 94),(R Z6168 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u84 Z2669 84),Z3555⟩,⟨⟨(R Z774 u77 77),Z5309,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1979,(R Z6492 u64 64),Z1979,Z1979⟩,(R u40 Z2843 40),Z3866⟩,⟨⟨(R u87 Z1072 87),Z5770,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z2235 107),Z7451,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3067,(R Z4358 u22 22)⟩⟩,⟨⟨⟨Z139,Z4712,Z139,Z139⟩,⟨Z1432,Z5862,Z1432,Z1432⟩,(R u113 Z2519 113),Z3316⟩,⟨⟨(R u78 Z486 78),Z5049,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1769,(R (R Z6289 u16 16) u64 64),Z1769,Z1769⟩,(R u113 Z2726 113),Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5478 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u40 Z2050 40),(R Z6708 u64 64),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z2887 u104 104),(R Z4063 u22 22)⟩,⟨⟨(R u87 Z1176 87),Z5789,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2252 43),(R Z7814 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3105,Z4572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4934,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5980,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,(R u113 Z2553 113),Z3417⟩,⟨⟨(R u107 Z545 107),Z5268,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1828 107),Z6384,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2775,Z3715⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5494 u22 22),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z7060 u16 16),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,Z2958,Z4120⟩,⟨⟨(R u87 Z1194 87),Z5805,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2311 45),Z3176,Z4611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1199 87),Z5810,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 Z2322 109),(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u65 Z239 65),(R Z4958 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1578 27),Z6016,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2558 113),Z3434⟩,⟨⟨Z565,Z5278,Z565,Z565⟩,⟨Z1847,Z6406,Z1847,Z1847⟩,Z2781,Z3735⟩,⟨⟨(R u84 Z1021 84),(R Z5499 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7295 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2975,Z4222⟩⟩,⟨⟨⟨Z35,Z4648,Z35,Z35⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5826,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u109 (R u107 Z2420 107) 109),Z3262⟩,⟨⟨(R u87 Z342 87),Z5020,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1630,(R Z6100 u64 64),Z1630,Z1630⟩,(R Z2650 u20 20),Z3501⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),Z5296,(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨(R u109 Z1930 109),(R Z6448 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2823 87),Z3823⟩,⟨⟨(R u84 Z1037 84),Z5759,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u43 Z2222 43),(R Z7360 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2999,(R Z4336 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4692,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5843,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u113 Z2508 113),Z3305⟩,⟨⟨(R u1 Z414 1),Z5036,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6216,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u84 Z2674 84),Z3578⟩,⟨⟨Z809,(R Z5467 u22 22),Z809,Z809⟩,⟨(R Z1994 u110 110),(R Z6568 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2853,Z3878⟩,⟨⟨Z1124,Z5777,Z1124,Z1124⟩,⟨(R u107 Z2240 107),(R Z7681 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3078 u64 64),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4726,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5867,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,(R u49 Z2524 49),Z3324⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5054,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1779,Z6298,Z1779,Z1779⟩,(R Z2756 u22 22),Z3639⟩,⟨⟨Z883,(R Z5483 u22 22),Z883,Z883⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z6767 u16 16),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,(R Z2892 u104 104),Z4092⟩,⟨⟨(R u87 Z1183 87),Z5794,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2273 107),(R Z7851 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3119 45),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4628,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5814,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u45 Z2330 45),(R Z3232 u64 64)⟩,⟨⟨(R u78 Z281 78),(R Z4962 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6040 u16 16),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u49 Z2588 49),Z3462⟩,⟨⟨(R Z588 u16 16),Z5282,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1878,(R Z6416 u94 94),Z1878,Z1878⟩,Z2785,Z3760⟩,⟨⟨(R u84 Z1025 84),(R Z5503 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2155,(R (R Z7331 u16 16) u64 64),Z2155,Z2155⟩,(R u90 Z2982 90),Z4236⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4662,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1336 90),Z5830,(R u90 Z1336 90),(R u90 Z1336 90)⟩,Z2480,Z3293⟩,⟨⟨(R u87 Z346 87),Z5024,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1657,Z6124,Z1657,Z1657⟩,(R u84 Z2661 84),Z3519⟩,⟨⟨Z724,Z5302,Z724,Z724⟩,⟨Z1949,Z6464,Z1949,Z1949⟩,Z2830,Z3854⟩,⟨⟨(R u84 Z1041 84),Z5763,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z2227 107),(R (R Z7376 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3028 107),(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4696,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z1384 27),Z5851,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u113 Z2512 113),Z3309⟩,⟨⟨(R Z455 u77 77),Z5041,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1731,(R Z6242 u16 16),Z1731,Z1731⟩,(R u113 Z2708 113),Z3599⟩,⟨⟨(R u78 Z816 78),(R Z5471 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z2035,(R Z6628 u64 64),Z2035,Z2035⟩,Z2868,Z3883⟩,⟨⟨Z1140,Z5781,Z1140,Z1140⟩,⟨(R u43 Z2245 43),(R Z7687 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3096,Z4556⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4927,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1459 84),Z5871,(R u84 Z1459 84),(R u84 Z1459 84)⟩,(R u49 Z2529 49),Z3328⟩,⟨⟨(R u78 Z503 78),(R Z5213 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1784,(R Z6316 u94 94),Z1784,Z1784⟩,Z2764,Z3651⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5487 u22 22),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u40 Z2060 40),(R Z6868 u64 64),(R u40 Z2060 40),(R u40 Z2060 40)⟩,(R u113 Z2928 113),Z4104⟩,⟨⟨(R u87 Z1187 87),Z5798,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2277 107),(R u109 (R u93 Z3141 93) 109),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4636,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5818,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u45 Z2335 45),Z3238⟩,⟨⟨(R u78 Z293 78),Z5012,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1607 87),Z6060,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2614 113),Z3488⟩,⟨⟨Z612,Z5286,Z612,Z612⟩,⟨(R Z1886 u104 104),Z6430,(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2815,Z3767⟩,⟨⟨(R u84 Z1029 84),(R Z5507 u22 22),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2178,(R Z7336 u16 16),Z2178,Z2178⟩,Z2986,Z4244⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1343 90),Z5834,(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R (R Z2485 u104 104) u110 110),Z3297⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z5028,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1671,Z6140,Z1671,Z1671⟩,Z2665,Z3546⟩,⟨⟨(R Z749 u16 16),Z5306,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1968,Z6484,Z1968,Z1968⟩,Z2834,Z3861⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5767,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u107 Z2232 107),(R Z7393 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3042 107),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1419 27),Z5857,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u113 Z2516 113),Z3313⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5045,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1755,(R (R Z6260 u16 16) u94 94),Z1755,Z1755⟩,(R u113 Z2718 113),Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5475 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2046 u104 104),Z6680,(R Z2046 u104 104),(R Z2046 u104 104)⟩,Z2879,Z4054⟩,⟨⟨(R Z1145 u94 94),Z5785,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2249 43),(R Z7753 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3102,Z4566⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4931,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u93 (R Z1515 u77 77) 93) u94 94),Z5960,(R (R u93 (R Z1515 u77 77) 93) u94 94),(R (R u93 (R Z1515 u77 77) 93) u94 94)⟩,(R u113 Z2549 113),Z3412⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z5219 u22 22),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u107 Z1818 107),(R Z6348 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2772,Z3708⟩,⟨⟨Z936,(R Z5491 u22 22),Z936,Z936⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6959,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,Z2946,Z4114⟩,⟨⟨(R u87 Z1191 87),Z5802,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2307 45),(R u109 (R u93 Z3150 93) 109),Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4640,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1242,Z5822,Z1242,Z1242⟩,(R u45 (R u43 Z2394 43) 45),Z3252⟩,⟨⟨(R u8 Z305 8),Z5016,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u87 Z1618 87),Z6072,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2633,Z3495⟩,⟨⟨(R u45 Z631 45),Z5290,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1890,Z6440,Z1890,Z1890⟩,Z2819,Z3799⟩,⟨⟨(R u84 Z1033 84),Z5755,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z2204 u110 110),(R (R Z7342 u16 16) u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u90 Z2990 90),Z4252⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4684,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5839,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u49 Z2495 49),Z3301⟩,⟨⟨(R u8 Z365 8),Z5032,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1675 u94 94),Z6182,(R Z1675 u94 94),(R Z1675 u94 94)⟩,(R u84 Z2670 84),Z3557⟩,⟨⟨(R Z776 u77 77),Z5310,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1988,Z6508,Z1988,Z1988⟩,(R u40 Z2846 40),Z3868⟩,⟨⟨(R u93 Z1076 93),Z5771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z2236 107),Z7663,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3073 u64 64),(R Z4360 u22 22)⟩⟩,⟨⟨⟨Z141,Z4716,Z141,Z141⟩,⟨(R (R Z1439 u20 20) u26 26),Z5863,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,(R u113 Z2520 113),Z3317⟩,⟨⟨(R u90 Z488 90),Z5050,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1772,(R (R Z6290 u16 16) u64 64),Z1772,Z1772⟩,Z2731,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5479 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u40 Z2051 40),Z6713,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2888,(R Z4064 u22 22)⟩,⟨⟨(R u87 Z1177 87),Z5790,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u107 Z2269 107),(R Z7832 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3108 45),Z4576⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4935,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5984,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2554 113),Z3418⟩,⟨⟨(R u107 Z547 107),Z5269,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1837,Z6392,Z1837,Z1837⟩,Z2776,Z3716⟩,⟨⟨(R u84 Z1016 84),(R Z5495 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R (R Z7067 u16 16) u64 64),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,Z2960,(R Z4194 u22 22)⟩,⟨⟨(R u87 Z1195 87),Z5806,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 Z2312 45),(R Z3179 u64 64),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,Z5811,Z1201,Z1201⟩,(R u109 Z2323 109),(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R Z244 u77 77),(R Z4959 u22 22),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u27 Z1579 27),Z6020,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u49 Z2576 49),Z3437⟩,⟨⟨Z579,Z5279,Z579,Z579⟩,⟨(R u40 Z1849 40),Z6410,(R u40 Z1849 40),(R u40 Z1849 40)⟩,Z2782,Z3756⟩,⟨⟨(R u84 Z1022 84),(R Z5500 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u90 Z2976 90),Z4228⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5827,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3263⟩,⟨⟨(R u87 Z343 87),Z5021,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1636,(R Z6108 u16 16),Z1636,Z1636⟩,(R Z2651 u20 20),Z3505⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),Z5297,(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨(R u109 Z1931 109),Z6454,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2827,Z3830⟩,⟨⟨(R u84 Z1038 84),Z5760,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u43 Z2224 43),(R (R Z7361 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3005 43),(R Z4340 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4693,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1361 27),Z5846,(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u113 Z2509 113),Z3306⟩,⟨⟨(R u65 Z434 65),Z5037,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6220,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2675,Z3579⟩,⟨⟨Z810,(R Z5468 u22 22),Z810,Z810⟩,⟨(R (R Z1995 u104 104) u110 110),(R Z6572 u94 94),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,(R u40 Z2856 40),Z3880⟩,⟨⟨Z1128,Z5778,Z1128,Z1128⟩,⟨(R u107 Z2241 107),Z7682,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3079,(R Z4366 u22 22)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4728,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5868,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,(R u49 Z2525 49),Z3325⟩,⟨⟨(R u78 Z498 78),Z5055,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1780,Z6300,Z1780,Z1780⟩,(R Z2760 u22 22),Z3641⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z5484 u22 22),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u40 Z2057 40),(R Z6772 u16 16),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R u49 Z2902 49),Z4096⟩,⟨⟨(R u87 Z1184 87),Z5795,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2274 107),(R u109 Z3134 109),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4630,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1229 87),Z5815,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u45 Z2331 45),(R Z3234 u64 64)⟩,⟨⟨(R u78 Z282 78),(R Z4963 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1601 93),Z6044,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2591 49),Z3463⟩,⟨⟨(R Z590 u16 16),Z5283,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1879,Z6418,Z1879,Z1879⟩,Z2786,Z3762⟩,⟨⟨(R u84 Z1026 84),(R Z5504 u22 22),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z2175,(R Z7333 u16 16),Z2175,Z2175⟩,Z2983,Z4238⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4664,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1337 90),Z5831,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R (R Z2482 u104 104) u110 110),Z3294⟩,⟨⟨(R Z348 u72 72),Z5025,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1660,Z6130,Z1660,Z1660⟩,Z2662,Z3521⟩,⟨⟨(R Z746 u16 16),Z5303,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u40 Z1955 40),Z6466,(R u40 Z1955 40),(R u40 Z1955 40)⟩,(R u87 Z2831 87),Z3858⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5764,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u107 Z2228 107),(R (R Z7382 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3031 107),(R Z4349 u22 22)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4700,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1385 27),Z5852,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u113 Z2513 113),Z3310⟩,⟨⟨Z459,Z5042,Z459,Z459⟩,⟨Z1742,(R Z6244 u16 16),Z1742,Z1742⟩,(R u113 Z2712 113),Z3601⟩,⟨⟨(R u78 Z819 78),(R Z5472 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z2038,Z6640,Z2038,Z2038⟩,Z2870,Z3885⟩,⟨⟨(R Z1142 u94 94),Z5782,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u43 Z2246 43),(R Z7739 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3099,Z4558⟩⟩,⟨⟨⟨Z182,Z4928,Z182,Z182⟩,⟨(R u93 Z1503 93),Z5872,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2530 49),Z3339⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5216 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u43 Z1789 43),Z6320,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2768,Z3675⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5488 u22 22),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u40 Z2061 40),(R Z6883 u64 64),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u113 Z2934 113),Z4106⟩,⟨⟨(R u87 Z1188 87),Z5799,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2278 107),(R u109 Z3143 109),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1236 87),Z5819,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u45 Z2337 45),Z3239⟩,⟨⟨(R Z296 u72 72),Z5013,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6064,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2616 113),Z3489⟩,⟨⟨Z614,Z5287,Z614,Z614⟩,⟨Z1887,Z6432,Z1887,Z1887⟩,Z2816,Z3769⟩,⟨⟨(R u84 Z1030 84),(R Z5508 u22 22),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2201,(R Z7338 u16 16),Z2201,Z2201⟩,(R u90 Z2987 90),Z4246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4676,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1347 90),Z5835,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u49 Z2490 49),Z3298⟩,⟨⟨(R u8 Z359 8),Z5029,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1672 u94 94),Z6152,(R Z1672 u94 94),(R Z1672 u94 94)⟩,(R u84 Z2667 84),Z3547⟩,⟨⟨(R Z772 u77 77),Z5307,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1975,Z6488,Z1975,Z1975⟩,Z2840,Z3863⟩,⟨⟨(R u93 (R u87 Z1070 87) 93),Z5768,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u107 Z2233 107),(R (R Z7394 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3047 u91 91),(R Z4354 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1420 27),Z5858,(R u27 Z1420 27),(R u27 Z1420 27)⟩,(R u113 Z2517 113),Z3314⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5046,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1756,(R Z6264 u16 16),Z1756,Z1756⟩,(R u113 Z2719 113),Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5476 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2047 u104 104),Z6684,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2881,(R Z4061 u22 22)⟩,⟨⟨(R Z1146 u94 94),Z5786,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2250 43),(R Z7762 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3103,Z4568⟩⟩,⟨⟨⟨Z194,Z4932,Z194,Z194⟩,⟨(R (R u93 (R Z1516 u77 77) 93) u94 94),Z5964,(R (R u93 (R Z1516 u77 77) 93) u94 94),(R (R u93 (R Z1516 u77 77) 93) u94 94)⟩,(R u113 Z2550 113),Z3413⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5220 u22 22),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u107 Z1819 107),Z6350,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2773,Z3712⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5492 u22 22),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z6981 u64 64),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,Z2947,Z4116⟩,⟨⟨(R u87 Z1192 87),Z5803,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2308 45),(R u109 (R u93 Z3151 93) 109),Z4609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1245 84),Z5823,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u45 (R u43 Z2395 43) 45),Z3258⟩,⟨⟨(R u8 Z309 8),Z5017,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1625,Z6076,Z1625,Z1625⟩,Z2636,Z3496⟩,⟨⟨(R u45 Z633 45),Z5291,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1918 109),Z6442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2820 87),Z3800⟩,⟨⟨(R u84 Z1034 84),Z5756,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z2206 u110 110),(R (R Z7353 u16 16) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u90 Z2991 90),(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4686,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5840,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u49 Z2505 49),Z3302⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z5033,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1677 u94 94),Z6184,(R Z1677 u94 94),(R Z1677 u94 94)⟩,Z2671,Z3560⟩,⟨⟨(R u78 Z804 78),(R Z5464 u22 22),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6536 u94 94),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,Z2847,Z3873⟩,⟨⟨(R u93 Z1077 93),Z5773,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z2237 107),(R Z7672 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3074 u64 64),(R Z4361 u22 22)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4720,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5864,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,(R u113 Z2521 113),Z3321⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5051,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1773,(R (R Z6291 u16 16) u64 64),Z1773,Z1773⟩,Z2734,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5480 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u40 Z2052 40),Z6719,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R Z2889 u104 104),Z4086⟩,⟨⟨(R u87 Z1178 87),Z5791,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2270 107),Z7843,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3111 45),Z4580⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4936,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5996 u94 94),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u113 Z2555 113),Z3420⟩,⟨⟨(R u107 Z551 107),Z5270,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1840,(R Z6400 u64 64),Z1840,Z1840⟩,Z2777,Z3719⟩,⟨⟨(R u84 Z1017 84),(R Z5496 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z7149,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,(R Z2968 u26 26),(R Z4196 u22 22)⟩,⟨⟨(R u87 Z1196 87),Z5807,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u109 Z2318 109),(R Z3181 u64 64),Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4624,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1221 8),Z5812,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u109 Z2325 109),(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z247,(R Z4960 u22 22),Z247,Z247⟩,⟨Z1582,Z6024,Z1582,Z1582⟩,(R u49 Z2578 49),Z3439⟩,⟨⟨(R Z586 u16 16),Z5280,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1853,Z6412,Z1853,Z1853⟩,Z2783,Z3758⟩,⟨⟨(R u84 Z1023 84),(R Z5501 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7319 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2978,Z4232⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1290 90),Z5828,(R u90 Z1290 90),(R u90 Z1290 90)⟩,Z2435,Z3291⟩,⟨⟨Z344,Z5022,Z344,Z344⟩,⟨(R (R Z1648 u16 16) u64 64),Z6112,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R Z2652 u20 20),Z3506⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z5298,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1939,Z6456,Z1939,Z1939⟩,(R u87 Z2828 87),Z3842⟩,⟨⟨(R u84 Z1039 84),Z5761,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u43 Z2225 43),(R (R Z7362 u16 16) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 (R u27 Z3009 27) 43),(R Z4344 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1362 27),Z5849,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u113 Z2510 113),Z3307⟩,⟨⟨(R u65 Z440 65),Z5039,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2682 49),Z3586⟩,⟨⟨Z813,(R Z5469 u22 22),Z813,Z813⟩,⟨Z1996,(R Z6592 u94 94),Z1996,Z1996⟩,(R u40 Z2859 40),Z3881⟩,⟨⟨Z1131,Z5779,Z1131,Z1131⟩,⟨(R u43 Z2243 43),(R Z7684 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3089,(R Z4368 u22 22)⟩⟩,⟨⟨⟨Z176,Z4732,Z176,Z176⟩,⟨(R u90 Z1455 90),Z5869,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2526 49),Z3326⟩,⟨⟨(R u90 Z499 90),Z5056,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1781,Z6304,Z1781,Z1781⟩,Z2762,Z3644⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5485 u22 22),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u40 (R u8 Z2058 8) 40),(R (R Z6778 u16 16) u64 64),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,(R u113 Z2921 113),Z4101⟩,⟨⟨(R u87 Z1185 87),Z5796,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2275 107),(R u109 Z3137 109),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1231 87),Z5816,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2332 45),(R Z3235 u64 64)⟩,⟨⟨(R u78 Z290 78),(R Z4964 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1602 93),Z6050,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2602 113),Z3465⟩,⟨⟨(R Z591 u16 16),Z5284,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1884 u104 104),Z6422,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2787,Z3763⟩,⟨⟨(R u84 Z1027 84),(R Z5505 u22 22),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2176,(R (R Z7334 u16 16) u94 94),Z2176,Z2176⟩,Z2984,Z4240⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1341 90),Z5832,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R (R Z2483 u104 104) u110 110),Z3295⟩,⟨⟨(R u8 Z354 8),Z5026,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1661,Z6132,Z1661,Z1661⟩,(R u84 Z2663 84),Z3522⟩,⟨⟨(R Z747 u16 16),Z5304,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u40 Z1956 40),Z6468,(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u87 Z2832 87),Z3859⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5765,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u107 Z2229 107),(R (R Z7391 u16 16) u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4702,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1386 27),Z5853,(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u113 Z2514 113),Z3311⟩,⟨⟨Z463,Z5043,Z463,Z463⟩,⟨Z1749,(R Z6248 u16 16),Z1749,Z1749⟩,(R u113 Z2713 113),Z3602⟩,⟨⟨Z822,(R Z5473 u22 22),Z822,Z822⟩,⟨(R Z2043 u104 104),Z6648,(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z2871,Z3886⟩,⟨⟨(R Z1143 u94 94),Z5783,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7747 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3100,Z4560⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4929,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1505 93),Z5903,(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u49 Z2531 49),Z3357⟩,⟨⟨(R u90 Z505 90),(R Z5217 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1807,Z6336,Z1807,Z1807⟩,Z2769,Z3677⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5489 u22 22),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z6889,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,(R u113 Z2937 113),Z4108⟩,⟨⟨(R u87 Z1189 87),Z5800,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2300 45),(R u109 Z3145 109),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4638,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1238 84),Z5820,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 (R u43 Z2383 43) 45),Z3241⟩,⟨⟨Z300,Z5014,Z300,Z300⟩,⟨(R u93 (R u87 Z1613 87) 93),(R Z6068 u94 94),(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,Z2626,Z3491⟩,⟨⟨Z615,Z5288,Z615,Z615⟩,⟨(R Z1888 u104 104),Z6434,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u87 Z2817 87),Z3793⟩,⟨⟨(R u84 Z1031 84),Z5753,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z2202 u110 110),(R Z7339 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u90 Z2988 90),Z4248⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1349 90),Z5836,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u49 Z2491 49),Z3299⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5030,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1673 u94 94),Z6160,(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2668,Z3548⟩,⟨⟨(R Z773 u77 77),Z5308,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1976,(R Z6490 u64 64),Z1976,Z1976⟩,Z2841,Z3864⟩,⟨⟨(R u87 Z1071 87),Z5769,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z2234 107),(R (R Z7396 u16 16) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3052,(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1423 27),Z5859,(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R u113 Z2518 113),Z3315⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5047,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1768,(R Z6284 u16 16),Z1768,Z1768⟩,(R u113 Z2720 113),Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5477 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2048,Z6696,Z2048,Z2048⟩,Z2884,(R Z4062 u22 22)⟩,⟨⟨(R Z1147 u94 94),Z5788,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2251 43),(R Z7768 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3104,Z4570⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4933,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u93 (R Z1517 u77 77) 93) u94 94),Z5978,(R (R u93 (R Z1517 u77 77) 93) u94 94),(R (R u93 (R Z1517 u77 77) 93) u94 94)⟩,(R u113 Z2551 113),Z3415⟩,⟨⟨(R u107 Z542 107),(R Z5221 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1827 107),Z6356,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2774,Z3713⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z5493 u22 22),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u40 Z2066 40),(R Z7056 u16 16),(R u40 Z2066 40),(R u40 Z2066 40)⟩,Z2949,Z4118⟩,⟨⟨(R u87 Z1193 87),Z5804,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2309 45),Z3158,Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,Z5824,Z1254,Z1254⟩,(R u109 (R u107 Z2409 107) 109),Z3260⟩,⟨⟨(R u87 Z340 87),Z5018,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1626,Z6084,Z1626,Z1626⟩,Z2642,Z3498⟩,⟨⟨(R u78 Z708 78),Z5293,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u109 Z1924 109),Z6444,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2821,Z3814⟩,⟨⟨(R u84 Z1035 84),Z5757,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z2213 43),(R Z7354 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2992 90),(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5841,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2506 113),Z3303⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z5034,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1678,Z6188,Z1678,Z1678⟩,(R u84 Z2672 84),Z3572⟩,⟨⟨(R u78 Z806 78),(R Z5465 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1991 u104 104) u110 110),Z6540,(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,(R u40 Z2850 40),Z3874⟩,⟨⟨(R u93 (R u87 Z1082 87) 93),Z5774,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u107 Z2238 107),Z7678,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3075 u64 64),(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4722,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 Z1451 90),Z5865,(R u90 Z1451 90),(R u90 Z1451 90)⟩,Z2522,Z3322⟩,⟨⟨(R u78 Z492 78),Z5052,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1774,(R (R Z6292 u16 16) u64 64),Z1774,Z1774⟩,Z2745,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5481 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z6732 u16 16),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,(R Z2890 u104 104),Z4088⟩,⟨⟨(R u87 Z1179 87),Z5792,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2271 107),(R Z7847 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3113 45),Z4584⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4956 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z6000,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2556 113),Z3432⟩,⟨⟨(R u107 Z556 107),Z5272,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1841,Z6402,Z1841,Z1841⟩,Z2778,Z3722⟩,⟨⟨(R u84 Z1018 84),(R Z5497 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2102,(R Z7172 u64 64),Z2102,Z2102⟩,(R Z2972 u26 26),Z4216⟩,⟨⟨(R u87 Z1197 87),Z5808,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2319 109),Z3195,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24767 ok24767)
