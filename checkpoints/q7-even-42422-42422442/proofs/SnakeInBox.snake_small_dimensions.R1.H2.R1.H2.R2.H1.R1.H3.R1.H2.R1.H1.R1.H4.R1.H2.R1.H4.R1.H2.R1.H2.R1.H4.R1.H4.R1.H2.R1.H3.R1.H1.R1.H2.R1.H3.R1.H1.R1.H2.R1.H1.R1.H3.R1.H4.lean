import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s27755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 8560226092389193351210) (lf 57349)) (node (lf 57728186064937) (lf 1080966174814896186) (lf 57728186064937) (lf 57728186064937)) (node (lf 1614019) (lf 109959216431150) (lf 1614019) (lf 1614019)) (node (lf 1080992019110232232) (lf 129751499767816) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110510650499207) (lf 107212584632344) (lf 1099008059235991612) (lf 110510650499207)) (node (lf 26941189349391) (lf 7084369463003828371480) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 1008916275747618888) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488242360368) (lf 1153055654555844622) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3422724115) (lf 109962102112302) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 7084387480700872769566) (lf 16443138197) (lf 16443138197)) (node (lf 1630359) (lf 1728572) (lf 1630359) (lf 1630359)) (node (lf 210014640652350) (lf 17181327410) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580369010710) (lf 83572547764248) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11584834534455803985946) (lf 819749693805674540) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1925351) (lf 1098994319367241776) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 801730897652367396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3449251) (lf 1044931877553012784) (lf 1204363)) (node (lf 101716705222793) (lf 9664659532) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181895) (lf 8265006136212335362102) (lf 5302181895) (lf 5302181895)) (node (lf 9224444023324234301610) (lf 6494019600652427411464) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 878307491057238046) (lf 1153055658179723332) (lf 2885804043)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 1004399483054063624) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057660081) (lf 101166076067876) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 8855364983772758523934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 116009483075620) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 2097212) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 900806796556959774) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 819749698234925100) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315693605) (lf 1098994319904112696) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 8560226089090658467876) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 8781713125362212110384) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 8855148807692109463576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 8265006138411358617658) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307833233580) (lf 936823494652952584) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11611021445) (lf 107213658619944) (lf 11611021445) (lf 11611021445)) (node (lf 97318390276241) (lf 6715371534432717832222) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085524113) (lf 1004396184921784334) (lf 123709085524113) (lf 123709085524113)) (node (lf 958579) (lf 127554489745446) (lf 958579) (lf 958579))) (node (node (lf 13745439023113) (lf 927848738507571264) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 837761893560336424) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 1004410480183771174) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 134154378182736) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 92368641392680) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 8855337969871575646252) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 1004417078864248894) (lf 7449944167) (lf 7449944167)) (node (lf 3490127) (lf 8560118003799113007142) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208302727) (lf 105564056191040) (lf 882809985133166652) (lf 11208302727)) (node (lf 59926672416805) (lf 7379472332187444281368) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 900825486644019264) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957436235982) (lf 96766553096206) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 711647915559436422) (lf 94568939356204) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 63225878470707) (lf 774706005379743774) (lf 63225878470707) (lf 63225878470707)) (node (lf 729111) (lf 1004399483859370004) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 17181261866) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080595979) (lf 123158389325900) (lf 2080595979) (lf 2080595979)) (node (lf 106115288719513) (lf 8855274917277769089064) (lf 106115288719513) (lf 106115288719513)) (node (lf 1013431976714764496) (lf 1062972119015325738) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162411) (lf 1153012775078117412) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174565) (lf 123154966773806) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738222010417) (lf 1080963973643681838) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129453998121) (lf 140753059438696) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 8707664936990316838954) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 1153049059365027882) (lf 155655)) (node (lf 92919941079177) (lf 927847086018904128) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167980613) (lf 1008919572671741998) (lf 5167980613) (lf 5167980613)) (node (lf 7315742795) (lf 6272631650169745866760) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454789) (lf 107212584878104) (lf 7674728344649111994430) (lf 92918464454789)) (node (lf 61026184060967) (lf 8264961083723387158552) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920481182758518798) (lf 1080987063388209228) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192107217) (lf 9932603412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 113260637044782) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 837756400163045406) (lf 16443023509) (lf 16443023509)) (node (lf 794713) (lf 14966980688) (lf 794713) (lf 794713)) (node (lf 17248944320) (lf 114361557975096) (lf 17248944320) (lf 17248944320))) (node (node (lf 105014031999119) (lf 900803498022076440) (lf 105014031999119) (lf 105014031999119)) (node (lf 138001528610987) (lf 94563100639276) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 1004407182454145074) (lf 1990891) (lf 1990891)) (node (lf 3195197) (lf 8707691955289546227748) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1597587) (lf 3219847) (lf 140749300006960) (lf 1597587)) (node (lf 8560118009301034123428) (lf 1080987065535823968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512007) (lf 8855337975369133785142) (lf 13490512007) (lf 13490512007)) (node (lf 7584194637) (lf 8560054936911655288840) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269899) (lf 1008895937332641822) (lf 9003074071839315427408) (lf 1269899)) (node (lf 62125695688749) (lf 7600959361861928157208) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 1004407179635572744) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419117745) (lf 114360215797796) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691241495) (lf 900827140340645946) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 1080950780041494558) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1062972118612672548) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 129755123646526) (lf 3260681) (lf 3260681))) (node (node (lf 10773348923201055662114) (lf 1080950781652107294) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4362592311) (lf 8264979109117012951084) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 116011630624828) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 8781695104366632828964) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 10939293742) (lf 828760191998033970) (lf 11074183301)) (node (lf 1053944578930204834) (lf 6715371531134182948888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485861384) (lf 900822188109135930) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584210991) (lf 140746615652360) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 92369916461096) (lf 1171471) (lf 1171471)) (node (lf 132503030833297) (lf 8264898036627138740254) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898670224) (lf 1004403881503293454) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958565) (lf 17181229094) (lf 958565) (lf 958565))) (node (node (lf 10330573028832560988180) (lf 107215269593152) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524279136297) (lf 1008898681950552104) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 1062972118746890278) (lf 1843421) (lf 1843421)) (node (lf 3522847) (lf 17181769832) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 864785696119324716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691372703) (lf 1080958476085723180) (lf 106115691372703) (lf 106115691372703)) (node (lf 7449927719) (lf 1099000917376532542) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 140748628918310) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 113262785069134) (lf 936856480001851452) (lf 13355835527)) (node (lf 11879686315) (lf 8855211858086892765208) (lf 11879686315) (lf 11879686315)) (node (lf 15772278987) (lf 105561169952832) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946257) (lf 114358739402766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394321764486) (lf 1008900885470511148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289920815357025861650) (lf 900806791724908574) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1540295949652901910) (lf 1044957719029415956) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 13872496543862660726840) (lf 104465416306736) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1269899) (lf 8053686339) (lf 1269899) (lf 1269899)) (node (lf 12416524441) (lf 8265006128515753967656) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 950360688256548912) (lf 843877) (lf 843877)) (node (lf 3326251) (lf 7010528450110397169700) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663433) (lf 864791193677463606) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691389105) (lf 927843783054671918) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807751488355205487591464) (lf 140753327874156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490145) (lf 855777391849996330) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1153055656434892842) (lf 1138821)) (node (lf 128104984289447) (lf 109960827076680) (lf 128104984289447) (lf 128104984289447)) (node (lf 125357748953282) (lf 123153356161070) (lf 125357748953282) (lf 125357748953282)) (node (lf 16846266603) (lf 8560027915313891016712) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261177481) (lf 1008913529116033048) (lf 8707800055974254477374) (lf 110512261177481)) (node (lf 34637770743847) (lf 7379535382582227583000) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297862) (lf 1080977168320561230) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363537) (lf 129752305074196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677893637) (lf 131954482479150) (lf 1677893637) (lf 1677893637)) (node (lf 134152365310100) (lf 8265006123018195828766) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288969) (lf 15973736558) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 17181376568) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552427150) (lf 1080947483117223960) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1126004372998078618) (lf 94566053429292) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 1098994319501459506) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 1044925280483246116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 8560172052492199690288) (lf 2483101701)) (node (lf 1400875) (lf 6346391613663047041048) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 100063611813942) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 7231916385199915925512) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 774711505823563816) (lf 1153055660864077932) (lf 11476787339)) (node (lf 62126769446957) (lf 1080947480969445400) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 1062972116733624328) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9445818464106941382832) (lf 17181212708) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 1080971125435793466) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 7084324435803647606824) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810587) (lf 1004396186532397094) (lf 1810587) (lf 1810587)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773))) (node (node (lf 11611218085) (lf 819747500822282280) (lf 11611218085) (lf 11611218085)) (node (lf 34638576148527) (lf 864785691555921964) (lf 34638576148527) (lf 34638576148527)) (node (lf 16443613413) (lf 127558314950716) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 6494019617145101828134) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 107212988088350) (lf 1062950674377441336) (lf 1006706695)) (node (lf 1417261) (lf 756688305382555672) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 927843785873408058) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449731119) (lf 8707745983091911983112) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105863866925062) (lf 819749701120606252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607889) (lf 6715389548831227346974) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 1004410478573158414) (lf 1990867) (lf 1990867)) (node (lf 991351) (lf 11408998442) (lf 991351) (lf 991351))) (node (node (lf 828746454143238280) (lf 1008916280780783688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 66524816023577) (lf 7084369471799921393704) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 140752454991910) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 134156391448686) (lf 3260709) (lf 3260709))) (node (node (lf 127005875314855) (lf 1008900884195442732) (lf 127005875314855) (lf 127005875314855)) (node (lf 864796144299327646) (lf 927836089292013612) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 792726996932493354) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 131952335257712) (lf 140750642249788) (lf 1122313)) (node (lf 15906218155) (lf 864774695634190360) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710789) (lf 1080969471739166784) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856716849) (lf 8560027918612425900046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 94566053412899) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1080950779504082974) (lf 12550824083) (lf 12550824083)) (node (lf 2023641) (lf 14966636582) (lf 2023641) (lf 2023641)) (node (lf 138004951548090) (lf 129754184122416) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 12550660251) (lf 1080977173353726030) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 1008898681950797864) (lf 34638710399027) (lf 34638710399027)) (node (lf 942183) (lf 1004407182319927344) (lf 942183) (lf 942183)) (node (lf 3162419) (lf 1153014974101405732) (lf 3162419) (lf 3162419))) (node (node (lf 57727112241161) (lf 1008906381753581622) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624272048) (lf 105558217064494) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108608430249) (lf 90169080578056) (lf 128108608430249) (lf 128108608430249)) (node (lf 3228003) (lf 1062942977796046890) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 8707691961886615994416) (lf 1138823)) (node (lf 128104984289445) (lf 109960827437128) (lf 128104984289445) (lf 128104984289445)) (node (lf 125357547602052) (lf 8264979114614571089974) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 6789149491433807593480) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454313395251101828) (lf 107212987285534) (lf 1153035866970128452) (lf 7379454313395251101828)) (node (lf 61027123585067) (lf 837753101628162072) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 14966390792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856721) (lf 1153029266679037972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220755) (lf 878307492667850806) (lf 1220755) (lf 1220755)) (node (lf 31339772796967) (lf 8855337962174994251806) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 1004396186398179364) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 15570108476) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 86871082647582) (lf 352291) (lf 352291)) (node (lf 4094124077) (lf 819749695282135084) (lf 4094124077) (lf 4094124077)) (node (lf 7047258181) (lf 1004407182856798264) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 8707718976887310499876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 8781587024572645507120) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7084261376612771282968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 1008906380142968886) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957302051044) (lf 1153018270757289992) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187979) (lf 819747494782369827) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126824) (lf 1008889887468552216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353743) (lf 140752454746120) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577896691) (lf 11140562982) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 900825483422752832) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 8264916056523206393896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1004403883113906214) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 17181474884) (lf 3408153) (lf 3408153))) (node (node (lf 11611185285) (lf 92368641032232) (lf 11611185285) (lf 11611185285)) (node (lf 4228341807) (lf 864785694508711980) (lf 4228341807) (lf 4228341807)) (node (lf 16443547813) (lf 130856849883196) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 792724797909237798) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764852231) (lf 107213927612460) (lf 1153029269094957112) (lf 4764852231)) (node (lf 33538124898341) (lf 774702701878804504) (lf 33538124898341) (lf 33538124898341)) (node (lf 7969930299079227113608) (lf 900825483691229248) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080995317913796814) (lf 8707908112678497615880) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113809185431687) (lf 864785697394393132) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564863632) (lf 774706002426953758) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 186922882859028) (lf 1071979316391034894) (lf 186922882859028) (lf 186922882859028)) (node (lf 974951) (lf 127554758180906) (lf 974951) (lf 974951))) (node (node (lf 972878684850667656) (lf 109959216431171) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526455) (lf 7084387486198430908456) (lf 12953526455) (lf 12953526455)) (node (lf 23623114832) (lf 1004407181917274154) (lf 23623114832) (lf 23623114832)) (node (lf 3211559) (lf 6494001601647080685604) (lf 3211559) (lf 3211559))) (node (node (lf 8486322021408760414342) (lf 102264245534766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 864791188308672558) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 1062977070374420584) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 8707655929791062081578) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083657170950) (lf 878288798956634136) (lf 140751447654460) (lf 9740205152083657170950)) (node (lf 15906218149) (lf 1008889885857529880) (lf 15906218149) (lf 15906218149)) (node (lf 1495254455284244554) (lf 109959216463944) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 62129454063665) (lf 855761998687207438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 107214597963822) (lf 11879456905) (lf 11879456905)) (node (lf 12416606357) (lf 7379517371482252951582) (lf 12416606357) (lf 12416606357)) (node (lf 1728663) (lf 14966718512) (lf 1728663) (lf 1728663)) (node (lf 25502253116) (lf 11945869362) (lf 25502253116) (lf 25502253116))) (node (node (lf 1810581) (lf 131954482544752) (lf 1810581) (lf 1810581)) (node (lf 33539064487963) (lf 927833890268758056) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 1062965522348212272) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 7674638258362913259556) (lf 3408183) (lf 3408183))) (node (node (lf 31338833158153) (lf 900822189719748666) (lf 31338833158153) (lf 31338833158153)) (node (lf 140750441873584) (lf 105561169854510) (lf 140750441873584) (lf 140750441873584)) (node (lf 132506789159081) (lf 101164197019656) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178857) (lf 8707718980185845383210) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 8707800044979138199594) (lf 90117)) (node (lf 57727649128457) (lf 102264246042682) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 123151745384494) (lf 1630403) (lf 1630403)) (node (lf 1080992018976014504) (lf 134149546344456) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110511187370119) (lf 878301993096364056) (lf 140753326932028) (lf 110511187370119)) (node (lf 61026184060971) (lf 7379517368183718068248) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920481182758551622) (lf 1080973869785677896) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312604388730732592) (lf 91269397528596) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 109964249595950) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 7379535385880762466334) (lf 12416491669) (lf 12416491669)) (node (lf 2023575) (lf 1826876) (lf 2023575) (lf 2023575)) (node (lf 210014640652350) (lf 12348522552) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1288063580369010702) (lf 819738704729260056) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105015911276715) (lf 837764092583591980) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990887) (lf 1099000916437008432) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1153019372147982372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3473785) (lf 1062946276330930224) (lf 1335435)) (node (lf 128104984289417) (lf 1008919575893114958) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 8855301946572114755638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 765686707470549000) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 900827138461597726) (lf 8707908152260916215888) (lf 2885902347)) (node (lf 61027123585039) (lf 8855301930079440338968) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 1004403881100640264) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 11006345252) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080579607) (lf 1080971125167358006) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 927828392710619166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866572952) (lf 122606552842276) (lf 123159866572952) (lf 123159866572952)) (node (lf 3514795) (lf 107764890763326) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 86871082893342) (lf 1466531) (lf 1466531)) (node (lf 35738356244511) (lf 7379535393577343860780) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 8707800041680603316260) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 3506559) (lf 9003074054247129382960) (lf 1220741)) (node (lf 102815948431499) (lf 711652312061558808) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 864793391090106426) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131957302001836) (lf 1044909887320457224) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1417361) (lf 927848736896958504) (lf 1417361) (lf 1417361)) (node (lf 132503030833321) (lf 6862945487022662680606) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178546321) (lf 950356287928270862) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121131109) (lf 129753513033766) (lf 8121131109) (lf 8121131109))) (node (node (lf 31337759301653) (lf 1008911880586788928) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 864783491727212584) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 1004417077253636134) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 17181573200) (lf 3408159) (lf 3408159))) (node (node (lf 30239321546759) (lf 94567664042028) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228243487) (lf 900814491527741484) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 1044957721847988286) (lf 7047274567) (lf 7047274567)) (node (lf 3244369) (lf 1153022670817132582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 107215269789760) (lf 1044939574134423612) (lf 13355786375)) (node (lf 59927477755949) (lf 774702703892070424) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 927847081589702720) (lf 1663051) (lf 1663051)) (node (lf 131407344877774) (lf 9529950222) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7600770206283894702214) (lf 107213927055404) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289668611578869858322) (lf 819741997224280094) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974919) (lf 116008409333780) (lf 974919) (lf 974919)) (node (lf 13872496543863466164312) (lf 97868346441776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3959676955) (lf 131954482479180) (lf 3959676955) (lf 3959676955)) (node (lf 101717107875993) (lf 837761897721184296) (lf 101717107875993) (lf 101717107875993)) (node (lf 1153045214564942040) (lf 1071979318270083114) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195179) (lf 6494019616045590200356) (lf 3195179) (lf 3195179))) (node (node (lf 22542605918217) (lf 131951059927086) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 100063611633710) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66527500509225) (lf 1071986468652433516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 828755793951522858) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 8781713122063677227050) (lf 155659)) (node (lf 128104447402149) (lf 1008911879311720512) (lf 128104447402149) (lf 128104447402149)) (node (lf 6778626117) (lf 1080977167783411758) (lf 6778626117) (lf 6778626117)) (node (lf 7315742763) (lf 6493992579054663139336) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370117) (lf 927848735823216664) (lf 8560172060188781084734) (lf 110511187370117)) (node (lf 34637904994319) (lf 8855256894083166552088) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920480632667160590) (lf 123153356161100) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192107185) (lf 104463537258516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 113262784528430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016476820) (lf 7379562407478526738462) (lf 101167016476820) (lf 101167016476820)) (node (lf 729161) (lf 15571083368) (lf 729161) (lf 729161)) (node (lf 17248813248) (lf 127555697705016) (lf 17248813248) (lf 17248813248))) (node (node (lf 999886538786652302) (lf 83572548010008) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001260109995) (lf 927836086473179180) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315)) (node (lf 3244349) (lf 855774093315112996) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 8707718983484380266544) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 123154966970464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 900819989085880374) (lf 15503843527) (lf 15503843527)) (node (lf 7584194605) (lf 8707628889501600137224) (lf 7584194605) (lf 7584194605))) (node (node (lf 1400971) (lf 1008913529518686238) (lf 1153055658985029712) (lf 1400971)) (node (lf 35737416622121) (lf 8265042148516679974936) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418185) (lf 1004417075240370184) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107210014928) (lf 127554355527716) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893331) (lf 107214866579514) (lf 10268893331) (lf 10268893331)) (node (lf 135802505339063) (lf 774711497971826728) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 1071979317867429924) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 130854635290686) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 86871083253790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356146207) (lf 8855274919476792344620) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443580645) (lf 122608700391484) (lf 16443580645) (lf 16443580645)) (node (lf 3408201) (lf 1153049058962374692) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 123158389325859) (lf 1062947375842558002) (lf 13221666949)) (node (lf 1053936882281627786) (lf 6862945483724127797272) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614601) (lf 1008908577555447866) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856700463) (lf 7231979435594699227144) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603750407) (lf 107213658980392) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751733905) (lf 8855193846986918133790) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 116008006680590) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443654372) (lf 96768432144426) (lf 16443654372) (lf 16443654372))) (node (node (lf 84628054252196339615170568) (lf 109964249628744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 1080956277062221864) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1071979318001647654) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 130857722298476) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 900814493138354220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 94566053675052) (lf 105015911309471) (lf 105015911309471)) (node (lf 6912794663) (lf 140752455188542) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 8781505954281794551846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208417415) (lf 123154966773795) (lf 1044942872669356092) (lf 11208417415)) (node (lf 130304007577771) (lf 774702706844860440) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 927847084408291392) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946225) (lf 129751902421006) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394254614662) (lf 1008913530458210348) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550856883) (lf 86866519244830) (lf 12550856883) (lf 12550856883)) (node (lf 1777875) (lf 1062965520469164052) (lf 1777875) (lf 1777875)) (node (lf 13872496542763149099064) (lf 107763951239216) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1532059) (lf 13087211596) (lf 1532059) (lf 1532059)) (node (lf 106115288604825) (lf 864783495485456424) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 1004403883784994864) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 7674611236765148987428) (lf 3178801) (lf 3178801))) (node (node (lf 57727649128487) (lf 900819990696493110) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744825) (lf 1008908577555300398) (lf 141300197744825) (lf 141300197744825)) (node (lf 108807751488355205353373736) (lf 140753462091886) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3514795) (lf 882798990016872490) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 801737494722134064) (lf 1204357)) (node (lf 101716168335497) (lf 927851484065415240) (lf 101716168335497) (lf 101716168335497)) (node (lf 109964384813188) (lf 131949449314350) (lf 109964384813188) (lf 109964384813188)) (node (lf 15906726091) (lf 8707601867903835865096) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 8707908142365311565886) (lf 110512261243017)) (node (lf 25841409253391) (lf 837753098675372056) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191291231262545068174) (lf 1080987063925211232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363505) (lf 134150351650836) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243006692703223812) (lf 10939727918) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134152767963284) (lf 8855301933377975222302) (lf 134152767963284) (lf 134152767963284)) (node (lf 8120967257) (lf 16376389748) (lf 8120967257) (lf 8120967257)) (node (lf 3162371) (lf 12751192124) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 83572548370456) (lf 1335331) (lf 1335331)) (node (lf 1126004372998013082) (lf 6863008545114027376684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 140752455090226) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 1062939679261163556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 1153029268558086192) (lf 4630585349)) (node (lf 32438747504683) (lf 711652307095502872) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259987013) (lf 8855364996966898057270) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 7674638242969750470664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 878296496611885096) (lf 1153055660998295662) (lf 13624270987)) (node (lf 62126769446953) (lf 83570937397272) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573321) (lf 1071979315988381704) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445818463007429755056) (lf 93469628776486) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546515) (lf 107214866939962) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 7379472340983537303592) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827027) (lf 950356289538883622) (lf 1827027) (lf 1827027)) (node (lf 3227925) (lf 127556503011396) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 837761899331797032) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148511) (lf 7600923344060025405484) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 129756532932668) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 765703200144965670) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 92369916657704) (lf 8707718987882426777656) (lf 2617319431)) (node (lf 26941055131685) (lf 8264898033328603856920) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8855446063959214129210) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 9002893888271801679880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87420906365067) (lf 878301994438541356) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446778294416) (lf 6862963501421172195358) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728659) (lf 1004417075643023374) (lf 1728659) (lf 1728659)) (node (lf 8121147495) (lf 104465013653546) (lf 8121147495) (lf 8121147495))) (node (node (lf 972861642219094152) (lf 1080973874818842696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524279021593) (lf 819747496258879528) (lf 66524279021593) (lf 66524279021593)) (node (lf 193520556769360) (lf 1004399485335765034) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309861) (lf 17181818990) (lf 3309861) (lf 3309861))) (node (node (lf 819747502366670982) (lf 1080958478233501740) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 105565935583390) (lf 1008900882584829996) (lf 105565935583390) (lf 105565935583390)) (node (lf 16577781927) (lf 1062972121565462608) (lf 16577781927) (lf 16577781927)) (node (lf 3408215) (lf 7010555475006696325162) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134926082057) (lf 131954482741360) (lf 1044949469739221052) (lf 40134926082057)) (node (lf 11879686309) (lf 900803493190025240) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 927851479636213832) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 747675607495917582) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316511015049) (lf 94568939716652) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308986035) (lf 86869472034846) (lf 16308986035) (lf 16308986035)) (node (lf 1777815) (lf 14161362986) (lf 1777815) (lf 1777815)) (node (lf 7852630077) (lf 130853695766576) (lf 7852630077) (lf 7852630077))) (node (node (lf 12550627475) (lf 113262784872526) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399019) (lf 1080956277062467624) (lf 34638710399019) (lf 34638710399019)) (node (lf 942187) (lf 950367285326413872) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 6789194542823244169252) (lf 3227955) (lf 3227955))) (node (node (lf 31339370061861) (lf 1080963975791640630) (lf 31339370061861) (lf 31339370061861)) (node (lf 1153027620231119024) (lf 927847081589604398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789388489) (lf 91268592222216) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260771) (lf 1071950177185005610) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 855780690384879664) (lf 1204359)) (node (lf 101716168319113) (lf 113259361976396) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 837769594302578742) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 747672308961034248) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399558) (lf 819744752982736926) (lf 8707908145663846449220) (lf 7379454317793767399558)) (node (lf 61026049810447) (lf 7379562404179991855128) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 1004392885984198664) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 91270471270436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 107214598144054) (lf 10268876933) (lf 10268876933)) (node (lf 34638441930791) (lf 900806794946347038) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 950356289404665892) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 15838576700) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 819742003264143390) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 7600878308063751618604) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 1044957721445335096) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8781505953182282924068) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122437) (lf 3383707) (lf 1153035865627951152) (lf 1122437)) (node (lf 90068884532267570048622626) (lf 7379409281792660979736) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874309) (lf 1080963974181027894) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 8560117987306438590472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11611021451) (lf 878301994170105896) (lf 11611021451) (lf 11611021451)) (node (lf 11216124835161333678120) (lf 1080947481506611224) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709085573265) (lf 14966439950) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 104464745218086) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 8855211866882985787432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 116009617293350) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 127557308317776) (lf 3424537) (lf 3424537))) (node (node (lf 15369347237) (lf 927833891879370792) (lf 15369347237) (lf 15369347237)) (node (lf 4228341791) (lf 900814488574951468) (lf 4228341791) (lf 4228341791)) (node (lf 15369543845) (lf 134154579509308) (lf 15369543845) (lf 15369543845)) (node (lf 3359055) (lf 8560081975002093977638) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 13087408174) (lf 1153035866164822072) (lf 4765048839)) (node (lf 59926403964965) (lf 6715389545532692463640) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 7600959383852160712768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131957436268774) (lf 1153051256106614792) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 113810124972175) (lf 878307491996762156) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080969475564830864) (lf 7600833264370896437278) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 186924762071060) (lf 140752454795278) (lf 186924762071060) (lf 186924762071060)) (node (lf 974903) (lf 129753781469226) (lf 974903) (lf 974903))) (node (node (lf 972878684850651272) (lf 109964249989192) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416639145) (lf 7379535391378320605224) (lf 12416639145) (lf 12416639145)) (node (lf 193520556769360) (lf 1004410480452206634) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 747687702123823140) (lf 3260711) (lf 3260711))) (node (node (lf 1035927981061849222) (lf 105562780467246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356260921) (lf 100060658843694) (lf 35738356260921) (lf 35738356260921)) (node (lf 66527500738633) (lf 1071984269629177960) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391835) (lf 9002803834970951778346) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083657170948) (lf 774708756306296856) (lf 1062977062656868412) (lf 9740205152083657170948)) (node (lf 1062946280693907620) (lf 1080947480969199640) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495254455284244548) (lf 8855365006862502707272) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 13577312605488510992464) (lf 882783596854083598) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 102265520603182) (lf 14026940553) (lf 14026940553)) (node (lf 16443187379) (lf 819741998700740638) (lf 16443187379) (lf 16443187379)) (node (lf 1827015) (lf 14966734898) (lf 1827015) (lf 1827015)) (node (lf 25636552814) (lf 104465550524466) (lf 25636552814) (lf 25636552814))) (node (node (lf 14765211796) (lf 711652313672171544) (lf 14765211796) (lf 14765211796)) (node (lf 34638576115755) (lf 8855446054063609479208) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990885) (lf 1062972119417978928) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 102264245682234) (lf 57728185999397) (lf 57728185999397)) (node (lf 1597507) (lf 927851479636181038) (lf 1597507) (lf 1597507)) (node (lf 1080992019110461640) (lf 9127297032) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211625) (lf 8781505956480817807402) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 1153035865225297962) (lf 155653)) (node (lf 57728185999369) (lf 900825488254632000) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 131948912148526) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 17180983304) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111943) (lf 878304192119652376) (lf 140753461166140) (lf 110512261111943)) (node (lf 34637904994343) (lf 819738700165857304) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322785372643846045710) (lf 1080977167783411788) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507192107241) (lf 93468420816916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 10939367470) (lf 10403094675) (lf 10403094675)) (node (lf 16443187365) (lf 837756397210255390) (lf 16443187365) (lf 16443187365)) (node (lf 9076798002143725928598) (lf 14161526846) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303419248833) (lf 104465953177656) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1288063580368977934) (lf 837753103238774808) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138001528610995) (lf 864785690750468140) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892547) (lf 140752455073840) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 828752495416639524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1071953475719888944) (lf 1597579)) (node (lf 128105521160329) (lf 1080977169931173966) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893181639) (lf 864791192066850870) (lf 13893181639) (lf 13893181639)) (node (lf 7315742797) (lf 7231889363602151653384) (lf 7315742797) (lf 7315742797))) (node (node (lf 5033517067) (lf 107212987531294) (lf 8781695128555888640080) (lf 5033517067)) (node (lf 1450033) (lf 864774699392434200) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 116007604027400) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314353) (lf 104464611000356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3691192343) (lf 107214598504502) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730988573316399126) (lf 8855446048566051340318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 614427) (lf 1004407181514620964) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 114361960628286) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 927828394321231902) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 837764093791649836) (lf 4362592315) (lf 4362592315)) (node (lf 7852564517) (lf 140752455139384) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 1153035864822644772) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1351813) (lf 3539327) (lf 1153051258790969392) (lf 1351813)) (node (lf 129205167038635) (lf 6346436649659320827928) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135164195684672269221896) (lf 8265042167208377647162) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 1062924286098374664) (lf 1957999) (lf 1957999))) (node (node (lf 1417349) (lf 1008913530189774888) (lf 1417349) (lf 1417349)) (node (lf 106114751766673) (lf 7084306415907579953182) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 1004399483456716814) (lf 132506252353681) (lf 132506252353681)) (node (lf 991349) (lf 130853024677926) (lf 991349) (lf 991349))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 92364077383720) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056347) (lf 1044957720237375526) (lf 2056347) (lf 2056347)) (node (lf 3473695) (lf 129757942218856) (lf 3473695) (lf 3473695))) (node (node (lf 56628540153895) (lf 819749699845537836) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405495) (lf 927836086473424940) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047274535) (lf 1062972120357503038) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 855775192826740774) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10134610055) (lf 109964250185800) (lf 1062953972912341052) (lf 10134610055)) (node (lf 59927477723173) (lf 7600833261072361553944) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 1008911876090331200) (lf 5302231115) (lf 5302231115)) (node (lf 1974385) (lf 104463134605326) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 927836092177694764) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11289920815357227327522) (lf 837756396002197534) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 581655) (lf 1004407180440879124) (lf 581655) (lf 581655)) (node (lf 13872496543863466164280) (lf 101166881374256) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302683) (lf 8053686307) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 7379562412976084877352) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564942032) (lf 140752455024682) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 6789167521225479897124) (lf 3244331) (lf 3244331))) (node (node (lf 57727112241189) (lf 9664659502) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702576) (lf 864793387331960878) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807456308923179341512744) (lf 1099008065611399276) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440993) (lf 8707691958588081111082) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 9003074050948594499626) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 1080969473349779520) (lf 101716705222823) (lf 101716705222823)) (node (lf 5167947781) (lf 113257751363630) (lf 5167947781) (lf 5167947781)) (node (lf 7449960491) (lf 738665109706276872) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001391241) (lf 1008889885857439768) (lf 1153029269497610302) (lf 92919001391241)) (node (lf 61027123601455) (lf 819738703118647320) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405666967695) (lf 131949449314380) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419363561) (lf 114359142055956) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 123156241842222) (lf 1220629) (lf 1220629)) (node (lf 134152768077988) (lf 864777994974527518) (lf 134152768077988) (lf 134152768077988)) (node (lf 991321) (lf 15839420524) (lf 991321) (lf 991321)) (node (lf 141303352131776) (lf 129754720993336) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459926) (lf 927825095786348568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855786745484361882) (lf 1008900880973807660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 1062965522482430002) (lf 1925283) (lf 1925283)) (node (lf 3277117) (lf 882795691481989156) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1153025970023153712) (lf 1089541)) (node (lf 8560118009301034123400) (lf 131951059992688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893165191) (lf 1008906378532192310) (lf 13893165191) (lf 13893165191)) (node (lf 62129722466349) (lf 6789194527430081380360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1663115) (lf 1080971123556745246) (lf 8781713156148537688168) (lf 1663115)) (node (lf 62125695688745) (lf 900803496411463704) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 1044957718224109576) (lf 62128917192781) (lf 62128917192781)) (node (lf 8892402629997261095088) (lf 129753378816036) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 927848738104918074) (lf 10671562903) (lf 10671562903)) (node (lf 135802102669479) (lf 6715389554328785485864) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 140751649669156) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 134153170223166) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 774711504548495400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4362592303) (lf 837764096744439852) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 122609505796156) (lf 15638241477) (lf 15638241477)) (node (lf 3424585) (lf 8781713118765142343716) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 89620399390744) (lf 8707718984583891894322) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 7084306412609045069848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 1080966172667117626) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 8560145008904202862600) (lf 7449960527) (lf 7449960527))) (node (node (lf 43432789794823) (lf 94568939110444) (lf 43432789794823) (lf 43432789794823)) (node (lf 132504104607913) (lf 756691606870229022) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898621072) (lf 122605076447246) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023543) (lf 97867943788586) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 927851487487967304) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953443865) (lf 92367030173736) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1098994318696153126) (lf 1827023) (lf 1827023)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 94567664287788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 864796144299327646) (lf 8265069181109560524844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040927463) (lf 1062965523690389572) (lf 16040927463) (lf 16040927463)) (node (lf 3490133) (lf 1153035864956862502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 123154966773827) (lf 1062957271447273532) (lf 13356032135)) (node (lf 11611234469) (lf 819738698689396760) (lf 11611234469) (lf 11611234469)) (node (lf 1053955576127045770) (lf 8855446067257749012544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856913489) (lf 130851414065166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956873) (lf 1080958479508570156) (lf 9731956873) (lf 9731956873)) (node (lf 12282388627) (lf 927828389891784734) (lf 12282388627) (lf 12282388627)) (node (lf 1827033) (lf 140752454844436) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 114361021104176) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 1008919579315667022) (lf 10671579283) (lf 10671579283)) (node (lf 864792845495894168) (lf 900812289551695912) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 942181) (lf 116010288382000) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 8560054952304818077732) (lf 3211569) (lf 3211569))) (node (node (lf 31338833174537) (lf 100065222426678) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744817) (lf 1080966172666970158) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404873) (lf 140753864745076) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539297) (lf 936842186350624810) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 828759092486406192) (lf 1335429)) (node (lf 101716705222821) (lf 1008916277358231624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 7084387493895012302902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1153011673687425032) (lf 15906726059) (lf 15906726059))) (node (node (lf 6198790635083801870468) (lf 1080971123154092056) (lf 8781713133058793504830) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 8264979098121896673304) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 1004380791356112904) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 17181081620) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876947) (lf 13087211566) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 864777997927317534) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 2097375) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 13153894460) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 756691608480841758) (lf 303139) (lf 303139)) (node (lf 1126002723126591642) (lf 7084369473998944649260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 116010825252920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 1071946878650122276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 8560226095687728234544) (lf 2483200005)) (node (lf 32438613270539) (lf 6715326495137909162008) (lf 32438613270539) (lf 32438613270539)) (node (lf 40136939708425) (lf 927841586850152502) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 8560081958509419560968) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476885643) (lf 92369915854888) (lf 11476885643) (lf 11476885643)) (node (lf 11215908654132681343016) (lf 8855364980474223640600) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 132505178595529) (lf 1098994316682887176) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 96768163708966) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 900825483422728227) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 774711499985092648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1004399485067329574) (lf 1827019) (lf 1827019)) (node (lf 3277077) (lf 129755526299716) (lf 3277077) (lf 3277077))) (node (node (lf 11342749829) (lf 864783497096069160) (lf 11342749829) (lf 11342749829)) (node (lf 4228341815) (lf 8265006130714777223212) (lf 4228341815) (lf 4228341815)) (node (lf 15906676901) (lf 129757338239036) (lf 15906676901) (lf 15906676901)) (node (lf 3440973) (lf 7010528451209908797478) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764803079) (lf 107213659177000) (lf 8707746009480191049784) (lf 4764803079)) (node (lf 33538393350187) (lf 8855193843688383250456) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 1008908579166224442) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192090831) (lf 1153029265873731592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431691) (lf 837764099630121004) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863656) (lf 7084324430306089467934) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7852302357) (lf 1044957718626762766) (lf 7852302357) (lf 7852302357)) (node (lf 8121147447) (lf 107763548586026) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667668) (lf 109959216431139) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11511056563710617518104) (lf 8264961092519480180776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 193520556769360) (lf 1004403883382341674) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326245) (lf 17181868148) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981128999074) (lf 94567664648236) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 105565935550622) (lf 1080958476622889004) (lf 105565935550622) (lf 105565935550622)) (node (lf 15503777959) (lf 1071979320820219984) (lf 15503777959) (lf 15503777959)) (node (lf 3424599) (lf 7674638261661448142890) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 10939924600) (lf 1062963868517138492) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 83567984361496) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 1008916274136842312) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722695729) (lf 765690006005432334) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 94566053601324) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 6863008537417445982238) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 14966669354) (lf 1728711) (lf 1728711)) (node (lf 25502318700) (lf 134152230699056) (lf 25502318700) (lf 25502318700))) (node (node (lf 12550627467) (lf 1080987068958376032) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 92367030419496) (lf 34638710399003) (lf 34638710399003)) (node (lf 106994141370981130044981282) (lf 1004410480854859824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 792723698397610020) (lf 3277107) (lf 3277107))) (node (node (lf 26940786647049) (lf 100065222787126) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441922744) (lf 1008911876090232878) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789388457) (lf 93467615510536) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309923) (lf 1098971775351881770) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 882802288551755824) (lf 1335431)) (node (lf 128105521160357) (lf 123154966773836) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302198343) (lf 7379562420672666271798) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 8560036922513145774088) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793767399556) (lf 878301993499017246) (lf 1153049061109858372) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 864774696439644184) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523156041) (lf 1004393985495842824) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347153) (lf 93469494558756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1253525) (lf 927848737836482614) (lf 1253525) (lf 1253525)) (node (lf 34638307680295) (lf 1080950779504328734) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 1004399484933111844) (lf 15101272265) (lf 15101272265)) (node (lf 3285391) (lf 15972810812) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 837756401773658142) (lf 1351843) (lf 1351843)) (node (lf 1423172670715281452) (lf 8264961094718503436332) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7852630117) (lf 1062965522885083192) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 8707908134668730171440) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 711652309108768792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 7379562422871689527354) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 855758700152324104) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1417355) (lf 864783498371137576) (lf 1417355) (lf 1417355)) (node (lf 11216124835161333661736) (lf 6346436652957855711262) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178595473) (lf 1004392886386851854) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 105564055633984) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 774711502937882664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 122606687060006) (lf 2056403) (lf 2056403)) (node (lf 3490073) (lf 129756331606096) (lf 3490073) (lf 3490073))) (node (node (lf 8412490009117514285188) (lf 1008898685172187176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307647519) (lf 7600959372857044434988) (lf 34638307647519) (lf 34638307647519)) (node (lf 9003074085041038983332) (lf 17181597756) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408207) (lf 1153018272770555942) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9597689991) (lf 107214598701110) (lf 8707908139066776682552) (lf 9597689991)) (node (lf 59927477723179) (lf 6862963498122637312024) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 8265042170506912530496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080995317913796814) (lf 1153055654153191432) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113810124955787) (lf 900814494413422636) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 8264916051025648255006) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 1004393986301149204) (lf 729159) (lf 729159)) (node (lf 16577781943) (lf 130853293113386) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 113262784528460) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 837761894768394280) (lf 12416639129) (lf 12416639129)) (node (lf 141302345441489) (lf 1004417077522071594) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 7010510435711887654948) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 109960827043886) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 927841584031383598) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642313) (lf 1099005866588143720) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490139) (lf 1153018273038991402) (lf 3490139) (lf 3490139)))) (node (node (node (lf 84122371432583) (lf 878296495538143256) (lf 140753058463804) (lf 84122371432583)) (node (lf 26941189349415) (lf 83570937151512) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 927851482454802504) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 140747018305550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 107214866432046) (lf 14027202705) (lf 14027202705)) (node (lf 12013838485) (lf 8264961087021922041886) (lf 12013838485) (lf 12013838485)) (node (lf 2023647) (lf 14161477688) (lf 2023647) (lf 2023647)) (node (lf 25636552766) (lf 127555295051826) (lf 25636552766) (lf 25636552766))) (node (node (lf 1302559) (lf 756688309945958424) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 1008898683561574440) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1071972721602969648) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 8707655926492527198244) (lf 3178809) (lf 3178809))) (node (node (lf 57727112224777) (lf 927843787484020794) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 1008916274136809518) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 114358336749576) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3228009) (lf 7674728333653995716650) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90119) (lf 3162479) (lf 8707908131370195288106) (lf 90119)) (node (lf 97318121824421) (lf 105562780565568) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 8053686318) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 878307490654584856) (lf 140753863868476) (lf 84122371432581)) (node (lf 26941189316623) (lf 7600878297068635340824) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 113257751363660) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419363565) (lf 96766955749396) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 13086851118) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 8264979101420431556638) (lf 16443187349) (lf 16443187349)) (node (lf 1777753) (lf 14966833214) (lf 1777753) (lf 1777753)) (node (lf 17248944352) (lf 107764488110136) (lf 17248944352) (lf 17248944352))) (node (node (lf 10551816850382935736334) (lf 864774701003046936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911211163) (lf 900814488306303020) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 116010422599730) (lf 1892515) (lf 1892515)) (node (lf 3178813) (lf 7231952429390097743908) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1098975073886765104) (lf 1335443)) (node (lf 6789194545579406164104) (lf 113259362320462) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503794375) (lf 8265042165009354391606) (lf 15503794375) (lf 15503794375)) (node (lf 7584194661) (lf 7674611221371986198536) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171595) (lf 927848736225869854) (lf 8781713142954398154832) (lf 1171595)) (node (lf 35737416622125) (lf 900803493458673688) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 122604673794056) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789224625) (lf 107763145932836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563207) (lf 864793393975787578) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 1008893186003435550) (lf 101717107957927) (lf 101717107957927)) (node (lf 23220273178) (lf 1044957720103157796) (lf 23220273178) (lf 23220273178)) (node (lf 3178761) (lf 127556100358206) (lf 3178761) (lf 3178761))) (node (node (lf 10773096719422698307588) (lf 1008893187614048286) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 35738356211743) (lf 7600896322462261133356) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778560549) (lf 122608297689148) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 8707908128071660404772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 13086605347) (lf 1153055656837546032) (lf 1613957)) (node (lf 837764100167843978) (lf 756688303369289752) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877768) (lf 8855337977568157040698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584211023) (lf 1071931485487333384) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567664795780) (lf 1080971124227833896) (lf 94567664795780) (lf 94567664795780)) (node (lf 132504104607917) (lf 7379454321087469649950) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670280) (lf 1004400582968360974) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121131109) (lf 134151559610406) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573011789929414664) (lf 1080971125838446656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 927833887449923624) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 1062965521677123622) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 134155988795496) (lf 3490079) (lf 3490079))) (node (node (lf 88858040197222780681601030) (lf 837764098355052588) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 1008900880974053420) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927751) (lf 1071979319612260414) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 882796790993616934) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208351879) (lf 13087408204) (lf 140750239547452) (lf 11208351879)) (node (lf 97318390292645) (lf 8264916047727113371672) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 1080969471202000960) (lf 7181279307) (lf 7181279307)) (node (lf 62129856946281) (lf 107761669537806) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394321764490) (lf 927848737165393964) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920813158002606098) (lf 864777994169073694) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 1004410478975811604) (lf 974871) (lf 974871)) (node (lf 13872496543863466033208) (lf 11811651632) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269907) (lf 10939727948) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 864783492532666408) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564909264) (lf 950357389721616432) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309867) (lf 765702100633337892) (lf 3309867) (lf 3309867))) (node (node (lf 31339370061863) (lf 837769595913191478) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 900822184887795758) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751456828358694338600) (lf 140753327775852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473761) (lf 1153022671085568042) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1153051258388316202) (lf 1106053)) (node (lf 97318121824393) (lf 105562780926016) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681079912863791333380) (lf 1080987063388209198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 7231862342004387381256) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187435657) (lf 1008889885857701912) (lf 8560226103384309628990) (lf 110511187435657)) (node (lf 61026184060943) (lf 7084387477402337886232) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532717199) (lf 1008919574282502222) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 127553281785876) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677893651) (lf 123158389325870) (lf 1677893651) (lf 1677893651)) (node (lf 134152768077972) (lf 7600923336363444011038) (lf 134152768077972) (lf 134152768077972)) (node (lf 729113) (lf 15839518828) (lf 729113) (lf 729113)) (node (lf 141303352131776) (lf 134152767569976) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 999903581552459918) (lf 1008889889079164952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1126004372998078634) (lf 1080958476085477420) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 1071979318806954034) (lf 1990851) (lf 1990851)) (node (lf 3326269) (lf 936838887815741476) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7674728336952530599984) (lf 1409359877)) (node (lf 8560118009301034107016) (lf 6198817661073102192664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 1080963973643862070) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 792708305234821128) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 107212987891742) (lf 1153051262549065832) (lf 10403045515)) (node (lf 62126769446959) (lf 1008889885857775640) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1062965519663857672) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107209818288) (lf 134151425392676) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893319) (lf 1008913531397734458) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 6862963506918730334248) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 140752454975524) (lf 2056413) (lf 2056413)) (node (lf 3293455) (lf 17181425726) (lf 3293455) (lf 3293455))) (node (node (lf 10773348923200854310916) (lf 92368640786472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 127557509644348) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 1153051257985663012) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 107212585435160) (lf 1153035865762168882) (lf 1105927)) (node (lf 1053944578863022218) (lf 7379454317788934766616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 102262635069498) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960495) (lf 8560172030501967134728) (lf 7449960495) (lf 7449960495))) (node (node (lf 43433863667727) (lf 107213926809644) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030800529) (lf 774706000413687838) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 1004407180038225934) (lf 1728707) (lf 1728707)) (node (lf 8121147507) (lf 101166478721066) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715094462601) (lf 1008916278633300040) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023593) (lf 6863008542915004121128) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 1099000915765919782) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 17181802604) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 927836090902626348) (lf 100616656707719) (lf 100616656707719)) (node (lf 105565935583414) (lf 8855364991469339918380) (lf 105565935583414) (lf 105565935583414)) (node (lf 15638257831) (lf 1062972120760156228) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 6789194546121779052586) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7305658333200028598407) (lf 123158389719136) (lf 1071964470836232252) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 837753097467314200) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921925) (lf 1008911877701107776) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 7010501416418004992014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456911) (lf 1080971124496269356) (lf 11879456911) (lf 11879456911)) (node (lf 16308953267) (lf 1008893184392413214) (lf 16308953267) (lf 16308953267)) (node (lf 1777863) (lf 14966620196) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 127555160834096) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579275) (lf 1080977171206242382) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 900812292504485928) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 122607358148656) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 8707628904894762926116) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999399) (lf 927841588460765238) (lf 57728185999399) (lf 57728185999399)) (node (lf 141300197695665) (lf 102262634922030) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789404841) (lf 639585917903945736) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162467) (lf 1044928579018129450) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 8560118009296671146032) (lf 1597573)) (node (lf 97318121808009) (lf 1080973871396290632) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026930679425286276) (lf 837769591349788726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846282987) (lf 6494001586253917896712) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379382255801213173892) (lf 107212585238552) (lf 8707800059272789360708) (lf 7379382255801213173892)) (node (lf 34637770743823) (lf 8855274908481676066840) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125265038) (lf 1004384089891045384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347177) (lf 8707691946493453205524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268876947) (lf 878304194132918326) (lf 10268876947) (lf 10268876947)) (node (lf 34638441930803) (lf 8265042151815214858270) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 1004393987374891044) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 13959299132) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 774706006990356510) (lf 319523) (lf 319523)) (node (lf 4362575931) (lf 7379517379178834346028) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 122607895019576) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 140748494700580) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8707800048277673082928) (lf 4630683653)) (node (lf 58827831877675) (lf 6862900447727854010392) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874311) (lf 8855446061760190873654) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 8707655911099364409352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 107213658374184) (lf 13624500363) (lf 13624500363)) (node (lf 91882494649641645491191848) (lf 8855446045267516456984) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 114912858284177) (lf 1099000913752653832) (lf 114912858284177) (lf 114912858284177)) (node (lf 1666396741098692658) (lf 101166210285606) (lf 1666396741098692658) (lf 1666396741098692658))) (node (node (lf 10671546503) (lf 900825489529700416) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925158) (lf 7600833269868454576168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1004400584578973734) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 134153572876356) (lf 3375385) (lf 3375385))) (node (node (lf 15369314469) (lf 900812294115098664) (lf 15369314469) (lf 15369314469)) (node (lf 34638576082975) (lf 8855301941074556616748) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443547845) (lf 130856044576828) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 6789194543922755797030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 94568939913260) (lf 9002893914660080746552) (lf 2617368583)) (node (lf 59926672416811) (lf 756688308335345688) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 1080966173204283450) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192058063) (lf 8707800026287440527368) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 87420906365063) (lf 878304193461829676) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080961228892078224) (lf 7379472335485979164702) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 186924762071108) (lf 1062972117136277518) (lf 186924762071108) (lf 186924762071108)) (node (lf 974963) (lf 114360618450986) (lf 974963) (lf 974963))) (node (node (lf 7969822186296669536392) (lf 109962102505544) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511308769138242404392) (lf 819747499211669544) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 23623114840) (lf 122606955495466) (lf 23623114840) (lf 23623114840)) (node (lf 3162407) (lf 6272640672762163413028) (lf 3162407) (lf 3162407))) (node (node (lf 1035920284480454790) (lf 100065222246446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105015844192414) (lf 837769590141796398) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870068535266164902) (lf 1062977069569114216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 8560081977201117233194) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869319544422404) (lf 13087408248) (lf 1071971067906097212) (lf 79791760605869319544422404)) (node (lf 15906250925) (lf 927825091356901400) (lf 15906250925) (lf 15906250925)) (node (lf 1495239061920104516) (lf 1080973869248512072) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129722499121) (lf 1153022669206519822) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559503) (lf 107213927415852) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416606373) (lf 7084369466302363254814) (lf 12416606373) (lf 12416606373)) (node (lf 2023635) (lf 14161412144) (lf 2023635) (lf 2023635)) (node (lf 25502318652) (lf 17181311024) (lf 25502318652) (lf 25502318652))) (node (node (lf 1269909) (lf 123158389522528) (lf 1269909) (lf 1269909)) (node (lf 33539064487979) (lf 8265069178910537269288) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1044957720908464176) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 7010555471708161441828) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128485) (lf 864793392700719162) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441922736) (lf 1080969471201902638) (lf 140750441922736) (lf 140750441922736)) (node (lf 128108474212521) (lf 96766150443016) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342691) (lf 140748897353770) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 936845484885508144) (lf 1597575)) (node (lf 128104447385737) (lf 131951059927116) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912860231) (lf 864791189114060854) (lf 6912860231) (lf 6912860231)) (node (lf 15772246187) (lf 1153012773199069192) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 878304192522305566) (lf 1153051260133146692) (lf 1138699)) (node (lf 61027123585063) (lf 7600923333064909127704) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412365) (lf 1004396184519131144) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347121) (lf 96768029491236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220741) (lf 1008913531129298998) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 86869472280606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1004403882979688484) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 16375513148) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 864777999537930270) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8855256905078282829868) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 1071979319209607224) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 8560172045895129923620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 8781695110963702595632) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 8264852997332330070040) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 864793388137316410) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302050988) (lf 882780298319200264) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1187973) (lf 900827139132686376) (lf 1187973) (lf 1187973)) (node (lf 106114751766697) (lf 756691601904173086) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353737) (lf 1004393985898496014) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 114360350015526) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 107215269232704) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 819747494782418984) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1004407181648838694) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 130855843250256) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 1080956279210246184) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 17181696060) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 7010564480006927826982) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 107214867136570) (lf 1153051259327840312) (lf 10134560903)) (node (lf 33538393350181) (lf 7084324427007554584600) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769480) (lf 8855337980866691924032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957436268750) (lf 91268994875406) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 113810124955783) (lf 900827139401121836) (lf 113810124955783) (lf 113810124955783)) (node (lf 32439284424723) (lf 8855211861385427648542) (lf 32439284424723) (lf 32439284424723)) (node (lf 974937) (lf 1004396185324437524) (lf 974937) (lf 974937)) (node (lf 135805928259766) (lf 134151828045866) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2080595987) (lf 123156241842252) (lf 2080595987) (lf 2080595987)) (node (lf 106115288719529) (lf 8264979106917989695528) (lf 106115288719529) (lf 106115288719529)) (node (lf 9445746397716005191888) (lf 1044957720505810986) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326247) (lf 8560036937906308562980) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663461) (lf 9664299054) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 1008906378532012078) (lf 35738356228145) (lf 35738356228145)) (node (lf 66528037642281) (lf 1099005867393450088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 801734196187250730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 89620398587928) (lf 1071986461069115452) (lf 92918464454791)) (node (lf 34637904994347) (lf 6863008534118911098904) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028331806735) (lf 8855446071655795523656) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510795824) (lf 8781505941087655018510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936845489248256136) (lf 107215269134382) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443138213) (lf 8855256897381701435422) (lf 16443138213) (lf 16443138213)) (node (lf 1826967) (lf 14966784056) (lf 1826967) (lf 1826967)) (node (lf 25636487230) (lf 129754318340146) (lf 25636487230) (lf 25636487230))) (node (node (lf 1288046537603203086) (lf 774702708455473176) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11584834534455804051482) (lf 1080956277599633448) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1876131) (lf 1071979318672736304) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 1153018272636338212) (lf 3211577) (lf 3211577))) (node (node (lf 31339370061833) (lf 1008908580776837178) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 1080973869248479278) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 127552476479496) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309929) (lf 8560172049193664806954) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p27755 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd145958abd025246c4522836d0a3645148f9854907a205ac8e451f582d60f428f8c7e50aad45ce3a0839722e546c68f88b390a922cac55e8b2d23622cc28f8cb2d16622cf41a286d523e146c68d88b2f236705ac8be4b2b965a2cf45988345165646ca8e4d1c9232546ce5968b3d16620d148d9836d0e163c423cdc79d0f3546ce45888b323e6147c8d951f3965a2cf459883450daa2ce48f8c51323df42fc3f487eb104a47b636286e6a3d71b1459e4b3790821efe40887be965726b42a4854f167a2cb436a90e71666145c595856109e6147c8688a4501b6049459b841d09d21f4441d881b0d8a4312595cb3d0a2e126c26284bb16762cdc59a85dd083a1194374881b10761eec241864b165546e61e091b8a3d30d9c0a851e78dfa47968c48556a3c713142b25181907620e48c051e18786468a8efc3c507e147760b2919c8aa714442578552a3b713442a351d9815200aa8ebc65f1a21475625e8496a3a7047c0de51d1823a05520a3c4e5028d460636d9180a39f102479851cb8a9e472a8dcd1b92175473627e850323970f1c86351c9907620e48c251c7a2ee048c8e2c7ed03021d263ce8748a38703d40ac5181a3021bf28e0d1890aa51dee410877aa37f1f948dec8210e7546ee31490b0a36346c48dcc38f22f546de417882d0df11e663cc91b58fd61fa42ab5147a28e20e28d9c9ad02ca153c096818b0c06034c08a80ed02a546463a3919107c946c60949168a35f3c141f08ee8a35b1fac3f4409d824645a204dc09b001e02728d5c2af07cd46a6175838ca34f0e5c37b51a585d60e428d1c6490dfd46860ac80a700ba04528cfd18f0df946762a783c9027206328cdc5570fc220ec3a0883922ad46660158603826e180a8cbc16f01a6062a8cac54902f545662879158a3271cdc8c18148a3231fac3cc518fa2b61f1a8c6d0bf231745ec8c4c7e1230f20ec41c51858db60ea437e5183821a05ea8c0c3bf165545fe3f090bea2fb04740bd517b8db60f0437e5179879604e486351778a2a155a8bac6fd107245ce41d879307c5045608d8115005545c62048b34a2df152c2a48562a2db109422f516b905e20b28b4c3a302c606028b3c7cd0fd620d437b51658f8e1eae41787aa8f9320843e451638a12458626d90d9217d457e37b86fd22bb20b48adc82f1079456626d81490f8e20bc39c5157a1a606028aac12d02a9435e37b855721ae20b28a9c13102a945461758338a29f1fac3a3514d8dce452e3f487eb104945263a0914790761e4a8a2c3a7068a3c120d5c0390355450e32386fe8bab02ac32145d38baa174c28251418c36196a89fc58d0b0201840eb473d904a1fac39e513d8ee21d2a89dc5a90bf944d630a80ab04e2093288ad1150e9944862e79120816b02d42a347638c1a0a6c050823c8eaf173c10891168ad3015c14981950eae07242b4856f035244d489c4757832a1d5c3ac882710521d2c3b181a90ad644e23c6c8090f1944e60508293047944de34983ed05b544d6881874a8f471f7c3d15133a2261d2a0d7c195035d44c610681d8a25f17142f3512d84d20932895c4290055449e14080a1224d42de30690b6a25306542d281a88e9f1d3c40c878b0739449e0ca82530471186602586188ffb20643fe51258c1e18ea891c17502e600aa890c06703b51d8641d881a8e2b1d8438a911f8f0e0e7288ec5890cb51c4e389800c8e2f1c5c00647338e6620643c542bba2160aea88dc7310ee3209c3b8473f87ba0dcc1ce47258e4a1cfa88cd1190ee110662008418a233209c3c3511780ce075a88ac8290ed920160e981d50032160412747218e422012889c8270ead44462e685fc8fef15d439087f6a21f182c11d510d8c22184c2a3510b8eae209c3b5510990521d8a87fc207033a44240de85770af243fa884c00f0022075c2c0824aa20f1854125477582020b8a38ec71d0ee944160b58390882f100402685bb082d440e4138760a20302ac12550ff83ae006412547a190321e8287ec19d009a16ec0de4803900643ee40c874e8fe3168401a81ae8e331c643f885748c87186c125463f8c7e15e432150f58332015c14981c881d320ec3a040e781ce00640744a17942e43d4255849d1449285e87a8a170942284a87cc34f068a0d445244a8186920d4c54050f78956177485150f59436287c2528a10a1e7014c2e281c8a1e32cf42f08bc2a1df13b4275816921db02dc2a350eb8d7a16ac36550e98ba2183c33147af90221eba873c54b0a3a13042b0460381ae4342300c6030aee1802872c1eb03be3842868c165031535d62a690d09ae735d46b98504a1c70e0c17a8589049d438630e824aa1bf1bbc376859488c305bc015445b88c213bc22d4619880216dc20c46178c32185c2a350dd82ce05a401550db8a42056286cc7e30bd720bc3e345e98bd615a42f450d7905e1f8a86ac629186d11de23284768f83210c24187238e461f02869c4e70df943462128496a19f385c71681ef1c69198630d824e8cbf19842c0865ea19b1bf41c7c7470fd6210a0adc247049605ac30e861f0a8d05460ad84f302a10e361c785450719432e2e0860d0ca543262d585faa18f05c40c650c58a360d2c37350c3874e42ea860c36902ad42fe2848556a17b05940c650bb8252060285cc5150aa502a605480ad0a8d42de0cc829906e608ea85ac1950355) (q (ReplayFast.packedGroup 6 0x180e2a78602a1a3153c86850e183424382330c1a10cc1104620084108217134c08541bd833a06f20ecc19f03b1076e0cf81da848f068412345658a9615922b1c54b0ac515862a585608abf152c2af41d7833e075a0eac19f03a9074e0cf81d288db101423644138802104a20ac4010829124e2a684928acf152c2b3424f8342093a124c1a1049109360d0824c8497068412544958a9a1252248c54d0921125e2a684968933153424c42f583460bd20c8c54f0321062e2a7818aa18f153c863418d8a9e06320c7c54f031d44d60d091348eaf067c3ab50ff84ce43fa930c0bf01721f1e01581150256054a39dc7c70e75478e2a491e28f8f297c39c8bb91392146c1a9854921ce2ebc2f186c50dd6207441787c724a3494426b50bd8a9e42f2213c4270a09497e25e8bb3176210742048444a4bb153c30180b901da00ac09990d0a4b72edc5d8863f0c52396a0bfc17f0a4a121285cc515029a46fc85c522ba32e00aa39dcbb514be1ce45dc873b245546c68fb86e68e770d4c28a86c50e762edc2ef91b0a49300ec04a52418b561b2c2c185fc8fd31b44920473b8a2a155c3f187e90fca20bc3f588210f8e209439d83530d8a135c37386eb080e139c2ec814d00e2492422d51b1a3621baa92cc119023e495e05c802aa4ab15342128504a32f153c8cb5253879604e419c525188122ec2927c8350f731fac3dc524d8f9a20d23d5c41d08ee11143d587b2a4572ebc8bb87e90fca1fac41088250e7648aa925c0d301ae00aa924c4c3139148ae28d835300e6178c91552478986023c0a9850108bd49062899240a48b0d2436a86e6a4870cdc37b5241905a1bda91fc81d0dc548f60918180a477451c1f35239821a055291bc79307c91eb641087aca45748ac0a65235825a023c0a95233893a2f1a40cc6e910361d1e41d87468ee720643b95231876a456e36d86fc8f07456c3c1519ba336138426f90cca3c7152c8f14b858c962e12917c349245b1b5437451b1a362207a915c4e70dd148a61a783e6a44f177c2f18bc0a13b102484e5225883a111a911c19d061948862568bb0a3a70c348e9830e96730ebc368834f0246146c59c87468e3f00343ef871e8c870684321521f8246052290ec10d09b5485e36686d50a0a04c45ca52138a02054a8bcc6e90c8e45e441147cd8fd61f323ddc83b0f7548263689208a20f06848834b2f877e2cba904c6490d021c04900d18710191e5e0a491bd0f2d466627084df064545e6340880f9022203a8a4c2ab075a0f9a867c79307cd2cf6096854f031605640aa80d3167935d67dd8205219d2cf608b90d6967320ec3c9881b0e6e0f9c374820302992cbe0e08322957b12d46ba482d8dce0cde19b882c948b0e8c09183e3229245a2458d16b0f2920e628d91788ef347ac373474790721bf239cc8b1165e1ce43bc91dd157a058c59c8b3d0da20eec37e88430fd61d1c9088181024629128bcc1490e7a1b9a19bc82f10390cd619a8503066d45ce368850d0d8a48028b8c1230da244061dd90cda19a060259cc7390ef2477455e88b1165e058c59c8b3d166b144c1dd919a91631ce43bc88b1078a05ac175838d07221bbc8804b338a5e14c41c84b318d8a136a459c54f22f11ce659e8b3111662af490b8a4506a2048c39c8b2f074645cc8b449ad872e0f8a3a0c40907a63c8a39cc741135a1474599816b11662af490b8a4502462cc459e8351241205ec0868b3d0a36052439c882f0f8e45c426c49ada4121d042a58561166a26b2459c7410a9648243bc88b11166059409c90d102f626b408c811f014e4662908c51f24291d069048b31167a2ce428985570fc21f9441d88210e8220e439d9213148a0d449088abd024645a40a48b2f2437043490cc16b02f548463bc81392421484e59e8b310a26155c3f1882f105a484c59786c5234d484e0b59212a423153c90890bca42f1de445888b306ba0474909815102d2059c86b89aca42b04c41ae91d0a42748248be4b3b8da20e948ba4b35967a439c2628b330c022cec59a863f0bba18a47a247c18f821c02908cb3d241f0e7c906c6d10df948265988b3d0a922ce459a8513217e1b143f187e9105e1fac3e3882509ae10245999209148a0d44905c6d10dcd482659e86c5217e1f8c41785130f8e136c0868779026214841ae8154a40f0bac1ae830ea40b023c86d52038a961c148f1520189b61f1c3e6882f0fd6207441e88350dc61bec33386f4a3d717ac40e50d7810e01f40154b2d8a9e05940c5860301a603d408a81529657144c86b477996562ce42a48779157a2cb459e91eb237205748bd817b1072043441d850d0f8a136a595cb2d167a144c2ab87e90fd620943f1882f0f8e1b5459a86c509ae136c86286e708120434522833f1666054404789ac8ef31de45958b388ef32cf428985570fd21fac41287e3105e1f1c59686d5166a1b1426b84db0dce4314204810d067e2914599812d0a4205521bfc31f06fe1de48ffc82f0f0547f620484d68ec31d8418f477790761dda8c0c81d0dcd2cae45988b1165646845228b3d165a1b548f590c52302206a8d0c54902ca153c096851f217a43442b183eb234205ea8fdc14923e21cda8fcc30702f51d863b08776a3ef461c40d51f3883a1f4641d87d109d147c641d883922f546c641091f0a28b152c25f851d0abd2cae5968b3d1662) (ReplayFast.packedGroup 6 0x15242b092cb176612cc25c8baf176e102496284e317721b142ee91eb89ae47ac37152cb88ca08844e4851f0a924b042b0849b258a10745d784bf176e18a4964c4790faa1ec2963c81322f54b164e4822124222e54961c12922f61b6c274883ea58305740bd47198e321e2a41bc5b708211e163c28836a57f0da40a852bd884a124295dc6290de915668d68558a573023c0a852b788ca1f5295ac0470825140e2818154a567107489c4b858a1212a42048b84a563036401552af80ce076a955c6e11e192ed62f1922e939327245d78bb50a122ec425484090aaa1f8c2f592ab09ad4ab686e817aa5571b145dc52a9811a0542953c12d232e180c08a52a58812425a90bc5bb083127261108bb5242e023c4e452a3861643ac18952a18f7e1f9a94fc12d02b1485e110811d0442148490b849b253d485e2848bb90d8a0884290815102a60cfc27c84ff0a02485c22c86e7080e460285dc3b302c642ea3e3c12f0f8d4a7e94f8bb8965b04b4596529f8d8a1424110855524ee1f9408687ef02a6054427c84ff0a020cfc90b86e6a53b0474110529b80c208a294cc7bf10821c0294bc77909b54a561dd923ca527493437a52918f6611ea947c483166e1bea946c0a7018d112625f85490a3a15820a3c449088e13540a345db82c6176a945c05d012d4a1e3689286a51320fc09284e88e8b1efc3a2521d8d7e4872943c6470df54a168c386faa50702a4063528188d21954248527f8da21bea8b8d17b23ee431239ed1710e7a48b2864c5ab219249d62c186ca826b04d493a527d8162190a313c6270de949e61e0927922f5088611089c88c2f00ec0638019012d123e30b848f08d948b61a5922ca4a310249105171824a0d2c0a64a5f8da2479a39dc41d09090886110873b093649f452f9171059e2ee4362850f0a92439c9288baea4fb45c41108bb1176e12ac5d7927b8a92439a417c13b105d494692886d10f8a17ac3e49187103a20c437d86e30dea19142ec86230d5949e6421925ba29e0612928c6c524a145c6110849b0e762ed48b882cf176212a424f8baf176602442fc845b01fe011c06c84190aee16ec115822f06b6076a910c6c5217e436686c84d6a2e32ed41109221176d42d620484d908eb11d43dbc7b70f9512262448b370dfd2e1626c85eb0fc61552409c5271085088611090b5098a2edc2608baf1772177425d8bb3083a2ec42328629170a120c33d87238e46204a85aca5f17722ed428a90b524ee2ed285acbb904421cec52f925b00e202240488bb50a2a45c43f287ad175e104c5d890b508121c4479c526d828a381292fc1330055496e5d88a5f176a08845dc91710fca1fbc3f185eb0a2a496c0a2926ca2b313cc86850b58986497c5d74221a2b242d4110873b14be3a345dc834b172a2ee419f88d911b615242b084f109e649e43628f40a4f3047c08c83010676073c92b527585da042a8accbb514be145485a9277177142d6110873b14be05146fe8089012245645d742218e7642d41105181a3d6135a110cbb91e1208847468bb90d8a0c1c7a050b5a16a297c88a8bb8a2b32ec420991cea22b143c36284db22b217ac2739180a19b15242b050b5a4ea1cec52f81411e1215241ad90e717722e5421a8bae8bb70ecc86644358daa143c36290c5103620743e885eb086a135a110c1dd1e1237f4112821b0442024479d8ea91dda2ebc2ed80350bba42d488a82bca4ef1b142aa90d909b549d65da8bb914be145439d8f090aaa1f943f7835b24d62e52939c133021549c638f87d688731ba421c87d0a4df16b420a444388861b8a92dcbb90d8a135c2048baf09861c4492d526d94be2ee428d86c5241549ae36290c48887138c22152478bba1baa8eac7e10ab545c628d855aa2731194241513185fa082c19d512d85d60cd2887c7bb090543ce1cf91e6a1cb19241df8700a1c7191c2414b358b5a1042597c1b7036a1062540c42508ad20ee0318504905f04d40154829894218a4413c47509061eec3d8415b8342056a410c521248d207e0b19170902f058c59a48158db62cba39fc2550e7d20460d190e2901715348ea41ab8b4e06aa402c1a1100920260d0912c900f065c89c4801833e44c23fac34f15011fce0f490e48eeb066c3ba47f183e243ca3f5c199221d1e760ca87f0838f065c0e342e783360b9a172c19b05c90ba60cd82e885c7066c17141c9832e07220e6c197039908f60cc823c8473066411c423f833208fa11dc199047509060cc8240881f0ff420741a9832a06a20d6c1950359069e0ca81a68f0b1e743c245278fd6149a3d4c7eb0f511c5e41487168f3f20a43cf478990521e223a6c8290e991ede40887b689d3208427447ef9042207a3edc82f0fb51f4e41787d28f6720bc3d946b790761ada3eac83b0fa91e463c8880a8fbf1e4440047a58f221e92211c7df08451cbe3ef872e8e571f7c395478190121e0239ac8090e691f6641387d88e27209c38947dd904e201a35bc8150d6d1f6e40b86b68aeb1fcc2ba47d98fde15d23ebc7f50ae9149e3ee85268fab1f6429347d38fb6149a274c7d509d11ea63eb84e88f4f1f4c27444238f52108a38dc7a70845003638d800ca4d31b44880c1632201499e2e281cb832e072a932c16524c704b40c650c58daa431291ac521246944860cf91208ec706643b15117833e445a2eac1a10ba9))) (q (q (ReplayFast.packedGroup 6 0x153c2e4829f0392013c02b80eb19890b069c882b704a215341608d6f04f6354c6b9874b220642dc6bf865f0d0e36126b9c19509f613f427f84ed0356069c8948d73006a360c30c8ce085834e44128854d0a9e4d4c9cc874b22064e9414c90b70ec64e7466682c101cd4e962a58d650e164e8e1638706a73b153c9cdcb4107762afa9ccc19504a206ac0d381a90062166c2d0939d04ee373e658935d1b9d4d4e9c8854d26a64e649cd865f0d2635929d0c05703914e6e9cd82970a9a197c16482c3135d4e7e2a6868b0cbd4e7613b8dd8a73715342a7865f05921a4c0738cdaa73309442a6854f1ac6376c6dc82770b360dcc6f181a90c161d2c881823b052e33649cbc0ef01cd4d4e9c88251272e358c6dc827706e6378c30585a103521d2c881823b26a60a5c6a5875719b14e5e2a6868f0cbd4e562e481c88d0b1534342865ea70f4e1c1e953938a9e4c329c8c2b719dd4e3e1b2822ea70b153430d9384a71b153430d85cd0cc54e2e1ac833ca70f14e429b9386a71314242aa538785d60e529c2c5d10cc54e0e17f8338a70317949bfc7df0ebd4dee02e80e2a6f315342a589bd1376127c4dc4d138a7214a40bd42b783620944136827904e633d46878d0319f24de467f83e1056e344467c8d0319fe0f849bd42b78c160a0c33582b70ed6440c11d837719f60bfc689537b8c1609442a6854f26f64df415b876b220608f40508cbb0186039a9bec54d0cca197a9bdc28104fa32ec67885d1222d4de66818d0f060a344e3798d12a6eb15342a79374a6ef15342a7827f0516358c66c937581624dce03380eaa6df4dbc6cd8d6b03ee347a9b8c51f0ac54dbe9b78d7703f634729b7c1f30402349a9b6c3b907862b4a036c06d00ce124a9b5c5b504de1902401c8030c65442630682830572442411e510b80ae171414382b9221607229b4c6510dfd4d9e20e84a3090931d628f8154904312b44104c738942129463a4821894e12bc63945f38cae10ac2484105811e20840a985f30a02106422c40af820a02bc01553658a22156a942c511094619442ad92850fc1471626e84e5238a15529b1c84110861efc8d6848309ba15529b0c64721c61b6c94c535f8156093a9aec0410b5a113c20a535b8c2a16d4137863ca67b1b4499e5359858e196a9a4c5e30e71385e40787e69c0f385c0fb81eb0406381a70bd34903fa079470b5349a692382a913d2271fde3e441299020a44f489c12a825f1ed9489e7bd82591fad43c639c922721e22f529abc31326ab041c17a5353852208ea9a8c0ef01fa124a804c513095a4be27d5d07d201209647d54f779fa63ddc12c901a9f174d449a98f9904c63e2a9a9c25f04c241929a8cf772056099480d534f8b6a06f29a6c1e503d63dda0d7c78b21f606ba9a5c19d03423dc2374d2f70dd14d260f88f58a6171b449855347932212b44c553458a26155a9a1c4ad0aa9037606f80dd00554d060cf819d0455462e2898321a316155a0cdc19703360c82982d3050fc52ebe232864708f22ebc37d533f8a5e14c41c9533d8dce47dc37d533b8a0204dc249846b00554ce6309846ca66f092c30d86150d5d492e1438ec48f83194420e84650f811f5e993924b08c34c9c0c8818f026e1182044c08900fe00aa233c0a701c9015623284670fa21f5c02a8422a66b036c07f925d817e4972999c5e50fbe1d52998c171031d4cbe279850108b94cb621680d909254c460489310a6571b6c8f35257817e495a994c3b114f91e963d2840ea4e705b49395327826642f2992c16502f54c8e2f2807526431cac3ff531f891a1322243c465090d497e09b925ea1c712ac232841d21c54c7625d85648ef31b143bc531b8a3a13042b353198bba3d2298bc6290df14c5628e84bf0acd3ce62048f388ef31de426b53138c621be2988c5f90986116a987c25304c2097c7f8502384b2096c811530da61a4c3c1e183b915e94c3e57183bb17ad4c361df83b507822b92904c5dd2411012e0258418a6171b6c5465309a3ee1ba2983c77b107e48c2982c7b308f14c0e12c825f1fb91d1e3a38554a603153c1eb52ff8da24bba6f6cde90de637b297ec40909b14bee8c7917aa36346c437e52f98dce4bde8a58554a5eb0e44870838c8f6f10243db52f389721592978c271220d4bbe28692ed8d8a4a5a975c51d0ac54ba68fb9230a21344243b652e78daa46c491852e589de157a967d2cf08ad4b8e3908632a5c30f141758b32a5af0f0496b47478e8e1f8296fc011012d42d628590b4a5bb192438052db816200aa96cc34b22294b5e1e18b80a5ab0ee437e52d38fde4312968c0ab049549260309248a59f010420c52cd8b721b2a965c5e50ffa1e2a963d26b229642fa962c4ef09214b061dc91a2a53b47845c847198e320e7294ac61f016e092a8a8c4f309e20f148a8528f8ef620fc8bd4bb982c60eec8cd45f78af2092a2f8c5f10bee16525dbc60f0b292e5619a830d165b43fc1c64ad58fae1e8c20749c9a30e478246dc16325291e963d2875482df05bc06e818a91b31b44232841d0c8e4a3a2edc1290bb508861108b9515aa04b44e4851f11b2236c2a490d10ac22cb408e8153176700ec9464b95a53a2e525d8c82b0de91ede23b87b709ad2ebe3dc8842972b2ec411089c90a3e152490892c10ac22e545db850b175e12cc5d98465258d2ede11089c90a3e) (ReplayFast.packedGroup 6 0x345c0fb8d448bb707ac0ef8d2680eb34746bb81e51a69014602880748b4b0f0c1df8ac08ad32afc5a48b3f23162d3227dd39d0786153c1dc8ac28997132c66082a31ac5132e14c829719b1131e36d85da889f10bc263423da266336a11dc23d1ade0f6c6b541a9889e06a4146823a835306a46b8444f99b2371c1458d7e8583191c6f542bd875e0ea41d28af4857319245a342b783ae007c2ca42b58a9e2f941dd8ae6853f014c9ca423b85460a7c66293751a6906a61478289199e4dd469f40f3841e027e030804b8ba2075a003c54d0a9e03cc073400586f60c5c172400384a20b040018005272200c40d3874b22261d343b682b72206001c0258071054a15342a7809f0c364e1432f8663271a19942df822b057a0f641d681a91b960f5418a8d51038f014c0e541a98a9a197c9c6807109f613b4348845f035215342a580c3137a26ec4db86d1250906a606189c0813f000c688404b8a960ad415c83d90cca4df43868dea800f01c4152819504a209ec003809f0352071c342822b0476183c342854d0572199432c85bf00961fc4678423b8d0a01c4128854d09f6152c27682b90cca08ec078845f1a1220846398b7684774de42a7854d014e038c027860f0a9619642df81c9263e350a0e3c54f1b72352c02981c703920c542b7823b06de0dcc6e383d107b20ad20d4c54d0a9e113c2a781a91b72336489382b506de0ddc1b983d91b1e371c19783d08353153430785d11956196204fc54d1ac61a146af87f121d234c2003c54d0a9e027c05380eb00ce33c413e8cf4800b000c16082a527220adc2a6854f000e09ec002809f014e00240758c9f00ce09f464e409f8a9a027c87481a9198209f465f41a985020a1c698409f9ac60a0466c400584a2001468840098a9a153c89440058a9a153c34280051abe32b4004912919a90026342854d0ad243a46a240058b3606a43a6876d0a9a0012003c27100060b049c882510a9a152c055872b0e961d443aa874d22261dc43c687210eda001c04f80091966378c0518cd9050e0a2c6a58dc70b4a0af433286750cee376c6ea845501f6132a2d2c54f07b20f841ea83291b3d00260558c990cc20dbc30d854d0cc616fc32f8665270a028c0048cbf1a920a2c2d08d3f070634dc2d2877505ca33742b986b50c66353c30c8d511a821a442398d428b4b153c18a83d507b20e72004c36f050e0a146678383198e16940e5800905c516962a7831507aa0f6415e40a38a9a153c051409f8a9a153c6dc8ca7270a34f414380a31999012e6a293a119a9001e2a682511a220016655865e800709449c882c10ed6000c1388005013e169402580068e5706540d581a90b3616846e7404b81f6012a003c25105824e443b5800304e2001404f80070b4b32c433582b8800f0ae42a6854b0cca19ac3378007099611546ec423d87ba0f7c6cb409f8156068429c852905120a3c146809f047a325466b8ccd197e00ec2d0806103521d443c6839d06de4d7c2c5802b0ad704640bd423d8a9a153c073937501da3272002c2710ed609442a6854f000a0a24147828d013e08f407380f1000e0af211eccd70cd60af204fc54f07b2027c6668cbf199e0f841ea83291991027e9ba8cf0800b09c43b58251000a012e15c80078ce219ac6e9400584a200c40d387530e5609c43b58005085e001c07882b900ea19ac0288cd6800f15342a58cab099100161288cb680074e44160876b054a0adc128827b0ad6000c3a587532226440c3d1872b192e001401c804b0b4a334421e8cb70a9a153c6ae860d0ec608f4669809f000e4e549b98d4299a315ac65b82b900ea19c40038d5d0c1a08f265bc54d0a96131c655c66505711696038854d09f6152c276842f08b2117434c84c901e201d40288cba8097094400280390b4e188c3b58cab085e16940254cab84a232ac128856b057132ae2b5854d0a96153c3328671098e3574655860d0ec608f4669809f014703b49bd404b800a10bc207856b0096183411e80a501460ae433892c88097327c6af845500950016002860d1ab5000e0d380030351325e2d9876f808e10622d2c59b0cde170499981a88adb19bc2e085e48ad715342a7828305120a3c6988cc1089f019c05380ea8097357433882b8800b15342a78d5b05061d8c11e8cd1013e001c9ca93731a81000e2d2859b0b4e15b42b58597005a000c0028031006a012c141823d0eca1dcc2278dab19ce37441808d8b06ee0ba2227c415089e18646ef935d196d113e64b844f19d11dae0ca82510ede1dac87d91030356069c0d48003006200d42cb856b0b3616846e7827100960a0c11e404b9ab6012c66f4dcf9b9e37629ccc54b0e0d0b0667c82690581336e02b82a127290b069c88cf927321d2c88182c104a215342a78cdb1ab24e1c6e38763272e333a9c3c54d0cbe1a4c6e54cdba7224e643a591030a9a153c9a982c5058e0fb407391d704a235943b18cdaa6a7153c9c383d4a25303b407350b780c200aa6b9c06106750bb624f8746858314e429b839f05820e4c1348cf885830b0413482c1272209446b782711af616840d4874b0ea2444c3c082ec99c30ed41dd8ac085db02ac0d0824f0cc216042c58d7f1ae634d49ba8cc505464e7417681cf27250bb61cf84fd09fe076c18a835b067235ac17683db06aa00ac01d8043194205146704d738a9a)) (q (ReplayFast.packedGroup 6 0x80c64d423984761da41dc8714835317440ea40a3853633d2004c1dd199232f40fd81f919aa198464a4003851633e40018239051606a43b1800919e2079c67f4009814606a4135800900064e641ac86190ea1028e0018239051609ac0d48763001214e429b828d0546028c65f81e703be4e4c6648cbd05ee0e42151d3991b95028e0d4800304720a2c3b1828d0a7214dc294939307220e4c05880a305460bf490c428d89fa13fc9c541a98a9a09ac004865f0a7214dc2a5870d03521db43a98deb1b9635941c9829907ba0ad2135c28b0472000c6668d6f0d0a18cc3a98da7051a09ac17d46859ade1a143958d968c670a2c6b78239199a000c0ee8359051a1864319872180ce074a146c0030a7214dc6d3939307220e4c12182f726ea028c151426b850a09fc69e93751aad00261458239000614e429b826b0ec61dac0048cbf03ce077c6648cbd06b20bdc30c8ccf07224e4a004c76b000608e4145826b0ec614e429b872100ea0024146835905ee18641c8939316ed186617b83590a7214dc2a783eb07ae18641ca472180121dac0018239051609ac3b1878d0e421a5c64c8b4710421bcc0f48cb09933000c151828b09fa13fc17f833b04da14e429b839526020fc2390c00305161c825a3cda303ce353a3c6c00304720a2c13587630ed60a8c1818d128ed7000c11c828b04d61d8c6628d350ed61e3465081e303da34746b583051b0a360c34b86f31af51e361458239001233123b5cd351aee07c40048ca08ec733e40ee87630ed633542e781d503ae0d640308cc903fe32523b5c1dd0402080c6648c9506b21d2a3b1c1dd00ce445c0e985cf06b2342c1008cfe851b1e346558cac84d70a2c00181dd04d606a43a987630eda2bc45a3876b222e173c2e886b101ea2ddc1ee8715051a4dda5bbcca90406370a5a3cdcb07ba0a1438a4af18a961c2a3c6c20303fe366a3b5c5390a6e0e4c698876b1a7d1db63b181a90006152c9ba80b101462d1c15147638a961c2c3b1476b86e61da63b4823b875a08ea3b4c54f0e2a0f0c5804763851636123a9c28b0006152c2a783d326a6090c9ba80a30e1618641518d351942078c68e42a38546077c0f48c9a854732740fa8d1683530a2c11c80030a9606a49a982a3168e1daa151d3530a9e0f541458239198a000c2a583290e1632fc30c81df197909ae11c854f0a9a09aa0d4ccc5199e0f741518715050a06a49c28cbe8e2b153c15a8b390e290a8e66785390a6e33041c9827f05690a2e11c828b0a9e1534164826a851708e42a5828b0e1a3452145c54d0a9e0b1413542818c8e2bb2135c0e7197508e61358d07047209ac2a6828105460a2c16391d68517153c1d683b907860efc5808b3915ed0a0611c826b0a9e0a2c59c82810e2b176c57383a915c5176e1d783c117b10a0616282810782275a140c54d058e197c2a78280851715342a7823b056a0b1416389d90cbe0eec140caed15e2191c688423b8a9e0e941d78ae4847309ac00182510a7214dc3c6839305020a2c6b88d6f1aa64e4c1b980a105f608e411d8714851709ac3c682810a7214dc1c9800305164e4c17d823b07e20ad217dc54b06b21c2c3b6428b84d6000c6d3828b1a7e079c0ef81eb1b3234946e183051b921bcc6e58dc50d2e4e62145c26b0f1a35646d38281000609441458dc70ec61d943b487730f220bec6e486f31b9637149cc86650d2e1a746e18dc108fe432a17dc1dd0bb61dac692830705f607dc0fa8ce51b121d4c0808377062a0b8a2edc4fd09fe0c1417f833919310a2e6d3800303ba153427e84ff0bb643a42e88dc503aa1bcc6e4830527050a065bb828b050235625bbcd71052e354a3c6c78d0a962ddc65983590e1532ce659800296ef000c5bb8cb384da1daa655c2010406328a64cc1dd1ae236640f381ff040232625bbcb771a2532663a98d3e96ef1e3413593990006077429c853706060be41838391100a01d4319869710424e4c6b881df1a491e3613580c9000618643b585db03521db43a88d848edb0d641ae8b390f1a1db259cc5390a6e46923c6c54f0f1a2b9c538881f17f11e361cb8dbe8edb153c5f28ae517de2ce4537426b8006152c2a7876d07aa4d4c3c683290e1618641358d511b0a077c69746339a4635bc0ef8d3c84d71db49a9854f07aa1e342a5870b0c320f4c175836f062a094413586331a5e0c1c6c98de919da1e7489e87748f1b1db467f93530a962ddc385878c98e731cc10281f91a4d31ce65681fb19351e36001854f07aa0f4c17584ff09fa0cec0ee8d2f03f607e43c64b778a962d1e385861895eb09b4185476d9a2a0fac67f80030eda08040ff81e703ba1e3467848219a921bcc6a7478d99321984685476d9a2a0fb467c476ba6de1e343b68d6b03c207e43b5478da6de077468e8d1f03ce07fc68b866119351db60ee81df03e607d469c866119451dae0ee936f1a6a1984650475580c2075a3a9c1d503a6173c0308cac8ea3077469781df03ea354465c874b80c2074a395c1e71a791c860ee8d851b4a07fc10081e7197237843308d508c33000c13782670c32354431983051b0a36940ee81ff040232e403081d70b9e3782342c1dd1ade365c0ff8201194e36c4330c0610b9e075a319cded1b7d18666df8d8503ce37b41828da48bb7176c13d938d270a01d22edc54d0d0a43a403ac0750bb6) (ReplayFast.packedGroup 6 0x203203cc6d122f1000603c800100f51b9637284df0dd5353e3238701166e121a6a5d1810dd535260b187d4998b14346624d4586d24aa244ec0c703621af6189830b0d7a0bd244dc89b113a00aa6a1c12f0106054a049c093257d35061d283971a6934fe36883af22bd34f628985551a731f8c69bd16b0d8a1bd246cc4a111b134d636886c522bd34c628e84b30ac134be314863115bd34ae20487789a53493426b4d278976158427784f30926150c0c54103826e040c01542b7833e0ada692c1eb2215348e28892508e7b146c39e40b38a5a02ca68fc12924f13476288924690130d9440445db8786176a68cc5ab2221345e36d90e49a2b18549b54d1384a6408a688c50924411c6e28d922c87ff0ffc38d442387fe108a687c549263932ae1078caa9a1702c412341ab86b245420cac1950355342609691ca9a0f0e949064683875e466a247c553095e1f9c407868283a30bac0db81b503a102ce059848e904f1194413482988ca20a267fc31306161af43654cf182e2062a677c12d02b2465c86b4ced88ca4d9a674c397262d0f768d783db07ba3b92673d003206e095483a4ce5802e163c2be811d2552030c0de86cb0625258e2c2857d0bfe2bb42fe48e391c618a431888ee91c7258c31588e299bf0d9c1f84cdd907a33668b586f499af18a466ac4a1175d334e1dd920c99a310142c584030b0a12ec65d4ccf8802100c2c2857d0a3a130422b8459012217f2664c6f10a8d331636285289983428c81a866b214932fe36887469977196c2484cad8cb61262653c21703792bb62618b768fe7381c57687f31ebe07d470e4c9f8802100c290845c993b0eec8ab437d8a8a14bc0bd43798eee1f54191831f06f20df40f18f6699370d9416683f899334d7c13d4c95992a127c254894c992b2574251894a97d3127c232930527112dde2008403011e148422c41058a420412576ce071c6a3dec0f18fba950308648e949cf84321e32404c1b1057e08ba3abc409127d1d46130825b202a3f8c30cc0ab1011074619a81cf03a2448c86f83908a6f06c4186446b81aa11ac2494529a526136a27ec4b5150113ee315867e899715249b842fb939e033c4e142ef8a2649da160d18924610a3628d92e924590a068c58b80847708ec1408d5704be3462140c255193508ee6b78d1d04b2354a11cc00f0032031a0d2c7690475028e2d98418813f340c1318d0e80131b145b5400786ce4742001c0030a9a14e429b8cc5013e0e7c1c9823927260d64146800700120b34165865f0996028c2a6865f0a9e278c4ec837307760a046dc40a38a9a197c265854f1ac6278c4ec864707762bb2004c003013e14e429b8cc5073e0e4c11c939306b20a34003819f09fa13fc19c82ef199213ec0518009034a355468c81f9195a07ec64f8d5f227e1d420d2c5390a6e0e7c1c984fb052e0694160806103ae173c17d837301f2276217dcd971b6207ec69142c18c320b0412c8ca703f2365a160c54d1a4634ac12e83731a522fa434d864717d9028e04f85390a6e33141cf839304724e4c1ac84fd09fe0ce429482fd02f5001e2a6854f000e039c16584fb0146445c3ab8577037a1862051c54d0a9e003c00880ea813f027c65f8cba813f027c662800305820bec0518b7685f70b0417d809f198a4e7c64c4b779ac636e4149825904ba352c6958de3040e31ca17dccc519823564667854d0d26197a160c09f198a06946888d15058211fc32382fb0d3e1aa46e98d5d04ba36b217dc09f198a327400185390a6e278c5fb82cb07da0e4c5bb8da6858332742a68bf307da341a0d2c54d0cbe4e7c3498c98813f331464e80030a9a08840d283e907da027c5c589c305a2197c1608b8e813f027c6f5829b1ac9027e2a6865f059a1a3c39c809f05f60a4c6aa81ef1abd027e64a809f0c310bee6a8854d0ba233420d2c003193a0884662854d1ab2069469282fb05360a4c6e38d3f0ba2081c668c1d70cc6003c5a342fb8a9a0bea0d2c003193a08842a681a519a20bee5c589c305a24e1c17d8b8e99a3000c64e82210a9a0a6c1498dc71a7e197c2e882cd0d1e198c39c913f03520d6430c4ccf8536371a662c003198a18549684cc5998a14a429c817b0a6e000c055824707220bf46838cb91993000c2a78cc9159e4b5c1dd8b3917053326001854f0786332459c936c999b0bf41c84cc98a9e2b3c1df8ad0998f19446354af195e23452662cd1519830fb45784cbf8a9a153c9cb4cbd823200aa65ccd031a1e09946774cb784960e52659c1a303420e52658c0ab25e132b66568d5704b636d2656c25904ca35823f8c1970fe1327664e8d14995703e492442a380c2025211dc23b054532a62c0824a994714e429b854f0ed60e42650c3e7228e1c0264ec3d915e1326e1298d22993336fc6b2825d1bd1325664a8c991a4e07846a24c9983de07ec68b4c959a72366c0f28d1e96ef2ddc6e291351ab209646928c73808a4d3a5bbc25d04ca356469280ab049a01145a3c5790379208605582468f1b16bc3b6c04503791dae19483d48ed3173c0ea47638d6a0ba23a9c3d507211d462e785a9056d1cae0b1923c8e2b16bc10f8685807e06f2319c2eb07a918666398d1f194607f46cd423b847632b40fa8d26847707dc11d42fb8c8e371a15ac69722750a8e68e8ca103fa35da145c3bb182909ae03081d88477)))) (q (q (q (ReplayFast.packedGroup 6 0x378e16883f09bbf2a541dd920d107a45ac6cc8a670186263a416c137012620b41ac8ddf05a2030c8ef83f1073e376c3628ba91bc348343188cdc9bbf207c6ef482d8a3627c416880c3173a378419f882c9bc30fc41cf920d107a45ac2e14ddf888a27fa6edc1631b9d37561cc82331fc520b636886c5105a170a3fdc1cf005504de09b809323164b1c4bd82d1018628c436a87fa904b1b1428990c5103a20942f5916b235a155437a847309ad374e1eb83f09ba314b42a1817a95eb2bd41174dcf9b6a372e41e920c9b9311bc3e684d6826f04dc0494c5f9b320e641198c5e98ff0ee43a34b858bf206c4185832f045118d631a859495f320240d88af5a536025a21cc1670269051e90783f0826f2bd409b8513028e0b4421c83590f5b303c1f8443995f212a43d64147826e2bd44cd84450da2144c2ab87e1230e051c63f8a36828f144c2ab87e50fde1f843688dc9170a051c0a081450871372628985570fc2461c3688b0325aa2ba2596c35923bd2bd628985570fc645ac39985c31a462cb209bc13706b22bd416883f11b8f0e7c52fc51314bd371611983991da137060b18db49ab335648034c5f8f0a0e0257ac4450a262bd44ce91e518bd36661cc931298bf1b4496a899895eb144c2ab87e1230e1b445dc8c5e888b0d641e28af506b20f142224b2d8a26155c3f1916b0fc2461c3628d11241a1bdc2058db506ea2cb263fd2d51465317e37e83c313b12cb63f287ef0fc645ac3f091870da21bdc37386e30df60e741a985c125952bd61758af507191116175838d061602ac02280c6826f111409b47fb8a261b142e1882b1062461c3f7920d0dce0e7c19f83f08fab0f5c1fb45c38d8a2cb2222c5130b86155a09bc445098610bc06181368f5b030c3d641379d1a1eb439986d1026d1cce36287328f5b2b443c4c6311a7904de3628d3d0faa04da222c445130645dc2e1c7e322d61b1468884730de91116368842f1336260c5dc86c505de34f409bc6310c5e04da0a1c36507e104de28985570fca1fbc37186e70fc645ac1a9814309d2170c2f287fb0f120e7437b4093812604dc2228c6d023a49946cc84a918be48d45064445823a1c1c09690d106ce2dec8aa83f901da017401d80a70a42026415f80c6828f144c25485550fca46f43d68c530812051c22286e109ca42e209bc093026e31b45518c7f258e308a6d8c0450362031a6ccc513073e32fa63fc093027204dc6368513217a303e1cf8a5e97ef1b546954b25873e0fce8c3920c826f04dc55b91dd186e1b14862881b230e48341df8c0e826f1b1409b410382ca42f40c780a7020504de28991dd0aae0fcc09b81330a26155c3f287ef164a36c405c80bf218a224c44a802a964b27cc862899087e71f848c3920f2179024e0498c6d16261b4428983f323cd1cce28985571a221f5459587e3081a17ac8b58db516621bd40af8631073a1336399811287e70f0c5fb409387e6024c592851318fe133457f86c518a62c646c5c521242931fe2898825235a15542548b191352311e0478b7b823a47a2266c5130d8a314c9228b191abe2b2a107c521041d024e08e836702a2024c90a852103564ad438383f901f213346238c7f1b16102484c420f80760fc419e80f9041e018404c4093823a0d9c0a8870707f203e46cc8c3722f620f441f850d0d8a17ac3f784d7248a10245bd809318fd36d68b585eb0a1a1b1426b8db50fa5339e3188ce698a712a420490d90aa90fce1f98a4118a62bfc59283590e0e1b4428d91e7073e0fd2629cb25258e29021f9c3f3156e37041ac81230e0e1b448808c53078a0fd26e1c495093210942664dc1956e30dc6dfc6c522e136ae08692ee9b1f0e6478d4b2d8c621bd21f9cdab0a26155c3f185eb1b722cb438383f31b1d1f5628985571a221b143ea4b2d86b22cb438383f91e223a5407c926c965b1c1c1f98bb914010fce1ac83c505d60fcc19a8b2d06151f563f1916b0fc2058c3ea8db588e21bd26d5cdb51b5536e60868b309b6b144c2ab87e123e236c6061863f173e18c46d6c7071e9d36ae4c892c713e5369e03081da9b4b12a43a34d439a8649824b1c521011e350c4b181529b4706741854c479772311c25491ce885310a444e4d9f8936176422d4bed87862fb26cdc233070136668c589f29b2f0eec3a3435f86be0b2c8ef4d93a43e46fc8bb4d8f956e205c54b4d8b895228a26c4c0c525591c8e5548a730c52033c3914d85824644026c1c5dd0bbe26da391c64b090e1c8c33f4ca1855e1b4432483ad1941121e32584869aff22c41f24d7b801e00440704d778a3a12cc8b64d718e8a12126b7d1871ac935ae09291fa9acb0ebc9064d63874a48ec6834337866e1bd26b0cf7d1a263f626afc11d012535761ad81b1044d356e6ad8ff9209a0ddc8324d5b9ab63fc41b88fe09ab70dec1b9904a9ab33f94370900c8183100c2678504817702ec060802a965f2cbc1174d4b8a1a352a3e3c4f30f8d355e178810b8256042a6aac4eb09f20552281c4f10a05354e097806e92c7258c290808f017e49842bf8587083217f49974d518346067c19d4c9f89de484a4b1c08f12c6327a44ec45f08b216b62d68418901b017401d809886d305a40b3811d06d2054401d889c8dd74014827837720f113760b381a305ea163c86e407b895a128451140798c8e01e434084dd221e) (ReplayFast.packedGroup 6 0x382378c5790af61bc26a4c6d1241a177c984406b83a6075403585d2972b05dc2a34b318a36048c0a54a8b816e093a534c25f1f5d20e630a824c902303e4226478789e213cc19d477fa3ee4832399c38304f5113638383f8810b1134937402d805a021435dc10d22e50cbe1fa81af873e337209bc63f1e9d0216042833f01cf043497f4085810a0dbc1ec817d026e039c2e3850d035e043417d8a8a810b1b141ec817d026e039c2e381af021a046408f8f0f010a0d4c3bf408587b205f409b85c7198a188c05e8d49057e06c41f88aa904f60c342bc85810b1a162c408832f0056089c11480850bf5171e38282c707f1039e08680e714d20f643c3836f0b8d0bee1e291df05d62e52073c1af07b205f409b85490e0a480c979856507f21a84353883901ce1b8483e86f3215d039e0be80e721620bec74041af860e0c24180811f03f21afc1ec810d0d7614347af8733017a06bc1b78da71517171c54592fb1661369e1e291df04d20e320d7c1af15520afc3bf83531a9106be3bf8123035d363e27884f306712aa6127827a8e671e1c6c787fd071a0f143688a690e662aa26c7c3d902fa04dc2a487870172363c8ef92ff14d20d2c5544d8f81fa159412583ed07191e1e66286310f0e2eaa554caa9173d29a65348aa98c6233123bfca9702c61dfa3fdc4f309e20cec6a887fa8d770c1c08f81f90d7e0f640be81370a920434382920325e615942b183f907ea13ac16382cd0d420e7c35d836f035620e42e38cdd0c621ce41a48a5a907305f4073905f1cee0bee31882fa8d7720e435d86f0907315242a581770152151c06384bb08d906be368883880c70f0c66e402d805a06bc031862910652a1e1dd83c113cd20ce19f82b98d8a0ae23dcc05d01291d363688db880c70c4c54380630e471b143148f4c835f1d340d745979d263c32031c2790c7d00b60d785490d7e05ec0ae806300590ae6368850d1b7107e62bc85890d95018e19f850d0da21b9c6da881c805b06bc2a4817b02d2059c2db8a871ebe1afc90c8da7005a49045f68cff0e9a15dc2bc857d0afe165c314872300c60fb47a740638a92486430c8629054a05ec0b483d9155207e49ac8d8900c60ae42ef907b2126401c8568373053229ba15cca4b148e0eec324909480c718a474983530136018c28e8d3108ae126c37a883510661ee440784790cfe119415c41f9818e00ec7498d8f0bbe3e9c0fc8e589b1f1ce4525839907764192554d0531d2e414482a905d1fca3e2401b85df06e606b412c874e8e470a942a4817b0a8649ec07e80f90ac243dc2778f0d26a23a4c55484a10e452fb62dc82730ed91dfe54b8a7b1b6a1b4441e92d48e9b15240bd921902ba2a1c6e783bb17d900b61ec81dd05960afc063802d008a00ec67f830b0af6165c17a83151b1e18a47868e9306aa1dfc3a681ad1d593a4e74881451c01363e74986311b1e2802749cbab103e29a2746d119073936c66d88cff25460c2c114857b065e0bd26d3c3f1073e15240bd815d1b9d1cfe13a863e84e308a46d3822e835f0f640be84450c522a1c746904b0d8a3d54362904b1e9a0fac1f786c5209618fc64b827104f2094478f8f2d1d5e3a4c79b8ef51dbe00d42d381af0e7d413699f9218a0973d7c6d6502380761dbe13487fc8b6f16dc3b74f5f9ebe37aa6a4ca55103e2d82198c333066214125d8cd4917613a3674683d902fa11143148a8707f23f847a74cdd99ba48327f0c2770c7d3f6627685469ebf15ec2c486389d1b1c1c543c3d902fa199409b85490e0a05ec0ae8e8d067e2a1c36286d50a1a3d7a7ddc6c50daa3d7e37391f110352a1e1ec817d0cca04dc38284490a9215940bd815d1d1a0d64286849b25e63d7c3628a830f6e2a1a7afc3d902fa199409b87050a9248640bd920302ba3a341ac881f13cd3a361fa839f1b9d381e1b38b7b0a06378c67280b907ae04c421c88a99aa2435a09bc137088a0bbc4544de988ca127c32893630e010bbe08682ef198a11cc68848a9947e1e2c57e88ab115228fc0868de9078a1b4408c811f06b20bac1c68335198a4bbc318835315ba2b2412187fa9bd328fc28d810d160e2cc43e291870da237a26f6c49f0aa911162228137021a45ec41e85eb1b7f1434598478b8daa04341a592ee8e670d2c0948838888b04dc222878b0e6536e619b86e68ffb02ac06347dd81aa4ac23c5d1770fc617ac2898db8888b024c2228a89131e0b443c38b2d15291e1e0b183bb1b9d111609b84450c5f0dbc08685c78da2048c28d86c516624bbc66287c50bd61f241a9862f0c6218948c387d1103a20c490686fb0b8e1b8c37b83c3073a1e2c3c387fd0fba179420e8652888b146c0868445241a463c598444587760f0c5f54137826e11146df8a3f134e030c56e85c30d8a4b4c4184dbf888a04dc6df917b107a45ac6f6898e899b0e7401b84cc9bdb030c2e18a669bd716c43654b8586961b543f7877b218a0c7c35f82dd061d20b67fb8fdd04be3dc2222c1370126111457e882d078a0bac5999218905b2c1c1ac8a3f0a3620b46f5839f0da2483441e883f22d61fbc6cc8add058e1b1437386e306a617645648b85101200ec57c4deb86b237ac16383f09bd71b445838add1b3220ac8c38de9a5aa2bba416cb0705a2030c1f88add073e36648ae920c888b04dc4168a8901260d646ef8445078a)) (q (ReplayFast.packedGroup 6 0x158424d90e70892357c6988079069e0d144d840798a1a21ac03c88131d2e11942ef89ba80f327f44d984650566177c03c486b944a280423288128e27102427e417f881217740bf46dd8a9246ca27ec50d09ad110e08e9206884f1b74213442184da1ff2208c5b3082105fe28b8442824f109425b889c819b0334093817f14521b14872417f8f963c3c0939101023a03346af8962824f00b43e58943128a282c87490f6819b00b43e5813f1e1e43ec8808521221621ac43686d11aca1434362883d107e210442190cb0bd636d43f787bf229e135c26d815f02c21b8c203803708e6044c2ec873109fa1c4c5118127084203340bf510b823a148404784c3193e04140238458a203285406183af1a6a0e6c5df50fb9286251450590f798ba023c290811d1a853c3e01687cb21d2145c78750ed87364c4a874ca0b0da204746a28b690d8a10242f18baea1b3118c3e94baf8a1a47aa409c163102522361e990608f9700b45d7888c8887135c3e585eb0f5e20742214e998bbe1b92458c3970746469c45883e288db187c2364baf9d3249ec5d781d10d8a43644c890e58c52432a86cc6c50a1a49ec426851d097e1b441d78d411a6a35944c2839b107a20fc0b5897f0bd61fbc6df84d70dce1b8c0868407068a17644c18457018a02f409a862ea1970ebc66e50938812424a74ccbaf03a2143474c89891e1f102436283af1e1d3a6628681d101863a643188a6114b20eac20486c51e1f48348c784d69d330ebc694c6c519b92fde8c38d06975f07444c38b6583a249ec54d851708121b1426b87c5230e48341e18a70942727bc5fb8a128e9b147421284b308b118be201912a83a334a40e8835102d6048c28d85491ade464a0e8c1d10c5e199428e927b0a921c242af849b09661b445048629175d0746694862f0d76199438492b50e9a0cfc1a9834b1d3224ec49b8b65183a18a43628cdd05d60e7c0e8830a9d330cfc3328f0f081218049518e9903621c540a28e548e9b146c31486c50e9942e63178665018608843168709026d42be40e920a8c5f34a40b585490c5e05ea852c3c313b5427616c8ef0a13312cc212851d259e35da694cfe71a51424e7988b351e7534a6849927b1a52030c1104d298a36207c61e86c50b86102469450958fa61d0a849c12324d227da82cc35b20b1377e25d932c9883094c7cb4c21898a1c22447d0ed02b522366ef8c21111e22340168aa11882299c28686c520ba2a2436a8345074e04a437392970ef2206c01b80e90fa206040c2805980b2057c0b0800d0e6a044a82ec6c505d61b441d7920d107a20fc2f587ef1b7e1b9c086833f069e0c2c0d88a529883377c0168c2115420e6c318905d15120d141d38c40a0bb0bac36883af19ba45d482e86bf067e0c3a82fc6d5068a1b9a82ec10d20ab36fc36291669bbf30846ef505388ca1f4a811c3130b6233fa7c4c6c50ded31061cd8c4098433f9c6104c418c620f8c3cad1b70f2930860169023069630841a98b69067e31041758f890d8a483466e883d0c6217ac11081b10616413e0868dbea09732c4319c3950c660e4a811c02d0a361b4436286e71036461c7c4920c988300b440f8c408e3f1c7c3ae4fe786a2146c36883af07e6206c8f64fc3818617527c4c3c317e9204e4098d069cef128406784868e8b128406781870e8a121a0d7c7bf0f9500b601681af0a92147c908811d06ce2dec8d98155232a00ec09784dd061e0c2c0ce85b921ba163c3654de18ba607626edc57d0b0a17f2664c5850b1e1b7c0604cad8b1e162c2028cc88bf715f42c285fa844f089c890822e8b0f1614201858b080a32b21b4c11d1a8a0da2197c57f0b0e17f2114c57f0b0e067c0ce85fb045106be0168367023a06bc1fc8b7b07b2376c0498fe10c520cbc82f86bf0dc20c4c8578273042e1e32197c62906ce0cba6edc02d023a06bc1b383f916f600ec07c876f00060fd41cf8d55059a0b1c0638019014e0264290921500d61b146ed8de106923f9c73b89e105263f0a6f0cde10e71376e6f08b9c9b97143494b4db1801e031a6b9c4990d22124a399c0a71fc906be0168367035e1c1a266c52101310cf610b8bec835f00b408e8b7b027e0f640d7836f02d6355c19e839f07da1ccc18781a3155235cc128850d0d8a483441e85eb22d636d46df84d70dee057c2664d738d8a35ca554cce50172435a399c11d067a46cc297816b15521ccc17f826d07291cce67f830b0c6e1cca554c1f90d7e047419e839f236614bc0b58d5716f62aa46b9ccdd0c622742554c16b0076339403e80b90056092c0d18394867b378c7c441af8d8a00b408e850316f600ec0be8e07035e0c3c189833d07ae0e7c01692150a0e14846e585eb1b82135c2048c44867b0fc416682c7018e06f400c80210aee15ec0eb82f502620cf20d7c17d005a047470386bf20460fc41cf81af19ba188c1eb811d017a0fc40fc8b7b0076140c09892150872354455485211b62007c04c4aa9823a02f45bd803b0a0604c421c8aa900560bfc6b941af873e06bc3188ddb1751408e5bd811d00760b341638bed018e33fc1858019004215ec04c8d8b05e93f9602e80e09f130fc40a8902320993d7e1b282bf07f1013602692169e1f177484e4eaf88ca204a74bc6d107762062749d28f07820c7a22ac4550c013a060b382f49b9f4d5c1864da7814e) (ReplayFast.packedGroup 6 0x42e04384c5027e016440f810b05de0cfc1a990b9127e2d9c2a482eb10261584021811901721fea177c059027e021c40f886b02172d9461f406d8aa201b2066c6d107861bf2043c7e900da033417788a912c2257c08e80c31a8a2dec4088bc716e2021c03e8aa901f2312c1cc90dd026a042c1f88163185a0b741cf86d502520d241bf48a98fd20d9c17747e980b201b40668c6480db0bbc08e806d0fd20bbc0b592190a5e32cc408c36716f605cc55447e980da0bbc3f4836710222dea3f4c17d1c0d041621c81048f1320fc22fc7ef0dc504161ae813102a2140c454406d85de117c0b5851300b204740618d45243205cc110852d0a5e32cc05f80b90d8a1fa40368c1f127e2d9c36a81290692491486b87c702fe1de440d81530fa214842188c5880db02e405f851318a61e2424d849f00da04144b1406d98b624ec01590d701b210b40368d528fd304741ae8b4688bf0bbc02c8513023a030c6a282210d8a117c49e893f187e2d9c1cc86f7106a20c48d687ef0aaa491424d8c1f06ba485421c92b902a213bc62c90d7094611ac631445f8d8a047406182210a2618c462989431a7a30f424d8521011e4ae464f845908be0cfc4fe44458a2605f422287858c5212b42aa8cd90fc510de11983990c560e043c286f8880f0e6437c42ef80b21fa419f8407164a14341778aaf153a352c3628a850daa0d2452882cb089a0fc4597839f154e4b0c3a38431086e2eba177c05902fa03346b780cd164a143420387e9067e01643628c5315360bbc3fa8a4d165e35940494b2f812217e498882cf165d0bbe1778b46964b101c59280c3152629d45318163076e08cc1cc86c507021e1437b4b25880e01640be80cd1ade033454789438a261b146e087e32712030c11086311b322ec46e48834880f1fa419f834b06a62d1420389431a9630b45a9917705961f8459283f0928701646328c1f22ee1f8c2f58c20880f2d143f4805902fa03346b780cd22ee1f8c2f5835306960cfc02c8c2116a2348c6df8d11183a051420389429843413c5a3c2eb02d6030c90c830f0a5e02e40fc8cb6968b1fa46108b47168a34aa1f9cdbf07e61f12695c0c30172091c6258c031b8a2f1a5a2c353067e45dc3f083f3073e0fc41658b45076e2d725a3c05918ca45dc3f1916b00b21b145a34c218fd201640be80cd1ade03348bb87e30bd60d4c02c8dc11a22348c6df8b59080e30f40a28943a62202443888e048fd301644a187e90a1a308454e8d4b1e1d30860668a238a1a364a3f4c94314462abc4a187e91447250c02c817d019a35bc06685131aad250e02c89431446308469586c51a9645c46164d4b878a0d6469fcde30e0e0fd2695c51b1a7d308628d8d4a9447250c02c817d0186288c22286650c5218fc6d64a238a36033406180591446348c9638dd51839288e28d80590e1634aa4a1c943144636e44a18d9f144701645118c20968f030c1108c3f07321bda4a1c51b024601640be80cd22ee1f8c3f2916b0fde46f4061814d00e235bc5a38d2312853c3e7dd8a849d2f0d94165844c9bab048c8bb87e5237a053403887ef00b22d1a6dcc0c3185a312c5e386c50732490c8624d9fa2ee1f843f180e922d6030c6cf90bb17320e647c44d9fa58e305a6c9c6d10d8a1de40bf84731b711fa60618a9314c61b141cc87e89adf11146b2c4ad0c5234f26abca8f0d8a37048574d4b98ca34fe36886c5229a45da695c16b05d603346c9810d01864864110852f017218c41ca91071e9d288e1ac80c30172091c51191771e223c0c76787e101d234ac5d283730e5534ae12e82551e1a3b9434f863e984331940618221187e0e645dac6c516552d1e11086c51a221e2437284071b3d288e6258bc71baa300a4a1cc3d1b320882458c05d0055208e28691ec80f31b1403c47cd8a2e34aa1d3c517176905ce0b98d5685170114055826d168e092a02cc3d902fa01641d7870b1e5e0f5418a8d65107a17ac1d3813f023a27ac74a87cd0a0e0dbc1758f010d8a0a2c26b47cd875e3cbc1ec817d07a50e9e6b28843235a4d141d38fe70a1a3c841cd905d14cd0e9e6b28843235a4d140cd8fe715290a2e01b8a2283370e5c79040599046250c28f813f0aa20164908819b0d8a469c458882b106a0cfc07487cd22d20a2c6df419b805a305a02cc6c50a1a1b541a283a70252417c3bc92ef10360ff401b80e90eee1f44861818503360162511c10105c6446c0894a138c6218a45cf49fd880e17646a549eb86ba454a4a1cfe71046359441e916b0aa21b148d3802d152521b6016898a9047359441e85eb104636fa435d11510470434409c54924311f2e03380e0830346440c047af893a4aca240c981055e2642223c5131ade1f842ab42b38d8a107428b82b30dca0cfc0aa8159021a01c46df9165088d0ace28b881d104617ac3d78dbf244a043403881528517048491c417f8a264be203cc4ab02fd00b63e580cd0a3e15242b084cb005a01e490891b30e121b44262828b13ee1bf46e0883c85170f0414540798f96033428f85490ac2132c0168c21019a1f2c908802d02fa15248d983d10a3e158426580790e121a8c354833f075e3c9c1ee86e11a7d01e603c80cd0f96484401685490a3e158426587090a1a12e41598a130d8a4b0c99e84811a3d0ace368850d1a5627aa03cc7cb019a15248d992110a3e))) (q (q (ReplayFast.packedGroup 6 0x30a461b8c2f17c20e7c8858c3301b6449e868813324ad442e24f910a985330bc491892102ca449c614927b13e530a65f0839f18761b4461487c113e60eac61950f582ca0f1c893465f87721944381448d891a197a403c3b907862b0a057c12d015d15be889910321ea15bc40344a1894212ac24e8c0a89432ffc2508bfa9ffb1b443804e279ffa10fc7134f9d887e3e728a8cecb1dce096474f42b38c924404159514da1fe0fc28a5c39707362eb28a3c01d0046039289fc12d21a144f615789e4a27728b402c89a8a26703c42335131933e00b4503512ba55e08aa7e8c11d257d3e4e3ab893a9eeb178450c4bd9825e20ea1d9cbe515ce0ecc5ec437b86f60a4418e8bd696e304ac5b84b8d8d520b6246cc8d9171933be0b58389111d23666778b9111b2270a689cf75261e344c7e84f759eea3e4c12b8f66841f04c41b3921516f613c41074cd38da21e246695129878e0f2417a51278a924442890c51523cd446e3bd883f241944662bb9274a22f0f1c1fa4d9b8e0a4c523c1c3b91b361e0c96a511182f6040e08f8102a21f06c467f92a30aee09c26cdc3991b35442e328846526c64da2880cd9f0f2543ee1ec8708815f147c0c880af031943de1608556a1d3147c86650e78a26479468347998f261e648c390e589be1bf21e5c3cb24c9437e09c90bc810704bc04190da829304941a58148a1af420c7cb825b1fed43066cf923695ab13e427590c090d7127c2aa92b70fc10f7e1fe8ad487bb21ac1ee83df1e053bce239843d081d398628f85668c7b094431e44b18cd211fc2584e5f847a3c4c1b8837b1da1109e0988521084d08f61b883771da506b611e81ac8ecf1d9c779924b1cd91d9e3b3828f05423ad23b3ce610512397a008c01900220262397c01900220252228c4510c010346068872f0ecd071e18c81c68c5f1484317802b010611626b8c70525e506be6ea81af09092cde59b9368800f1404277800689170174233416d82da062a1d5c4bb0915060e06783ab030647146b84fbd825e035c0c54e938db63a4a6a7c4a11a9d044e08081129a4f078c0fa8fbc8dd3392421f90708ae3009400b80c685cf006c01080e4834b144c374406b834a01aa0f9c1f31a4d071e8898771038e15c417341598a2617742a9914b0dc502be0ac815500ba00f405750cb825a465c0c580ff02da435a3cfc16302520ecc0c347598b321fc4207879f0eb1432675182531da12ece0968b7b21a203b45d950c3821a42e62a49324a15f46246835093875e1bfc1c7923ca1030594946818aa0bf124424a842d01c1413e321801903ad072602b82870391349e74f8ea104023aaa0c7c165031d07ce69381f703e63c2a693ceef03f63b924d6c6db0645187630e824889cb0f64036448b81b6349c2968531092614040c5436186c248120c2c1850306139427385252532122a0c8c12d03211fae12e87ea8ab3156468b43a1874226b2677c9c3209e08845c3c549240523662a48b8f1712439c5c384ab0bba23645c584bb19dd413e1ec8b9100da2b3c2868d410d8a2e0c459904f170133be5c3909317112cf659e816d19dd41763238f4a9f77477456742818502417452c4281a0be3eec140505da0be144c40f8b831aa62e0497086c520b9417e03689c2993f327c1874fbb9b161b147dd8b8d0a1a2e1c6298b88a0bb2ee48b0921b1705117e28986d1241a1d1c66e883f0ce6117a827d05f204f47dc8c24fbb9722154446788cd171200b48d08ace9b5b0ebc8c380e91b593c3e00e802301c1121e250848689bb05ac26e40b38a8602ca26dc50909b5381e28484d69bab142c97e480d81da203268cc68d1a312a2e30f8a8a886b049421a47c1893a1f026e4c1332675371610e91308f5712743d54c9d82c6461c0748c9c9b8302c43e54db9819e27926d6d0d30309368e3f08d9fa30e1bfa247c5e1091d13861e184e087cb0e6c1f244e1a6d2366442184e1236936669b48843019e496a6c9c347102935be1e186490dfe210c8d691768ab315644214d6587864da26abc1230309354e28a83209a970d441a78a50884301142104d458a424cbc0ab4d2b83620c2a60ac3b71829257e1a7895e996f18c423c4cb38a42495264fd2cd0615316e1ae830a987b42047fa8257204d30860d18da2880f18ac2034c1da3ce0f0c5364bb18bf2115a404c09b0c021fca21cc119087101c60388808975f1b14371454d8a9a17cc2ca90df23b5202e215880a8bdb17b422d410586c2339408e80b902092dc627c812f23b12d9e1c7818696cb0d7408e815096a7177c9174b47834606745a2c30b243a0c32597c25b1da12c9624f8f4287cb0ac41f249fd895e27f2554c4ef092527f63f093648f231e443af496396be131c5aa4819805a2dc20b9c6d11031045e08b817292bf0aac1f346819c2e1a024a1c5f90e1d22a60f4829e87bf0f6c1ef8ee690d70f7478942ef834606841c642b3875646aa043c11d1a8901b60368059010e0bbc54e851f0d8a143493d8c591022319c2ee82b3183e04a436a86e310361f4420e8c6309764332159cc670bba147c09890cd0a3e126c25d82b318c5204628f84c521990bbe043810b8aa200b2036c087021601b409f805905de1b145b2927b01863164110863f0bba18ac7a290c91e991fa61cc837f8c563c6a177c02d18cd042e085806d00b20bbc1a5802d183d) (ReplayFast.packedGroup 6 0x16760118739062a07042ce8461077e3aea2cec73917660e7c1e3887b0b3a0d1c1a48a6a90f729740928d930b571dec41f915a8b3b0e7c39c81c117661b6c918883f0ef60c8c0928a6b0e72070436d839f246220fc3bd8323176604943f783a7037e3604533402397661ce443d8125068e23cc36a88cd0382008c1cf83c706464c1c46a4023919a1ce40d0819f0346008c46a85ab0b39008e01181a302e20f1c97a41438596050a6f0c2af218134de1df8de89a5f21043df87ae99432f540168bc8984304e48684bc386a232825dfc3c5041d27ce36d89f29737459c8bf4b3b8a3e1c148b74a8182524a3c4d647ff81b643423ecc3a923e20d0c86741bf837e1f643fc927b0aa2216442b87ff2342265a4e5c9970fff1ffc4e648df8106119a3fcc44915fd1f665e188dd11be06fc2a887d9044246843fc47d9837e43a43ec8bc1098a272a3ecc3d9037e199457f41bf8a9206fc11087d914c22f0c28d83510aa22eec0168ad702ca2a045cb88b317460e5c59d4a81824a47223ecc7d9037e49ec332863f139a08842a88a81055e2362540c6290cca42724e9c3ad11b11f66224927b13a506fe0df8d9b150215248ee87d91a622f2c5cc8a6317922f1428d834b0c8e2e0e362933c8fb32a042a4844924f634c44e989d523ba2b6c47288e714ca1f645cd90f50a362e9c597c3b518752b6e3688cd695032a0456c8549089234c45708adf1a5e2b6c9438d3710792a06540927b13992a062a8927b0fff00b44ea42fb86b20bea0dfca610aa22f0c4e581bf0ff32b5c0168bba837f15249018bc30a36237446f91dd21ea2e5c5d1872724620d2c092883f02e61dec2ec90f1135a0d9416581bf24ba08b23e0c6db077e1f023eccb9b069629923d5c4091e291e8e4e684a913951d6676081fb1d351cb60928d928e4f0efc1da8b828c172a04186413d803e00a409e80c08bd3047461045e788121eaa2ddce9b03ee3b022d5c1c107623ed41bb8fc48b3b07042ce446183aa1c840e98585001e11822cec3b11f7d103e25a92bc865b16ac36582418b0617fa10ac1652102010c0bd40d18812393a050c0a1094648ca050cbbf093e2eea002cb2f000a188c8c8401181420a6c23f80d104810016002801104ba013478a41c78a0a0cb46f0419983da071a03bc1f100ed0016008825704ba2cbc311825123223b9c022800503ba085c10c82071bf63c6475c80770526398c05380ef018d01de2e2843f0066167c3ac87f10c5a4e02002c623165e4644008825d04ae3b9c5f68f1f000a1354744400584ba095c7738bed1e3e094402281bd0aee1e3478c830305fa3c0c77c8005085e10fc6fd80f9023a026a002c6e104ba095c77380771bf603e4002862b0bd207bc3aa8eb8800b1ad42cf83fd0c1606643fc87710fb200142e08f131e3a44dc79040778dc2167c019820500ee18c420740778f461ffc31585e880232cbc74e80111d9e3b441318ecb042a4692008cb2f1d3a46ac03b8ed5002210bc5978e9d03ba3b441318ecb042e081c6fa8eb30066014c8d84077965e3a7412885bb00ee37d4653919a80ef16747678b2f1d3a094487e81dd002210bc03b8edf06120bfc7428ed11d9a00bc0a2826302023b2c1038eb300a61c9a2cecb2f1d3a094487e8215233501de5978e9d04a243f403b8eb3040e466a03bc59d165e3a7412890fd03ba004421780530bce3a14017814500ee1cb43ef8ed104c63b2c10c8ed90dc244ba2f3c59d165e3a7412890fd03ba004421782fd1da23b3413183191d96086476c86e10b8a179c9334011965e3a7400884171da900468cd8b2f1d3a46bc10c8ed9040e3acc0088df500a6085476781dd006610fc8d8ced10de63b7c18482ff1d0a3b340a281010e4f01dc0e38726a35f2cbc74e91aba33646965f68edf0de63b42008c01123373b2c1318ed080232cbc74e8251007e085c07c8011018d053e02f814f0129464e07e82d88ec704043b151919d3a3ab412e8ea2a3134624597c265165d462676d82591e35329e01f8ca68bcf4dfc2f351519e8a10fc79a50c99e9a4aac7a24cf59eaa3d243708f10815b162432040a9815202b48a88255219102b60548ecb1d3a097c76840a9a2f201142da80a9015a106476a40ad84a245e42da80ad03f21902056c0a904a2011406391791dbe33cc67a80ad02d216d412886410c22151c0bc84d51d0902a61288045018e45e42da918902f2464412a8cf919ee02a28c8c5b504a2340468180a981521844320518984a245e42da864103f2011490b91891dd6095478a5189a3123a1c26a8ef4a31309548c0ce8909aa3c7a8bcd16d22f23b6c12a8f1aa2f3098c12b8ed0a2db3b2c778825d1dcd45a63019256a2cf0ebc6cf50d3907a1d0c8699168a2cb00ec04b5161a4be14128afc3af193a0e5c91b44898ca212228abc6db0e8d454e36d928485db14241764d818a2630ea1d0c345074135a6868801f004a0392678c50d18771b1436891b0986f35a46b383191a6530ce6b686f31b0106be23281ae985f1b148b04c23a49e1be25cfc12d19e11ede28b86c50f6d27ce1d68de89247248c4f94a138fde208a491c9231846030c5cf839b185e18fc5098f1a97c310243188f3495ff1c24265492392460f6461d8093185d248e61d855112422bfc0168c2e924327cc5f08921124630a605f87d697c327cc49086031246)) (q (ReplayFast.packedGroup 6 0xdbc267848508ca1524656815d02ca35040e288ae890b0dbc2a584cf0a9232b44b5806d02ca22920c1c43b1e2d048640f80d30242256c4a885131a0e210c8d68ded12950486090848501a614446f687e10f7633b4064918708ca128c40f8847030648c4492418383063084457418382c6060c48a48478a2242bc6f6448581a60484242881e8a2f3fdc814825721051216251851112d62fdc8ea414b8d8a25aa090c96101a6207c4bb81210f7e2104683412192ee1274232841d090a032401688ab21a225dc28b81210272247c36a814a9063025422c481f90c6252440f894510620dbc3ae481f81a6207c24f893e903f25243688513103d20c603688a090531bdc8b5923e903f1d1c1dc88fe8fef1004201851d097e2ec23f8d1dd12411f7e2848c52847b3c4c11e8efa8f9f162c012824f0b0a007c0ed83d71cfe3f2c1498ffa8f4f442c48d4777825a35a23aec54f099e1524392c16519591b0e09c8d68838b0e943e990d281a7034c44581c512821b0c41887ef0e491b0e0e289410eba0e6c36188e68ebb1bdc36289728ea3102472a472592e611361a886d11045034e226896d0a921c9448e80d3114e131c8d9892c8e4b1134908896c81a711344b6851f0a9604b40608725123a437c8688d690656034a392c44d12da147c096854b062a33222f2c8230d8a20748b591a6889b25cc0e2894100b2229c6e39264838b071419f89730bca25b4511895c838b17944b689730802163c2be844d0d961b1482b86d112ba0714411444d8bca25b44b985130d8a2574629894d089a21a44b9840119ca4c444458353118511362f2896d12e62574362858f0afa1b2c2c58971089a18e42568629215203f426446e78a2630ba2f2c5e512e6152490c810d0da24bbc1f99173067e0e7c4b886358e0a0fd22f2c9730bca247436a80290b1e0bd431a888b069636ac2c7857d0d96179401482f5002e327c1888365037a1b0e06188688c6b163c1b3811d193d17a689990d08bcb17944b6892d23ba2ee445345e5a42224b44b9888b23ba207c45344e9a3124642250c3bf2655117e24d8b7719290bb631b863485bf10742048828802b00544f2823785be08dc176839f0d8a117a176c2ed002a278a16fc2df08cf0e7c906883d0bd6430c6df42df85da304c60382df079218a42a48c0117c634c436d8cd518190b7e00a83c913ae0bb400a89e305be48c441f87ef0db600544f284238a1617745d743798a9235c2176c16505d90c8e279916e863f15242b242ed802a08d41cf854902f604341f989e485c3029c6d8846685bf0f1c00a89d8846b0f2411a812d21a204745d9836716f645541638521221e203211bc01513c108d600a823513020f241cf8dc703862f8a11ac3c9073e2f7c608823514f1009e8728556802b005416f8c11002a0b7c01383c9046e2f7a16fc02707920eac16f82e117c604946098705098a4c5460685671802301c36d850702950b86013851b05be0f241cf8197170e248a16fc3ab07920b7c5ee8be315b62f6a16fc3ab073e49ec16f8c0d18024d8460342df804e08de1cf82358a36065e1a58c3a8297127420e84090f4e1ecc23b40d78c8e3d4a013c027002a29e453e80d7170e29ea06bc3ab14ee2b6c53a4015804e0f1c1cf801501ae29bc362920d107a45ac37b83990186296206bc197002a035c1cf814a838b20740bf847319b1052e1a581250a261b54906883f02e61d1c3f791bd0ef62e143738323021a1b0c2e2814b088207c43f880530eba1d7c3ef85e5094e108c27440158a12035c00a86db0389005616582c5002907161cf8747093624544898c07266a127c606419781ae009c1cf819714fa070e28a932a832f0cfc1cf8d8081af0f245f18027079229b428a8c0e804f0f241cf8367004e064c06b8be311f21b442868b3d0a3e1d1c5ef40d786ce009c1cf80d70a12455a06bc36701ad064e1b385e8822b0fac26540d7825a434467280d3121a4a9c95480c30029034e28f91c321d101560cb85c90fed009e096920501a601540138bfd18121274601402781a604b4902802705a2035c5fd84a717fd035e25784a31815009e0969197240a034c01381930936432c06b9205004e064c076811502a1064e48084a31211034e09687fe80ab126c09692051cc231d4382810d094230148b98c06804f240c251890a802b0f1c1cf81c301a615fc00a8849116a23ec36d8905176621fc20c8125068e143c01383eb122648c40b98055107e07943bd89ac80ab06740d18f83033a3e5c1bb934a804f143c1a38125034206740c98027062a2d1c35e87c50f9e04343bb8725063e0c8c0a582e1038a01cc1bc81e300aa102c7c341c3862a180c0e980230afa005c45b81bd078e23f45d988810052163c8948399120e0d1c012824711fa211c20083fb05da0b7c17087511eb63d9c7c681c5038608dc11a840d081649c23a8c347004a091c2c5857d119a1d443209050919b162c2be83e90c82344a176cfdf1f02412412983e92025034e5d980bf078e0e7c01180d3073229bc5a083470a1e30ec5f740d382ca180c1cf859d01b6034c015811902f6152492e88cd14ee29e453a86db05d9233679083eb10f73c0c74481451bf51676301912680472ecc011859d10f60e7c46c88cf14b21b6c28a80bf0e8e126c5c4849f17161ffc06d8dc890f7167401188cf1851) (ReplayFast.packedGroup 6 0x3043ae892e832f133c65640c181821974014845f032e224412791dd123e1b541a58dab0cba065c22f8029049e477448f83c707b20304448884b01ae034c1fd92191666258416e86c50696146c99e864d0daa208c3bc881b103a102c3b3916b083e1bdc2e186b70e31093e0cb865d08be0304448894506a2093c48f86d5204e208a127c8b30051065e01488b30182117c0cb8549243204348b986d112461b1444a834b1b95065e127845f0182065c27984010b1e15f400f854922de12fc2b0870512761b2c262888712321d5c8b286c5086a394a127c45f005203040cb84f30c6a15242b0850d049e063c1cf8c3a8c6b0d441a28882832f00a4060854f08be332428386352396431c4438919073e065a31ac45f0052153c66485070182431c1cf863511060d4461d4635873e0d1461d40c18052153c09680c10c6a147c325463580520304684812d0cba153c22f80d3128a1b444598cc9121e148431a865112a221043df87af12c10306014865d01ae24bc2a48585025a153c28f80c10b1e1b7c2b08165025a153c28f80c1004a007c0c6818b0656039407a929e8cbb00a432e872507421ddc39247678daa04943e847258e4a1b1422f47258e4a0f1c2c7845f0afa1b2c99891dd01a608dc24f824f1e811c9622f80d7110a477496389168cbb1c9422f858f0afa1b2c2a8870b0d8a197447f472588be1c0636286d10a26155c52f8b2b0fca0f6c509465d81a6162c2c286510cc642ca31ac651075a1c0211bc91b258e2222014c45f005222ac28980d3046e15543f091870cba49fa014c45f0c6a228406b889f01a61b14286858f0afa1b2c014865d267900a600b8029004a007c1a283511136110c43c463581ae227c22f85492432143408683f30da245cc1cf92ed115a0cfc31a472391022444576890289c7127c26f84e30aaa4a8489c46eb8fc21eec73b88fc8d8733b406788fc8cbb194444c460b81ae217a2f4c69f1e8512163f1917688bf12144b5887701ae24cc069845f12ee152c28f85e912b6127430588af025a192e4598cc88c1721dc06980d712662454325858b004a161400f817d01d639a426289790cba182a2f4caed199d117e06980d7126621dc24289150c9625ac2008025003e117c36180eb1cce4e2420487e112b61eec2f446c39a12252445989f31249192e06480cf173e22ba242c96b10ee12144bb80d3093e225c28a846510ee37b43f187b3018632dc47b45e9915e21dc0698025003e245407580cf1cee39a42618978890b25ac200858b0afa030c93d88f70c822f844ad41218ca20efc73f40d78242035c069848512ee192c45791dd124a25ac2f489148c970484242897701a6058c284886b12d51216242812112f2034c2c585850afa25ac31c86290cb24172242c0d702421c148f1887683131b442898c7e82974674242412181ae034c2c785850afa052c0c481210a9212fc38291e30aca1b2c24d85711ebe17fc32588650bc61b147a3464b917e1edc46041218296192c44881210c96034c36888db0e92211432f890e8c97205c090423586ca08d42ee85e3118d08d64a985df117d06262c7857d0d961b140a5812101a6162c2c286591ea21b443238d851129052e06b83a102421e4c908881710dd048606b80d30242052c0c48b3b115608d411bc49f114908d659d88ab0a1a1b443a383b911310626090814b031221e444c814b0da2146c09080d706de034c2c580250b0a007c32f8651077203ac33188430f9e46b41ac88a507f237b438288aa8313035c16888508297048406b80d3004a007c8ee86c3031208d416880e5031e052c11b4235a3ba14340a5823507e20cfc3258b2f123d192e61d83b51446246a0a5c6d10cbe0ee441f88430fde46b40a587a7123d052e286814b1bda49ac448414b9112052c86245e9876a442a2c9cfed1faa097c7b5424f804a007c07880e48313035c00f85490e0a093c8b7412186de133c0c4854b0a921c94090424f8aca13cc2f4418981a6062445588ad0a26191c93f8843235a37b4452418981ae009400f87070312063c1fb80e50afa162c31c836f0052163c8ee82f5004a0b1412788e31ab506262c5854f01ae47742c9864b0b0a007c0ec87231992196411b818907d21d9a325c5850b2615f42fe858f0e0e1b2c67a45938e46164a305c64b1cd9164e06b836523ba162c1b780290b1e0bd42008593080600942be87070d960fe47af82cb0c1609342648457142e1baa391c0d706de009400f84f321a2039474b858f0afa1b2c014858f23ba0bd439181650a9e133c0bc8cac8e4715f400b80c3037a0c42361c0d70eee0e861b38ce482432294456858b0b1e15f436586390e45035e1d088311052212409080d30b161614434881f0d86196438780d68d87333c3618850903f00b44b08ccf10cd1e4e263885c874320c441481210742247c667885c8743212440f83a117ee1e4a434c873199e25d2418c81f21ce2122414c81f1092439c4248121103e20a425f88911062100498888c506a2358c155890e906320a409084bf10dd20a6090844915da21ba25fd27b097d1fde3628828897f100400b8403003e14743fb84bf1061212640f884912ee034c85f87e1230e0e949b489149093048493d8876908f22ac288c02d12c112160968cc8838b162c2be86388243207c0698121038a350443b41c58a96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46b485f403d858a0afc4d74021815e09dc0104035821a0fca010c2bf00420c7401a8a4707720f0c52588b3145d00d61f6820e804300841f682c5058e0afc4d88035041e295201ac2bf058e0b141f6802107b2069c78283550efa3ca47898035093619cc0e28f271a32201201ac25113620a94792803d1e561234732897d006a04c475d80f321b61f2c4e0403d8f9e199c79384550262436c3004035a22615bc02b81cb1da616fc8a0402187da0afc18a831d1e5200f43e18021145e131c52540218f86069c1f682bf062a0c7478282c5058e008479581a90f263aec18c8efb05ea4d5400d801302121332010c1a71e0a3c4c18a82c5058e0afc3e888031d760c0474582730d7a3a9401085a1006a06b47324301860220163798f2c90071d2c0ea81510b064d523e8c3151df60c6475d8769100a3c9c11e866716c11f3e523864914a91f0e1f68149236609a499f403d834e0afc16282c702920fb49318531007a1c1a18ec31d08c234242d2477581262dca0a4c2c5057e25f4057c2bf058a02bc4de89af058e26fc42a8853034e1dd44ca91dd21ea27044d885a51a2e052441f4775857e0b1405785599382064601689b8815f0b1415f89af058e26fc28a80af132a0f0c3248da30aad02be16282bf135e0b1c4df91dd0eea15644d8403d8a3e4a7c0968c7526e215841f68191015e00f48a340af815e147c00f801700524a7c3e185608f9726bc90489b689bb0c2c35e817b0036137201ec03d00ba1f0e25980988f27160c88e4775937e12b44dc423d847a397c3c983731d991d3e403939a8b4b169459f83b5168116961dc83bf169d069e1f483ef057e0d640d38f2f08c316943ba8b3e834f0d641f483ef057e09441ec8f211e5e1d3c45a8b3f08c20ed40d3474f87de0fa415f82c506b226c41df8f2e863b291c1df8a48834f3b2418e8f0105f20bdc74a8eb1006a1d3c0d3470388122942288c36706ca026a1dec7090ac90ec624884930c8a03245b38702857b1bec900867a804f461c8d68026829346f4288810d029105d61259295049205d42a34281857a0a043e183b1077a2c023e1cc1515ed0d063d290f9069a0d0454647a7816203923d2c7a5149a43e452b47a58f4a2d441a58b6a8f4b0d0c87c8b568f43149461184788f3b150429792c50ac11e6628685090a1e2ae23c9ce5f1df11e467de922a8f031b5480444cd82aa13340a84779802602621b0c13106c11dde2d088030f391dd61e08abe8ee71bcc6ee475b8f021d6a3b2c2090ea91d8e3b287730ec51d9e3798ca4862f0c5c1b88e8d0ee91d760f3831916a1028e02080a28eaf14fc295817a8b9b0a2445444cf8b9a133a399c3290e95133e26884cf0b522eda392c03b099e134c05388b08e47338c0a28ca48e2713ac7ec44b188e612c2375c5c919b6194e3c88652869f0d3c1a28ac08d8715dc2bc865a8d6f029c3e540e1803e009407046598a1647f2326d10107cd008600d802101c1182e2a086328963182c21e87a10f8612c2159c3af056503de01480f70c9a12f442d464d8052100c20284910c8a19344878659122a197628991c124fd196642d89150c9a243c07b8029080a100c24886450cca49fc42191ad22ee1c8c25489068c9b00a407b89150da2100c20284b9092219142be927f107a20fc2f587ef0d8a143437189070bb2192c84c89028c971b1438940f781ee169c42d40f7922200a4202858b08061614487885b01ee23fc32d85870922032406d84b71132240c6d689fc888b10fc72b40f790b616142c58029080a100c07b84b7197503de2c2858b1222243c481802910b6100c202865b0922154c3f091870b0e03dc325889922f62ee447c88fd078a1112325c85b0052036c2c3463590c621cc157885a87670ebc3cc4281857a0eca0cac28111b100e601c81948293146c0a4460b8b3e3bca2fdc0ed0e65161e2c380288b4f334401440b38a7602ca2adc273139d11b613c8c72816f02dc2364511824a2e12270c2bf15f112fe286877888bf04a474944458e0e0fda0cac5a70f4a065220fc41f088a35d410081ff1c39111620f8e191f6e080c7e0441f883e11140f481eb1c75111620f8e2d03e2405a20fc1e703de07b471a43fb893e28921d0d347131d022e290808b02a50a0e1d08ec505063aca1d0c28904fa3b721bdcf291dfe3b6c1bd8ec2846f3d4c7a186691e9d08d63628b14838b3ca479586691e4904f61e380db2661035e1d691a281a70f0c6cc40298052035a060c6c50dc900a622f8029038a034c09e80c10d8a163c2be86cb07b20bec2228236838b04f4014851108bd034e1d0813d0052117c069886f10ce144c6f687e1230e033442d413d81821b742c7845f0afa1b2c060854b005205f42c282fb0dbe04f428e83fb170e030c0e285fb11c63d1411a90c887f700a422f8551005a219a06bc0d70052016422f40d788be00a403688628183035c069802901820fec20f8705125e138447e441f8b16035c22f80d30b0a24c432c86470b1e15f436586c51ea1030606083fb8052117c036860a8183182c06080d707f624bc069841f1252130c592892a883f117c06b83fb125e144c01480d30946156c3f087bb0d8624aa1fdc0c1170e182a060c45f01ae030406b89310052117c069824f125e144c49586eb1bd9093e28e916e818324c449485fb263100a601480d70cba) (ReplayFast.packedGroup 6 0x254e520802d1561060609181808def20ac37b495187722b9a4a6d0ed054e35fa4a2cdf71dd610fc77749418db64a248c242b7856e0e02499c7f50f4922de45b8a389263152485e84f30ac124be2a491590ac124ae4958496925b0014700492b892a13bc494c52d0ac124966638bf892432c3c3288ae6923f2864039899290db21b44bd49178a1a1fda14ec29d122d246e2bb891a923b16d413c864087f70fec514491b8b02190248cc0c30c7d122e076848a922f41cc720843f20d10a1613e82851fd105b6099816c922b05948fa487388061014439401980324b7a3aac2792519055e27c815685470a8c3aa491384da2082213c5d1209d0a8e01f80610546109c04c491184a2092a487c2890c0e128c14f42bb85120aec2e6405f80be20ea391c5af058a02fc0de42db8e46365216ac2d501860b6a486cf9504b63fca466c8cd13010a76486906b088238fa149c29d0525243621d843d1c852416482907a853b0a7473982911ce90a7614e82971f65242e7068e4504b6388a149ce791f8a0a4c7f44903920641d20e9c1d503a615dc00781bc9213074c0ea80191951241e2bc8418920b3e4412d8fee92073fb412d8f8e8cc707e488c86629203153c8b048ffa4be434244dc89b045d0a8e01f82a291fb20bc19d48fb8996093c04d48f98c0e11fa3d3cdbb1b521354671465384c241ea0e3c061007603ec0e345c984c23c6a01cc43b00711056217841480a310fc028429f8b92194c14f4689828a044a30dc61b0b3309a4968456d84da175207ac05d01e9114e03387a688971a2489240518066166402893210ad9071e0a780990896114c0e3403988e600e21fdc3fb143d239e2da8275194d03d607a80988dd71bac4dd48e3980600b460848db84a2031a374c6e920f9233e05f8cbc919b277403989ae918f267c4ed80cf1411206640c8b7c918b130c21448c393be033c50d48bf805a28720c0c163030121464288b1e916f2a740168aa490db21b44c948b594ea00b453e48b1943a00b451548819102261a238c4710fa522b65108409143122ae0b1909486f700141bd47f78da21fda454c0051e95229e562834915ed1e4e829883d0f2522863628c42913f001478d42d984a20b6244dc03b15e922663158631191115ee0f48f60815b15ec0564895877e456a445c62b0c622ac2444c5c3249a192a443c62b0c62319a442d3a307e922064da80731409205641f877b102921fe1a980208c9f0ee443c41c186920702243cb37090d073e0e7822a8a6f0bac29b45878052036c0e585868aeb1c7432785748ebf1b84810405580aa1d7a0a5c54f0295212e1e08a808a6b212c507434187b20d02258c033096102160238084816714d405947cf85de040a270c36509c113fe27f8b7086d305ac1b447b78776434a375c49d0f6d11fe23f82a10dd5139e178927288d30bac92942458caa091423443a388ca139a0c0c3a3030104ee09d81cf0675089e0d882268f2f0eb44cc473b805212f4246428f851e36b2273c49d0e75137e1d487ce87c745d41f184e709be1e5a43cc6511a5e4da2439c493005119f6314867c8ba70eb44f242b784ae1be20d3c2eb23520cd46c781a7048a174c15b486b874a0ebc5844869875a0e945724863854e45b22edc3ad0bb506be20e849d035d217e1a69148851f0a3c8b345db87b20ea42ed8ae290b72c0c2048b048a6f06c429b921d06150b0616090be90ab3abc9b448538c920eb46f047458e8a289a428c4091635212e89e8a2c909315dc2fa82709063279415589c0905b460478a48299d6a3bbc0f88df68cfb12b433f46218c5219f20b7c16f01be00aa0e0c1c123322d4a234c4690c41207e324867e824f14840478126857b191415e481ba2ba4b0240bc4ab0bba0af2405c6db1a6d201e6e184c88763058c1dd83b0900b0ee452f48038a261b441e191e68fa332c426640718bb201c23e7d185068648ea381c703149d1f2e0168aca8f872c7c60384898786033c24447938776450a32bc657101516fe25493648113072c167808901fd16862988394834b1b540d245938b2616fc12c85a08b7f16fc7c742418af609021b5c36b255110a605f808f0a4210a4930477d86ca11b23acc0530b8a4c8a306ce2f04b238822ebc4ef09e2175a0e5c405039516fe2c982551ef116867f68253203d15be2b785a104b2097c76545a19d3e095474e456f9d463b441298ee6899b20b42668c412051133698182551efd12362018405092200a223dcd1308f6123412a82631edd12367be825d1ec511ee689930f04ca358210ec21d0f1911562018405005212f41c9c49124fa4a54249435586aa3e147f1825320290d561aa8fcf04be3d921aac25904aa3dca19cc0a1179a2f142548bbc863b3d5c7ac82551eb50c061808fb304a63ee2180c25f04b23ec2008c60d0021072e20181cb005109de5a48a5f1699072e25e8492838b001478641ad8956102423d41a9800a3b6a0d3c4f909ee0ce20a4c465216904ae7a28f3508763cf2084c02107e103ce2d785fc815f05ac1c9405780ae1d6475b405780ae3c2c0f08eaa80af07940f78ea0807b055409586bc8043069c01083f5058a0afc01e83c513660afc16281a700420fd401e83c900ae26545dc89bc807b00f402bc0210996052201ec03d034e00841fa839f058a0b1c15f89bf136226f436d92dd1086)) (q (ReplayFast.packedGroup 6 0x454304899a822b058c1ac8a870faa0d9c38288bf067e471c31340e786b20d9c03580e7140609144ce40e7930a14542ab87e1230e280c368899d150e1bf2060c06b0182153c8ee816501ce090c2a480bd02f6065c1b280c501860464181811516ea2dfc4648b570c5223fc92f816f0db633545bc4115822a15248ee828c8487039c06091dd00d60d941b3879904862df45b190f716ad090e060836701ce030c3cc91dd00d6280c12189f507bf16ac4f2424395720e84413930b0e8d039e0608165067e090c2a480e702f5090e06180c106ca090c8ee833f07b21dd44d889bd13721b143c0432f969e4b1c5af4243818205948ee854f00d60774121854902f6065c06180c5022a0c0c146c28d0ac6093c27990bd21a20fa43908808851b077418183eb07de063c08187b9033e0cbc3f94115822a4992121c0c307b2090c0498a1e8487090c060806b07be477419f86c51d3220748b586f50c520a344f643df8bbe477419f89e713fe27ec25681a48487030c1ec80c123ba0d9c3cc83a113061cb44c740c186b20302068c5df143d030606182431356090c516836504862704035836704860304515836507be144448f8601256a288450c803f01a10f7e2a48d31140628843c98a268487030c1b2833f07be248c1218ac10bbe1b14372881d22d64aec57d424387be030412143df81820f7a367c62913450f7e1ef86b3867e1826362850d25cd0f7e035899d00d6091601689fa81830d9c03580c1018615443cc85570fc203a450189f5217626aa060c36706ca01ac19f80c30aa21e64359892313ce266c0b185570fc61f943f7916b0d8a030441191151a2236d412287d31d321bd468e86cf0da6044430488b907bd1ace36a91ee8bfb2c1c62a802d1895161662a8a951832284c5f541fd83fa20d453741fd99e22a620fac1fd03ea37c41018eaa8af73a0c0f58e8e82e3217441d8d270af501d62868b8280d701d41b2833f0f1e22cc6848171078e0bbc8e691cb09e613e487a80c30a9222740bd916f0afa161400b80f706061c142fe806b11961acc46048b1923e3812359ccf105720efc359478f80ea0d94061878f132a15442ac489d8a9205ac0bd83e904d20be41c6478f86b201d42a4816b02f60434061833f25fe1e3c4fa48978a3a2272441c3c319e1217641d8e1503be387a41dce391a4e3dfa401c803132520566788a568c4f33c44c9407580ea189c2808029027a21ba03ac0c300ea0f141cf862706ca0cfc40c845f012a238a22fccf1164d053e6788ab8812b205441d407586b2189c1b2881900ea189c04a888280eb189c03a8b3305ba0cfc0a788e30786117c41dccf11871053e1b38a3e812b189c458407590ba4862035c06b0fe601d40a7883b012921760868627067e2172441caef164e284c57e485da5fe28aa40cc8191591189e441862706ca4774280858701ee217445d92c71195217642e8a1310ed220e31391dd1a120cfc28080f711060efc67888968a0303148e5850109f213cc8e683c705de02f44804803930626041df8cf08c4f0d6431380c313ea4d143f0918714464832313c62706ca1454963880309422d32401cd530b562bca396d2f70e59189e1b2833f06ce189c5368a3510062a32313c62714ae462c51746278c4e290c40a8a7c8c4f144c8c586269447275c1e1899a8f1f279440a89aa8e5b2d4c1cec093156105fe3688515176a1b1415c84bf073a4cf40bf860708e6167c971878e8b571cb41df85aa902b04a440a917a94271cb41df911a80d71d2c03541f583fa07dc0fa8dfe905f266c121c02d13d906e66fd8e030de638020d3d1a904862ce417781b9037620bc0d349fd86422e823bcc01b0ef11b1e17583c506b244b48d4914d1689030652485df0181189e51a84a11465102e20586c71c0d0916364862683670bb412281b293e7192437d4791825a1e424f1c39f0069004e009815093c3068c91146818aa612bc2f08680914f28648a98a26807f360c7ba401382aa148404c8013007e1af23f3c667207106ce0d985948cfb1f9c156880f0cf921ce2bc81bb0c6e3262424c1b1109233fa413d329151909c62c1858904e21a5c64c4759940648c44fa44ed89da209a1a7c34f114d071e10981c68e7b127439e4347869a0d1a3aac0f10ea91c8e165872280a3080c02842458dde09122cec0fb01da21cc2ce44dd8e720b341104429a432137201ec9eb007907c60f88758863b2ddc214431787b60c5a180c30106390b1616282cb004527660028f28939f12a450244c7898e30e241ac3bf14fd009e415802710691e561d28794937f13944e8428d8bbe0a324b6c4d51dd513ee9c48e1709f523f60028f4e904f13ac0ad861d21dd1cf62048826886b10d439e48698812127479846b38c52248a344cb3508221aca017c02f0d11179e28585e6904f1074413446986b611a23fac4bb212d0d8e6a890b711f90a8e4b68a1e814b031c94180a709f2434200fc13106c6055200ec0a5221100661d78868801f003c00f9164801f459400c800f003a017447f420984120a8a3c9c1630f250d1e09f87f5068e30924d9c51f253d26be0a28df683fb37dc77781fd1d3d25468988a0e8f2b0eec4a843e58c561e541f249ad95a601645d64975a2a238024a9c953157525ce6508ade92e3016455d496d945a00b44d44961a58227924aec2a71809) (ReplayFast.packedGroup 6 0xd9c110833f11d223ac89f812d022e17945d4416f817e27420a7c5eb0d8d052e32382de827f35941c78184825b05943c8928c80e30a94038808281eb06545c840e784c6095c7f78ff50dc23f8a070c51704aa098c80740d1a1ae03447d7825d1ee1034612c8265201d025604a9035207a19a481f4095812a19cc3369040812b1f9c81b4083998219c433b90ac80e319bc33c90a680d701ac12f82651de101ae74f82631d5900fe77282031bf100f6058929521c2151a010c39d1575004e36d8da4800f030c003400fa33e3752003c00f23ba001c03585c72422004c4bd89ab1352268c122862901c20e7c6944013800e01ac2e38013007a0a9415f80210a9201c451689e51442478432488410f7e203c73b8621144e34c401f40718aa200b428d835301a205cc4ef403d800e01ac1f8839f001e477c0098123018a48442e385490aa2039c0b1803d145a2794510816f23c219243148d311082286440784ab0cfe19ec15685d909c2270201ec163024615242a8802d0da2483450f883f10861fbc8a78187118634c42118a108027001c00792110aa247744364007800e004c00791dd1355001e00380131455001e00391770fc617ac28a8013001e01ac43b8bb914060f140b582eb07221bb429b81a71689001e009800f23ba01ac4c9808313ca0e7c1e28a0302c600f416383f914422154513811d16f6001c2fd8dd11ae500f6009800f13ca1c1c51680950c920ab43408d8b1431004e00791dd007a0302007c00f13ea01ac00985c70a92003c038816502f604348b9892280e3004c0078551105e27d2007c01300d602f403880c501ea052c09f800f025a21d443b83df11fe008411389c0829704b42a4806b0b8e34c45108a2d144e1b6c66b412d8a9205943c5817a81eb004c03880c500d6171c096814b01ea264a0a5c5491a62053c4c9412d802601c436a812c81eb059428f84cb029603d2096c549018a05940bd806b0b8e152c0bf812d032e062407a84ca831326444c0898b13121924314881681eb0594931913f21d226cc8d083ed045203d2096c06b1a120f1c88b812d109e040a0bfc5491a62053c4c8898b15b626320a7c8df227d04b62bf819d03421634177863907da09ea038c06b0026171c2a88071025a21b41518549029e26ac5108a030eb218a441e87b30f26289c69881ad1431053e1a5851b00d6374c9868d49004104b600990e9093601ac03885c71ba64c34152802122b605fc4208a21145a27944078629103d01c603580130b8e15242a89219021a05c48d9886d0546456c41e916b0bd61b6c2a480710c52335437a86c51baa289c6988a1880e3456c41f877b237a1fbc2a88a211346277c1a5871b1662070403881908213026c3a840e180d6042204ac06b00420fe2041c06b03f900f60358a5f073e07f2009c03d145600f4009806b0106038404a8c19151230b414686c519e233741a990d516aa00840c4812c812b038404a834b048633c2070c06b078e038488b409580d6224455785010d8a090c0a78cdd069218a45298021156e06247af4083818200f60098799007a020c2ab87e1230e21dc2808758810700f44fa918d135500f604a81930026260c009879900d600f416383f1073e0f1c0418014831321cc0d882710d96373a041c0830312261201ec06b07b21c1c1d0803d07f1025604a819380261e64035812d0e0e0b1c3d6412d80d60fe443f8f10812b004c3cc86d1012a307451a40959b8e01ac04a80e1a7460fc204ac06b07f23c441a480208107483441e85eb13161b1427e847319b900f63968020802702f45bd8193023a03140358013058e0afc0108273007a1c1c3a58429062633fc68481170a5a16dc2be86c30bf6370c403862f142e3e9482d81e11f99004e08e806b07f21c1c424806b19be2dec04183d7023a44fc096805d0025020e03583f90e0e337c1cf8b7b017a064c00380c51a12045c8d985fb01c200ac29680831ae60fdc40c80951872322c6088c810f82323a04ac82f241a20fc3f78349074e117c04a8bfc87ef0fdc4fa88a713c90fde1fb89ed13ae442c4f743f799e20d242b489b9101626ea01ec06b057e09cc01e86bd0a421de2197c8ab0e5505c60b88999077e288a070c403080a00a40708d72820f0c4c083830c851b0ed41dc8bde848b26ac4d489990da20d4c28d85df0c9209120b9c3c302e50916984927e84870efc1da8bea83fb22141f8417f8a1a07f40bf892283fb0d24678417f8bbe04520b8c3c1144505be5108a2d0e8a279208ac6d10d8a1e2490640e7848a280a060c8bf134d01ae061836501ce477403580c106ce0cfc08a816f16ae1694678416fa3ba169440a8cf1169a2dd436d912116fa15246b8844916f21f045b7411584a201ac06082c701ce045419f816f23ba27d48ee89d7077233c20b7c06b01820b1c073836704a204540b786b307bd05be8ee833f100504568ee836702ca199419f81150a921c142b188fb02f60fdc279810d06060e7c868872102e20fcc5b1411583fa0f640b781150b0905be1978b62822b280c0bf898481cf030c07380c1058e01ac19f836506ce0d6408a85510e0a0fdc1cf855919e22b3208ac115145e2b045618ac90a2a3384995411592c62ee45a78d531495039e06180c1058e0d641b380e700d604544d581dd1772131c6cd870511f622c208ac359067e))) (q (q (ReplayFast.packedGroup 6 0x8c0b5810f24c60e7c52f80231166043c2848b9109422e82011c0130442008c0878551072e03d63858f20804700dc0098221021e2b4c46b88d501ea29740118b93024a271a07acbad0da200dc5698165021e1424879926281971c347904037821e142400982210aae1f8c8b585eb0fc236b45cd83af020a1afc26d84d7006e0ff402c868323ce1bd4478816102be1b6436b859f0c0e49c406580f4820b043c0098221177205f44d6810f0a12004c1108105088e27f2082c013044201640098221021e14242ab82eb0fc2461c1d786fd0dae1b6447a88f106422ee45cd85510e163d5478086c905ca15d407a40a1875e0ea456840238752070a009c10f0a12004c01180a1020a04cc5d186c7177e17ac2428a60820b008c6c58104824f14243c24105820a02840878a5f078603d2082c1050143008c8ee89970026008c8ee8ad706c228c4050883f10861fbc8d6812715be064c57087390da20d4c4114127821e14249a18ad88143008c8ee810f0a1202840938adf05a205bc5704127a3ba043c32492c115a60d7c56c87390cfa4d0a050cfbb0047028409386db02521f848c3812d22f6456c44a86fb073e04f45c58647171e0b446f1814f06ca008c570413d827a2b3a096c12702521f848c38895138504a685f810e824f271446988d100262e5c093892305a2231452d8129029e2e82094d177021d049e0968b99021e14249a187e1230e27cc5c040a1824e05cc0a5810f0a121b6c09480a117560ed43a3849f1791028636d8013021e14242a8818524620ed441f88430e8e1fbc0c381910046064c05041858db6043c28487270e8e127c5d241298026043c28481290aaa1f848c3923117562e8c16884c3031104a6009849b025223b44778bc117562f3c9188425107a061456f82c52669061636d81848253126c00982d1031248c441f87ef025206442c3802303262ef446e933483270b4498885f9012201349c7419195ae311c570926b146104a69188843229e20f424d86db021e14242a881291aa6058c961879f0fa6106c064846301fe0ec419c808f14c9062608788d711aa2e8c5d3933515a6354c18e8a5c82e7271c0b9814a830f453c0948163030e11f43d441858252058c86c83b082e70b04087414b821e2e4c85f87e1230e2e0496a812d8da22e82093c1271726043c2848b812582210c8d693431731049e09386db021e14243938747095a2e92093c6db0026043c2849231076a210c3a391ad095a129c4e68bc5021e2eec8bb8a63017e049a009c12d021e004c2a987e1230e052c0878013025a154c3f0918723ba4a74570414b9742345c5c8412d821e004c2a987e50fde1b442114013821e04b40a5801305a205be0a79344828f1b443e285eb230e20740a3414f8da21f843f291870fde051e0a3833f1045004e087850902de004c4cb91771aa62ee43f189c5029e271a009c01312fd05be009897f029605948ce812d07b227141a5816f0bc61ce426e836507e20e7c678416f821e0d2c21787a30349052e4ea812d021e1424168814b15c223cc47b8165233a2e845c886db077e1d1c942849b266a2f420a5c013020b043c2848a6b22ee2ee43f189fd029e2eb2009c14b02de05cc07a83c302de043c284810500262f2a0b9c10f0a12065437383c3021a04541b59348820b04145d0416f829610bc087850913aa05bc3688bbf138e1e8c6cb416f93aa052c4e283c10db627348cf864a82972ecc0878ad90fbe1b14570412d825a2f52099cbb9021d04b61ec810f0aa2024c5e4410f825a043c28581be825b043c0968221037e15240a5839f02de480c0c2813302e625cc362802d0bba334c8b9921b1749061649880f1031d05be087854910ae21644e581652221052e0b7810f025a08842a4817302ca05ec08681852406052a0c2c3f313a9052e087854902ca05ec08681bf07560fcc5e58bd502962f420b9c10f025a08840df854915c2265c56c920300f22b7a0b7c10f025a08840be816f170e272a0b7c17d0266043c0df89730bba0452099c10f025a08840df842f0a9227549018973179618fc95a84ab0c52052c20487f517a104b608785490a960f64096813302fa0ebc47988f702de05cc21789d5098a2f2c95a90cd09d613bc2048f311e463c5424e914b17a205ac409846b19de233c0bfc6330a82377a0b9c1bf021d05be08781bf026604b41ec810f15fe29ac5ea8549077a126c0b78bd1097627520b7c3af0c8e107437f9093108214943df84828267043c0968549026604b4570810f037e23641d6816f0b0e0eac30180b9119e238443c88e482df04b44ea4133a64a2b82096c12d06a2274c678412d821e04b436e805910fa05ac2a48a3102f6278c3e7412d821e016409685491a822b4c08e9324825b350452e4125817e180c09c84392455043e5e98125021e2b72092c125021a2744301812d14ce23a447588cf232e04e496c8b9c824b274447488eb024a04cc8b4412593a2180c0968a6711d223ac85e9197073e1b1405f802b087249cc5ce82dd024a0d2c36a8761218904b64e888e9023a04b45e381510b3a2f4c0168adc82230f0c1f9410f805a2f1a02dc50f0686212c4a08d6b2372347c02d85cb021e04440b0871f039100761d781630f6e457c1cb832f212647fc00e8380825b05bc1b3822117a604b44df8adc825b0d745ce8bd30daa) (ReplayFast.packedGroup 6 0xae00b802a805318ac0038665026d003600680f7021600a4003801302c2060c20e84a5000e004c315815f0f85060e643862b02bd058607b800d021600a4003801309764334315815f163e058436d8c310356313c1dd8163086e301a0b0c007002618ac0af8029163e058441e91e1180d058600b8007002618ac0af80bf00522c7c4b384bb219a142c2a485eb22d6101c62792190356043408c8c3109b21f74961843108660af4495415f8da21b1419b842281ef003408580790216003400380130c5a050c3de90e3081212ac00380130c5a03da0a1c7b3035903de014927b256a2e1c00380130c7e41b484f9097073212ec2ae8c51164603dc5969291186a20f48bd400d821649ec0df8007002600345538c790c5634a4111839f02862db2006c10b005249ec0df8007002618b40068a3b163634a4111839f02862b1a006c551005a005c0038013021618b493d81bf155a25544ab89590a1e048c0c18c491026043408c92570a52013c35f86c105f630ac36d917b07824b0c66a883d107e210c63e85eb0ef6377c26c8463081a149c0b0815f0e2e00341ff871d0b960ba41924183800e004c1dd816318be3002085c02924f62e1c2a8810b1632320c0168c768217042c93d92b50a922e1c0c18c8d093a001c009863f048618c40c391830291060e0858029170e06fc28686c50306126c24e90cd15622c743688123045247cc37b4183800e004c5c38029021610743628183163a1224602418388ca1964204863108e9051e07890d08053005c05c810f2172180c01488ce8217005c5c3814712de042c590860324b242e2085cb87028e32140858c90828f2e1c0c181470a9215440df8007002612ec1d590cd12a608a40c38c8d16520e640bd8c57021a06ac6ea92fb124508a600380130732222458e8c4d0d8a06ac8b88922830749ec2a88c7b190631dc1d5802d1631051e93d92b5170e051c25d87ab1909051e114927b256a2e1c0df800700264334279863f0486051c3ff90b90fe21e2c55a4147800e004c5c3927b256a18fc12190cd0a0e154412282cb028e1b143fb818309ad09163e58b72845349ec5c392b5000e004c31f822904873234204863120d908a62f18916844f12ac31690a284470d4c15c41cb85fa0e320dfc367023a054407c836b000e004c0df81cb044311b48bc41bf800e004c189902303f206fc23d41fd84aa3562099d03d026640620e5c007015617dc043876c839307247d38259200d0726132825d1ed9070e0e18f910ca640820e1c1c304be099481e41c39f4e098c7bd41c184aa38220dfc00725a104865fc8c25024231aa0d3c00709d2004a0d2c01724be42f20cbc273040e1db20cac0070026064e79081919d6209647704189800e208203dc3fb00f606242538a1c831301ec50d4187873205ac62b418591fa004a08ac0051e79043e07780fd125d03de07e90cc81b71c4c2b0406384f611ec0094029800e004c2c681a1033a15fc320847a804b005c0d092da802f00940148063002e343c06d4025802e15f42c786cb1ea9005e00b83d90e12018c012858f0afa1b2c014840109721234346909901ee045408780c310cd04560618864821f102479b40f78186036a012c01700c615f401484050b16100c0098641004a12e41c9848d0d26218c07b4025a1f6005e00b802500c6169c06dc6c510ed009606d80630e0a009206dc0170d8a2522012c063005212e418f401781b6005c031858f0afa1b2c2c58025127e001c009870504961904843901104ba42c200bc0db002e24fa06dc57d0b16036c31c80630b1e1b2c0148401002e251c0878629199e1d3484c86351bb6088c821401780c6005c01280070b4e031a087c949127601e44a340db80c600a425c848d0c8a036c0878705129224ec93f918f0c95043e06d802900c612e42c7857d0d9610042c590a1215611cc8588641000e3e4a06dc44900c700a42028063022a036c4a4893f0d8a1f7c49d8185081e03dc3858645021d061603180db12921b1449f858f0afa1b2c2c586390e2246ec4a340db81ee036c08a81738a26155c3f09187027b0eb4906410f822a1974200858f0afa1b2c8508473216232c4087901104fe337206dc11512d6142406d897926861f848c380d681b7045443b80290e76072c06d8645173622ba08ac13d10dd043e031858f0afa1b2c385810f208d018e0318115027b161c09e411590de018e08a858b000e018c2be863b0e0e001c0098029080a162c201802526a2092c07041338dc2410a031c063022b001c2b840638052161c07b873b0c8a072c003845505a212f4009858b0afa19042fd817300c625ac452894b0a261b140a3865d0786381c21d811480c7001c00986310266018a0b9c455005212f439d857d0802005c988845b037a1a34266416f89524a92031c95b11461b14031414f86b20bd20a5c0c3002504f64238976826712a4673412d88763932094c2651efd043e350868b0919038607085171fba0974822410587a20a0477440a181422b941d78be481430f0c1d68b00806f14840478d428047144c65f40138046004c110810f0a12155c3f09187230a00dc45987e50fde028452d844d174100de0508037002608840878a31217e1f943f7844d15c10286082803715c2041401b80130442043c3628ad90fbe2b5c2908d5f242a0d3c0508cf0820b)) (q (ReplayFast.packedGroup 6 0x95412e8d78869f35b412b8db2868f0d1c55240d38246034a179c06f00550b9e173841a85cb0e6c1cc89f685c7351c6a686f31a750aae29e853b081a1dcc6d742419c9239743798e5a83c714b455440b186c60cdc82f403998d22c344418bf0804b00e4058802507b212e42a581a10a920a1c21185410a86187c0598a8b02963f946e0843319621084356843703c60904179834f0ea5078e35681e30bde0b920f1d0e9083a0b8c46682ab1d6a078c74f44378a9234c2219c0390a9612e40588549050e09a2211c54b097200e40588549050e09a4211442980ea1242211c54b097200e40588549050e00942fd814b0842370482f92f309721a3411587f3072743a40a5841c850f0d8c0a684f5072500e625c803906c60bec24a4039807207ee25c807589de433201cc4b9092600e425c8928807312e424b8645004a154428f8039029601d201cc4b9092e10a434686870d26147c28e8645004a052c21083ad256a0f6421983d503f600e47768f171cd20f841438f090ed63afa0fdc3d91dd63c5473383e1050e3c1c3b58ebc80730eb42118e9f1de23bbc01c81fb0c99108e1ec82ab08460d6c44d44339dd23ca47938ea51e4a3c8c15580388853147c28e84b9092e191401285511a1e10cc2148437075a3ff441f87ef089a21b221bc3ad14422864204908d018a104a219c5510a3e01d621889e506a201d2218c8b5146510a6012851f1a1e154443684b9004a125c687864504d20f641ea851d0d1210c403a842914422864418840920b110c61a8842907c222b48384429915a40ca012c4b9125e42e406f8024884f109c81b411f823e0464015439d885210c41ce8e0a886309841318e0c885338dc709825f1c89109e1328f78884726d420ec97d132a3f9c4e0439d84ca38ba012c119023e0092172c27101ee17d435642e39be637dc0ef8df0847f0e74137400ba2061dc417182e5001615cc11f441b814e019c015440f8872076a206cdd91bae151a0abc4eb02ad101e1758c5a877327dc1dc89da8807273c50542c5941612b450642c1a21a16cc0f44135826a0b0481582551ff10b0613182c4826b41947f48257203502562da838e8107139c09a83ce80e3025403886750105008620182c1152e2644459892314f600845518895107a45ac55890ed02950b0616080bf13210b060368165080e062c09c82c11245101e558806d00422a8c1d28407156a442c53d440780420dbc44980dd080b4c9c21c83ce804300542a883d90041100e5208971154600542a88020857f1544036409398ce024c638425184a20afa124c2510491031e12880c6836709448c940a584a20292056c251015900f6128803c802706cc0094007800e004a200c25112350ffe128928c87f7094427643f784a2109a11cc25104710f7e128876c83a709440e943c184a224221ddc25108950ed629b8012876334ac00943a784a2441a10ec25104390e4e128839282eb09440ba43a184a220821cec251107109c613880128723326400942e184a20b821c7c25122490dce1288ca6842b094410a436b84a22e321b3c2510c390d8e128929486c3094497a435f84a2223a1a9c2510ff90d3e6ae8012817702ec0094187830e004a1a5c2510e290d26128878c8673094493e433784a2190a197c251266d0c961288d0a863b094430b42fb84a21752177c25121f90b5e12890e084f309e4009427584ea004a136c26d002509ce1398012818b0314009426f84de004a133c267002509a61348012817b02f400941b18362004a0dec25103790b4e12882d28593094416b424784a2091a161c2c900250ade1618012849b094431f41e984a219020ddc2510499060631b801282b706ec009414d84a2056a0a0c39b1299016e091850f068647c442584df00b61cdc0a6401d872e0e940b1809d148a06043a1834d23fe45ac15b801c8217127420485e708ee1ec43da91f30f9205046ea406d802a030c384810b00da49ec95a8c8d1e72320a036c1e900da2bfc0a38a4083d31b4498d806d03d2051e8b7831f09e6051a0f4cb1916262c741a887cc821728345168aff0da226441a88a2d227636ac85c40158186042c0618a2d0da221c42a480070026287c0168631135242e410a8245020613cc50080150ac20e643c1849b0f41030e0618c8907b2024c649414d83d20532061c2ef0026030c51442ef98da0e6c065425399e60bbc12a82531a410bbe6b682591a350bb685c828085d33f1471e906120c601dc832426b80d63b9c74f913504d50b7e003863e829f05ac0b3814e84d7096476540f38b9e03ca107c91f138107160038013049207140d4889f000a27647a290c906e62d8c10281ef125a3b0c135820f19550b7662b8bb916510b1e82886e120f50b1612e8fd2826704cc162825d187a1d7c80a42c59fb63f3c3708fd6857f0c242dc868502a1031e07d872f018d06160038184857b05e45ca42ada0ea3e3c130901e80d701ac78d8ea304c23b9a01bc81b080d005e00b8036824b005c09242a3802e45a20d9c0170365037600b80dc851b005c1b1427f802e233a13dc01711fd09c600b82ec8497005c3ee4245802e43d2121c01709fd08a600b92568447005c2a641ad802e1fea081c017020506ae00b87c68177005c05d4187802e36220c1c0172245058600b87d682bf005c2f84137802e437207bc0170b29) (ReplayFast.packedGroup 6 0x99478b428d89f213d426982f28483240c120825d04ca3daa120d00304b23e8a10ace0904ba384a0e4c5b5009206f20b8d00b20fe09647d6415d874205ac0ae4169820642e2071c0070e0a038c1fa83f905a215248b7831f0d4205a40b881a683770724482417182ba0e1c1fd41698e0a038c1fc82cd063e1a9c5f68cf481c7038c311883281c7001c3828d9b01c62e1c10a8b3b06ca23ec0b4883302e218c450841718c62262c039824082d315444dc802d1329038e3828b8706ca23ec2a48379042a366c41b8305000e44640fc832d048e47e41ac8307102605a40dd823900c6038c40083e902e2088c14982e8848f02b46f540b586c60d9c05a824684a3185406942319ed23e6c14d82951cde1c847ae42238446097412c8f9884473da41328ff8832700ec0218150831b13a4135869f032505fe7908f4f04ca3ac20aec17b00860d4a0adc6150c79009e01390ec821714640854149860a09420a0c49d029104fe0cf841a821f01143aa40d39222001a04cc35b0769016e0068d3e804b0e6c1f2401d819e194409f401982d618ca009c3af0f2d00460088549228a478c0c684cb0aa221b400986d11fce0d444d187cd1341004e00884cb23c615440c6886d0a9245141ec866513ca286451089ab10ea0eb40a080d3097200942af84ef003a0c8c9408a0302ba026431980c50f8a150437684130cb2088c24885f30d7e0a340c0815b0d1e16f2008c013004a004402d8551003200b451380110aa2016c00c802d13ca00442a8805b003200b41d788790892286200cc01107b6004c01280110032043c4d283911331004e1ec8019021e05ac31980110032043c02d85410dda05fc15b83a5097217cc8748231070a4834422879b12be0e4c787814104e2004c031439380b6006408782b7074a12e4874838504624834422879b12be20f48b585410be605fc37684950d0e018c876819d0972043c009c01307250e962a8805b056e00b40088019021e26941c886dd070b08c43bf83848723154402d802d0022006408783ad10f211244d043858aa2113421842b780321b7415b4381944e36e44d542b7802200640878551056e12e406942b78032043c008855101a60064087801100b608c40bf86ed0dde15040b585490be60adc24a86450d0e1bfc031883d033a45ac11190ed05190ade2f98f0f1af6088c1ff828d84e2056c031427f82b6088a0bfc54100220064087805b0aa21a4c35490e9046205fc277849101a60a94016920d051a211415b879b24520f9c1a88a2e84630e7c8d485da82ff1aa486640d390da289c4d580d313c900460a58011009f15fc0ce81a10b1a07a427440118a9202e426290cd09d6052c2a5814d003205ac1ec810f0c66152400c816b021e02e40bd827f02fe013c262814b06de016c118869f0d2603bc00288a9035204540088e6a846315240b5817b04620be41c283dc846315240b5817b023202fc05c90cd09e613c40a5927b07b20e341cf83d504620c0c2c9828d070212740a08c0087030504606428da41a20f48b590ec84630cec146806701fd05fe1ec802502fd043e0b585490a960ec485c40198a920f6400c80df0296131408790cd12620fec1e781ad024900661c8801924f608c41d783a510d628dc42d86d106a212fa118c39100b615441f9801924f64ad41ec8231161221441cb888c8463016c00c84c524f64ad4118839702c61edc78a8f1708de1f4a118c3d90e82312200cc39100b600642068a03083a016c00c8c9d0f6e058c41591ff072e457c37c8381054a188c1188063009a11c478a441d80b60e4400c89ab081b15441f9c02d07c6350451b43e386a233c21c8d0e910221a7435480df07b2484414083d107ba0cac7968f130de63ca2195c1f9060a3e2c1c8410587b20f4408e91950a8a0a0428f8549020a3c4c7948f2704c603140c3824302a601740308e651a4a3aea0aac52f0b4102660748d9f1aae48f432280c902ba182c24a405b87b2199402d90e908922044348869d0d524ad406f811d24221b7417683d107ba3ba47948f2b1e263c8c745860704c613543bb8f2d060a3a9200fc53f122a04c400f815302aa00ec04c832b17b1016e2a4854b00b642e40b283b181be02e4262810f0c06052c866892f09d600f408f81ad8afe06742c681e908f5016e02d8b1f147a0d4467883ad07e5016e02d83b1035a0ebc7f38d35072e2a4a1d8c3af1fce33c41a28a84835b0ebc17581af19e234d4086833f1a960e6c1d8405b875e19944b489651566016c6188439144200742628c4f219a02fc409814b05d602e4086839b07c60cfc1a681ad16e90fce2a88431180e3f9c57543db81be26aa191c3af212648f4322874321b2124206fc44901be286410a803505cf42e408681af87e641541ed92fe81bf063406f80bd014e02ac497869d0d5245e206fc4492172010c209810d035e24bc498839f05ce037c08f83f310e90b9e1f98a2110d2289a0d7c18d2172010c35184b90d3a1aa41738063034209ec229848b04561fcc0d742e7a172010c0ce827b11b60b9c24581b10606107c0d7c9b90dd627020c6c1af0a9205942b184f308ce06320d7c54908924bcc2a4856309e6434406490b9021a286451081af144d08562a480070e0a0c8c10a4035a1722184081839f006a283a1a3c60d1c150d064998341068e1e921a7ccf3069e)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0b1865f019e2d9a004c757001209d429f853d03920bf402483950c2a002a024c275001a093434f82cf05ca36f2004c00905fa1d5a004c00904e601140ce853f0a7a134c27a84f9072a002c87f80ab0af200ac1b9806f01de0ffa004c273011233cc0048309009209746804049811233cc1398d8d1b6637941bb839b1142014c6f34009811233cc2ad80490012105c0528157015237346ce8ceb1b1a375c657843f028a01541bb8a90815309cc12e8054814b0cf4187408984e601140ce90ff01561864192857906e60a3202ac55b0092002420b84f709f236543d38da91b0e36bc2dc8bed067a065c56a8ca505b60cec69d843f06322a0a024c52b0a7e0c0c0bd400b8a7e14f42cc8394801301343ab830900aa002c619875706060c2400580890c4614fc2958009040207fc0f382ab05c6173c3b287671969002602481b1000e1d5c17e83090a7e14f4052826d19e60e540048b591b760ddc6c840a58eae0c0c184800b01120f8468040899b2a1bcc6d0400b80aa01240d880070eae0bf4184830309ee13e4044833b001633cc1378db31bca35e46ce83e1001208040ff8dd70cc232ba005c7570606015402480a5001633f2052c2791af1002e3ab82fd011201246808315001609e46c6400b87c20ddc005911e8113015402480070eae0bf418483030a7e14f40448cf3072a09e46d98de51af236746c683e106ee2282044c055009206c4003875705fa0c0c1378db31af236746c683e101121d746a3408989ea13ac3b4874b08b9015613980498eae01240ce84f509d60154052834f084202ac04480f101f60a3422e820b069102963ab804909ea13ac2ad845d08ae085c08e80c680ab1d5c27a84eb0392015410c88e708b901563ab81c905fa0c240ce84d1015236a46dd8d6d1b0e0ff42d186b5014a0d2c267815f041632946db86051a7601542e640a58eae0c0c0548d95061236ec2da8049033a14f429d853309ea14ac275845d08ae36bc39280fb07761b840528ccb09320e02054c4f509d602c422e845701f6108405440b18eae072417e8303033a14fc29e84f509ee13e4275834b1b8a133c2fc820b08b24d6c0878cf3072a09546b38d7d1a6630dc661837705422f5a044c19d09a613d4275845908ae0d2c04080ba80d3001c1b281bc801b001c034800d05a2093203dcc9708b5003603d800d00d20fbc79080430ede1df40c8800680f7003403483e9196241340068069000e093465882a50efa0632032c34704be0192034ccb1001a001c1b2846d0add01960e08e0a801b001c006824c80370fc402b83f4801b32c4003806908021c1434e869700ae01ec4f080b11bc600342a783c90546167430181db09a608b42368064801b02c405f8de30172001c03480ad08021a7434b805700f62784006846d003603b41168067081e04fa00dc0890872046400d8c9e8163001c0348057015101a6658806880f716c400381f903d101a60ca8c9b08d9016e02d82d91d95016e15382a91419006e17883d6801b003402b80a9000d003602b800704a608ec02d81bf001a02e403486870d3a1a5c20080ad035a01941f5801b06ca0d6417c811f0dbe0e3411e807b04d607540fa82831681019600380ad080202e40df83f1062605e40bb82c100c901a648c805a80cb278408f830d00d201ec07f845b0a46019203dc0810a46017a034c3330dbd019603280690a0a0cc436f401b80ae016c006800707d60b7c3438697080202b4188814f02f64cfc003922706ca0d6417a801b03b20c0403d930d269901ee23082771eee0a1412f823080b7018c02bc05707da0fbc02d405780ae014c003807b059a02c203dc05700a6001c03d82c881633f8427440738926125421586930cb5015e02983ed07de06842cc857900ae040c67f4057800e02ac02b83630c3601cc05886a91b8608e46d3407b8d3e13a202bc05307da0fbc0ae807b0d4a0b3400382e1031e069c2cc8579074205ac055836119720bac67f83c102f2015c0a684611a0901ee0ae807300a6001c264807b0525057634f8fe080e71c140298549000e3f840ae81a680a70fb41f78053059a1a7c3528073000e0f7c5f682270aee15e40e24073859a0a2a029c73f00e6081c10b821903ba0a6c1f683ef000e05bc0da8309000e0f640028f0d13b224b476181a91e8a432418d80530b8a0a441ab875b039906d6002859682df01cc0da821707de072c0a8816f059606740038239026e05ec2a4898e839701cc10383ed07de07b414d83ed03960fb414d800700e6081c17e837a844f4cfc15b416f8aa21c1a039c29b07da0fbc00382c9037e003439182f305de0b2415280f901fa116c14c822700e60a5c315859705fa0e346ad8b5b02de2d7214bc2c91696001414b4073860e0c8c039892c864731dc5ff8631052d0c1e183862b0b2e0bf41c68d5b052e2f9a183c4af00e637f2113c2ef08b62264061859705fa0e346ad8b5f188a089c62542998042222c14c8aaf1556294c113c5e1044d0a6614c84af091e1c0c84b429994e62a9c25684fb21220a64801429793b206a414b80ef1cd50a6e21082cb051507b617e833483c33c34761829b03da07841a58eac85e716d41ef42e99dae3c5c12c8ea8856f072c90c40158aa2005214dc29b1e1907b67868ec303da380214dcec303de3d1214acfa104ca428a149cea91e7a) (ReplayFast.packedGroup 6 0x1c0c280cb031f001c1cb8c488197000c065818d8006001c00881850e16066c62440d78c92001c1d6885301ae19341cd883d069a17ac4db818b8a1e0262090c5eb0131001e0018007024224e449a850918b242fc3f087e30fca461c2f5916b0fde318452f86d124fe1b9c362840b1f12482c2e18db50dea1b8c18b83750c4a17043ed8718800f000c62c80071616007454d81d118c1001e0018a05000642e449b800683134cb40c14125824a06163808120824b049407ac00301e904961cd814b143104860908189162d04860908c45024a22cc6134125800631741d48003024a32040c28c5c824b000c6408121188a31740c48b1707964994613839f00910486001894f142a062458b836f024a0f3c09041898006285462e84e51901015621c913f023a01520c3c00305b106161f18aaa82e3000c065416d800600741738a3a82530e6c1bf40899dea25b474340658d2e1a64006405da03e38bc21e901c80af1a7412640298b26489c22080650539006e0b58e80801b41c4724843d20f1001e30180b9023d00161e680038006003402e800707f200a407083650515000e094805700060fa402e800d02d6001c05c836105ee05fa001c00300ae003402e800700360014068808906c60e241c182bd06150016094805700360f14165800d000e1c8c0e98bed051600120a7c7d1005104a602e800702da053a014c029025217247cb4129825229a2014d02902524112002c05d000e001467a802882db01740038045001a0d4c47e4057801a015a002c00503c1015e0b6818900ae06120b6c16d00ba001c070836500ba001c06e817e816b14e405a40dd81ba0922094c263025105760d1831082130e7c1c6828081c740ec12a9004814b0e9c3e8815d0d363eac220843b1ca9005633280a5002a038c1278b3b19364ad45108a19041e04220b7c05d0e1105b602e83f882c70bec031416181c21334307891c81b705dc06d415f9d0e26bc772415d9f4a41e412c900482af0bec068402980520b444e0402980ae001c0148b7e829f00340bf413f9e3e3d341318ef4816b14c429f816b0169014e01d80a700a504ce07c82d2825b3e746fe4121817e058208dc399124d046608c8dfd211210fc84741198232392c220908a823310f4096410f834206b2082ca4d158a2da46a98b5082073b0c1318eb4802b1c1400a40dd8af20f7a04fc0dd013d039e09980dd01ce07f4163409f987a027c82140dd987a098c12a900c813f09747ed405d80ae017404f8cf719f20374055800701a705e40a6405d81ba015c08280d300ba0fc2069c0dd0156001c1f580d30b12040c1d0410580ae03740548006813f001c06e83a100ae037404f800d000e01ac02e80ab07e2034c2c481038706327a02ec00707d601742bc824924320bdc599409f82f20374055800704a203cc04f814c81e734341318d0081bb015c003800d22f102a6658806a8117180c0b6822880b7082c07940519e2a3c746fd8f191dce0144731401f8f2a028200ec4cb21d22bfc054869d0072007c08e851f0a92152c0bd8d550a0605440c9801c807306740d08062803f00e48748aff098a1fe428f85490a96047400f917c807300e408e86dd24220bb201cc33f15fe1fe487484b909961a7434880a9098a037c28f8551023a1b74908805b0656022c0a9880d1e5a037401c88c7046a00b409040dd899643a434e86a30152131406f86650209022e2a4917d0a8a047426590e90d3a02a40978243030e01147c5405b8a9245f49088368806b0ab4213826304be3e8a011c03514161424011808b13d1008e01180351416142406e805b13ed03761ae8af1006a282c85f87e30bd614241758b45023a0bac1ae89eb1aaa05441048786806b154401a408b8942276a011ca0f0046022c0814023806e283c01180a521721aec50640239416008c4f48825140d00d6505803512a1008e45980228117267c0528a0b214a297a02dc36f14162ee487b899f13d2008e20281651416218409c83b913b6062c01180dd1412442c50340238272282c02d8037140e046c04584030046283a02dca07008a0314318805b021e27a202dc8b313ee0e844ed8233073215bc7fb8ff10d3e016a087ca07141620945074103941a281c314866502062bfc50582c51a79040e31480370a36040c5058d392685040e314855112a2430c66240c78022220205dc04507fd029606f8551014902c6485821504ca096471540a9a1d21aa426540a580222542044cdbd1a5a09946f340778736283a037d08320fa41c47e480771c9101a6486817080bf015c1b5405d808a01a201bc981006e261c009898f0022152401084810c92035c420880f131618a433f849b077900de4c0884d000e01744c7899301c6008401b8985048a21b202ec993000e260402e897b078634a4318898a80bb01744c9898123ba0f1c4c1801b077e0cfc678405d93262604402898480ab0d74053819302a2014e02e802a80930d14678401380a60124009805513360ea452f89aa80ab01648c689f4803b017c09b40138026297c09889ab177204745018407088616e435f8a2113ca007451386cb0fbe134435c8cb31431014e029805513060ea452f899280ab49941cf8a5f0a124cac4fa405387b21544385805300aa066c501405580a6297c873839f24ca2612029c3cb0093264c52f83ad1301)) (q (ReplayFast.packedGroup 6 0x14c03a803724ca0e7c024800e80eb014c036c343075233c4007405380a605f403a405380a607544eb800f02e627c2029c053001d015621e8f1680a7008c3628015217e1f943f7855102ba10e409c90d10a26458c086812500a601547028037028a482a00ac077003a00dc1a88549002a05bc112806d049e158c788800706b617742288f4880ef01644d388b313fe05740cd4075801e1b1403a90b9021a36fc2f5881d003a00dc2a480150aa2003c011806d02de0d4437292eb0bba001a03ac01d006e005400789a903a60d4436782b8804b016400740198a3a001a007c01900ea005415f81d9004a01d400a82bf0a9221d403b89ab02d242e41cf80bd018a043413d8a210192003c36d89f51166280c4f292c1090e20f451385eb1a6205b2007c077135601d40628875017a09ec0648a21217204340b4839f002a0afc2a48d4f144e34c4007800680ef01dc5018075003a00dc0ec8015057e087c4f287d9056627244fa834d0f8a062c4e0407783b201d400e8037002a0afc04e8749108a258203ac077012e26ac515851500ea0c844fa4075812e28ac28a89ab00ea07640538a0313ca0ecc8bb885f0fc604844e040a7812e26ac51581d9013a03a43f09176812f28ac0ec80770a2a03d41cb917714061f843f691870f3627948c2885f075a27d44e091e70d9a11a203bca2b0026076203ac07701e900662e981d8801312e404b80090032005403a809ba19a3f0c0a584ef06c6124203ac0f900c5007e17883108033006400f8fc30029007e00c84b90a96152400a814b219a0a1c3ce90ee803312e400c92b5008e109444b40198012025c03184b90e9a001c0c086a50d2606343a680070012025c03184b9058602f406f905f014e15042a180c6801315240ce8097097203540048019003e09cc35680df0caa02cc2fd8d77009a001c053816b04fd007e0a580198012067400c80d9008a092c09b856a803302ec004c0150032035404b84b900121ab400f8045033a15b407f83ab00fe060c2b084ef0926150406340198032035404b84b900121ab400f854b002a0eac022856d069e026c2a080750925000e00181328213000c08442438006250a082c00302090076001801c8047000c011424180060d02041c0030105024e00180928367000c0d9423b80061e52050c003014108d600189208467000c4924231800622da117c00305a908b600188a08453000c11a42278006221a112c0030779087e00185348433000c3a941d18006074210bc00315e108560018ca2841f000c16942098006318a0fec003161907ee0018c6883f3000c60f41ed8006319a0f1c00318c90786001893c83b3000c50741d5800627a20e9c003133d073e0018c6a839b000c5f941cb80062a7a0e4c003161d07160018a9c8383000c55041bf8006310a0ddc003187d06d60018a8e835f000c38741ad80060f4a0d4c00317e1069e0018b428347000c5fa4197800629c20cac0031629064e0018b108313000c580418580060db20bac00307a901ce0018c6e8033052c00a4009803e12e4039800904ce000c49780188013000c25c801f00e600242a5892f02d60d7c319409b800606740de857902ea18cc2a1818880e71504377849300e64b9200fc01f0972026c3498564813712e4495401f812e12e4489809b000624bc00f83d30269026e06a84b90362061420b8003000e12e400e814b125e026c0534185884a1474026845681ab005406a8d310b5e12e432b85ff059e087c07f40d589720354346856481ab005425c80d901aa158427784910a8606740c24191843e08941898225043e43ac1854097812e1a5c0c0d1e30029031e0018632814f000c1e9801f0231025e25c831f0d0e1a7c04b8d77097210440538cb1005224743098428814f000c04b8d7708221a1c34f8007097209e40c080a7032207ec248852d0a82150c0a580df02f6031c08f81cf00ce1fcc825874f07a60462063c197012e052c06f86870d3e09e40c88181018e09c40ca87210bad031e001801d1aee064c1178341018e37e20c9c00303260db20cbc4b90d0e07ec4948490832b1adc1154193845e160c1ad800322560db20c8c003033e4d043f980111179060625c86871255025e00184b90076064c34381950302007404b418183261a1c0c881812131064625c8195007606441ff8abc832b03b44954097812e4a2c2168496832712e400a80ed0ace078c2b24191a1d20c7208dc0030736046a03bc00300ed063e34b87d0831b02c412084410375061608f817a818f000c063408f811e001a0b6cdd5000d0576001870a805300a40a3c45b000d005e06e846d002e45e2045c00305020f4409a4017800604741a482ef033a0b4c09980fd01de005c5b2808b000e0a041e68118824b15fc0ce85910d96057206bc6e90d3a0a72065c00317f1001e09280cb01ae000c00e8007155a01640b640cb824a051c065816b0a9205ec0868007035e320a06bc0d7030a0494065816b0a9205ec0868007035e30020c2c00717860abc26f8c2a81af000c0658007028e1c24790839b029622cc0c282af01ad06160038c0100b22ba2092c125000d051e00380110249032e001818d01961c240c781470309063e001818d0e12001c0c78b1b1a822c0a0c7c00700b2063c7904185819606344fc80070aa201b45088ce91056461c96089dc8197) (ReplayFast.packedGroup 6 0x3bc02b800305de13a2001c00308b6001c02780490516011c009404f8006116c00380510516004c713825d009d014622d8007052a013c132812c809f111484b40498092110421d8e0f04ca3942024c04904ca3e7c7d48e11096239c2024ce59087a426a023c4410876394412e8e24808702fc20c4039802a0b0c1678047035a00e4833800301fa0e84024822305de0d240214049859e0b0c0238015035a00e407e80030d3601ec00384110231011e023804911fa0b0a024c04705860b3c145817e808f32c4167846d002a1a8434d816b05860b3c10b80c70a5e14f405c8003058201ec0528006808704640a340398476028201ad02f087e40d2018cee71bf6080c78c400d806a003401c855b009e03f40c3800d007200d42ad804f01fa00c41074039801a00e430d80430d1e227c2d4838e8087003401c8035009e03f434a8186807300e400680350092013c07e820f008e08342cc83a10b020d4c11c804303b60bac1854039801a00d4024804f01fa02ec0c38035007202cc0374049801a012405481868093003407780fd008e01440ee821119623c6c02480af1c8e19a47204049808e003407e80510b3218146588f1b0422077407780351e3a01248348e7b1f8e19a423f405180ae3c82024cf1b01de03f478b84b11cc5011e0238039001a061c01c8918808f3a8c0068f1b00d2096c7fb804701fa017a023cf1b04b6003401a80b11fee013c7f686a5012e03bc0c34039806a0034350869b009d00c61038030806b003c64b800d006a0b3c177804701fa015c0ab85ad0d5500d60238051082500be9868f12801b003464b800d001e2464007800d005e001c26185ed00924c4402782b5029d0036007800d00a600d420b804f00723c82006c00d00a33c8493d81ae801b014c00680510d5e1ab42fc805680a3058c0068053009a01260279311069100360298007006a105c028800c806b001c1ce80350092110459a81c280a7014c2618055029e4ad4028405580a6130c20b80511e41014e0b880530982001c05b806a80a73c84042805700a600e403540538982090a024c39d1e36019402e403980ae01440248dfb01e200e410e80450416014c05c8087051a00847818f1b1dce095c10b814500ea034c76840539dce0aa478d82b10c5a06a2024c051000e3c6c02e80491c7e3904239867712ba07b2024cf1b000e0174130804900a600d2024c0071e36017412b809b00920bec0414049800e3c6c02e825701360bec02b80510416001c78d805d04ae077402480c300aa41a4837890f1f8d026e7f5843d1fd9012607f804901363b42028c00700ae3c6c3328051098a0024027805d0d1a098405e80551f1a012407f40bd83ba3c6c706820b009202ba028c665000e015c0ee8f1b00a21a8c346805d04c237ec02a906920de3e34303820b1f8e0a2414f849d0946300a028c04f01e21a4402840bb80be06cc11c86a10d2a1ba47e4908501a2001c15080ab096a039473e40b38166003c35484c300ae08ac20b80ba816f105c05b40bb800e02de6fd8f19087e3c52059c0b3001e015c115804d009d02ce059800e8063003c07e82cf058602a4332804f05de02cc83e8e491f9241e47cb84410b3600c40f840b3859e015a057ce1b1c8e390447c8dee81531a94790409d8de63bc203bc14b001d015e03b814b00ae029c04e81a1015203ec0a580b9017e06f417785b90066001c040811f1059029e110856e80af01dc0a580570ade11b444f405780ee027402b828b014d015e0a58057009e01ec20840a780d6052a04ec14b069215bc03586970b52056a041c0830cee19a481240838106407a04bcfeb096239d2041c66b20ed01de07e80f9017e052c117869f0d4a227c02789070b3101b608e8151002e0a2c17b81552365019601a826100a710f47c640339e2e3c5421d8f18805f019406b4001808a02ac46d804d005e01d40368f350002135409f40019c02013479a80331e3601d418282ff02a2014c7868eff02260f840ff8735038a1ca4204800080db00bc03a804d04c63c546fd803300da0c1417f85b902a2014c7818ef907be222c089810126221cc40038199087e3ae41058f1880db013403640759d22098c744406d84c620b2017cee71de200bc18286f3027d00be7788df71d0e3b9c026815102be3b94445808905fe16e477183df005e04049888731000e06644a2820b0205019e131897480a7165c131887a809303b400a80b9029603ac033804900a605dc03a8ccd074201b203ac2d700db04d417e8303066a0422029c37d00a64414057881305ee0cdc145815107ba0774036859702be089c13186651e3a3ae415d8dfa80db072c0e281c10c622fa2029c3a122f1013e22d829d000d012605c8015029606b40b5804902f614bc0ba81ad05d6031c488828b0b120d6c64f4049802a06b40b58175029602e407581790092013c0d6838922f1013e02780b7018d013e10b8546809313dc1a7828b07060d6c09d403781e633da00ac0b9017e180c01b81a5002a0a8a01bc04f029500962618006804717bc07b401582ca047c041401384e6083c17780fd01f2116c0038013002a10f4799401584e6083c07e8f3a802709cc10780f91bfd003e00a80230092003c012899a801f003c0368022801f008c0098037001e012400e80c0802b008c0078015001e1c0401140498046))) (q (q (ReplayFast.packedGroup 6 0x8cc2719284805b002c0ae8002801700542a880990012152400e80310092002c029817b00ee043401680a70466073c318873c814f0744368810b039100b60fe811103f5002e01681fd03f6082409186d1001500b632781c9005a073a051c05700aa00d201bc0370069027601e8190810f078c016807280c3029c030808700d5026e19c80708047199422740218046008204cc09b004101260248020802f0dbc00b408b86de022a04ac18f0041021e1b78086811f199412640898cca0892002c2190009021640980048103110c002407586de1bc2032c1170009018e197802080c30dbc89a405f8dde001202ec6ed0009016e1c5800480b31a8c01040578d3a008202ac6970041014e0b5800480970bac00240478cca05ba01bccb1066e01c201ac00d006a095401b404580aa3bba01ec07f023d00ee3588020806f051c032805e801300240104003800600dc03b40038076000c7f0403b8006008403b82370c3623f201bc0011ded007e00f803705d201da00fc037003e00ec08a85e90e7d00ee139801f9dda007c00081b0806f00dc776800100ed00de30d8f3f04d232c479e82930ab63cec333803380060082012c08100410006019801f007e00948bc8037042e01ec00780b5000205e401e4025803e00cc01f804b0076020403d8c97004900fe2b7806b0c2a09340f480810b6601ec0144033803e012c019856f00d6185412681e90bea00fa019c04b003e00cc0238045036e1052019c04b1a2a16d4022841500a6095401940539daa10ec21e8ed9069637d2025cf1700a6098c12a8f3d1a2a3b5a023c04704c600ce019834b0019011e0958f35069610f4700403b8b6a00840ad80950ce23c7412a8edc803f00ec03b856f00d618540f4803b00ee014c035801f0b5200fe2d98057006610ec02e401f807601dc0488093021e15bc035824d226a18540c781e90b6216cc0a3805b0056047c00f403b80ee0a2c05340318a9200642b04013802600c40ee85af07be01da018c1dd00ee011c035401383ba00fc044803103ea02642dd8085002601d4047803b00c2067c03180ab0056134c02c804b015d0216658803103ea022404c85bb007e004c0188089013216ec0478084813307ac0ef8eaa80630774236809d0132028c01f803104da004c0424031811200fc01883050372080c7a286f31e8d027604c803f03ba0c0c05383f700e2025c000409981120264058809d04c6040c0f58f44813b00fc04480a301620c1404e8099060615ec05981eb0de63b0a059cf451d823bf41368ed904fa0ddc3b187ea8163077423640a385ee00fa04ecec703d63d1a04cceb903d63c62044c03f1dde02644148eb503ca3a7c182809d0606028c044409d83ca3a7c1828ef5013a3b9a04cccf719f200fc0ee808f01320ca4042828b03ea01840258cb1015f071c03840a98152008204ccee7007e07743a581f508da0c1477886f31de9023e01f81dd064e0bdc3a581f4807f07740f9846d007e3bbc77282051bee07740f7808f1d6900fe0ee8099040207ac01f808f1d6d026678581ff03ce37fc760808f80c2075c2e8809700e301c43568020810b08f41c6800480eb3c9c75281f71dd1016610a8d0319f60dc4002c01500ea0214047815d015e01640028b0922ee1f8443581ad0042000c816828f17dd016600280af22ee1f848c38059027a2b92047c08500ea00460088020810b01d401081bf011e15440428189005a06ea047c075004205740018f211dee01dc0488263029e09547a7823f1dc101d6332816f00ee1994315824d1e9d010e2a48042808301040414043803201d2002c005008606d402c8a988087005451b4025804a051a013c0250041001600e80af00ee0244049802700fa023c04c810f005610e402180051836348c60b402780ee024c048811d003a02bc006811b035600bc0138043837608b43ef4005800a0e6c03b402f8086023c0a94005802a0c54002802e815f00542fe407580ea1582010c0150041003e07f800e800f001c0074025804a003a03dc07b001d016e02d800e811f023c00740a9897a003a052c4bb001d028607e800e81371314007409981f2003a04bc0fb001d01fe03f800e812702fc00740918172003a03ec07d001d005600a800e8007000c0074023833a008a02bc0571e31014e0298f16811b05e406d400b876e002a043c0dd04d9021600a80de810710bc2094007896e001a040c5f9000d01ee048800680b70204003402787360032010c2bf0126030c01085150aae1f8c2f587ed0f36016c02c83af05ba4cac491807b004e323203dc09916fe217c609405b80f6030a010c0210126030c02d807b8e022ca202dc0c30a1201641d791e726562ee4366892318ae04c4221811d06ba0bac35f9119080e0cec646804d00b61f7c3b28d45000d01d600384c1001d01be046800e80d3152c0a64029996200a2032ce2708761104712405fa0023ffc21e8e28806b116c003805f00ca00d4719406588761104718405f88b6001c81a8e35087a40c2011c5af00460d2202ec25f1d4d015e755825f1ddd015621d8eea80a73aa412f8eec80a3038c83c404f8966001a024c551002208c2023ccb1014d010e29080068073086c0c2401384261cca001c0390d521a94349869f05860b3c07780570006004c2cc85790085004e01c869f05860b3c34986a50d52) (ReplayFast.packedGroup 5 0xc2a008c015004a043400881fa804b152403b817b005a0004029401583c600540fe80250351004e03b80a1007d002e0028015010e002c01480ca801700540438029001e0054043800b032a4e243f087e30f76004c0e78027000e007a014c6c500510016002807680031fa4000402380460002016c08f000100a60938000804f050c00040259ade0002010c0890001006e03c8000802f056400040139cee0002008d1730001003e3148000801b12ac000400b895a0002004c04700010016000808f02510006000801100ee05740198013029d000603b8009000200cc026800f002600140138059001a019c4a24005802e00040028009009a00540058033012200dc2ec8349004a021c05581f9038a10d40fd4013806600ea007c04d00663454051803a801300cc002815d029d0016000800d002a002c01980990a920c7c018800f01260e64041805302f6001403580550051001617e800500be017448e8021013600d2000c017006600540058001013215242b0809109d6004c0358039001200b417e80850036022a004c0330016005c000801301320024035834b0cc601c2016c0330016005c000801301320054004854901221584275806b06960124018801b061e027c073810d045200b40fd401b8a9201a2009c0990a92158427580330126024418f80090a9602bc20080ad00aa091c99c8013008203dc00d817b0a8e01d401e8107061a00ac02d807f04820d5201ec03d0309006e0bb801a808315242a58611221a023400dc01b0621004e2a4856109d6024c2a58d1505e6247402881672219000604b8017002a002c0198013003e00040488105006602bc03d809d0082011200bc033015e01dc0488093002e015c037807d0056018403240578066325c031814f012a015c01440639fa20bca00bc0770126024401980af00c601bc03e802b00d6005c032406380ee00cc7e8806d00d500fe0a7803b9e423bdc12a82631dc234547a7402d83a2073c3188140801701dc00581a9005a00740d180cb0d8a05743ef803a805b002c0d486310066065c01681a322ee004c3f181a70f6600fc24d80a908f211940e6403f8066007c00084a91de2009401f8cb100c500b600581a9002a02640048031014e032a005c02d0016078c00a81fd0786297c0fd406381260bcc21c8051815e024464b802b00fe00d2016c0150066002c0588077012200b4043815d0b7e12a43f087bb230e01440548073019a0722028c06300a102c6005815d007700cc01380770122053c03180e102c20bcc012803a810f021c0c940af821e01da055c4a9003d01ce1d187af019e08d2016c00b00e600b40548027039e)) (q (ReplayFast.packedGroup 2 0x3c0128465021a42d2001c013002205740038002802b002c0004013802a0004006815d0026007a00ac549014a0082008c04f0061000600281e1002a07e403b802d000200440e2801d023a01940f18093012200ac09781fb005e1b543628016802b01dc00881c5005a00045b28081009604741ae806f0292) (ReplayFast.packedGroup 1 0x50002000c004800b000215242b1801b0031000e00180430029000e0008003001a001c011801e800f000c000800d039e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27755 : (runProg 6 (evenMask 217) (s27755,get4 s27755 0) p27755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s27755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,Z7618,(R u1 Z3 1)⟩,⟨Z1007,(R Z4855 u8 8),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5556 u87 87) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2679 u124 124),(R (R Z6775 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z174,(R Z4068 u87 87),(R Z7792 u94 94),Z174⟩,⟨Z1151,Z4992,Z1151,Z1151⟩,⟨Z2015,(R Z5808 u124 124),Z2015,Z2015⟩,⟨(R Z2865 u64 64),(R Z7172 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4386 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1343 90),Z5258,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2239 107),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4737 u8 8) u87 87),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1490 u61 61),(R Z5419 u87 87),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u113 Z2511 113),Z6486,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,(R Z7435 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7655 u94 94),(R u65 Z28 65)⟩,⟨Z1032,(R (R (R Z4880 u8 8) u102 102) u124 124),Z1032,Z1032⟩,⟨(R u43 Z1802 43),Z5667,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2731,Z6806,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z4216,(R Z7832 u64 64),(R u1 Z206 1)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z2052,Z5984,Z2052,Z2052⟩,⟨Z2882,(R (R Z7297 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨Z1384,Z5294,Z1384,Z1384⟩,⟨(R u107 Z2277 107),(R Z6314 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3328,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R Z5451 u124 124),Z1573,Z1573⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z7474,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7682,(R u65 Z65 65)⟩,⟨Z1068,Z4933,Z1068,Z1068⟩,⟨Z1856,Z5712,Z1856,Z1856⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6850 u94 94),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4284 u102 102),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1239,Z5196,Z1239,Z1239⟩,⟨Z2093,Z6120,Z2093,Z2093⟩,⟨(R u62 (R u42 Z2952 42) 62),(R (R Z7315 u16 16) u80 80),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨Z567,Z4564,Z567,Z567⟩,⟨Z1418,(R Z5329 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6376,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R Z7386 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z941,(R (R Z4796 u8 8) u124 124),Z941,Z941⟩,⟨(R u63 Z1591 63),Z5477,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2576 49),Z6608,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3686,Z7526,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4010 u8 8),(R Z7769 u94 94),(R u65 Z117 65)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨Z1889,(R Z5758 u124 124),Z1889,Z1889⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7056 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4338 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1267,(R Z5219 u124 124),Z1267,Z1267⟩,⟨(R u43 Z2214 43),Z6188,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3067,Z3067⟩⟩,⟨⟨(R u45 Z633 45),(R Z4632 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1445,Z5369,Z1445,Z1445⟩,⟨(R Z2483 u80 80),Z6436,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3517,(R Z7410 u64 64),Z3517,Z3517⟩⟩,⟨⟨Z991,(R (R Z4821 u8 8) u87 87),Z991,Z991⟩,⟨Z1636,(R Z5528 u87 87),Z1636,Z1636⟩,⟨Z2647,(R Z6688 u64 64),Z2647,Z2647⟩,⟨Z3758,Z7584,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R Z7626 u64 64),(R u1 Z9 1)⟩,⟨Z1018,(R Z4861 u8 8),Z1018,Z1018⟩,⟨(R u42 Z1742 42),(R Z5567 u87 87),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u49 Z2687 49),Z6780,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z179,(R Z4092 u102 102),Z7797,Z179⟩,⟨Z1155,Z4997,Z1155,Z1155⟩,⟨(R Z2021 u47 47),(R Z5828 u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2869,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z446 65),(R Z4394 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1353 90),(R Z5265 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6272 u16 16) u80 80),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7356 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z767,(R Z4742 u8 8),Z767,Z767⟩,⟨Z1507,(R (R Z5423 u87 87) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3599,Z7449,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7659 u64 64) u94 94),(R u65 Z32 65)⟩,⟨Z1037,(R Z4894 u8 8),Z1037,Z1037⟩,⟨(R u107 Z1819 107),Z5676,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u62 Z2748 62),Z6813,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4234,Z7838,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1205,Z5022,Z1205,Z1205⟩,⟨Z2060,Z6000,Z2060,Z2060⟩,⟨Z2886,(R (R Z7301 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z531 43),Z4520,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1391,(R Z5307 u124 124),Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6336,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R (R Z7373 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z905 u26 26),(R Z4780 u8 8),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u63 Z1579 63),Z5459,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2549 113),(R Z6574 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7480,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3919 u87 87),(R Z7688 u94 94),(R u65 Z69 65)⟩,⟨(R Z1090 u87 87),Z4940,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1863,(R Z5722 u124 124),Z1863,Z1863⟩,⟨(R u63 Z2796 63),(R (R Z6855 u64 64) u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z300,(R Z4302 u124 124),Z300,Z300⟩,⟨Z1243,Z5203,Z1243,Z1243⟩,⟨(R Z2099 u102 102),Z6132,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4580 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1422,(R Z5335 u87 87),Z1422,Z1422⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6388,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3467,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z959,(R Z4803 u8 8),Z959,Z959⟩,⟨Z1604,(R Z5484 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2588 49),Z6624,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R (R Z7538 u64 64) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4024 u8 8),(R Z7776 u94 94),(R u65 Z127 65)⟩,⟨(R u70 Z1124 70),Z4962,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1930 109),(R (R Z5765 u102 102) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2843,(R (R Z7062 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z351 u87 87),Z4350,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1279 u26 26),(R Z5226 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z6216,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨(R Z3077 u64 64),(R (R Z7335 u16 16) u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4639 u102 102) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1453 90),Z5377,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2490 49),Z6454,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3525,Z7415,Z3525,Z3525⟩⟩,⟨⟨Z995,(R Z4839 u8 8),Z995,Z995⟩,⟨Z1656,(R Z5535 u87 87),Z1656,Z1656⟩,⟨Z2653,(R Z6700 u64 64),Z2653,Z2653⟩,⟨Z3762,(R Z7597 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R Z7632 u64 64),(R u65 Z20 65)⟩,⟨Z1022,(R (R Z4868 u8 8) u102 102),Z1022,Z1022⟩,⟨(R (R Z1778 u102 102) u106 106),(R (R Z5578 u87 87) u124 124),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R u113 Z2712 113),Z6788,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z186,Z4104,Z7804,Z186⟩,⟨Z1159,Z5003,Z1159,Z1159⟩,⟨Z2043,(R Z5847 u124 124),Z2043,Z2043⟩,⟨Z2874,(R (R Z7184 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u42 Z474 42),(R Z4408 u87 87),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5272,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z6284 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7361 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4747 u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1515 u94 94),(R (R Z5428 u87 87) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2519 113),Z6526,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R Z7456 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z7668,(R u1 Z38 1)⟩,⟨Z1042,Z4922,Z1042,Z1042⟩,⟨Z1838,(R (R Z5684 u102 102) u124 124),Z1838,Z1838⟩,⟨(R u62 Z2754 62),Z6822,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4254,(R Z7851 u64 64),(R u65 Z232 65)⟩,⟨Z1216,(R Z5032 u102 102),Z1216,Z1216⟩,⟨(R Z2072 u8 8),Z6016,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2891,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),Z4540,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,Z5317,Z1398,Z1398⟩,⟨(R u109 Z2317 109),Z6352,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3412,(R (R Z7377 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z920 90),(R Z4787 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1583,(R Z5465 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2553 113),(R Z6584 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,Z7489,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3984 u8 8),(R Z7737 u94 94),(R u1 Z89 1)⟩,⟨Z1095,(R Z4944 u102 102),Z1095,Z1095⟩,⟨Z1880,(R Z5735 u124 124),Z1880,Z1880⟩,⟨(R u63 Z2807 63),Z6865,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4322,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1247,Z5210,Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6144,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4604,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1432,Z5353,Z1432,Z1432⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3493,(R (R Z7395 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z971,(R Z4808 u8 8),Z971,Z971⟩,⟨(R Z1621 u127 127),(R Z5491 u124 124),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2614 113),Z6648,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,(R Z7569 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4034 u8 8),(R (R Z7781 u64 64) u94 94),Z141⟩,⟨(R u70 Z1131 70),(R Z4969 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1949,(R Z5783 u124 124),Z1949,Z1949⟩,⟨Z2850,Z7077,Z2850,Z2850⟩⟩,⟨⟨(R u70 Z383 70),(R Z4357 u124 124),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1286 90),(R Z5231 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2229 107),(R (R Z6240 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R Z7339 u16 16) u80 80),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4660,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1467,(R Z5392 u102 102),Z1467,Z1467⟩,⟨(R u49 Z2496 49),Z6464,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3553,(R Z7422 u64 64),Z3553,Z3553⟩⟩,⟨⟨Z999,(R Z4844 u8 8),Z999,Z999⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5543 u87 87) u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2664,(R (R Z6764 u16 16) u80 80),Z2664,Z2664⟩,⟨Z3769,(R Z7601 u94 94),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,Z7648,(R u65 Z24 65)⟩,⟨Z1028,(R (R Z4873 u8 8) u124 124),Z1028,Z1028⟩,⟨(R (R Z1782 u102 102) u106 106),Z5658,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u113 Z2719 113),Z6796,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z190,(R Z4200 u87 87),(R Z7822 u64 64),Z190⟩,⟨Z1163,(R Z5009 u124 124),Z1163,Z1163⟩,⟨Z2048,(R (R Z5968 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2878,(R Z7277 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4476,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1362,Z5281,Z1362,Z1362⟩,⟨(R u43 Z2251 43),Z6300,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4770 u8 8) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 Z1528 62),(R Z5446 u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7464,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7675,(R u1 Z45 1)⟩,⟨Z1063,Z4927,Z1063,Z1063⟩,⟨Z1847,(R Z5699 u124 124),Z1847,Z1847⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6828 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4265,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1224 u8 8),(R Z5048 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4555,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1409,Z5322,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6364,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4791 u8 8) u102 102),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u63 Z1587 63),(R Z5470 u124 124),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2557 113),(R Z6592 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,(R Z7503 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3992 u8 8),(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z1100,(R Z4952 u87 87),Z1100,Z1100⟩,⟨Z1885,(R Z5753 u102 102),Z1885,Z1885⟩,⟨(R Z2834 u127 127),Z6874,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z333,Z4330,Z333,Z333⟩,⟨(R Z1251 u87 87),(R Z5214 u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),Z6160,(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7327 u16 16) u80 80),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4611 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1440 90),Z5363,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6420,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3500,Z7399,Z3500,Z3500⟩⟩,⟨⟨Z986,(R (R Z4815 u8 8) u87 87),Z986,Z986⟩,⟨Z1625,(R Z5522 u87 87),Z1625,Z1625⟩,⟨Z2628,Z6676,Z2628,Z2628⟩,⟨Z3733,Z7574,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4056,(R (R Z7786 u64 64) u94 94),(R Z166 u8 8)⟩,⟨(R u70 Z1140 70),(R Z4974 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z1967 u6 6) u46 46),(R (R Z5793 u102 102) u124 124),(R (R Z1967 u6 6) u46 46),(R (R Z1967 u6 6) u46 46)⟩,⟨Z2859,(R Z7137 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z391 70),(R Z4376 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1336 90),Z5249,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2234 107),(R (R Z6248 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7344 u16 16) u80 80) u94 94),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4712 u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1472,(R Z5400 u124 124),Z1472,Z1472⟩,⟨(R u113 Z2507 113),Z6478,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,Z7428,Z3574,Z3574⟩⟩,⟨⟨Z1003,(R Z4850 u8 8),Z1003,Z1003⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z5548 u87 87) u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2673,(R (R Z6769 u16 16) u80 80),Z2673,Z2673⟩,⟨Z3793,Z7608,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7619,(R u1 Z4 1)⟩,⟨Z1008,(R (R Z4856 u8 8) u124 124),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5561 u87 87) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2680 u124 124),(R (R Z6777 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z176,Z4076,(R (R Z7793 u64 64) u94 94),Z176⟩,⟨Z1152,Z4993,Z1152,Z1152⟩,⟨(R Z2017 u47 47),(R Z5811 u124 124),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2866 u64 64),(R (R Z7174 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4388 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1347 90),Z5259,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2240 107),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4739 u8 8),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1503,(R Z5420 u87 87),Z1503,Z1503⟩,⟨(R u113 Z2512 113),Z6488,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7443 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7656 u94 94),(R u65 Z29 65)⟩,⟨Z1034,(R Z4884 u8 8),Z1034,Z1034⟩,⟨Z1807,Z5668,Z1807,Z1807⟩,⟨Z2734,(R Z6809 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z211 1),Z4220,Z7833,(R u1 Z211 1)⟩,⟨Z1168,Z5017,Z1168,Z1168⟩,⟨Z2054,Z5992,Z2054,Z2054⟩,⟨Z2883,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u43 Z519 43),Z4500,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,(R Z5295 u124 124),Z1385,Z1385⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6316 u94 94),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3337,(R (R Z7370 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4776 u8 8) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1575,Z5455,Z1575,Z1575⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7475,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,Z7683,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1076,(R Z4934 u124 124),Z1076,Z1076⟩,⟨Z1858,(R Z5714 u124 124),Z1858,Z1858⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6851 u94 94),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4288,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1240,Z5197,Z1240,Z1240⟩,⟨Z2094,Z6122,Z2094,Z2094⟩,⟨(R u62 Z2957 62),(R (R Z7316 u16 16) u80 80),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z568,Z4570,Z568,Z568⟩,⟨Z1419,(R Z5330 u87 87),Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z6380,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z944,(R (R Z4799 u8 8) u87 87),Z944,Z944⟩,⟨(R u63 Z1592 63),(R Z5478 u124 124),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2578 49),Z6612,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3691,(R Z7530 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4012 u8 8),(R Z7771 u94 94),(R u65 Z118 65)⟩,⟨Z1110,(R Z4958 u102 102),Z1110,Z1110⟩,⟨Z1890,(R Z5761 u102 102),Z1890,Z1890⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7059 u16 16) u80 80) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z348,(R Z4340 u102 102),Z348,Z348⟩,⟨(R Z1275 u26 26),(R Z5223 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2222 43),(R Z6198 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3073 u64 64),(R (R Z7332 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4636 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1447,(R Z5370 u124 124),Z1447,Z1447⟩,⟨(R Z2484 u80 80),Z6440,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3519,Z7411,Z3519,Z3519⟩⟩,⟨⟨Z992,(R (R Z4822 u8 8) u87 87),Z992,Z992⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5529 u87 87) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2648,Z6692,Z2648,Z2648⟩,⟨Z3759,(R Z7588 u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,Z7627,(R u1 Z12 1)⟩,⟨Z1019,(R Z4863 u8 8),Z1019,Z1019⟩,⟨(R u42 Z1748 42),(R Z5568 u87 87),(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨(R u49 Z2688 49),Z6781,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z182,Z4096,Z7798,Z182⟩,⟨Z1156,Z4998,Z1156,Z1156⟩,⟨(R Z2022 u47 47),(R (R Z5829 u102 102) u124 124),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2870,(R (R Z7180 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z455,(R Z4396 u87 87),Z455,Z455⟩,⟨(R (R u90 Z1354 90) u94 94),Z5268,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z6276 u16 16) u80 80),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7357 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4743 u8 8) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1510,(R Z5424 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2516 113),Z6508,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3601,(R Z7453 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z7663,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4895 u8 8) u124 124),Z1038,Z1038⟩,⟨(R u107 Z1827 107),(R Z5677 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u62 Z2749 62),Z6814,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4236,(R Z7842 u64 64),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1206,Z5024,Z1206,Z1206⟩,⟨Z2061,Z6008,Z2061,Z2061⟩,⟨Z2887,(R (R Z7302 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z542 107),(R Z4524 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1393,(R Z5313 u87 87),Z1393,Z1393⟩,⟨(R u109 Z2314 109),Z6340,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R (R Z7374 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z906,(R (R Z4781 u8 8) u124 124),Z906,Z906⟩,⟨Z1580,Z5460,Z1580,Z1580⟩,⟨(R u113 Z2550 113),(R Z6576 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3653,(R Z7482 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R Z7701 u94 94),(R u65 Z70 65)⟩,⟨(R Z1091 u87 87),Z4941,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1870,(R Z5727 u102 102),Z1870,Z1870⟩,⟨Z2797,Z6856,Z2797,Z2797⟩⟩,⟨⟨Z317,(R Z4304 u124 124),Z317,Z317⟩,⟨Z1244,Z5204,Z1244,Z1244⟩,⟨Z2100,(R Z6134 u94 94),Z2100,Z2100⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7320 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z589,(R Z4592 u102 102),Z589,Z589⟩,⟨Z1423,(R Z5336 u87 87),Z1423,Z1423⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6392,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3488,(R (R Z7392 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z960,(R Z4804 u8 8),Z960,Z960⟩,⟨Z1610,(R (R Z5485 u102 102) u124 124),Z1610,Z1610⟩,⟨(R u49 Z2591 49),(R Z6628 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3712,Z7543,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4029 u8 8),(R Z7777 u94 94),(R u65 Z128 65)⟩,⟨Z1125,(R Z4963 u124 124),Z1125,Z1125⟩,⟨(R u109 Z1931 109),(R Z5771 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2844,(R (R Z7064 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u87 87),Z4352,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1281 90),(R (R Z5227 u87 87) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2226 107),Z6218,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3078 u64 64),(R (R Z7336 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4640 u102 102) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1456,(R Z5379 u124 124),Z1456,Z1456⟩,⟨(R u49 Z2491 49),Z6456,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩,⟨⟨Z996,(R Z4840 u8 8),Z996,Z996⟩,⟨Z1658,(R Z5537 u87 87),Z1658,Z1658⟩,⟨Z2654,(R Z6708 u64 64),Z2654,Z2654⟩,⟨Z3763,(R Z7598 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7634 u94 94),(R u65 Z21 65)⟩,⟨Z1023,(R Z4869 u8 8),Z1023,Z1023⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z5581 u87 87) u124 124),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R u113 Z2713 113),Z6789,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z187,Z4106,Z7808,Z187⟩,⟨Z1160,(R Z5004 u102 102),Z1160,Z1160⟩,⟨Z2044,(R Z5863 u124 124),Z2044,Z2044⟩,⟨Z2875,(R (R Z7186 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4410 u87 87) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5273,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z6288 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3317,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z830,(R (R Z4748 u8 8) u124 124),Z830,Z830⟩,⟨(R Z1516 u94 94),Z5443,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2520 113),(R Z6532 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3614,(R Z7457 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R Z7672 u64 64),(R u1 Z39 1)⟩,⟨Z1044,(R Z4923 u87 87),Z1044,Z1044⟩,⟨Z1840,Z5689,Z1840,Z1840⟩,⟨Z2757,Z6823,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),Z4256,(R Z7852 u64 64),(R u65 Z233 65)⟩,⟨Z1219,(R (R Z5033 u102 102) u124 124),Z1219,Z1219⟩,⟨Z2080,Z6020,Z2080,Z2080⟩,⟨Z2892,(R (R Z7307 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z551 107),(R Z4544 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,Z5318,Z1399,Z1399⟩,⟨(R u109 Z2318 109),Z6354,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3415,(R (R Z7378 u16 16) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z922,(R Z4788 u8 8),Z922,Z922⟩,⟨Z1584,Z5466,Z1584,Z1584⟩,⟨(R u113 Z2554 113),(R Z6586 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,(R Z7492 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3986 u8 8),Z7744,(R u1 Z91 1)⟩,⟨Z1096,Z4947,Z1096,Z1096⟩,⟨Z1881,Z5743,Z1881,Z1881⟩,⟨Z2810,Z6867,Z2810,Z2810⟩⟩,⟨⟨Z328,Z4324,Z328,Z328⟩,⟨(R Z1248 u87 87),Z5211,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6148,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3007 43),(R (R Z7324 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z613 u80 80),Z4608,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1433,(R Z5355 u102 102),Z1433,Z1433⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6404,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3495,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z983 u87 87),(R Z4809 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5500 u124 124),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3718,Z7570,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z161,(R Z4036 u8 8),(R Z7782 u94 94),Z161⟩,⟨(R u70 Z1133 70),(R Z4970 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R Z5789 u102 102),Z1955,Z1955⟩,⟨Z2852,(R Z7086 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z385,(R Z4358 u124 124),Z385,Z385⟩,⟨(R u90 Z1287 90),(R (R Z5232 u87 87) u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2230 107),(R (R Z6242 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3176 62),(R (R Z7340 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4664 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1468,(R Z5393 u102 102),Z1468,Z1468⟩,⟨(R u49 Z2499 49),Z6466,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3557,Z7424,Z3557,Z3557⟩⟩,⟨⟨Z1000,(R Z4845 u8 8),Z1000,Z1000⟩,⟨(R Z1673 u94 94),(R Z5544 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2666,(R (R Z6765 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3771,(R Z7602 u94 94),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7652 u94 94),(R u65 Z25 65)⟩,⟨Z1029,(R (R Z4876 u8 8) u102 102),Z1029,Z1029⟩,⟨Z1784,(R Z5660 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2720 113),(R Z6797 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z192,Z4206,Z7823,Z192⟩,⟨Z1164,Z5012,Z1164,Z1164⟩,⟨Z2049,Z5972,Z2049,Z2049⟩,⟨Z2879,(R (R Z7293 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),(R Z4484 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1365,(R Z5282 u124 124),Z1365,Z1365⟩,⟨(R u43 Z2252 43),Z6302,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3323,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4772 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 Z1534 62),Z5447,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2526 49),Z6552,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7465,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R Z7677 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1064,Z4928,Z1064,Z1064⟩,⟨Z1849,(R Z5702 u124 124),Z1849,Z1849⟩,⟨(R Z2782 u126 126),Z6843,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z276 70),Z4268,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1226 u8 8),(R Z5051 u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2084,(R (R Z6108 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4556,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1410,Z5323,Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R Z6366 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R (R Z7383 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u90 Z927 90),(R Z4792 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u63 Z1588 63),(R Z5473 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2558 113),(R Z6594 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3680,Z7507,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3996 u8 8) u87 87),(R Z7758 u64 64),(R u1 Z104 1)⟩,⟨Z1102,Z4954,Z1102,Z1102⟩,⟨Z1886,Z5754,Z1886,Z1886⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z6880 u64 64),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z335,Z4332,Z335,Z335⟩,⟨(R Z1252 u87 87),Z5215,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),(R Z6168 u64 64),(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7328 u16 16) u80 80),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4612 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u90 Z1441 90),Z5364,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6424,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3503,(R Z7402 u94 94),Z3503,Z3503⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4816 u8 8) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1626,(R (R Z5524 u87 87) u102 102),Z1626,Z1626⟩,⟨Z2642,Z6680,Z2642,Z2642⟩,⟨Z3735,Z7576,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4062,(R Z7787 u94 94),(R Z167 u8 8)⟩,⟨(R Z1143 u94 94),(R Z4975 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z1969 u6 6) u46 46),Z5798,(R (R Z1969 u6 6) u46 46),(R (R Z1969 u6 6) u46 46)⟩,⟨(R Z2861 u64 64),(R Z7138 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4378 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1337 90),(R Z5250 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2235 107),(R (R Z6252 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7345 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4734 u8 8),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1477,Z5408,Z1477,Z1477⟩,⟨(R u113 Z2508 113),Z6480,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,Z7429,Z3575,Z3575⟩⟩,⟨⟨Z1004,(R (R Z4851 u8 8) u102 102),Z1004,Z1004⟩,⟨Z1678,(R Z5552 u87 87),Z1678,Z1678⟩,⟨(R Z2675 u124 124),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3794,Z7609,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R Z7622 u64 64),(R u1 Z5 1)⟩,⟨Z1009,(R Z4859 u8 8),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5562 u87 87) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2681,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z177,Z4080,(R (R Z7795 u64 64) u94 94),Z177⟩,⟨Z1153,(R Z4994 u102 102),Z1153,Z1153⟩,⟨(R Z2018 u47 47),(R Z5819 u102 102),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2867,(R (R Z7175 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4390 u87 87) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1348 90),(R Z5260 u102 102),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2241 107),(R (R Z6262 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3310,(R (R Z7354 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4740 u8 8),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1505,(R Z5421 u87 87),Z1505,Z1505⟩,⟨(R u113 Z2513 113),(R Z6492 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R Z7444 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7657 u94 94),(R u65 Z30 65)⟩,⟨Z1035,(R Z4885 u8 8),Z1035,Z1035⟩,⟨(R u107 Z1815 107),(R Z5669 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u62 Z2742 62),Z6811,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4224 u102 102),Z7834,(R u1 Z213 1)⟩,⟨Z1201,(R Z5018 u124 124),Z1201,Z1201⟩,⟨Z2055,(R Z5994 u94 94),Z2055,Z2055⟩,⟨Z2884,(R (R Z7299 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u43 Z522 43),(R Z4504 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1386,Z5303,Z1386,Z1386⟩,⟨(R u45 Z2310 45),Z6320,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,(R (R Z7371 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z883,(R Z4777 u8 8),Z883,Z883⟩,⟨(R u63 Z1576 63),(R Z5456 u102 102),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2531 49),(R Z6568 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z7478 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R Z7684 u64 64),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1077,Z4937,Z1077,Z1077⟩,⟨Z1859,Z5720,Z1859,Z1859⟩,⟨Z2787,(R Z6852 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4296,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1241,Z5198,Z1241,Z1241⟩,⟨Z2095,Z6124,Z2095,Z2095⟩,⟨(R u62 (R u42 Z2958 42) 62),(R (R Z7317 u16 16) u80 80),(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨Z579,Z4572,Z579,Z579⟩,⟨Z1420,(R (R Z5332 u87 87) u102 102),Z1420,Z1420⟩,⟨(R u109 Z2327 109),Z6384,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3464,(R (R Z7388 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z945,(R Z4801 u8 8),Z945,Z945⟩,⟨Z1599,(R Z5481 u102 102),Z1599,Z1599⟩,⟨(R u49 Z2579 49),Z6616,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,(R Z7531 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u8 8),(R Z7772 u94 94),(R u65 Z125 65)⟩,⟨Z1113,Z4959,Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z5763 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2840,(R (R Z7060 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u87 87),Z4342,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1276 u26 26),(R Z5224 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2223 43),Z6204,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3074 u64 64),(R (R Z7333 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4637 u102 102) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1450 90),Z5373,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R Z2485 u80 80),(R Z6448 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3521,Z7413,Z3521,Z3521⟩⟩,⟨⟨Z993,(R (R (R Z4823 u8 8) u87 87) u124 124),Z993,Z993⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5532 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2651,Z6694,Z2651,Z2651⟩,⟨Z3760,Z7593,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7628,(R u1 Z18 1)⟩,⟨Z1020,(R Z4864 u8 8),Z1020,Z1020⟩,⟨(R u42 Z1749 42),(R (R Z5569 u87 87) u124 124),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R u49 Z2694 49),(R Z6784 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z184,Z4101,(R Z7802 u64 64),Z184⟩,⟨Z1157,(R Z4999 u124 124),Z1157,Z1157⟩,⟨Z2032,(R (R Z5832 u102 102) u124 124),Z2032,Z2032⟩,⟨Z2871,(R (R Z7182 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z459,(R Z4402 u87 87),Z459,Z459⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5269 u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (R Z6278 u16 16) u80 80),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7358 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4744 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1513 u94 94),(R Z5426 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2517 113),Z6518,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3602,(R Z7454 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7666 u64 64),Z35⟩,⟨Z1040,(R (R Z4898 u8 8) u124 124),Z1040,Z1040⟩,⟨(R u107 Z1828 107),(R Z5682 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2750,Z6819,Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4240,Z7843,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1208,(R Z5026 u124 124),Z1208,Z1208⟩,⟨Z2063,Z6012,Z2063,Z2063⟩,⟨Z2889,(R (R Z7303 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),Z4528,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1395,Z5315,Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z6346 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,(R (R Z7375 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z907 u26 26),(R Z4784 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u63 Z1581 63),(R Z5461 u124 124),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2551 113),(R Z6580 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3654,Z7483,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u8 8),Z7708,(R u65 Z71 65)⟩,⟨Z1093,Z4942,Z1093,Z1093⟩,⟨Z1875,(R Z5728 u102 102),Z1875,Z1875⟩,⟨(R u63 Z2801 63),Z6858,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z318,(R Z4314 u87 87),Z318,Z318⟩,⟨Z1245,(R Z5205 u124 124),Z1245,Z1245⟩,⟨(R Z2101 u102 102),(R Z6136 u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2999,(R (R Z7321 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),Z4596,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1430,(R (R Z5337 u87 87) u124 124),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6394,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3489,(R (R Z7393 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R Z4805 u8 8) u102 102),Z962,Z962⟩,⟨(R Z1619 u87 87),Z5489,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2602 113),Z6638,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3713,(R Z7556 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4031 u8 8),(R Z7778 u94 94),(R u65 Z130 65)⟩,⟨(R u70 Z1127 70),(R Z4967 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1939 u102 102),Z5779,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2846,(R (R Z7065 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u70 Z380 70),Z4354,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1283 90),(R Z5228 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2227 107),(R Z6232 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R (R Z7337 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1464 u124 124),(R Z5382 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2492 49),(R Z6458 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3546,Z7418,Z3546,Z3546⟩⟩,⟨⟨Z997,(R (R Z4841 u8 8) u102 102),Z997,Z997⟩,⟨Z1660,(R Z5538 u87 87),Z1660,Z1660⟩,⟨Z2660,(R Z6712 u64 64),Z2660,Z2660⟩,⟨Z3764,(R Z7599 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R Z7643 u94 94),(R u65 Z22 65)⟩,⟨Z1026,(R Z4871 u8 8),Z1026,Z1026⟩,⟨(R Z1780 u102 102),Z5653,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2714 113),(R Z6792 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z188,Z4108,Z7812,Z188⟩,⟨Z1161,Z5007,Z1161,Z1161⟩,⟨Z2046,Z5960,Z2046,Z2046⟩,⟨Z2876,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4412 u87 87) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1360,(R Z5274 u124 124),Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4768 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1517 u94 94),Z5444,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2521 113),(R Z6534 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3615,(R Z7458 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7673,(R u1 Z43 1)⟩,⟨Z1050,Z4925,Z1050,Z1050⟩,⟨Z1841,(R Z5690 u124 124),Z1841,Z1841⟩,⟨Z2764,Z6824,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),(R Z4258 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1222 u8 8),Z5038,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2081,Z6022,Z2081,Z2081⟩,⟨(R u49 Z2902 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4553,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1407,(R Z5319 u102 102),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6356,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3417,(R (R Z7379 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z923 90),(R Z4789 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1585 63),Z5468,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2555 113),(R Z6588 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3674,Z7493,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3988 u8 8),Z7750,(R u1 Z92 1)⟩,⟨Z1097,Z4948,Z1097,Z1097⟩,⟨Z1882,(R Z5744 u124 124),Z1882,Z1882⟩,⟨Z2816,(R Z6868 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z330,Z4326,Z330,Z330⟩,⟨(R Z1249 u87 87),Z5212,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u42 Z2175 42),Z6152,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R u43 Z3009 43),(R (R Z7325 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4609 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1434 u26 26),Z5358,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6412,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3496,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4810 u8 8) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5503 u124 124),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3719,Z7572,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4038 u8 8) u124 124),(R Z7783 u94 94),(R Z164 u8 8)⟩,⟨Z1134,(R (R Z4971 u87 87) u102 102),Z1134,Z1134⟩,⟨(R Z1964 u46 46),(R Z5791 u102 102),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2853,(R Z7098 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z386,(R Z4359 u124 124),Z386,Z386⟩,⟨Z1306,Z5247,Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R (R Z6244 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7341 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4696,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1469,(R (R Z5394 u102 102) u124 124),Z1469,Z1469⟩,⟨(R u49 Z2505 49),Z6468,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3559,(R Z7425 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1001,(R (R Z4846 u8 8) u124 124),Z1001,Z1001⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5546 u87 87),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2667,(R (R Z6766 u16 16) u80 80),Z2667,Z2667⟩,⟨Z3773,(R Z7603 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R Z7653 u94 94),(R u65 Z26 65)⟩,⟨Z1030,(R (R Z4878 u8 8) u102 102),Z1030,Z1030⟩,⟨(R u43 Z1789 43),Z5663,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),Z6801,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z193,Z4208,(R Z7826 u64 64),Z193⟩,⟨Z1165,(R Z5013 u102 102),Z1165,Z1165⟩,⟨Z2050,Z5976,Z2050,Z2050⟩,⟨Z2880,(R (R Z7294 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4488,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1371,(R Z5288 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2273 107),Z6304,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3324,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5449,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u49 Z2527 49),Z6554,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7468,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7678,(R u65 Z63 65)⟩,⟨Z1065,(R Z4929 u102 102),Z1065,Z1065⟩,⟨Z1850,Z5708,Z1850,Z1850⟩,⟨(R Z2783 u102 102),(R Z6848 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4274,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1227 u8 8),Z5193,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2085,Z6112,Z2085,Z2085⟩,⟨(R u113 Z2928 113),(R (R Z7313 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,(R Z4558 u102 102),Z559,Z559⟩,⟨Z1411,(R Z5324 u124 124),Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R Z6368 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3437,(R (R Z7384 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z932,(R Z4794 u8 8),Z932,Z932⟩,⟨Z1589,Z5474,Z1589,Z1589⟩,⟨Z2574,(R (R Z6598 u64 64) u94 94),Z2574,Z2574⟩,⟨Z3682,(R Z7511 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4004 u8 8),Z7759,(R u65 Z115 65)⟩,⟨Z1104,Z4955,Z1104,Z1104⟩,⟨Z1887,Z5756,Z1887,Z1887⟩,⟨(R Z2836 u87 87),(R Z6883 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z341,Z4334,Z341,Z341⟩,⟨Z1254,Z5217,Z1254,Z1254⟩,⟨(R u43 Z2212 43),Z6180,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3045 107),(R (R Z7329 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z618,(R Z4624 u102 102),Z618,Z618⟩,⟨(R u90 Z1442 90),(R Z5365 u102 102),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2478,Z6428,Z2478,Z2478⟩,⟨Z3505,Z7403,Z3505,Z3505⟩⟩,⟨⟨Z989,(R (R Z4817 u8 8) u87 87),Z989,Z989⟩,⟨Z1627,(R Z5525 u87 87),Z1627,Z1627⟩,⟨Z2645,Z6682,Z2645,Z2645⟩,⟨Z3739,(R Z7577 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z172,Z4064,(R (R Z7790 u64 64) u94 94),Z172⟩,⟨Z1149,(R (R Z4976 u87 87) u124 124),Z1149,Z1149⟩,⟨Z2003,(R Z5799 u124 124),Z2003,Z2003⟩,⟨(R Z2862 u64 64),(R (R Z7144 u64 64) u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4380 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1341 90),Z5253,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2236 107),(R (R Z6254 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7348 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,(R Z4735 u8 8),Z724,Z724⟩,⟨Z1483,(R Z5409 u124 124),Z1483,Z1483⟩,⟨(R u113 Z2509 113),Z6482,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3581,Z7430,Z3581,Z3581⟩⟩,⟨⟨Z1005,(R Z4852 u8 8),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5554 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2676 u124 124),(R (R Z6773 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3795,Z7612,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3818,Z7623,(R u1 Z8 1)⟩,⟨Z1016,(R (R Z4860 u8 8) u102 102),Z1016,Z1016⟩,⟨Z1731,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1731,Z1731⟩,⟨(R u49 Z2682 49),Z6779,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,Z4084,(R (R Z7796 u64 64) u94 94),Z178⟩,⟨Z1154,Z4995,Z1154,Z1154⟩,⟨(R Z2020 u47 47),(R (R Z5820 u102 102) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2868,(R (R Z7176 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4392 u87 87) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1349 90),Z5263,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2242,(R (R Z6264 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7355 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4741 u8 8),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1506,(R Z5422 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2514 113),(R Z6498 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3598,Z7446,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7658 u94 94),(R u65 Z31 65)⟩,⟨Z1036,(R (R Z4886 u8 8) u124 124),Z1036,Z1036⟩,⟨(R u107 Z1818 107),Z5675,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u62 Z2745 62),Z6812,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4228,Z7837,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1203,(R Z5021 u102 102),Z1203,Z1203⟩,⟨Z2057,(R Z5996 u94 94),Z2057,Z2057⟩,⟨Z2885,(R (R Z7300 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z530 43),Z4514,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1388,(R Z5304 u124 124),Z1388,Z1388⟩,⟨(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61),Z6332,(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,(R (R Z7372 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z904 u26 26),(R Z4779 u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1578,Z5457,Z1578,Z1578⟩,⟨(R u49 Z2532 49),(R Z6572 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3644,Z7479,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3918 u87 87),(R Z7687 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1089 u87 87),(R Z4938 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1862,Z5721,Z1862,Z1862⟩,⟨(R u63 Z2795 63),(R Z6853 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4300,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1242,Z5199,Z1242,Z1242⟩,⟨(R Z2096 u102 102),Z6128,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u42 Z2960 42),(R (R Z7318 u16 16) u80 80),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R Z587 u16 16),Z4576,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1421,(R Z5333 u87 87),Z1421,Z1421⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R (R Z7390 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z957,(R Z4802 u8 8),Z957,Z957⟩,⟨Z1601,(R Z5483 u102 102),Z1601,Z1601⟩,⟨(R u49 Z2587 49),Z6620,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R Z7532 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4020 u8 8) u102 102),(R (R Z7775 u64 64) u94 94),(R u65 Z126 65)⟩,⟨Z1122,Z4961,Z1122,Z1122⟩,⟨(R u45 Z1898 45),(R Z5764 u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2841,(R (R Z7061 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z350 u87 87),Z4344,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1278 u26 26),(R Z5225 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),Z6208,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3075 u64 64),(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4638 u102 102) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1451 90),(R Z5374 u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R Z2486 u80 80),Z6450,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3524,(R Z7414 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z994,(R Z4838 u8 8),Z994,Z994⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5533 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2652,(R Z6698 u64 64),Z2652,Z2652⟩,⟨Z3761,(R Z7596 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7629 u64 64),(R u65 Z19 65)⟩,⟨Z1021,(R (R Z4865 u8 8) u124 124),Z1021,Z1021⟩,⟨Z1754,(R Z5577 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2708 113),Z6786,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z185,Z4103,Z7803,Z185⟩,⟨Z1158,Z5002,Z1158,Z1158⟩,⟨Z2038,(R Z5844 u124 124),Z2038,Z2038⟩,⟨Z2873,(R (R Z7183 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R u42 Z463 42),(R Z4404 u87 87),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5270,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 (R u42 Z2246 42) 43),(R (R Z6280 u16 16) u80 80),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7360 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4746 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5427 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3604,(R Z7455 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7667,(R u1 Z37 1)⟩,⟨Z1041,Z4921,Z1041,Z1041⟩,⟨Z1837,(R Z5683 u102 102),Z1837,Z1837⟩,⟨(R u62 Z2751 62),(R Z6820 u94 94),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4244 u124 124),(R Z7845 u64 64),(R u65 Z231 65)⟩,⟨Z1210,(R Z5031 u102 102),Z1210,Z1210⟩,⟨Z2066,Z6014,Z2066,Z2066⟩,⟨Z2890,(R (R Z7305 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z547 107),Z4536,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,Z5316,Z1397,Z1397⟩,⟨(R u109 Z2316 109),(R Z6348 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3388,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4785 u8 8) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u63 Z1582 63),Z5464,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2552 113),(R Z6582 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,(R Z7485 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u8 8),(R Z7722 u64 64),Z88⟩,⟨(R Z1094 u87 87),Z4943,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R (R Z5729 u102 102) u124 124),Z1879,Z1879⟩,⟨(R u63 Z2802 63),Z6864,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z320,(R Z4316 u87 87),Z320,Z320⟩,⟨Z1246,(R Z5208 u87 87),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6140,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3002 43),(R (R Z7322 u16 16) u80 80),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨Z1431,Z5352,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6396,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3491,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z970,(R Z4806 u8 8),Z970,Z970⟩,⟨(R (R Z1620 u87 87) u127 127),Z5490,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2605 113),Z6640,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,Z7568,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z139,(R Z4032 u8 8),(R Z7779 u94 94),Z139⟩,⟨Z1128,(R Z4968 u87 87),Z1128,Z1128⟩,⟨Z1944,(R Z5780 u124 124),Z1944,Z1944⟩,⟨Z2847,Z7074,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z382 70),Z4356,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u90 Z1284 90),(R Z5230 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2228 107),(R (R Z6236 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R (R Z7338 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4658,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1466,(R Z5387 u124 124),Z1466,Z1466⟩,⟨(R u49 Z2495 49),(R Z6460 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,Z7419,Z3547,Z3547⟩⟩,⟨⟨Z998,(R Z4842 u8 8),Z998,Z998⟩,⟨Z1669,(R (R Z5539 u87 87) u124 124),Z1669,Z1669⟩,⟨Z2661,(R Z6739 u94 94),Z2661,Z2661⟩,⟨Z3765,(R Z7600 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z7647,(R u65 Z23 65)⟩,⟨Z1027,(R Z4872 u8 8),Z1027,Z1027⟩,⟨(R Z1781 u106 106),(R Z5655 u102 102),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2718 113),Z6794,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z189,(R Z4112 u124 124),Z7819,Z189⟩,⟨Z1162,Z5008,Z1162,Z1162⟩,⟨Z2047,Z5964,Z2047,Z2047⟩,⟨Z2877,Z7253,Z2877,Z2877⟩⟩,⟨⟨(R u90 Z488 90),Z4472,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1361,Z5280,Z1361,Z1361⟩,⟨(R u43 Z2250 43),Z6296,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3319,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 Z1523 62),Z5445,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2522,(R Z6536 u94 94),Z2522,Z2522⟩,⟨Z3616,(R (R Z7460 u64 64) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7674,(R u1 Z44 1)⟩,⟨Z1051,Z4926,Z1051,Z1051⟩,⟨Z1843,Z5698,Z1843,Z1843⟩,⟨Z2773,Z6825,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),(R Z4260 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1223,Z5047,Z1223,Z1223⟩,⟨Z2082,Z6024,Z2082,Z2082⟩,⟨(R (R Z2916 u41 41) u61 61),(R (R Z7310 u16 16) u80 80),(R (R Z2916 u41 41) u61 61),(R (R Z2916 u41 41) u61 61)⟩⟩,⟨⟨(R u107 Z556 107),Z4554,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1408,Z5320,Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R (R Z7381 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u90 Z924 90),(R Z4790 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1586,Z5469,Z1586,Z1586⟩,⟨(R u113 Z2556 113),(R Z6590 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7502,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u8 8),Z7752,(R u1 Z100 1)⟩,⟨Z1099,(R Z4949 u124 124),Z1099,Z1099⟩,⟨Z1884,(R Z5747 u124 124),Z1884,Z1884⟩,⟨Z2819,Z6870,Z2819,Z2819⟩⟩,⟨⟨Z331,Z4328,Z331,Z331⟩,⟨(R Z1250 u87 87),Z5213,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z6156,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7326 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z615,(R Z4610 u124 124),Z615,Z615⟩,⟨(R Z1435 u26 26),(R Z5360 u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6416 u94 94),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3498,Z7398,Z3498,Z3498⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4814 u8 8) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5521 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2626,Z6674,Z2626,Z2626⟩,⟨Z3722,Z7573,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4040 u8 8) u124 124),(R Z7784 u94 94),Z165⟩,⟨(R u70 Z1137 70),(R Z4972 u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R Z1965 u6 6) u46 46),(R Z5792 u102 102),(R (R Z1965 u6 6) u46 46),(R (R Z1965 u6 6) u46 46)⟩,⟨Z2856,(R Z7136 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z389,(R Z4360 u124 124),Z389,Z389⟩,⟨(R u90 Z1335 90),Z5248,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2233 107),(R (R Z6246 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4700 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1471,Z5398,Z1471,Z1471⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,Z7426,Z3572,Z3572⟩⟩,⟨⟨Z1002,(R Z4849 u8 8),Z1002,Z1002⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5547 u87 87),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2670,(R (R Z6767 u16 16) u80 80),Z2670,Z2670⟩,⟨Z3774,(R (R Z7604 u64 64) u94 94),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7654 u94 94),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z4879 u8 8) u102 102),Z1031,Z1031⟩,⟨(R u43 Z1801 43),(R Z5664 u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2726 113),(R Z6805 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z4212,(R Z7829 u64 64),Z194⟩,⟨Z1166,Z5014,Z1166,Z1166⟩,⟨Z2051,Z5980,Z2051,Z2051⟩,⟨Z2881,(R (R Z7295 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4496,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1383,(R (R Z5289 u102 102) u124 124),Z1383,Z1383⟩,⟨(R u107 Z2275 107),Z6312,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3325,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,Z5450,Z1572,Z1572⟩,⟨(R u49 Z2528 49),Z6560,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,Z7469,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7679,(R u65 Z64 65)⟩,⟨Z1067,Z4932,Z1067,Z1067⟩,⟨Z1853,(R Z5709 u102 102),Z1853,Z1853⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6849 u94 94),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4280,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1238,(R Z5194 u87 87),Z1238,Z1238⟩,⟨Z2092,Z6116,Z2092,Z2092⟩,⟨Z2946,(R (R Z7314 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z565,(R Z4560 u102 102),Z565,Z565⟩,⟨Z1413,(R Z5328 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6372,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R (R Z7385 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z936,(R Z4795 u8 8),Z936,Z936⟩,⟨(R u63 Z1590 63),Z5476,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2575,(R (R Z6600 u64 64) u94 94),Z2575,Z2575⟩,⟨Z3684,Z7514,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4008 u8 8),(R Z7765 u64 64),(R u65 Z116 65)⟩,⟨Z1106,Z4956,Z1106,Z1106⟩,⟨Z1888,Z5757,Z1888,Z1888⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7054 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z344,Z4336,Z344,Z344⟩,⟨Z1266,Z5218,Z1266,Z1266⟩,⟨(R u43 Z2213 43),Z6184,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7330 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4630 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1444,Z5368,Z1444,Z1444⟩,⟨Z2482,Z6432,Z2482,Z2482⟩,⟨Z3506,Z7406,Z3506,Z3506⟩⟩,⟨⟨Z990,(R (R (R Z4818 u8 8) u87 87) u102 102),Z990,Z990⟩,⟨Z1630,(R Z5527 u87 87),Z1630,Z1630⟩,⟨Z2646,Z6684,Z2646,Z2646⟩,⟨Z3756,(R Z7579 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z173,(R Z4066 u87 87),(R Z7791 u94 94),Z173⟩,⟨Z1150,Z4991,Z1150,Z1150⟩,⟨Z2006,Z5807,Z2006,Z2006⟩,⟨(R Z2864 u64 64),Z7149,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4384 u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1342 90),Z5254,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2237 107),(R (R Z6256 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4736 u8 8),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1489 u61 61),(R Z5412 u124 124),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u113 Z2510 113),Z6484,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3582,(R Z7433 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z1006,(R Z4854 u8 8),Z1006,Z1006⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5555 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2678 u124 124),(R (R Z6774 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3799,Z7613,Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27755 ok27755)
