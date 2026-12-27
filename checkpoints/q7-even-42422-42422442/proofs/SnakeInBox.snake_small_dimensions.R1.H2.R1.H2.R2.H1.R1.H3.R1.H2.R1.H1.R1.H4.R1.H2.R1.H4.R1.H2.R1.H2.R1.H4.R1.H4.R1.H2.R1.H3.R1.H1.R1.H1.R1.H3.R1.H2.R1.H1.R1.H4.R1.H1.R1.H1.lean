import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 15570108472) (lf 57349)) (node (lf 130304812884133) (lf 123158724870216) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132676) (lf 950349690724188172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590605) (lf 846766899831537684) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 9150404802561591132190) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 129756532932664) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 801734202898137130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 19059671052) (lf 1116999922052169780) (lf 19059671052) (lf 19059671052)) (node (lf 172631513251882) (lf 8264952087519248678956) (lf 172631513251882) (lf 172631513251882)) (node (lf 1843297) (lf 7010402336126691033100) (lf 1843297) (lf 1843297)) (node (lf 1144052860663513322) (lf 96768029491236) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 31338833174537) (lf 112160789856286) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 8265042165009354391606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 882808890453426188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227941) (lf 882808892466692138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3178857) (lf 16376103028) (lf 1597587)) (node (lf 7449600049) (lf 138552290541646) (lf 7449600049) (lf 7449600049)) (node (lf 1712209) (lf 116008409301012) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 7010555462912068419604) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 17047249022) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 8855364983772758523934) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967257) (lf 1062965523690389572) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 97867272749106) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8191210140627843072142) (lf 107215269298240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956087) (lf 9150512896649229615148) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990885) (lf 792721504743063564) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 12617809956) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 97318121824393) (lf 123156577386536) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 900825484228100160) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 129751768203276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 8707664940288851722288) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 4362477609) (lf 139654889193596) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595529) (lf 1310803) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 1062952876085444628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 1080971123556745246) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841239) (lf 810740297540993064) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 765699906710355976) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 1540256) (lf 16712130791) (lf 16712130791))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200686117023) (lf 9371765743541136310324) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852597349) (lf 747674507715854348) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 96768163708966) (lf 3187075) (lf 3187075))) (node (node (lf 128654404575394) (lf 100067638165556) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560226109437932765320) (lf 9371954901322555981888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 846770197963816974) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 8707718983484380266544) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 1080969475564863656) (lf 9150359766565317345310) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726248130400632900) (lf 1004400585250062384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 801730904363253796) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282224791) (lf 94568939421740) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 9298023796645367906344) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369941) (lf 792708304966385672) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 91270471270436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3691323431) (lf 1135030262339436640) (lf 3691323431) (lf 3691323431)) (node (lf 106115691323553) (lf 1144013269855010868) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 6567833600744187363340) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 7010555475006696325162) (lf 3424537) (lf 3424537))) (node (node (lf 97318390292645) (lf 131953610063926) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 1117024657037197396) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 765699907515662356) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457357) (lf 1044938479589195826) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 16375513144) (lf 1138821)) (node (lf 8707655931444491223180) (lf 139651399532616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 122604942196748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 7010510426915794632724) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167489035) (lf 13826023502) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864341) (lf 7527136360068471586846) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 1826872) (lf 2023647) (lf 2023647)) (node (lf 68727597867109) (lf 882798996190953514) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1288081174635470870) (lf 918841538581725238) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139101174472877) (lf 819749695819005996) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457315920) (lf 6051198665889813790732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065690716) (lf 8707664933691781955620) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 26940786647049) (lf 131951999451166) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 9371864823832450269238) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129453998121) (lf 12617613324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 1098981674580869162) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 134153170223166) (lf 2483101701)) (node (lf 7449436199) (lf 16643981396) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412361) (lf 1062965520469164052) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 801722101290909716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113260302033030) (lf 878296495940796446) (lf 113260302033030) (lf 113260302033030)) (node (lf 1098977826827436180) (lf 1134993975838146590) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 991321) (lf 15570108499) (lf 991321) (lf 991321)) (node (lf 1135043461982863540) (lf 12617777208) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15033704606) (lf 1008913531800387648) (lf 15033704606) (lf 15033704606)) (node (lf 516151) (lf 8855446056262632734764) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1062937482385784844) (lf 1990887) (lf 1990887)) (node (lf 14093884496544365527102) (lf 9003074047650059616292) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 9150503900445091135552) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 855780690384846896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672361) (lf 756691604454309918) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 950363985986175012) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 8707718968091217477652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12080816274) (lf 1144021518340046878) (lf 12080816274) (lf 12080816274)) (node (lf 1107989974220161190) (lf 9297969753449839362088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 10738532360) (lf 1728715) (lf 1728715)) (node (lf 17114783975) (lf 13154648132) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 1117004870861127756) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650863194270) (lf 8265006135112823734324) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 8707610877302113878028) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 103365233541158) (lf 3293443) (lf 3293443))) (node (node (lf 1417261) (lf 113261777895476) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 127555160834096) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 100617462112403) (lf 7084360459103108497438) (lf 100617462112403) (lf 100617462112403)) (node (lf 729111) (lf 950363986791481392) (lf 729111) (lf 729111)) (node (lf 132507057660081) (lf 1044925284241702948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825377289) (lf 1080958479508570156) (lf 3825377289) (lf 3825377289)) (node (lf 66524816023605) (lf 9371864816135868874792) (lf 66524816023605) (lf 66524816023605)) (node (lf 1024093) (lf 7010564463514253410312) (lf 1024093) (lf 1024093)) (node (lf 136905708339416) (lf 846770199440212004) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1035927981128999074) (lf 1117024662070427760) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115624304800) (lf 9371954894725486215220) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449944167) (lf 8707655913298387664908) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 801734195918815274) (lf 3391773) (lf 3391773))) (node (node (lf 103915460059301) (lf 109964048269376) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 9372026976508780085344) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824868412175078228012) (lf 103364831641620) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440975) (lf 8707718984583891894322) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1062957276816310340) (lf 1138823)) (node (lf 3288686631) (lf 131955086458956) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 1098994316951322636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 846770198366470164) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 94567463469188) (lf 1597524) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915996995733) (lf 9298023791147809767454) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 134154580099188) (lf 2023575) (lf 2023575)) (node (lf 68727329169461) (lf 11409817642) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88521357615247) (lf 1008913531129298998) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551351550124) (lf 9371765739143089799212) (lf 138551351550124) (lf 138551351550124)) (node (lf 8302034753247350751392) (lf 666609714423037964) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527069) (lf 855774093315080228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727112224777) (lf 94569274638376) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 1116992771199762486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 104463000387596) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506477) (lf 104465013653546) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 130857722298476) (lf 4630618117)) (node (lf 4228177935) (lf 136354475212896) (lf 4228177935) (lf 4228177935)) (node (lf 62127843418185) (lf 122606956314666) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 9002812830075578630164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403094675) (lf 900809546275553310) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930803) (lf 9371954882630858309662) (lf 34638441930803) (lf 34638441930803)) (node (lf 136354476007624) (lf 5239505895649074839560) (lf 136354476007624) (lf 136354476007624)) (node (lf 2023543) (lf 129753110380600) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 1135012670153392192) (lf 303139) (lf 303139)) (node (lf 1040447) (lf 9372062976718496792620) (lf 1040447) (lf 1040447)) (node (lf 1925315) (lf 6567779557548658819084) (lf 1925315) (lf 1925315)) (node (lf 140204578889919) (lf 6567806593440074252326) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044931881915957412) (lf 109962706092076) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 9371873836529263165504) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1071944681774759950) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522871) (lf 11811618864) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 132503030833321) (lf 9371702681051725103134) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670284) (lf 11006533668) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510992464) (lf 114359142055956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 253975) (lf 107213658685480) (lf 253975) (lf 253975)) (node (lf 9076653868811560468630) (lf 8264961092519480180776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 8560027915313891016712) (lf 2056347) (lf 2056347)) (node (lf 2039929) (lf 15839002732) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499013) (lf 131954482479188) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047669808) (lf 8855337974269622157364) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 765688906225369100) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 855787294433984550) (lf 3227913) (lf 3227913))) (node (node (lf 24741897609229) (lf 136351522422836) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 9371954905720602493000) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 855787292823371790) (lf 16846282987) (lf 16846282987)) (node (lf 3195205) (lf 134152230699056) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109962438189188) (lf 13087522846) (lf 109962438189188) (lf 109962438189188)) (node (lf 8929043885775664726162) (lf 8855247890182446678046) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 14161412144) (lf 581655) (lf 581655)) (node (lf 1085498367919390896) (lf 765703206855852070) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261056277933637640) (lf 819754099167117364) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362543145) (lf 9298167911833444024360) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 12617580552) (lf 794719) (lf 794719)) (node (lf 8389615723) (lf 6567833613938326896676) (lf 8389615723) (lf 8389615723))) (node (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 9372080995515052818484) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 7010564465713276665868) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 8707664936990316838954) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 9298276037806919712880) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 1062937482922655764) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375445) (lf 134152364916786) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 15570796648) (lf 1204363)) (node (lf 4228259879) (lf 13825114190) (lf 4228259879) (lf 4228259879)) (node (lf 8191291231262545068174) (lf 116011094360078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 93468420816916) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 16644333688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 9298059819944828796958) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 1827004) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 1062946279820984368) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 105014032031887) (lf 900827140743299136) (lf 105014032031887) (lf 105014032031887)) (node (lf 532543) (lf 9371846803936382615596) (lf 532543) (lf 532543)) (node (lf 843877) (lf 9002677717688710758412) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 11006312484) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57728185999369) (lf 109962437656616) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 9371954895824997842998) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 8781587004781436207116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 129753781469226) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 14161510560) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788341966) (lf 882786895388934164) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 172051) (lf 927831144039825438) (lf 172051) (lf 172051)) (node (lf 93696104730989123407855638) (lf 9298275992726942973982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007691) (lf 846753704886501384) (lf 1007691) (lf 1007691)) (node (lf 8523800679) (lf 107764757299268) (lf 8523800679) (lf 8523800679))) (node (node (lf 1351843) (lf 109964249694280) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 819754093865517108) (lf 69823216672799) (lf 69823216672799)) (node (lf 1597603) (lf 8707601870102859120652) (lf 1597603) (lf 1597603)) (node (lf 1148555360443547838) (lf 792724797640802342) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 1144019866924777536) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 90169483231246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 1071960077219250224) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564863656) (lf 7527046288075924013086) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728707) (lf 14161330214) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 130851816718356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 819749701120606252) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 7527136365566029725736) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 846767998537875464) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164280) (lf 6567788577942053109796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412490009117514285188) (lf 139651063988308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 9371864822732938641460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 8560054939110678544396) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 8781713119864653971494) (lf 3244301) (lf 3244301))) (node (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 9372081008709192351820) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 8781713106670514438158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 1098976173398360114) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 7379517371482252951582) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 1062965522482430002) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1062940782262845478) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871821664394) (lf 1008905283517022260) (lf 86871821664394) (lf 86871821664394)) (node (lf 94300641436780481776877608) (lf 9372062974519473537064) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1843423) (lf 6124958620587021942796) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 8560081973902582349860) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727112241189) (lf 98966650126366) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 9150449851752004452406) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1062926485121597452) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1062942977796014122) (lf 3490079) (lf 3490079))) (node (node (lf 103915728511117) (lf 139650862661696) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 116011094310920) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 6272631656766815633428) (lf 132507057823917) (lf 132507057823917)) (node (lf 3490133) (lf 1540152) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 1099008059235991608) (lf 155655)) (node (lf 130303739076749) (lf 131954818023496) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 1004392886252634124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 9002749779680795328532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412501) (lf 9297978755151535980574) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 129757338239032) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 93469226237994) (lf 2007157) (lf 2007157))) (node (node (lf 156136825323532) (lf 1135014320561684532) (lf 156136825323532) (lf 156136825323532)) (node (lf 1414197357364789290) (lf 8855247897879028072492) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 12986944728738600517712) (lf 7674485122781442850828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 801730897383931940) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999399) (lf 113260301500446) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 9298059833138968330294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 1062952875548573708) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 1044938479052324906) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 9003074061943710777406) (lf 7158066364012550996100)) (node (lf 7449485327) (lf 139651802185806) (lf 7449485327) (lf 7449485327)) (node (lf 44535523156041) (lf 116011094409236) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735787) (lf 8707655917696434176020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86871016292486) (lf 756691601501478942) (lf 86871016292486) (lf 86871016292486)) (node (lf 846776247694688404) (lf 9150512888952648220702) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794713) (lf 1098994320709419076) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 103366039699506) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140077751713934) (lf 1008911876090232867) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 1008900880974118956) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 87970325921804) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 8707718976887310499876) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289447) (lf 131952670539816) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 8265042170506912530496) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 130851279847436) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391797) (lf 9002812845468741419056) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 7583703081) (lf 6641584558137745408030) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353743) (lf 950356289404665892) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 1071960075340202004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5704687637) (lf 1116999920575774750) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322675) (lf 8264952085320225423400) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056413) (lf 87970057486344) (lf 2056413) (lf 2056413)) (node (lf 16712130743) (lf 1062953976402378814) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044227608610) (lf 927853686511222860) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200551833759) (lf 7379562419573154644020) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 846767998806310924) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 801731996895559718) (lf 3227907) (lf 3227907))) (node (node (lf 1053936882281627786) (lf 105565196386356) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 9298276011418640646208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 93468018163726) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 9002866888664269963312) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 116010288349232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507191877809) (lf 90170691354660) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12282159239) (lf 107213927120940) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 8265042157312772997160) (lf 8120639543) (lf 8120639543)) (node (lf 761941) (lf 7010555456314998652936) (lf 761941) (lf 761941)) (node (lf 136905708437736) (lf 6494019616045590200356) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88859811120682653817520134) (lf 1135030259721961539) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557105825) (lf 8855446060660679245876) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369543845) (lf 792710503989641228) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 8707655929791062081578) (lf 3490073) (lf 3490073))) (node (node (lf 103915728511147) (lf 136351656640566) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162629) (lf 1135039055815114836) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 792721505279934484) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490125) (lf 1062952878098710578) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1044939579771912254) (lf 1204357)) (node (lf 8707709976289488486540) (lf 113263388508236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 116011094343692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 6494019607249497178132) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5167751181) (lf 688163) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 864777995511398430) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 116011631607876) (lf 1826967) (lf 1826967)) (node (lf 68727597867093) (lf 1044928582776586282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1288081174635470862) (lf 107214598209590) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 139100905971885) (lf 8264961094718503436332) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709890896033) (lf 6272559594774731063308) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067245805) (lf 9002812838871671652388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727649128485) (lf 136350046027806) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026932878649893058) (lf 8265069186607118663734) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500509225) (lf 7231979437793722482700) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 12617859114) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 129756331606096) (lf 4630585349)) (node (lf 4228210703) (lf 16912449620) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434569) (lf 14161182740) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 846774596413046804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 810737553727979550) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9002857884217955877012) (lf 8855446048566051340318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 1099008065611399276) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004498612) (lf 104464342564920) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 123158188531870) (lf 1080971125838446656) (lf 123158188531870) (lf 123158188531870)) (node (lf 4228309023) (lf 9150593961442522431532) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 10738565132) (lf 1892547) (lf 1892547)) (node (lf 14093884494345342271550) (lf 129753378816036) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 128104447385737) (lf 98967589650476) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 9298077853035035983936) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 747685508603494414) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408183) (lf 1044931877552980016) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446953) (lf 8264898036627138740254) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 1004407181514620964) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 8781505944386189901844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 98966046916740) (lf 810740302842593320) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974220161174) (lf 9371756729744811786280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 17114783927) (lf 1062977066146562152) (lf 17114783927) (lf 17114783927))) (node (node (lf 125905692598437) (lf 1135019269370642508) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796011678) (lf 9150449850652492824628) (lf 139650796011678) (lf 139650796011678)) (node (lf 7315693605) (lf 8781397853597086302220) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 855775192826708006) (lf 3350935) (lf 3350935))) (node (node (lf 26941055131685) (lf 12080283700) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 9371864833728054919240) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 801718802756026382) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 8781713125362212110384) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812293645844612) (lf 3539327) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133602945179827) (lf 7527082316872943042590) (lf 133602945179827) (lf 133602945179827)) (node (lf 680007) (lf 1004407182319927344) (lf 680007) (lf 680007)) (node (lf 132506789224625) (lf 1062939682751217700) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1261038683465875464) (lf 1080971124496269356) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 3825639465) (lf 1008898681950863400) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 103363220275208) (lf 15101305037) (lf 15101305037)) (node (lf 136905574121688) (lf 7010528450110397169700) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1035920284480454790) (lf 1135039060579942512) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194305052832) (lf 9150666023434607001652) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274535) (lf 8781442889593360089100) (lf 7047274535) (lf 7047274535)) (node (lf 3440925) (lf 846774597889441834) (lf 3440925) (lf 3440925))) (node (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 9298276029010826690656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824881924623227781164) (lf 855771900063236116) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3457359) (lf 104465550524466) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 13154877508) (lf 1204359)) (node (lf 4228259883) (lf 136353133035596) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929432590) (lf 9395920908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007367613317292) (lf 7010528441314304147476) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112159649513604) (lf 15033983072) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702859460787) (lf 9371810767442782191646) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 1540179) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187077582389300) (lf 801737501433020464) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 105014166282391) (lf 1116999922186387510) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150149804) (lf 7600959372857044434988) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714764448) (lf 846758103201513484) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 1044925280483213348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31339370061833) (lf 98967321215016) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026932878448541828) (lf 1144014369366638646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487591464) (lf 107761535320076) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457327) (lf 107763548586026) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 134156257230956) (lf 2483200005)) (node (lf 7449600039) (lf 138553498501216) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192781) (lf 122607358967856) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 97866467393556) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013707411) (lf 900827138461597726) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9150666011339979096094) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 720652915320127496) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 134151156957240) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 1135014321366990912) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 738667308461096972) (lf 1925283) (lf 1925283)) (node (lf 140204578824383) (lf 765703199876530214) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044928033423917192) (lf 112161729380396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035269) (lf 1008911876090396736) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 10738581518) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211577) (lf 882808892869345328) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607917) (lf 6641602572536254922782) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670280) (lf 14161313828) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111225344864161882050265136) (lf 127553281785876) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 450583) (lf 1135014319756378152) (lf 450583) (lf 450583)) (node (lf 35737953558581) (lf 9150404808059149271080) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 90169080578056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 15973220462) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229502117) (lf 136352529055828) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 9150485879449511854132) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 846770197829599244) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 12617826342) (lf 3293449) (lf 3293449))) (node (node (lf 59926403964965) (lf 138550545711156) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 9298276015816687157320) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1062952875682791438) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 103366038847538) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006739467) (lf 13087604776) (lf 1006739467) (lf 1006739467)) (node (lf 1089970077883973778) (lf 9150395795362336374814) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974871) (lf 14966718512) (lf 974871) (lf 974871)) (node (lf 1085498367650955440) (lf 792724804620124198) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261056277933621256) (lf 864790095440904244) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 66524816023593) (lf 9371954888128416448552) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 104462731952136) (lf 778319) (lf 778319)) (node (lf 1024123) (lf 792723698129174564) (lf 1024123) (lf 1024123))) (node (node (lf 26940786663461) (lf 1144052856904466556) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 8707664920497642422284) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 9002812842170206535722) (lf 3408159) (lf 3408159))) (node (node (lf 103915728511141) (lf 131954281152576) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 9372081028500401651824) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 1071944682177413140) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391829) (lf 104466221613112) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1099008064067895404) (lf 1335435)) (node (lf 3288653839) (lf 123159127523406) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125297806) (lf 14161133582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 6567833605142233874452) (lf 7584211023) (lf 7584211023))) (node (node (lf 112161729912964) (lf 16644595832) (lf 112161729912964) (lf 112161729912964)) (node (lf 103915996881045) (lf 9371846796239801221150) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901717) (lf 1062972120357503038) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576181) (lf 1071953479075741744) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191075032088930599054) (lf 918839888039215168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 9371864818334892130348) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 1044938478649671716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 97318121824421) (lf 112161460944936) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 9298276005921082507318) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 114358605185036) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326257) (lf 134151828045866) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 3288703017) (lf 139654083887216) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573325) (lf 116011631378500) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 1062930883168108564) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 172037) (lf 107212987596830) (lf 172037) (lf 172037)) (node (lf 93696104703966975552176150) (lf 9372080983420424912926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765696389844770111562) (lf 846754804398145544) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523800631) (lf 127555966599272) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 8264961099116549947444) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 9002749775282748817420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555359906676926) (lf 846773498109362214) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 368683) (lf 136350985551916) (lf 368683) (lf 368683)) (node (lf 128107132035209) (lf 8855446067257749012544) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 846767998940528654) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3506491) (lf 1098981674983522352) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 131953275011240) (lf 774706002963824670) (lf 131953275011240) (lf 131953275011240)) (node (lf 1990867) (lf 122606955462698) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 134150351650836) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 8265006128515753967656) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 7010510420318724866056) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466033208) (lf 747687701855387684) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412526037914533249156) (lf 1080987068958376032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926222979120) (lf 1008905279020630068) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 6567833617236861780010) (lf 3293453) (lf 3293453))) (node (node (lf 59926672416781) (lf 112162400469046) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613)) (node (lf 3408201) (lf 11945836594) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10403029131) (lf 13087703092) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 7527091324072197799966) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 1062972119552196658) (lf 1777863) (lf 1777863)) (node (lf 16846348531) (lf 1071947981517602854) (lf 16846348531) (lf 16846348531))) (node (node (lf 19059081228) (lf 1008913530995081268) (lf 19059081228) (lf 19059081228)) (node (lf 4228276267) (lf 9372080988917983051816) (lf 4228276267) (lf 4228276267)) (node (lf 1827023) (lf 6272532573176966791180) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 8707655926492527198244) (lf 16980599019) (lf 16980599019))) (node (node (lf 31339370061863) (lf 100066161770526) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1098955282677432332) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1098971775351849002) (lf 3522847) (lf 3522847))) (node (node (lf 130304812916909) (lf 112163608428616) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 950340894631034892) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 6493992585651732906004) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539285) (lf 1062953972912341048) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 15838576696) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 950357387305697292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 90169885884436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 13691543628) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 9371765731446508404766) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 679992) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 103365502828586) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302559) (lf 878307492667850806) (lf 1302559) (lf 1302559)) (node (lf 106115557138605) (lf 9150395803058917769260) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 8781289767206029213708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 846774597486788644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241161) (lf 10603888670) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 9371846809433940754486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 1071960074803331084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1062952877561839658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3228009) (lf 129755123646526) (lf 872488965)) (node (lf 4228210727) (lf 15033172052) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412365) (lf 950367283447365652) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 9002803822876323872788) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113259295359110) (lf 756691603313459230) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675319574692) (lf 9371873817837565493278) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901705) (lf 13154017348) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982863588) (lf 1062947379332612146) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 123708011454623) (lf 1008911880586788928) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 1116987273641623596) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 103364831576076) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902529118) (lf 104464611000356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 9298059838636526469184) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388457) (lf 134149814779916) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424565) (lf 97868346441776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 7583834161) (lf 6715371534432717832222) (lf 7583834161) (lf 7583834161)) (node (lf 123709085556937) (lf 1004399484933111844) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 1098981673104474132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966046916740) (lf 1134996726899245086) (lf 98966046916740) (lf 98966046916740)) (node (lf 100617327796375) (lf 8855247895680004816936) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 103364831543304) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 12751994942) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274378863047984037892) (lf 112163272949836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565935550622) (lf 7527136372163099492404) (lf 105565935550622) (lf 105565935550622)) (node (lf 7047258149) (lf 7010510422517748121612) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 846774597621006374) (lf 3252619) (lf 3252619))) (node (node (lf 1053936882281627786) (lf 109963242962996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 9372062987713613070400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 846773496498749454) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 104465416306736) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691421747) (lf 9371720695450234617886) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 122607358115888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 103365100175396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 819742003734659206) (lf 1008900885470511148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953542185) (lf 8265060171711282511912) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369933) (lf 8560081958509419560968) (lf 8389369933) (lf 8389369933)) (node (lf 136905708437720) (lf 6567806592340562624548) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 127005875314855) (lf 1135030264486920288) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305052832) (lf 9150593965840568942644) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003074085041038983332) (lf 846773496364531724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 9002803834970951778346) (lf 3522841) (lf 3522841))) (node (node (lf 97318390292621) (lf 138550679928886) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9150666047623862812768) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 801728704534691860) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359055) (lf 12617924658) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1062953978281427006) (lf 1335429)) (node (lf 8707709974640019669132) (lf 13690896460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 950363984375562252) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 6567806583544469602324) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797121270128132100) (lf 1335380) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716797751741530132) (lf 8265006123018195828766) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023623) (lf 127557510332520) (lf 2023623) (lf 2023623)) (node (lf 68727597867061) (lf 1062942981286101034) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10551960982613777367054) (lf 1008906378532012067) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105565801316524) (lf 9150404810258172526636) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709622460577) (lf 6493920523659648335884) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245757) (lf 97867541135396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338833158153) (lf 138549069316126) (lf 31338833158153) (lf 31338833158153)) (node (lf 918844288368394372) (lf 9150512902146787754038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487820840) (lf 8707718963693170966540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 8707718980185845383210) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3244397) (lf 129757942218856) (lf 1409392645)) (node (lf 7449600043) (lf 17046683732) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192783) (lf 116009483894820) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485263) (lf 7010564470111323176980) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319459988) (lf 9150593953745941037086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950553) (lf 15839420524) (lf 16711950553) (lf 16711950553)) (node (lf 1135041812513980596) (lf 107762877497400) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 123158188531870) (lf 1116998271643877440) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 6272631652368769122316) (lf 1892515) (lf 1892515)) (node (lf 115457101795695841518534718) (lf 130852890460196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104984289417) (lf 100067101294636) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 9371864829330008408128) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 765699907113009166) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1062946276330897456) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 11216124835161333661736) (lf 9150341752166807830558) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1008921229322191048) (lf 1062965521542905892) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695729) (lf 104463537258516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 819747502097350696) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107986125593821334) (lf 7084369471799921393704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 6493992579054663139336) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 15570567272) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517145063557) (lf 1144026468625399884) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 6494019602851450667020) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 1044926379994841126) (lf 3514795) (lf 3514795))) (node (node (lf 26941055131661) (lf 123157382692916) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181295691) (lf 9150512912042392404040) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 103363622928398) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 129754184122416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812293645844612) (lf 107212987195422) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 819754100241744018) (lf 810734799982854174) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974931) (lf 950367285326413872) (lf 974931) (lf 974931)) (node (lf 1085498367919587536) (lf 1098968479770247204) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056275651919880) (lf 1116987276527599660) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 66524279119913) (lf 1116985074618368040) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 1044909887320424456) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 8486322021408760414342) (lf 1144046259834699888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624206496) (lf 9298239976024551850036) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 7010564482205951082538) (lf 3490077) (lf 3490077))) (node (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9372063005305799114848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091627) (lf 882793497827508244) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490127) (lf 9003074055346641010738) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1062963873886077008) (lf 1335431)) (node (lf 3288686607) (lf 138552156323916) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967695) (lf 14161117196) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 8707628896098669903892) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 16107462768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1728700) (lf 1777753) (lf 1777753)) (node (lf 112434528969722038816768052) (lf 96767761121328) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 105014166282383) (lf 1144021519950659638) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 900814489111822380) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 7010429357724455305228) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664395965) (lf 1062939679261130788) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57728186064937) (lf 100066832859176) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 9150593966940080570422) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205353373736) (lf 8560226075896518934540) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 114360618450986) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 7449403407) (lf 139653010145376) (lf 7449403407) (lf 7449403407)) (node (lf 62128917192777) (lf 116010423418930) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 103364025581588) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013756563) (lf 918823944785068062) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 9298239963929923944478) (lf 34638441930791) (lf 34638441930791)) (node (lf 680011) (lf 6124949611188743929864) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 1310776) (lf 8121147447) (lf 8121147447))) (node (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 7084369478396991160372) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 846766899294666764) (lf 1990851) (lf 1990851)) (node (lf 140204310388927) (lf 846770199574429734) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1044931881915957384) (lf 11543412780) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455598217) (lf 1116998268757901376) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 6493992582353198022670) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277113) (lf 1044938479454978096) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607913) (lf 6715389548831227346974) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898653896) (lf 14966620196) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510795824) (lf 9003074038853966594068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2080563219) (lf 810742501865848876) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 9297978760649094119464) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 16375873652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6641602578041397330052) (lf 138549404860500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028280) (lf 918833285667848244) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 7010528436916257636364) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 104464745218086) (lf 3326217) (lf 3326217))) (node (node (lf 59926403964941) (lf 139650057355316) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 9150512914241415659596) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 12617629710) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 855781789896474674) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 11544059948) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 9297969747952281223198) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 116011094655026) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085497268139327664) (lf 103365234393126) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671579283) (lf 98966985932852) (lf 10671579283) (lf 10671579283)) (node (lf 8120705081) (lf 9150666016837537234984) (lf 8120705081) (lf 8120705081)) (node (lf 1040479) (lf 107761266884616) (lf 1040479) (lf 1040479)) (node (lf 1040507) (lf 846773497975144484) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174565) (lf 92369580261406) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927))) (node (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 9372081032898448162936) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091621) (lf 1098966279941685268) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424597) (lf 130854501072952) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 15839232108) (lf 1597579)) (node (lf 7449485351) (lf 131955220676686) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125265038) (lf 116009215361044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735147) (lf 792714902036152340) (lf 8523735147) (lf 8523735147))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9150503881753393463326) (lf 134702859460773) (lf 134702859460773)) (node (lf 729173) (lf 14161526846) (lf 729173) (lf 729173)) (node (lf 139104933028069) (lf 1098975076840013872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843104918) (lf 927847087293972544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 927836086876094508) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 738678309214519308) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 1062952877159186468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 9372062982216054931510) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 127552744914956) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 801737494453698608) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 138555109113976) (lf 4362477613) (lf 4362477613)) (node (lf 132505178595533) (lf 116012436684880) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1098959680723943444) (lf 1974385) (lf 1974385))) (node (node (lf 434197) (lf 1008895937332641822) (lf 434197) (lf 434197)) (node (lf 93696104730989123407757334) (lf 6715425583125804515368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 720657313366704136) (lf 1827037) (lf 1827037)) (node (lf 16712130803) (lf 129754989854828) (lf 16712130803) (lf 16712130803))) (node (node (lf 1400995) (lf 1117002671837872200) (lf 1400995) (lf 1400995)) (node (lf 106115691372703) (lf 9150404814656219037748) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 8560081975002093977638) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 876587) (lf 138550008840236) (lf 876587) (lf 876587)) (node (lf 8560262142083443769540) (lf 9150593972437638709312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 8707610878401625505806) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522875) (lf 12617908272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 131954281685164) (lf 8264916051025648255006) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728659) (lf 14161362986) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 765702107344224292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 900827139401121836) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 8855301938875533361192) (lf 66524816023607) (lf 66524816023607)) (node (lf 794717) (lf 8560036922513145774088) (lf 794717) (lf 794717)) (node (lf 13872496543862660726840) (lf 846768000416923684) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8412526040113556504708) (lf 1117015865977405536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 1080962874132299828) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 9002776796880513089548) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 792726996664057898) (lf 3375385) (lf 3375385))) (node (node (lf 59926403915789) (lf 12214501430) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 1117015860944044116) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 738678309751390228) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424585) (lf 855787295239290930) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 819741999237611550) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 14161428530) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 11141382182) (lf 16577880243) (lf 16577880243))) (node (node (lf 156136825323532) (lf 1080962877555081268) (lf 156136825323532) (lf 156136825323532)) (node (lf 172631513350194) (lf 6715425585324827770924) (lf 172631513350194) (lf 172631513350194)) (node (lf 2089183) (lf 6493893502061884063756) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 8781442902787499622436) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663433) (lf 105563719991326) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 9395699724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 11408965674) (lf 3178789) (lf 3178789))) (node (node (lf 130304007577741) (lf 113263120072776) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 116009215295500) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 6567779561946705330196) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359063) (lf 12751192120) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 15972810808) (lf 1106053)) (node (lf 8707709976289488486564) (lf 138551887888456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 116007872430092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 747678905762365460) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 13691805772) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 7379562407478526738462) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 1728568) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 855777398426681386) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1288081172555022350) (lf 900827140072210486) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139101174472885) (lf 9371756731943835041836) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 720657313635139596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436586065756252) (lf 7010564478907416199204) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 31339370061861) (lf 123155906297886) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 1098981672567603212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 1071960076816597034) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 130854635290686) (lf 1409359877)) (node (lf 2886000655) (lf 16107044948) (lf 2886000655) (lf 2886000655)) (node (lf 62127843434573) (lf 1044951121959649300) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735783) (lf 96766955749396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113260302033034) (lf 774708756708950046) (lf 113260302033034) (lf 113260302033034)) (node (lf 1098981675319574676) (lf 1116979577060229150) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 729161) (lf 14161576004) (lf 729161) (lf 729161)) (node (lf 9298276040563618513076) (lf 11946688562) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12886220958) (lf 1008911876090257472) (lf 12886220958) (lf 12886220958)) (node (lf 69823350956063) (lf 1144008871808499756) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 855771899526365196) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902398014) (lf 114360215797796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 666610813934665742) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522869) (lf 103365904629808) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 7379454321087469649950) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579145) (lf 116011094540324) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 12617678868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10000416900) (lf 1135014319085289502) (lf 10000416900) (lf 10000416900)) (node (lf 855784546461073558) (lf 9150395800859894513704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (node (lf 16577880247) (lf 1062957274937262148) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414894044026257412) (lf 1080976073842098252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139650863194294) (lf 864790090139303988) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852630117) (lf 8560036924712169029644) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 8560090982201348735014) (lf 3285391) (lf 3285391))) (node (node (lf 128654337392778) (lf 112162266251316) (lf 128654337392778) (lf 128654337392778)) (node (lf 8560262142083443753096) (lf 9372081002112122585152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 8707655914397899292686) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 107763951239216) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92368171745412) (lf 3473791) (lf 92368171745412) (lf 92368171745412)) (node (lf 92487031301390908245950482) (lf 6715425577628246376478) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 116011094638640) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 855774099891798052) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825393673) (lf 1008913530458210348) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 9150503887250951602216) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 96766150443016) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 765702100364902436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 819747502366670982) (lf 1144037463741677664) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115624304816) (lf 9298167918430513791028) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 96768432144426) (lf 3375389) (lf 3375389))) (node (node (lf 130304007577771) (lf 139650191573046) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 9298240000213807661152) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016382146554406048989228) (lf 87970862792724) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408207) (lf 8560145031993947045938) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 12752224318) (lf 1597573)) (node (lf 8707709976289488437388) (lf 123158993305676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 1004407179904008204) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368015970476) (lf 765693304271880212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835717) (lf 688195) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996995749) (lf 9150449838557864919070) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 129756533588076) (lf 1630359) (lf 1630359)) (node (lf 66528305913909) (lf 1098971778305130538) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88521357615255) (lf 1008906378532118582) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551351550132) (lf 9297978762848117375020) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764496) (lf 6567707499954620760076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067180221) (lf 103365099323428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57728185999397) (lf 139648580960286) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 1008906378532257846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 9002866868873060663308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375405) (lf 9002866885365735079978) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 130857453863016) (lf 2483134469)) (node (lf 7449436175) (lf 131956428636256) (lf 7449436175) (lf 7449436175)) (node (lf 53331750395977) (lf 122606553661476) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 8707664924895688933396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 9298167906335885885470) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 16376291444) (lf 16711885001) (lf 16711885001)) (node (lf 1135043461982748852) (lf 127554087092280) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15033958561) (lf 1116999922857476160) (lf 15033958561) (lf 15033958561)) (node (lf 516127) (lf 9372026947921477763116) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 6493992581253686394892) (lf 1990891) (lf 1990891)) (node (lf 140204578889967) (lf 134151425392676) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 792726454291169416) (lf 105564659515436) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135754527527676485877768) (lf 9150512907644345892928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803241) (lf 792721504877281294) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 1098975073886732336) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 106114751766697) (lf 9297915704756752678942) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080978823360118984) (lf 1062972118612672548) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722499121) (lf 107762072190996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12080816260) (lf 878301994170105896) (lf 12080816260) (lf 12080816260)) (node (lf 1107989974220062870) (lf 819747496795750440) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 846766899026231304) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363702) (lf 1099008062188847212) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 125906229469349) (lf 123158389325908) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356228145) (lf 9371810779537410097204) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 6567806579146423091212) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 11140530214) (lf 3547567) (lf 3547567))) (node (node (lf 59926672416811) (lf 131953475846196) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 9298086864632337252424) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 9529917454) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 130853695766576) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438189190) (lf 13086916643) (lf 109962438189190) (lf 109962438189190)) (node (lf 1089971177462849698) (lf 8264952079822667284510) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 974919) (lf 1098994319367241776) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 11007164452) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1261056277933637652) (lf 1135014320024813612) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120639541) (lf 8855446054063609479208) (lf 8120639541) (lf 8120639541)) (node (lf 16980353229) (lf 9127264264) (lf 16980353229) (lf 16980353229)) (node (lf 8523849851) (lf 93469494558756) (lf 8523849851) (lf 8523849851))) (node (node (lf 1035927981061849222) (lf 1135043458626453624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115489988768) (lf 9372062981116543303732) (lf 106115489988768) (lf 106115489988768)) (node (lf 16577798375) (lf 846774595876175884) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8560090984400371990570) (lf 3522845) (lf 3522845))) (node (node (lf 103915460059277) (lf 12885590080) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 9372081019704308629600) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 1044923084413141012) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244369) (lf 129754318340146) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 13960183888) (lf 1597575)) (node (lf 7449485355) (lf 139651667968076) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297862) (lf 9396019212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 9002776801278559600660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112161729912970) (lf 16107724912) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702322573477) (lf 9150485867354883948574) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 1540191) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 1044931881311469616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014032031895) (lf 900825489529700416) (lf 105014032031895) (lf 105014032031895)) (node (lf 4362592311) (lf 8265042159511796252716) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976446263456) (lf 8707529812508821061644) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104127525053) (lf 1098968476816965668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727649128457) (lf 105564391079976) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 9298167919530025418806) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 8707800028486463782924) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 9003074050948594499626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567661961254) (lf 136355548954736) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12396716465226540220488) (lf 14161281080) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1144046262788374734) (lf 855765297222058004) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1220629) (lf 918841536971112478) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 9372026940224896368670) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 6272523563778688778248) (lf 1007699) (lf 1007699)) (node (lf 8523800691) (lf 104466222415934) (lf 8523800691) (lf 8523800691))) (node (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 7527091336166825705524) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 7010501415318493364236) (lf 1990819) (lf 1990819)) (node (lf 1148555360443678942) (lf 93469628776486) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1044931881915941000) (lf 123156845821996) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107668906181) (lf 1135012667535818816) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063144) (lf 846766899428884494) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 1062952877964492848) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 105564995944616) (lf 7379472335485979164702) (lf 105564995944616) (lf 105564995944616)) (node (lf 696403) (lf 116011094556710) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 129752305074196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563207) (lf 878300894926897196) (lf 2080563207) (lf 2080563207)) (node (lf 66524279136309) (lf 9371765736944066543656) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 747672308692598792) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164312) (lf 6494001601647080685604) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412526040113757855906) (lf 138551552344148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 9150503893848021368884) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 7231889365801174908940) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 114360350015526) (lf 3195149) (lf 3195149))) (node (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 9298167931624653324364) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 114358739402766) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1062947375842525234) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 13087637548) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 950367285460631602) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 855775199403425830) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 107214463991860) (lf 10671579275) (lf 10671579275)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 778271) (lf 134149546344456) (lf 778271) (lf 778271)) (node (lf 17114833147) (lf 7010555471708161441828) (lf 17114833147) (lf 17114833147))) (node (node (lf 22542605918217) (lf 94568603549726) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 103363488710668) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 103365501976618) (lf 3473695) (lf 3473695))) (node (node (lf 130304007577765) (lf 138551351017536) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 950340894362599432) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 10738630676) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473749) (lf 134153036005432) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335443) (lf 3309923) (lf 15973449838) (lf 1335443)) (node (lf 4228259855) (lf 136353267253326) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092016033906830) (lf 950356288330924052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 846773496901402644) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5301854223) (lf 16913031292) (lf 5301854223) (lf 5301854223)) (node (lf 134702859460757) (lf 9298077834343338311710) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288969) (lf 14966833214) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028021) (lf 11812470832) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191210140627843104910) (lf 105564055699520) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592311) (lf 8265069181109560524844) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 765699906978791436) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 1098981674178215972) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128104447402149) (lf 11274977320) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165191) (lf 9372080996614564446262) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 8781713105571002810380) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309875) (lf 7010564485504485965872) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 139654620758136) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573321) (lf 134154579869812) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 9932570644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 696341) (lf 1008913529518686238) (lf 696341) (lf 696341)) (node (lf 105015642841255) (lf 7379508369780556333096) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 134153036365940) (lf 17114800375) (lf 17114800375))) (node (node (lf 1466531) (lf 1135017070347386952) (lf 1466531) (lf 1466531)) (node (lf 140200686117047) (lf 9297978767246163886132) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315726437) (lf 6494001588452941152268) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 8707655927592038826022) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 94569476931722) (lf 139649520484396) (lf 94569476931722) (lf 94569476931722)) (node (lf 7969930299079227113608) (lf 9298167925027583557696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 765690005736996878) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3350935) (lf 7674701315354766327856) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751537159) (lf 3359103) (lf 2751537159) (lf 2751537159)) (node (lf 131954281685160) (lf 8855211861385427648542) (lf 131954281685160) (lf 131954281685160)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 792723705108496420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 3825655849) (lf 9150449844055423057960) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 765686707202113544) (lf 6241820749) (lf 6241820749)) (node (lf 13872496542763149099064) (lf 8560036937906308562980) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1368103) (lf 1135030259721961507) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 1116991671688134708) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 846773498377797674) (lf 3408153) (lf 3408153))) (node (node (lf 11068532859376786292748) (lf 123157516910646) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 42336231399437) (lf 1135030259721961556) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 747685509006147604) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375437) (lf 936852088532107314) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13624254603) (lf 13087719478) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 8264961087021922041886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 14161510456) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 792727003643379754) (lf 16846315699) (lf 16846315699))) (node (node (lf 19059671060) (lf 1116991674574110772) (lf 19059671060) (lf 19059671060)) (node (lf 172631513350186) (lf 810742496564248620) (lf 172631513350186) (lf 172631513350186)) (node (lf 1826975) (lf 846754804666581004) (lf 1826975) (lf 1826975)) (node (lf 17114816747) (lf 9002803831672416895012) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128487) (lf 109961766567966) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 7527172402059630149686) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 855787292689154060) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 855787294702420010) (lf 3195173) (lf 3195173))) (node (node (lf 103915460010125) (lf 13422461000) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 122606285062156) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057627309) (lf 738671706507608084) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 13153894456) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p29842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462a897c321225e44da878d0f110bd462e3e08352a2e313d426e9170a31313f41a0811d09a21ce28a0c4f10a0a204443080d1065e45028a6d14d0ee1461e20a8634a30b1bfc37e853aa30701048c0c0c5003202628bfc45b0dfa1a028bec22f1f7145ee3e490ff021545e62a8860aa2ef206440b51758b9219648555173816609b28b8c4a3228a141a8b7c0bf09c603fa8b6c0ff22d743e43af516981a243ac084505ba0b603ba8b3c4d7207a204c42b876900e14596068911e80e302fc07f406f80de001c038516389da1c72881c5a1220545863b888610f820d5a8afc57f0dd1457634c86a10a75456e1228358a2a31afc27e86970d3a1bdc8a8515989ee0cbc0845157817e442622b9108a2ab1ba42a986ac8ef31de417e88190f75454e3798706a2a31cdc8a7c6230c4e14ea8a3c4f5228d45364308810a21f13d4887514b89fe0cf48a4c0e10239451e283881110c2443e3b8885f221d44462749110a22b127422b91148f631f343d8514586aa450e40b88190f9145063b88108a27f12bc2d686e8a27b204489dc86110bd44e627785fb0e3d44de27a86bb06421c9a89ac4f50d760ce43935111864e4442899c4a30a0d44c6393912f90be2184896c7c106a944ae30c8728a2531bcc27b80d904ca0cac17e87b910ae1dcc084510d89f24432893c24506ad44961cb83c4a24741ac383512190ae215288fc4f70636042288ec8590fea11923f9c7f310ae1f6a88dc70720d640f23fac8490fe9446642a911790ae218a88ac46501de444e3f988570ebd444627a86ef21da215442b877310c6443e08484730e4d443625690f6a217138c22b8683093a02fc884c4650fea21243b580fea20f15b439b51058e0e141c835d06b10a9440e35f84fd0b2e14ec37f86230e6d440634b869d0a7543fe40c8778a1fb1b0c37250fba0da03fa87cc8570ed143de2768512a1eb1244372484b902e206442550f38ee243c643087c0a1df13f435f8738a1db1bbc38350eb81fe1dc4874c8610ecd0f661ec84d2a1cf03dc08e4145806e0512872c07d2121438e2bd8579092543862e98632a1bf1b2c39c50dd8a5e14cc05a8272a1b7010404c4763909620643b150d98aa216da855c5510c19071609e807d03de07120f8c5cf00fa07c40e2477fa1561dfa85cc5712171435e2bb86328137020c2694097812e002404d50d5895e124a84ec5770ba642740b750d38b9e070214cc13f053143462b881a3215916fe23d847d0b7d433e2b68632853302cc14c9094a19b1b0c25785b30dcd432e04081c2a1930dcc1f483848faf203c3eb50c78f121df21ffc3f307fe134a862c0b32187010406250c183ca01f40df50bf83ca071285ec37308be0e0a41fc13f0a4e14bc0b7801304e91d2e2a985b8809301242ca46eb8e9620fa371c6e308fa1baa412c841104942ee2e4860aa173015c0b7475790a21d5a85bc33f0c6542d62978632a167157430550b1908220b2857c7170e1e40e21c9c37707fa0e4a3cec3730a9a117c1c247658272011c14d815c8e9f213c3ce47218e9e1d9238dc71b09861c8241ec37707251f5602d84928f9f15b42dc47478ada16da3a0c0af0cee04dc3e787d50e821d1c3ce883d04ce0b8c34a50ad80ae05aa855c8510f2942a60b381690022149c0e350938272424a309c1390c2520be3a5882e8f13213c3c450a78272012c2b1815a8f1720ac2f347458e8a1e2a2e5c5cb0b9a134a138c1390ac219e40ae800b04e1427e0cd8139214e056428e851f213d429e003800902d6149c0e150a58b9e070a851c139051e184a850c3770096158c1c743c786ee012c2b18390800704dc0c182b3078e000c133509f82d6427600881c2881711fc167440588161304202475b901e1d6a84dc8410fa5426609c804b0ac605623c0c82d028f21043c040338a9600cc0a350978bae02140e250958cf209ca849c5610cf209cc005815ca123174c0e1461384da09bc005852102b9183e307851f0c25423e4308770815315b42da40a7814e0044054508d8cf20a5c3555089a11a42242188423143942368448a03084e27f2845c9d114521a4451e50899416284421589faa10f19e42a986a4a10b02042e781c68b7f13e42868737099a105a2dec5bf0a3a16f2668c17f02e63342841c4f9095a144a840c4f908760f3c20c506789f6419a83fc07d03ca024283ec5d30c6941ee6068c0f092541e633e813f058609d283bc5d5038519ee24984d30cf614ec37f86cea09f413c091907581ee008a1e3c56b02c50f061e3847b078116561bb855f0725164e42b87f28a33165428c8592a0e7138c231907181fa41be3fa88490ed541b63b4906b90ae204a3f6c4fd09261cc4269474d8e9a1fb2832c4ab09f210fc83284c10a1d41a627d8397079e10e420c5067872e1072832c39709f210fc20c506389f21114275850ea0c30f3c200505f8cfe09ca82eccd519c2060c67246398ba6071a31bc6390a4e18da82dc77110c21d7282cc6cb0691415e27b86f50216415639390538ef22064434505181060712827c0db01ea048a826c62d0149412e2a985b4a09317bc823c6010a7541162f886030a75410e13282b8a0830994146503f89520b8c36d503d89e2125c26b850696f340f45bc82d5169540f617382db167940ee06c81088a07128c281503980f601fc26950378262051281ac0410125) (ReplayFast.packedGroup 6 0x26bc12b849505b212bc2568b1705ca1bdc23e84790e6e18ac877831509ba237486f8b1300c21da458e8a5b0852450246ec2d904ae12544d784ad132212bc58b84dd05ca1bdc23e84790e6e188c31388dd11c22c6458f8991092a12bc37b847d08f21cdc26e86230c4e2374470816911ae1b8c25788dd08fa11e439b84770cc2440c3408291051e2c84584824102c23ce2590c0bf0ed237fc0c48e1c8fbb21243ee446388ae02fc07f906f08c52c6618688d691c31a0c880915711c1235e91586e2902f0184178876885cb0bc458c4257935e0b6412b8991102e1bdc35f84fd0e6e0b94372869f0d2e1a7446a88d7229d205e16c82570d7e46d440b4b1f91c22c7c46d48dd91c62c7c46e4817861a3fe212bc2d9135e264412b85ad22f60bc45908b2d22e22c2c361925b0dc22c0440b8b23093a48f28b8c31d243d2c8617885ad09ba45c42518b2116220c5c8df4b218d86496c59086e0a37f16b4069920f0dc21ac490d51378bea44da58bc2f1162e01843b48b228ec31d8442487c506a92c668b88b18964348dc5834b15a40e0d42589cb151626295c27180bf09e645a23b7c7cd0edd2c6658c8b27163f01843b4c4e3017e0bce8b680ea85b326bc4c882f104ae45ec3b486f705b22cac58f90df24390b663b486f705e213c417984a305b2494c530831b16410b6637b90df161a0b6406987c510921d848df8b248ed345ec1788769165a476c595476985e21da459892518946467a3b4c4dd09e246ec8ed881310ae1da407f80bf164d095e4c889af05e22644037824104ae4294670521d96160c6435a921c963f45ec52e831b0dee13f458f9250a26f17b429d4b2196421dc41209136a2f713b48e24b1f89ee18ac58f8241013e45ea930c69b0d46453a8edc4f50dea476a92ac6dd1086217e43084f510be1c9a904c4f921ed2c86530925516410b6658682d92411467e26e84f10dea467c283484b90961b7292fc86110be445a92ec4f122662044430885f22571bd48954503817e137427890fb0a05496e36191b58d3e1b928cdc86110be44ae19884f52255445e37a919a8f731aec8da91ef222e1ee292cc4dd24af1bd41999147a28e11a42339054a36b1bd419691b4a3eb13d437a86b30dba47d44215255813e042a929c4fd0c56494639b873b0d960d12927c2e1249b1ad436e524b90ae1da408050df89fe0d0c86f51ef8dea13d48f7524988ae118a923c0bd09c61a3c88a524589f2049c2895243817e4452920c4730db948fe07f9207a1f21f0a3d6c77510921eb4903517ba2f60d4291ec683164644262719108a4771a7c57f523982720a9291bc683164e48d60619108a4671afc3725231818603fa914c2a524520a9a3cfc79f0e9300144078748a45f13748d0c4f72341424609e9090a45b0344077522b8cb21c6a81dc4f7067240ea914c04702b1489e04380fca37b13dc8de47f990321fe23f2c8610fc9489681c922380720242852c061136103ce09e90a481d703cc23480eaa4430cdc903521f8d764876069921b82c2482415e87a90f81205e0618b2285e70bcc40b521988ae126c061868f09c61192904c241063e0d4240bc4f12376205c40c87c9241120d641b8834a1eb11fc87a521789de17ec38c521581a6465a909c4ef0e3148462c386dca41f1a0c34f8b07164e02f488a520d893a46fa82ecf3d03324172905c4ef0e3d4826120835aa40f058415e50678882419a3c9c8370f2547e637986b323f1480618d82f52401481636d82c985922152901c31b24030344879c35521e6447a8ffc4e9017a46ac8b580eea3fb03448fdc6f523f30ccc82ac4f520a947a625491e8a3ef13d437a82f523b547468e886daa26313d489851f590c2217c8f751dd88ae02fc8ee51f38d1a44128f8c4a109e21374283881110c2217c35986f523df0cc439351ed8d061c6a8f5c3cf09a5449e18c881710321f2489351b989e2136c37791b8a3d303bc3b186daa3cf1d9c08051e58186138c34791088593215c42242c7858e124416451e38eda206442d51e18de61a343835055a0aa04228efc6cb238313f48e051dd8d1611928eac4e923a9476e359831d2261476620a80a6a3af43c41ab51d589361a2c8ab5149898a12f48a451d390ae1da407f51d18b262112882c4f10942136c88247ab85720bf43d591cf90ae1ee23d4c8610f51473642286daa39709947ea51c9a276210a3fec8610ffa11d28e3c6c50d9214ea8e2c4f9089612ac28747cb8f9a1f2a8e1c8670fd720dc3f551c18dee1ce28dfc0bf01dd44d627b8339226946f619a903aa0871ad416b9042a377128426e8506a3731c9c89e8506a36f0c5c1aa51b584ca0bf2252c4a50b0a1b728d9c4f5067644aa8d8c5710b7146be27584490a1d46b62d091a90a7546ae05e80fea33713d435d919aa35317b437d8718a21f155c0ab50e98dde0ccc07f90e9221d469e27f833d2296439c07a8022a26b1bbc89a903aa34b217c430876701fd44ce26e9132a347098c165519f863a13d48cf51a1a266034440d81090ef71f343bd519f9022205c43088190f6e217c3e482ff0e52467610b8356a31b0b6c8c6519b866e1c9a8ccc8490f59465e26e84a3226603bc40a919590921d828c9c6912229464636086bd0a7544d68299134a31f215c42a8708a31b1bd4897518b88ea1d7443087fca2e30c948b8513790c2)) (q (ReplayFast.packedGroup 6 0x141296ec39708a111be89d87e50dde185c392846f08254b6e2e4860ca5b301540d852d78956112c28b52d589d6420a969c0d305c64832968c343023947468e88464a59f0ccc58b438f808a0e3a3a1c4f501a61aec3a188690e49470e20791c30e494b36248811ca59716bc37151a7a34e1192964c4e101821a4423252c781c21b2c1a182caa58b133420452c382ca1b342be52c1810e10226cecda51b3a1b546be529da53a483295fc05300d14af637792b18d664ac2428c4a706fe02fc42852bb8d061b9295cc7eb0eed4ade16c84d2a56b0bbc07792b388e61b6a958c6170e494abe2bf83c2a55b00fc01c8404a55710040228390a553010404840eba22603aa953c6c704d61a028f4c2ef0d1e03048f4485590aa218a952c6b30e494a8e01d8068a543443c3fd876f23f14a7e00c80c4a53b1c8443547f38a521a92230c7f308c14a6e04090908ec74a4c3b1903ea5331bd494bc6b30e4d4a56310872aa49b0b8c926529381a60b8c07852918ab2182a947d0ff02194a363419108a51712b4287507189d202fc838910e820f03440835289817e492289ec70f09a51fde89e85068fc3470c20743eb86fe49241f587e10fed4a1e9248593102614128b8c4df06fe45c49244839881e19443a6c74d10714a1626e80fea507036c01152818d6649fe3778726a4fb0f3c20b527b813a0e5420946af89da1452354c6af0a421aa28e6c49d0d16138423291150b2611cc8e65279895a145a93bc6f5065641523bfd0370efe093293ac57702dd202637b873a8e931d244045241962e43fc43486190e5548d63658738a44315541c751bb8c7e103a8d6d195101612a4920920ca34f444c07651978096158c0ae51698c56456637b8736a2af0f2c2075141852a067c166511b89ba49c2874c619066e1caa869c0d122b14326275850ea17f15541c550a9872e0ef2382c6830bb61c1284ec597235941e62719234a0e703848d3505789b6446a827c4e921d14106278919699a313dc8b4486189c6455a3a0c27d0e81215e27f904e90a3115c839484f8d764882424c4a32281211e27491aa9083006483c42d385a6410241bc33320ad05162a78144906313a4876482989e246ea40fc13b21a5207609e90a8903304f4869480f827a42fa406c54921911f3609e909c8a1305f46684033826200ca085c4f702150e06278850884cf04dc133437386e60e021c1c37307050e161b98384828704c40a1446588ae1192230c45708c11c9e27a8726820f13dc083410d89ee0432394c4f50e511c9627a87248e5b13d4396441389e6104a207c4f3081d104627984108f7b1f343de47a78f9a1e9a402c81910091d0e40c87428edb20643b64005908200123a8c8410ea11f4642887d08fc320dc3f047ff90921ffa405c849108d1e9642487a49003215c40047a390ae1e8a401c86110051ede43087b68f7f1efc41447d98f7e1f623a9c80f0ea51ed641887b48a37213c40e851a9013207c28d44bb901a12ea403c8090975201640584ba9007201425d4801900e12ea23ac80308e91ffe3ff84748e87200423a40058e8600128fdc6b323f5058e2b581338266058a939c0d9021313dc0845271894614162788504a4df070429781bf24db0064139472b89ea1caa81fc6b5207d441e27e9106a1cf13fc8735173827e45ca87bc4fd21ed1e7601a879ca17304ec85c50cb827a432a856c13b2159439609e90e4a10b04f4842508d8ac2423284ac13f2129424e14b909284e30a5c1385077827a41da82fc13f20bd18e609e863882bb04e40ae415b8272056a1c5c37707150e461bb83908d03116c3405051827a41420abc13902ad056609c815882ab04e40aa416d827605b20b7c13b02dd06fe09e81be8a2b13e428a451389f2144a288c4f90a21143e27c850e82d704ec0b54169827605a20b3c13b02cd0e361bb838c871f0ddc1c7441989f6106228bc4f90a2d071e09e81c6838304f40e041c3827a070a20dc4fb0835105e27d8416883b13ec20e441f89f6107a39fc4fd0e7d1cde27e87368e7713f439d4273827e09ca13ac13f04e909b609f826c84df04fc137412189fe048208dc4ff0235047627f811c823f13fc08f473989fa1ce239ec4fd0e79486e255921aa4d71bdc8775269867e477a8bfc6c522fd07c609e81f0a1a304ec8685097827a425a84fc1e1213d418e2559062a4cf1bfc37e862722064574371412389fe048a932c3cf080d498e25792538b5a1b8291ec03900cd441e3649106a46f1bdc86f45ed8bda471a915c3372371487e144828b1e1d48768e78772a3cf117c637511d8d2244723b8c77110c2479a90dc4f909d61114288521589e20b7c90a485590ae2154907c4e922a542c62f387d3a1621f4a8fcc4e901fd457e361915e963f1a4458f47e390321f8a88ec45709d244728eec7f910b546be27c91aea37f155c2dc511d8e0e030c88e519f8dca1ba434c9102a2e31fcc1d6513389e244ca887c4a909d24772882c843164321843b891bc963f13a491a450789e2141a58ec68b16331bcc8824b1381a247e236bc4a905ee01842c580f10ec61b72329c4eb0876100212cc8450dad095e37087190afe176c329424b935e095c589899104960bc412c8fb0962f13dc06881089627095c4dc48e18272443a46ec31906ad0b9624b919e85b31bec37c853a84af26bc4c882f11322) (ReplayFast.packedGroup 6 0x127458f53a38bca1c229d0c47f0a252cce3468b32a73b1a343458b5aa7374e6c9cf939d1ebd4e7e0e581d71aa54e760e88d64a7373bd49cad3951dd14e660e581d91f094e5e0e98fb6a72b073469a5393808e4e462b0815ca71f0ca41988b9ca53f002494f538d86623b129c5cb8f0d1e2cea9c0c0d120b62c5a9b7c865222d4d9e24e84a909462f729b0c55326cd4d468108fe505023c8242fc85f0a094d0e2ae820302b94cf627f84fd06954c2635986b513cd48ee06980eea40b0dfc92451dda3ba43b28f4c68f13a5469e254880b232a1b7423980eea34b00240e1519389c24d0a8b6c4430a294556127820e8f631ec443550a588921452830c4ab0a252cce90291e0964713a4080415f82be26d2590c2d523fd2c269c0881294cb02f48204a55817a4cf2454c5fb20c1057e4d79361024a057c4dc88a922da25dc9a8937126dd22a64d788a91646295424e8861137a1a2c4dd4a55895a4d8c3618683227e1ba42d7899112ee127405f84e301a242948d348a9817e138c52a91e91612469453288a711524552584ca6114c70cbc6684a55a4762c842568a5514c6299445388a9233d298e05f84e32611295605f84e31612298c52a934314a52c2605f84e301a22c248c98b32a47702fc91d4b21817e138c59053898d8644fa42fc85f10214e1e3b687baa65b453499640cf89de17ec20040c9819e002c06447a78ff61e9c1465385a41a4d643af53838ebe4e0687c91aaa6ff44ec8f7537d895e16b41de534381a61a449a1537b85be3ff2933c6bf0e72499c39e53658ae205ba8c9d36523262c1a0afc15f13694dde3599241867649029bad20f22421dca9a7c00900d12c46197900e82bf26bc0af934f26ea0494588937726e225da9bcc3311ff94dde27180bf093a4dbc53084ad26c6496c3418a5308ca1fec3b791aaa6df127405f84e313764dbc9b1537596224d4693489bea2ab1b2c19f87390dfa12b48aa534f935e057c5888125269e25dc05f9350a6c712b487e5351a09e26f29a7c49d135e4d3c53188a71152299458f91d514a629842569322a69f47a48d2527790061d9a8f4d1d5137946964dd849d017e138c25686c30dca1ba4341855308ca1fc43fd908f0ede2c5c9a783150e721cf443a887726412c46588916d824a45b48f48a55017e46928f4c0d124ee26b28b6c12523d2229c4548a5514ca4c5c8b68a60a62f13b498b51e9817e13b427180d123d24d428b6c0bf09c645b496951e98da212744d6936d137e1ad48e886f723d21a0c4d583070e394d46276887510ee26ec4df9317895a4c5a584c49d017e138c5845309a68e26b2588c0bf162248ee36889bd26da4732588c12516222c8e4bb89bd226a26b2588c0bf09c604945888b23164329849a38b0c96232c449a78b2114c92c8e256849d017e138c0928b0996121194587c68324652c263f887fb211e1dbc8fc8a63237a2c3a0afc9af26124d449b08b2309ba141c408913b02be2c24934912b164d057e9848b2309ba48ec5928507102a202c06982e3207e1ad492690410d0615fc2c380bd13222bfc183815f06c24d7e1948ffc96432c843b3523b96461374984863d0a0e2044409913b21f24d8c59393750d8649648d58a5b24762bfc19e80e10dc61b9418382cf095e4d7a9bacb27222e2c229b1d363235648ea8cdc6f523361d9a9b9c04301214dc606891faa6df1a0c23293290fe143ee87d903ca6db26b49b5c2e313754da634f86e2a6cf154438d5365960e0b545885363a4d60d7c371871b0aa21c6c37b86bf0e3a1cdc27792daa6c34d6c81e89b6a6bf15c438d83670aa2068c2dc535d866633428d2c4e3234a445a9adc81326b343e48b75351936a26dc9a889bca6af0cbc917535589c64d4e87d9132a167173c8595351817e4d329a7d1f916654d368fc934ba0da44ca9a4c0bf09c64d1e1958cd0a68b423c4089132a6870b5488a53418982143a99fc3070d3e0d9c99b871a81e303b4078827b05f94cf616a80eea677202c81f533980aa48f299bc6670dc54cd601f883ca6670dec26953318ac21a92997c25506cd21262148848a65b135c282532b8c56105a994d08f259d4c9e829872aa64b034493bc6bb24ed4c5e37b86bf24d61cdc1af92330dd21c7c34e86970ada4c5a8aac6cb26464554919522b8d7648aa991c6c324660cfc37487390e7a1a84990c56d23094c7e39c873d24661ba437f86fd0ada154c29d531da30a1cda98dc32b1022423c93945ab808605722cfc59f0b5614ea98cc5590d554c5e2e4853aa62b1b2c317930ea62716cc37442bb820a04a20afc815232a20443d480d301de03c405b805d054e06d4131815f05754c46408908f21a54c3e19f91850e714c360ac800702d54c2e0c48fb0a61312742518b22a60f1f643c34fc79f8e117c71353058c5e18b429d446f8c2e1bbc89d846f0e52027418a8120a6071bcc40153018d22030c72252ff8ffe219297ec55f07151ef617e87bd10b90f4e1e98408a5f745dc28352f980f2024297bc397082d4bd625c83eca5e7216c8bb92708bdb17d42f6528789ae125c217837f250d4bc61c8855b080d4bbe02b816ea5db1b547585061887a41823c5c51b0f15170e2e18802a5d71afc374519f8d7e467a974c6f725cf1afc39b52e58d7649fa971c5a90a754b862b1883ca10f0a8c84382aca2af10948ab52df8842))) (q (q (ReplayFast.packedGroup 6 0x8dc29286ab0e3623542fe8367049e4cb447f88f111f2232c42588fca65b04e4131935091ab50b446a500b961a4cba11bc23714e32c348074237961a08dc537c2fb1f151e4e80582fb1f0508de586823706cd1dde24b932c846f06e437b873b23821244a00824f03c2094c31c801100120074040885724d6470493482391b7e13b426a86f70e761854358823704ca25ec1979416846f270411b8fd914e229bc4258a42846f46f419487770f2608da425c2e1109508de11b8161132550b613288d8a85710ec287540f9b1207447c553618ac2055a941d3610b6d3e9604589da9e671bdc39d81c928022c34a014f3183ba3ba2794c04302a936fe586926b25052e36586926b012e13bc9414b0da4d60c1c7d289d1171a09946df8fa5171a0c24183926b161a0b545824b0d9e5236fc7d28b8d161a0d8c93483070cfe0c248e086c90d8a120c37b873b24d613f4a1682b528565004798940f012e13bc81c942f001a0242798c6c90d8a1244798813b25de048c07b942f1a9e075c0ed8ee51e663dc2a17c0970122003c02190471c5150b624186f709fa50bca1690e51ed950be0e581cf1e0e3ccc7f4542b85aa50aaa16cd711eda076ca0887171fd150ae1958a72a84f09947ed540f839e0734a078f331ae53e965c682e31b7f3ca45c69269060e19fc18486f70e763ff41098dbe9e6717242ae940902b936fea008f69056e3ccc977821f1b7d3ca6586836324d20c1c33f83090dee1cec7d294011e513e969348307161a0d8c5c6867f1f8a0ac47d2524ba0724aa25c6c307061249a433f8b0d06c6492c5c6938b9f4a3ec413e827b04f23f4471393931e013ca67ce8fa905f63d725c6c30924d22e3411f89ac971b49a44f086f70e764704a13847d24d221f45c687170bda196c2878910971b509c925830724d649a45c68b95171e12a49c59078971b1bdc39d8309280218ac586942924960d8c9359269024a13b438c868313ba138ca158b8d1e522a02a15c0c309364422a14c34d02bd509ea1384a1249649a48f289dca84f49ac93489e2a84b04e409e8eeea49749a418389c09e5306ec197809f02163d847c6877303b6492a69dcd3b1e52076c77f54239e0234f40ed8f2aa8433c041098eeea83f34aca0eced103aa3a42a0dc2fb1d212c3658683090dee1ceca00941983763a42a0bcffd04f23c92a0acf7d04f23bbaa08d0970ba6414682884d2a04b3e447e281cb039e0734792902526863642a00c5d303814d2e0b08f4ea68f061476b4b0d961a0c2493491c108fa48241838e771616439c57e484b8942161c4258506a1cf13749a591aa9cef0b8c75a4b0da8220c24183926b24d239dc5868265160939de935830724d247042488309282239dc9a390e704ca50029a3cb3d21ce06fc0dd8e8304f209f413d8e5d1d1e4e4c6f04e77a4d249ac1839411238211f49048fd506121bdc7ec94151d5639dc59e827b09ba334273bceab268e0acc13d8e770e7e0044a005415865e3f62a09c1a702a94d1e26e93469fb329cc1328a809fab2d941328b949e873e9478681d91fdd3c2e7858f4303a607446b94f439e1207546984f0b9ee23b940ee8d4e9c5338a47858fa103963c22785c1cf03a63bc2714cf711eb607647724dcb9faa08941158f4325de372a6fece291fb23c2c1448dfc9fb30a1c1428e309c533f64714828b1e05503ea078d3103963582a08d269060e19fc753540f83a20734778540d803e00848e3540b8aba055aa04c00d001e471aa03c4e70116040a977c57725dd50162508506a80706ec7c55401960a06fc19481bb1d0d4ffe39d873d0d92461226cc4d90a094ff626c84330a094fee022807901254fe603e8092a7ef19d420a866ea7eb0ca480753f38a5614c431a473f82de1b242bb873ea7e3497c89953e9887a4fa292fd25f1021103e25a840ea20b1a0c882903ea64f12a407751c98972103a36dd16b23f119fe137867f0cfa1ce219cc339264e40ea247c6ef0db6472439243d7891e037c20c83d7004539ee10d8e7a8fc318841ca83cb0fc21cb29f7c585205d41d69eb8121023e037c83a53eda38e1cf29a1c04326854fae03c80a4a7d318ac1e78673082e16642d2848d2639473605f91cca7cf136c9f2c4a30a0d4f8e2c787bf0f0d217e216885ea7c3020431c53df8802133490b53dd83b23baa9edc52f0d554f6635d91b8a7af03d406d811ca60f4c1c1b95115817a44529eac0190385411e2e490468f4f1e9c23253d384ca0ca47165219a432030c3d3c2650f4d4f460eb81dd1c454f3e2c793cd80c61d4c41353cb81a629929e4c41508a14f1e01c809288230f2c20853c5840e4f0e107884580fa071a390d2190b2621143fd872101861a3c95ac4a925694f0605e8e46a08717f438f47afa0861ebc8de5273818249ca98cc4ed250544562719114a507470437b86c50e3a4c6438f51bb81be4a0a1f5c431079646ec1f553bf97361a4459e505b817e127482d52cda59a144c8c4c47d08fe4622966c4c509860d0496693bd86821ce29ddc4f509e6288a9dcc0bd1bed429627590a4a76f02fc6fb53b58b0a3b32921c4e301a6490a9d9c5db0e114ec62ef86f30e114ebe1bf8ec8a087036482151938182464a9d6c52f0c191ebe87f87aea0870cac821527389c2445282dc0d920b649ca9d5c32903763e429d4c1bf27354e9e0a38758a74b) (ReplayFast.packedGroup 6 0x485625991a0872701142ad8392a30f0cac4f350f1865e43c2055c4fb09fe001c00480aaa28f15c40cd8557261943c627e84ff06520cc4542508d837e0704004908c8e570154033435986b243c43954f1f869a13f427f83491e3d451609e81c30a62008a15bc043056d423628f8158986330c46174c3380fa06fa618cc33039630c283dc5571fbb010c0ac4487890e122424584791fba41ea82dcc6503b6320a826c57102d1411e0c581d71321402e2ab81ab1fcf00f40ac4f83834a3e0a7f0c0630ea61e127efc5270c193f760ee8c9a84c3199c1304fb5877601aa7cac2df20b505b62b8816c9f0715c402a816c9edf15dc0b44f6b80ae059a7abc5c10bcd3d1e02a816a9e8b0154799c57102d53cc61988a509e3f0c6464f4f1b89b6451a785c34905953c1e0d08f0580aa3b962bb816a826701440994ed98ad2163a2f9c5f30a751e363df878c9baf15dc8564dcb850a3c7a6b7c029206d335602d8057083133362e781e72195332e2a58ac50f031e042f34b8d8ad215149f18ac4961b17242bb865b230d2b16017903691db1f643aa48e98c421ca2472c28504f63bc246dc8db050a09ec78448db9e2a09fc7eb48d99bee39bc1428eb48c5318a41ce8416919f13bc95b4381893e0e023b1c4dd228a141a316cd651dea07747db436ba786070211bd1c10d8a2c341b5862d004208dc93482751fc91c4605f921486d708dc58686f7027e04e409e836b0e222364006801b012a1d8c1fe871e8e23233c58691c10d9249ac127825325061c42467c13d161a04e4006801b11b51d8e006801b09de02621b5c13d027204fc11b8b0d23821b2437b873b24d61d8c47288cf25061984714820706d5239609e8b0d027e04e411b88e5119a23666b78fdd24d20ca446c4763961a04fc11b8711201623943b18fe091cb04f409c800d00362c3412788db840e081430380928ec704f409c800d003604fc11b8b0d0ec602546b788748ec704f409c813f046e2c348e0848d08fa1bdc935926909de1c7434188cd1ade23b446c88e90b0a236c83183c311ca01742508762919b003400d80908e232c3411b813d027e04e409d88cd0e223b9478382251db1233693488cd065204fc11b8fea8e231c4409d813f02f23d12388c13d027e04ec3884abf8ab6157c38d49ab958a161455f484b9096062c0bf81971995212e425819102f2335241fc83f1f79212e9a38ccc907f3c840eb8d888c5b2c3431683668e7f3e0c78d81cb1f6918b658691c10d921b1439f862d208a2e32388cf6f1e8e08947f3406d807601b2316c62d0e7e20fc6eb91c1161a1b14934884b1e0a1c4437b82370e7649ac93489ab137626b416b8dcb1ed13c16316873f1bae4704362926904de470458686c524d21c46351871b0aba1c4412d484b8dee212a6ebc6f7161a08dc39d92690cba094c38d86a3280219fc7b58fdd044a3d125c6c71b0d462c3411b92690cfe3f9241fc73f23821b2436286f70e76072441f9047012e2e326b7cf051ed607446b74b8d961a20fc2ae8b8d1b7f503c79047118e2235fe15680b304e92e3637b81c91097500439d483f839208dc58686f70e7649a438d86a30ac22e34a00867f1e151cfe11b8b0d23821b1437b873b24d649a48e3914f0b92174c38f871b09de1cfc41f8fe504ea0064005884a91ab23546bf8d5303a634d26bfc1d51e6123566c18f1d03a23e12425c84b04b520fe8468fe48e7f47043628b0d0dee1cec8e385c90e3e1c6c27784ed098a453c9828237091a124423e9269049e114439f8271034e06a46eb473f86d2025c2e985c9107e1cfc13a8019209a35fa39fc34d0e7d20fe1a6801304ea1cfe785815e8c5b08dc58691c1091a11f437b873b24d236fc311862d0b92235438f873f107e13b4277805506ce11440d18dd7878a42247ef4dbfa382471c37b91c10e7649a49778b0d0d921b140b4873f002636fc13a87109b7f2c341b491c1092249ac6df9319098a35fe091812894e3002400c80c691fb001c00980c691ab1b240b44237846e1bdc39d8a71161a500453748cf8cb24362422c01d001e02621b5c34d02be0daa3c9d00d1efe07546bf4711829e1a8c15242b78aba056211bcb0d0dee08dc38f82b703ce0d9a15bd26923821b143648b0d0dee08dc38f82ab108a49ac2fe90d90e22235479a871f0f263e4415b8ee902f22334467904491ab2c3417d900e908b04ec0b6801720890aae1278366846f08dc1318b0d23821b24362848d08fa1bdc39d926b09da13bc46a82ab029205440a9883d108a453c982928308a20ef48449016908b08dc1558149161a4704364926b24d2005c0b6836704a60784941879311fa3d447f982b3108923f617d8f351eee0adc422c183119d1c460fb8366855708dc1318b0d0dee1cec8e088450b921c443019409281a0aaa422cb0d04c608dc8e086f70e761c6c35188452812174c10680410545211658686f70e7623f4103820f0ba6211247fc90b237a22ea47ec237161a1c6c351826311aa1bdc39d91c1049e094c47e820d0ba618e400e91c691fb49a48e086c902d249ac5869283046e1c6c35184ef107a13b4362848d08fa1bdc39d907f0126007403c930508a20ef484484511f2a3d5c1138dd691ab13bc00d800d027204f491c87111097024c10642ab818e0aaa11bcb0d23821b14358926b24d23ccc6df84d509da)) (q (ReplayFast.packedGroup 6 0x51c61e59470a9cb0cac8d054e38a4e182aa70c5db27c607540ed8f5ca343136c8d0521da43a0bfa988c4db26224f92a6fc053004553769038100a9b728ac503837f14294bc69788402a9b3091451c483ba40e0d5228dc51b10751de6273808b02010d261a48ec4815f20143dd40ad815a02bc3bc54d78bca022c69446578c36195aa6ac057014545868b08108a23f16fc31584430982130c20b848d0e6d1de63bc911ea9a712843a654d18902134a959c4e122a51446275843b0a2249f23a6c4db0a0d195e32b874d08250c8e34682e906aa1f1440590f308d24aca085c3230215533e1a6830f1d8153261ac8a2ca73b53249ce8b66a8d707aca3554cd8ab60e2aa65c6f7068a1ce2a64c277273a1a3c5ef54c78d461a6c29d54578bc634a25f1c4ab087e143a193c32725012db65f1945716d9531617782e3166920062ad8551077917762ee87488b7f18ac221916d0b7e143a235c46b1001530e8a78736a9831b2c39b54bfa3f62d3a2dac5510b694e8e27293a2a97b0ab42ac894685731ad425487c10f8a1ea44059195057240fc14180eea9771bdc8214411884e027c20854b983720812086c427013e043495c8410a96f0c6c1998bc0a96b17e42b082088f7b1ef48a94be3a8ae1a3c5f1540f8a6a14c41bd940ea967148c29585b4a81b14ac1bc853106f650328e8c49b23a152c603c94aea903069ca4054af80a6028aa56c2cf058e1b1c13954ab849e0dba970c3b5076606dc1c6c04b25c100fe1c6838b214200fc2aa81b6a953196c39b54a786fe018467a4abf957e0e2a59fc2ef05c62cfa986c04702b50c0e2ac930c826b04d409b8302a94b011ca364d7f9afe0a92a51c079014552860598272a08b1b343639044a93f059c0b4805921c543a60b580590595210e421913b21d1021604281c6a75b14849d6549da12e134aa4dc139027a0812a4cc47d08fe0b32a4bc1b7035e15c4825549585ee0b8c567549382924552a48c63d0b0e26aa910c3b32441523e1718b40a91b173c0e3548b84a60dba1cdc47d08fe0b2a032c39b00ca0f0a353c51f0a5e1a9a8c3c333230d52260298066a8fb51f48058ecaa90f0cfc91a5485a8fa3ac2a41c51f0a5e1a92a40c56103ea3f72a3fc86323dd51f66f880e9198d037616382cf01ba09caa2ac1b128aa06daa3dc1e528d520f6022883ca8f351cca3345958b2a0f02a3bc2791c5d51d6365873c88f311e426954598cf25162a39c5210a5e1822a38c4f7260551be21284d8a8db15740ae546b80fa0252a34c56102b54cee99d8858a8cf1564352546585c61ad44059199207e0ae43418263054d518e37b871ea8c3081c37d836aa5b34b640db545f84a60d9aa2ec33f06cd4e8e37993a2881711f420552d9a5b201a2a2dc42514314b761e192dd078151662b086a6872f106c20f839708a9515e345868d16b9515602a816ea7b7147c9ed545382720a8aa28c42f14051b660dd82fe85930b2436c544f848a0c6430d83530cae20d43e3544d8b0a161c4cc4359848a1acc30c832506b1104630d8410a897001c00480a2a24b12ac21f9124a25b0c9c896908f28954bd625992f4a25b0bd4896544b864e2c5aa24c4a905ea1b722ccc5990b4a46125a6cb4d0d1a1a2c5a34b4d969a1a3c5db500d829206ba7f1d00d1f0a0bec7f154478386147c0ae544586f2116424950d9a1b215447ef50479e323ec480090471af9510e28f85270b75342668b8d0903b234327d9c13f02760b3270fcfb31f76117c70f4fffa01238fc22f8ffea8830f141df8555107950fe029803900d5286e219842714351b7e22b84df1001118623083ac8db31b6423386dea87b0ab4151867904e94e8608f8121098a4e829d8c6b30dea185c8e1451188f61442902c4df2409332e0ee8cca891f1acc24752738d2249ca9cfc4e5276129560698a54a61b173c98642ab860a0aaa874c6bb21d1372e1448dcaa72f072c9cb5395a73e4e52926c4a924994a4e2549292a8770c1c481533983424ce2a15c4eb2855504e01e9412a87302040df52d1895a48ca964c0e125a1051624e92c8826304c40a2481f83ce207a860c13d218150de0f38818901b00c440652cd824a4b329c9c2a127254a2e276928aa86b1bd418e9296a867098c18081b904160a3c1045317a62e4432a18c61723921ca2239c2fd0f76473c87f886308e550be36486c5230a453c39d4947855a0a8c33c86a492071a7c38d48ef894612744a748df91be23bc4a585e312d523ae47588f70d16240a475c68f0d1a255a46fc8df0bbe179447548df928e178446f465386ee0dec329542d860a0dbaa0bc4eb0a25503e38084d29c0737f471e82791c055036319841ea6fb069c0ac484b89a21c7a284c84b26fa142476f818919b911ce199872708e60422a04c2550b5e06d24a1c9371ef207647ae49378396074c7d640cf887a033a49ac421268e033c49a8425085e24da49ac943085224d2067c37706f6033a9f1cd631af2073c6a853c386f60de4995537d9096339477c81771e794d1e1bb837926f94cb60d49228a63f06a483d4b099612446a3bbc77702114c6607082cea61b079c30652e382ba093c0ad5171847e3d8a407c07d101d0fae1ca84e7094e0dfc05f924922e21fc43f283eaa153110485452b78b3a4b8a430c49d10c14a0e2b685d10a7549c625686bf263d4536938914d0215) (ReplayFast.packedGroup 6 0x43e48c689dd24b6272c23691ab0f82139c3f2913b141a1124831942b144e27fca188a18aa6b0c7425687c310c611b492d957a88db54d44e542d384ae28b418e86f509ea12b4ac286c301c2561c43187290e4e1854236912b144e46bc37486e505a628342d785970d06214c27287bd1006098c1e483cb059a286422190ad0835561eac286c322420b4a3e3d12b0f4721ac3e588dc85a712b4372868305a5160e02d816a85a7095c4188a2c84af22444468257068649c212bc9dd0b061afc2568891111a1bdc9359159251613b418a861508420b6ca548a27048a0d443e187c70f4620d412b86830d3e272c05e82d2a9531bdc35f94a922a21c6211ec6bf112222348ac8581145608f4abe957f895a4baa961c22f05fd08f611e9563062a0d0ca8b8984847b4b9c44688910b021afc11c866f2afe090411e899f136a17e4374918508f64b0aabfc6bf22b2160eac28a2a8b03440c37e92e686a72774ac28a2905ba0c5c2c0957f06a516064ee958514521ad416e83170de6222c44787c10f861f143d487b721f2448440591952b16160c2c084e9241e47e459180d325260bfc3848685005a02e403a82bd00a217143a4557f8de6561cac5864d2afe1f0c89084e90e11561eac3884cab172774ac2924d145156264ee958514520b748ed8a2cab0b277418b9585145a4b9443595878f9655faac2d5850f8655faac2d57d2242560e90795818d064b42abfd56513b955f64ee8a2525f7136c25192fb2ac9237612288dc8f7b1bcc3de5435848a289a3fbc4a10fee50d22b7c71d0dc61b942b782d881df034c17180eea25f0b6c897557ba22e2772898c6b305ea44c2abcd01d1e42074c7c55577a38e4562abad297145112de8bd89ff094e13b417a91db145a48dc2df89dd14320c6411e81bb01a61ad4279839506a21f043db87fd096e0bfaab9c6a10aa21b8aab1c6bf0e793ade4cf806113fd3a6e2aa83909cf70f8c1d383728c83072430644378c82103421b4e73839206fa6d8c27f050639b26d7ceb705f63a12019c28b006536ae1dc956284c3098474d8e7b1b6109861308223046a39ca130cdaf043a36aa0fdc1fb04c155c6048956f80f6046aab6c011001201aaab5c0110012019a7abc6431ead099e33b8266aad33b04762835d1d3d559e2688122aacb0b6c8db523b85b648eaab1c5550b7555861a08236aabf014c9f540eb81d6175aa0dd41b1d895576aae828504fe3f6aaaece3f04f238caaadcdf71d4f09fc75352ddaaaa4b7422a55599e42391c13f8fe4aaaf33c41d49012aaab12bc256845487ab0f5420f55538026006405253f3a5de15dc05393f30c6e18d486f851f230940c6323864d206102c605880f89d2f1ad43d64bd789ce13a45eb4e699d2e39a2755c6b30d6a2d02750ceab1d060bec7505491807a155c0ad513d88ba03325a8c717227926aea4889ab0b162d42986c67904dd0a86150930c9a6b013c316c02500c511c604081c688d318b469a43af88d211c41d7551d894e11c407383aea5c704e4a8e92e2aaa32044aa7c7b723460bf2aa6c33d06d1552e31592e8873f105c20d839f0145552614781e92a7609cc00c9446aa8f07a40df4f1380e60232757cef31e2605fc76d4e699cbe398c0ca8e689bff37fc1418f168c5b3abc31681d71b053abe0ee81d91ac934d678e8d350c593a5e74b818b030e3aba74bce97031e3a528b1c6f722c555162ea81c0aa8702f466849038616240a72dce5b20120a14797554181620312a9fc45b0d59456e18f915aaa7b0c643b1519d8e52467417f553b801600240f481c30a5e09caa9cc0250a7e0fa4a9bc3a906e554d61738354a197173c8655533817e4e02998d331054d43a626e85068d8f0b1c29486c721d154c607182caaa5f02fc66845a7a2a253ca2cdc5a70b3646129c5c81322424e2aa96c0150036028a9c5c4db2a25481617392028baf126490240858bae02123f0c27727150f5e21187e081b7036c1eb4b2181a62c82987c6cb261d0fae21383eaa9d753ac20145d987a21762a95c2972a5319e435654d581025352a93c2e705aa2deaa92c5f70ce9548e2d786e8aa4315843564d3583b634d2a8fc6c10dd15476007853aaa371bbc38446938a361a4a947c8e910d2027c9475519873a1062427c2df109d485630c92150e5221a487fd0ff162d1b3e00b801d06f2028c20c45738ae61b3aa35c04328d5478626d91e0aa2f03448b05515813e2862999c45926654cc699882a2a8a704fca2954d1879e534420f55138de6178438455118bc24072a87c5b1077947ae27d91eaaa1b027c510550b8fa2208aa84c6cb067e1cf2995c3cf087a4caa98dd31b0a0950c61ca9430aa0f45fc8a7524f8b0e493aa82c6f72271498637b94f324c21cdaa81c0bf08c9540604380faa48f03449235285817e4a12923c2ef248d298e27180bf14c550bea1787388caf08fc32b54ff8016148413954fd808e0332a7dd10729f316d48258718a2af077474c5141836a45040d74381872a0e0440887e522ad4bee97d87c8a4ab1acc92a54f7808e0552168c13f02760b4287bd0f708fa4702a7ac31523bd53ce37b9216a9e3130c39c47ad81b20cd43d691bc8caf0e5404f8656a9df0cbc9c054ed8082031a916d16b245953ae2ad860aa3c713a48f154e9a3aa2eca8f1c5e50ef2478c38454e78ee6434aa0dd41b1d4d)))) (q (q (q (ReplayFast.packedGroup 6 0x13b4183943b0d3e55cc2b7402d936a001451280f1011227bc0168125130a03448fd8a2d00ee28ac183926922c644144ee4077865e017e27486f3162e1dcc87c91cf22422c8c17f81d50e1100b60168a2b011227bc07883071d8100b64da802d130a017c5068005144a486c4ff90a5144e16142758515084210ec32b8a1880bf26d4019c6f323c500b64da86f3000a289404489ef259a28b4274802d23c62832016c6b30de6001451290a5144e544c429913b0e4a4af430a8511143100160028301145a02244f78341130a0c5419f89dd01b24d140844005811227bc1808a2d046e28ac26d8267144e1bcc27880f11116223c8998811102643e48908b2323f2544c9cf8709241e00b405c89b5060a0aac649899f100601dc0468759028e0014019804d00be3c84678803d00cd099e1808a2d011227bc251838114561bcc26d9311130a0d0489984d91022204c4ee87b721f2448436580e121be51d45918709059e0b2c268862704ce048c12a90ac89b30c0451684a3070228ac194808913de4c444c283410de603c489993f510220c143db86d913690e061808a2d011227bcab0838086030c049f889dc860302244f7925d144e49644c280e1067a44cc40887b722761364515833123de0c5c35891a284cf176c04380f104c650cc133830089b302244f780f10dea4cfc5148331252d11b683584d881e303c451385dd0b4e272c04489ef08da0c5419e833f130a28b430c9215144a12b406480bd2a8613542738513141a0d7ca1586371c8511b604489ef13962244446846d24d249c45158a250c3b02f49a6446d945a0cc4236442f824a4432078c5a70bba1b0c04489ef139603c44c280e1067a0b3c1658263019202f42178a2b2ac21b5c51689b5066206ec70981c128724374091442f939602f404489ef271227fc448888d0e0613a434a8a25161247e4210842f08521d9c5068a190f6e0f3c66a8629062e05ac198825527d228b2078c5dd0b4e272c197861d01e228ac226c4e92a8503c604489ef067e28b437a832f271227fc3618891111a1e7c4da83090bfa094c38d869d01a2129c58b87730eea473c8ca80f100ba3adca0481650b5e440416c86e90cde19d489c84ad0c4a11323cfc08913de0cfc51686f50dd70cbc375461d865e02244f785a70c3a28ac9348a2d0dea1b5c4da86eb8db243fc3dd46d78612517a30ec32f0bba169c9c489ff0e061bcc30e8a2d0d2a3c6c51246958d864d8c25686e90b5e168435686790d8d1876448888d24e2558c512862b09b6212450c45dd9452272c06482ef017a38fa2d3c9dd139602244f78891111a0b5406985a7130a29943dc91290f5e28945168a2b262e28a22d3c9cb13ba034c16a808913de29943dc8a25259a28b228dc33f201d12de2218a188703261404489ef09ba49642838a2d102249a484791bd13b90d4e2f6865d22b10c9e64e949f1ea90c8e37986d8862f1bcc17e40d59ffa0d747d8408986a627740448a2d24be0c8a044c089064e289a044c35313ba0c5c0448a2501aa1afc1c040d586a6277418b8089144a03541c0ca290942141c40d87cb0b7d035606a91691432456430a8089144a224444691510b4e498c50689ff28b60e021a9c0d5064620448478327144e0d4c51692370d9626148b49515021511ce2fe890286a702249288a24864f449c191c31701124f9451243178112137451240d581aa28b45158089144a222c44782dd864a1bbc26d84a32262141c8dc88111026206c35c86b7227644843e587290e121c1c1aa861d0a8e0b9c28d869481ab03545138a2b0112289446e87c922ee4f9a06ac08914560d3406a89852afa0ae686f84d1025e4b22133c1d5136908f618c955081ab0ae40448105069a08f431580a71432027c0968db2811303545158089130a099c15cd2011451099e044834d04af049c88640d7a41e02dc13186830551035606a8a2d0112261418d8891111a48040689205145245844e584ad233e50d206ac089130a1c8cac482af01aa02b6379831b2222413c2748473265202b414182670cee214c3d0951b0dd6151c34a40d58e46562415786f30112261418d888b111e1acc193905510c611cc41b832301aa035c87c912123f22c8c907802d00e61e7c13341bda9524a2a044d18d13ba02245158353144e034c276825714520b740de8a2d063e46dc25b82b9136a272c18594ba837b095c514918d13ba0b748ed408989d2095c514918d13ba1ad416e888b111e12a406981bd141a1b5c3e087c30f8a1ea487c91211016465481f944924764a4c3448685017602e418b86f316460af4384808900a215ac2ee46d7a31a277412b8a290b7f0b748db41bd86a6289c8c689dd04ae28a44268a2d01a612a435a84eb089216fc8e28a1913fe13cc1ca86d7063e55943e087fd0f861bcc1ed84e921f2473c8908b2305fe1c2404381bd0bb6332c20283c718a12136377912e86a7095c514918d13ba1ad416e884d094a27fca1891ab0f861f1487c919529920d4c51554c9a0c62834254903f09ce295434189cb22c60404185808b136950c612b8a29231a277416e94c8909b21343e591ab84ae28a48c689dd05ba456a8c6c0e104ae28a417a91db145a1b2c1a191c114561bcc18c83552a9e1f021acc2f506b111b64e582d3819202f4726425784ae28b4256831d05a628ac94584212a6a) (ReplayFast.packedGroup 6 0x157475f8cc8870b117c3a0808b07093afe01e937c83f707ec75dce9103a239ba75cc02507ca2892751c08b14211e361f289fa8d4f3a140e88e6483f741440e4838d0d4e1b440fd90dd1d72157487f8047272652940ac8ebf052a05c40cd81a90a9a3a8c7548e750f1a3aea87fc1fb21b337a40748ea883f74364353838d20a2072476590ff22321b8c33385a7035207ec183860ea2331574389829d0c2214bc35650ff83aa0174a424ecb83923b2a86cc38d20a2072474290d51d974e4c3b2829b0a7a157476550d59d063ab60748de08f1b15ac15983a90f191a9e0e4941d0aba0e3435390d51d721d946f680e91d5943560e49051283a43642ae90ff008e43543b294a502b23afc75d829502e2066c2a683a91d463aa473a82b30ad61e36099878d0b2143fe87f8df6a1b3199c0d490d8a1ff40fc0748eb29d9707242d38025008e43540aa8171033615bc0ea8ecb21fe39e42b58051279a16422b7ce8d1d163a247389539075215ac2b746a78ac20724760829d0d4d36be6d78ea28d4f1c4c3538610a1ff3b2c1d48ec6a1ab072402390d521fe43742ae815903523aa475d86d51d7d43fe3b285570aba43fa86ac1c903aa435474787650aae3a2c888c6d51d0543fe76792ed1d95437675e90d583aa3a12863ced521173b3436a8eb4a0d7022c5095053a0a6347c0e58d1ca0a7075c0e68e5ca0a33fdc6958e9f039a3a42827c52f0c2140fe22f80049fef072404b4f4b83923c7404b8f1a9e630a749c84f1d9e3a076c0ea8e7e9e3b3a340e68e989e37348469481cf1a3d3c4690388dc9deb12ac21f934125ed3ba625786c326253b8e86886e29dbb015c0524e9782c2232a71ac6f9254d36ce60b85d6993b0bd4a9e4c5189c6540a60bc7fb18271dbc8b74be1825e3b025dac01101252db621d840281fb138c05f80fc969b12b40928516961304949044ab789ea138c22b916f0dea49da553c6f523de2a961988863239e1b62402c6f308ae1a2c402885b25652a860dd8e8494cb138c18d952e94b30cc494a43c5895e0f1252bcf111e9605cc7d44a2d882a18da515c32f1e610a862b082a094531afca789082944f04fc09d82c6944b150ca9b4a19a03e3e2c1148f52941b0cec8d99053021120d617880bf00c203aa32ac6b314b6138c05f87ad0caa294a3d6c68f05de474232aca5b017e138c25486b30e460c1c8f88a5d09da1454830836f0842295c11c91ef10c6219c2c9883508ca175c3418a590e36429421d85db14be1eb432a49ffa12e173c82849ef817a1a3495a49dd84f23fb24e5c01500360292475c98511d5267e22d82729207261453948eb920629d2424c8eb109126164c28ab90d222a9a4c2c68d0d1e2aa2481c68b14d9223e4478e5e9203075477148918a3a538a447ce7f03a23482446d48325211f1684587c50009222e5a68bc3176a1a445a5484992a62404348896e906f2db45f88b6b0d222f823e2c68b23d11eb63d68aa50c362ada3d6c6210c322a8223ac76f08e91e86aa294010e6d1e7e2dc85b70d8643523acc75927324e5c7af47599dea3c740e78ee88e4b3fe479081751ea51c1633085808d3b025c27790388d2b002c13a4657a0421b5480c4625831a060476e45dd9c6a487c7fb45a7835223822c5c4fd067e1b2c24984cb0e71150627192308707009c2a083a908be0e0c2b7d50b0b2114460148133218e40da26cc1f328250c062a581dd158906f627681bc85c317b4a61410d8d860b2a078c2e10f5902260648e46805b17946c14005805a28a4002810d133e017c51686f506620222002c301021a267c0028a250b16161c4ff92d7144d022617b84a924a900b6180805f145a02244f780f1005a0c140028a251122223425682672916144c5158a2709d6283489584b7a2324e7a180c05f145a001451280f1011227bc448888d024a261419980d1162e1dcc3bd912110d6445c8fd89dd14524d8c1338683241e28aa086c05f145a1bd404489ef01e200b41828005144a2244446824f02920c04092898506662c5c3b9877b21f2473c435810d1456099caba4381888619c2180c08913de03c401683052955043659182ff010e52e202fc08913de03c40168305000a28949668985021a130ca4389dd06560c041c0805f29550e0604489ef021a130ca43899f07023dbc0b486c90e6d0e0604489ef021a130ca4389dd01e200b4182816105be3d22180c08913de03c40168305000a289408684c3259a2614a4389dd06560aac39d899f1ede05847a8410d811227bc0028a25259a261401680f11122223408682ab133e0c049388a2886030cbc04489ef01e200b418282f71fe504360028a25011227bc9668985065e03c40168305067e277402f9083295628a44cf94951d2d017e04489ef067e277402f8a2b0de6001451292cd130a03c4016830506c246f43b984e919a243e48e79121016e2c8c17f82fd010e06e4131820b0e0a0a9a02fc005144a02244f792cd130a03c401683051122223427682370dee458ca5d83150e3e1a6c3518a2701a2181c2f88a0d238e04348ac9305143100b64da8005144a03c404489ef112222340168a29095a099c51586f309d2017c289851709d6283404b93a30bca022c4298c1718263684401860f079612da02fc88d112202244f780f1000a28941338a2b024a261402f8315066649c45164267895a)) (q (ReplayFast.packedGroup 6 0x54aa8edc1e9051e511a8e4c36706de0454a5751ab83c23afa1f6c4f30796200c1f6515ba06a08126a8cd631a66072c6a84855a5021a2c42a5107a47248a273bc8db1c752cc60c38f409087210c9274a53835e4d940db49b589de47aa12ec2db22b50906120825d137a294c9b5910714a626d49668e7716622c9488b80d325394546183836e936b26d44d75107824a26bc16d89b5a36e1f0c87c916f13693b361868e4694b70b6c9c24a5381a6443409289af114f0b6c9c28004848309044d6425da2a226f4120910d04b90b86969800484bb4db475a4241937a09744df86f72982090452d86270c4613b486f84f9198e3b344538a530caa531c1704ecd937a09744df92691d9a090252dd2690dee437c52d8ecda40226ba593c6f729f5296e52f81270da213b48b585150b0a441c7664a53937a09744df86f721be090452d872114a509068d58241166212b436186e50d0621845934241a4d2477c4d78315239229841209516a39349a412b51aba46e26fa896c4ad24b543ce0648e3e9c6b0e54215861723924a923d6c0bd09c61eb2581c1751f55195634d8e3486b318641ac425d937a097432a469398a24a242a68692848309041228991160629844118b24960712b47df925b14be2c0c06882e721e5097612e87df221a26ec12e912d12ed19564de825d135e057c886865526e226ea32ac65514c1097612e89af024a0cf48c6880101920cc4726518d860e553212ec25d13720d3412591f713763efe25686c32a45097612e8fbf0f8e26ba7dfc125067a4e821acc3250dea463212ec6190c7a1c8c12e84212516476c4d783591375097630c863d0e46476c4d78325048a46ac08a825d204e28b47df51db89da049428a8a2d1da5475e1978ec4a3a300240ae51cd8bb64b028dcd06d01f51f7e1a6812688d71bbc359842707964af430b846b23850fb63ef83eca367185c95293b108d711ac431516ba2d626c28d5c25d1d3d46368eb8728a2d741848b584ed137a18f490d84ed0c1e3b442ef89b2a3030bd48e6516ba5ae26e28b4c0c91bed45862218516a2a350a409343c5895a112c2d6913f0dc612341e25139868651d2883c6f7220e13b4904906108fa456432f94f8a263045405343c5877a0f142af933488c312641bf8423072a1182894c2db2485449e0d28f44915313bc45446c18d82165c3745119853a4d82888d16b01d9213e069884ea1ff0b549e550dda65a0a9286ac5290d9a42f613982caa1570cccaa14f4b8d1e0b5c90c4ecf85c6490a765c4dd26353b2616d80d327093b1e8b5920c944b00ac5124ead8b465492072c01700420394a224e8f867e0b3a745c6bf095e166c3744e899e9a062c79c4cd98c4a3362742c6bf2ac64c8439c4e81865e1132738c4fd1ede527c26592e69cbb1274a994dad82d23dbc2bc873c9a47048408f849109a24ef268fc1691ed6059c295800720e9331e00e802101f24cca660c44125ed32ce2a986a50a5216ea413d40b26c21c6a400c0bd1001208e271952e900302fc57f47ab81a247fa3cec8010ce90b8638c85f505c1119e23387aa8e9f154432c860a8e83172432e92908b23172432e860c8adf0e7c053438f87f248821c1c555071d00d632586d50756066428c400383763a0c0018e890a921e741d08cc71cba072401a8e850e820554023803d1bc203a466040359d0a05c40018e890a921e741d08cc71cba176c0e48741006a32cc2d384d903363a3c7458cc11ce21b542b5856f0b220e0c68f88231bc2010c6d64035998e39740018e890a921e741d0874102e2176c0e48f1d1cfe3c6c0218f311d1e16ac2ab8e8b0c9a1b5428c88230fa200d40648de0806b00d485e47418e820a6c01a8de080071e741d08cc71cba07242b1804b213205740b882771d06209c660900b1d7e06747458e7f1ce214fc326856b0b1e3a144108f31051e1e243a78e8f1d0219dc00148279d063ab46638e5d0392158c691479d998e39740e4879d19823a0c4138e890ac63ab4691c7651d09209e4138cc71cba348c0d48e8b033639c42b5879d0a7e05c42ed8e8519820ea4015837d1d0607243a08cb31d1e203436a80471d96164468f88231b5b1f446d6474185360a746f08e8f0e8242f2691ccc71cba0724691804702aa0a6c7424741853a3a3c22f828f1d021d0474148278f3a33046638e5d0bb6072478e8f1b00863a14413815505364352413c1c9198e39742ed8f1d1e36010c73f8e851e623a3c3ce8cc102e2348c3b2829b0aae158c7458e89075219346d687d7104e444428c4dad805628941ed91809a471e74406d0d519811e766638e5d0bb6072401e900b1d1614fc4068f1d1cfe3c6c742879d033a39c410d92f91b591e760e4803d1e623a3c84c81551d120a3c14d8e811bc23a0c22f87410f3a0f6c7a5480d998e39740e4900b1d1614fc01e85db28263afc0d385610ac63a3c7448d231992347c147829b10193aee0348ea580220242691d56d0121341e0d191b0998f074c7484cb383924e4c2b093910b5600f46598cc7290a075486a4cb39a0e32cc0748d2299934374692453d88be3b221c2c667215507ee75d81fb20a2072466490dd198e00f40d394131d7e3cc484c829b051e14f41c281d51d1e3a24406cde11d023a0c22f874110190e167638ecf1be23a9475880310709331e66381d5198133260fd90510392) (ReplayFast.packedGroup 6 0x459c4a9410f821612ac05688891102254c24e844522f625a48b780bf14ca1d9c3b588c32276465491d8913240e1b2c0878970888b02b4085888912a625bc27086f308ae13cc1bb837b22de1d9c3b7880310ba0f2c4a484eb088a4ecc200423d89d247e43b7885d22a5042e11e810a87af490c3e4423d815a08f4440888907ae187c44b85bf0f46161449f918112711e8e17a87a312ae45bc8d6876a8f470bd48c089390856513a30fc8970b7e13e4a5984ed0dee331c86f82f50c3e161480045bf92a6127e788916e87af02b411e888107ae25b48fb896887af2204056888907ae25c43d1810e87af08f4298852b0c6202b4a5988891142185c9f78882847b22040568889021608f444143cd86fe118a11ec89b047a0f5c1e684e7079613cc02f8805113d0f3627c83cc87af1c8c44343cd89da1bdc6639237079908f6391889b110e228437a831d07ad042e44080ad1112127c49d893d10522044847823d021622ca11ec93b127a13743fb89411052206c3e585bf120e1b2c91b80e1068624fc379823c893f02b44408893093e327444d48699f163ef40e7901c8217027c085485f80ce0efa403d08f0e0f027c08343d78d660f5a12cc707224209623b1c37706f212ac225950e8e470ddc007837b003a13ac831844925e210042ff80908d630d0c86f80e12acd0dc6257931286371bdc27e84ef198d02b618d88a106e202b435888888d6f099471946b191261ac4ab0889f0946001405f910923f21a0c87c9233102612bc88d842911051ac600780210252001406393b68a07380c6fe827d050237fa056c0ad11010c6e1b880ad11121bd4391892909460c6c4578763120a1aec19686b110be4f6449586b70a051d8e4949219095e246421485038a062482391c31b0e4621c218dc37111260cc490a80d123420c6c44f47238e4614ac298863b111218841988763001e008419e8005018e02fc725476386e2224c198888910fe1aec52c886922ee128c444911b27b21d8a3bbcd551dee3bac0e68d368d631374271894e8c13134438c4371800a1ac4056888110da1ac44388889015a2204477800f0042031c2569209259a1ddc26f845707960f6c27985310a4602fc25d88070ede1fd42eb83710c1202fc26f849d2512040c1f48e5686e30dc48fc893e91df1ac40568881110e13ac841886d824a21c2358c8890d6221b4276810509f2331c37686f711d30014453c3cb09e61b7c3b992cf114121b60078021018e0ddc4368371110600141bf80bf1c9d21ee9b1886f8d062184002486d87b6148c2988609113e225c00285df017e395a3bac95912da0fac4a046b18d62221c2758105095a13e422c8021003a03e4002940f161e2182358c105095a13e444484f309da221c8318883000a0344253839508ae331c37b84e311424b3c19987752a861ffc43d86b123691dde37a86f312e5043e18e810e8ec710b444b86b7911210a42108935268e24fa349ca5b13c1187e49c8ec9120d0f3643f80d3114d0dc622593468637225c00289350eed02b63b180ad111104d625691ae821f1bd430b8728815b043c082831b22ca48143bd886b2406299491782db015a25644a786f509f212b46f991b701c902b690182db14ca1b440568958821f1a4c087813512b21bd44749251129d04d63688371093a45bc05f876b21f24654409923b22660f3437a8134879b259c48a80e1246104d6279916f0ece138c22b8803079a43e43e1876b0fea44ec3db849d063a1ca409a872706aa187c35b82dc8d27043c368837110da232437a831d11761274271886122de2adc3b3876b21f20f343db913b0fea1f0c17e872906aa19dc30f82dd85ce1a4a087c10f11761bcc1b888e9129e21bc16e895891d312b490c8959225e242a087c00f0042031c37984e1093a115c29a85310e061c04279916f017e1d9c3b590f90ede44ec4019195102621741e5923b22661c242ed88ef021e259c18e88e8821f1bcc6f984ff0e060ddc1bd8459095a481c484891509d6100418e8729281e112430a810e9be71ac43618915063a1c9a087c4ad243e481c08789e1122a185c6f948ef916e22fc78f84eb198d1d8e3b188ef249e204c89988bf0fca22ea927d0f922de22ea91cc0bf025637da477c31b240a23bc91c8a65245e253a91cc6bf09fa12b40728a65236f255c92d88f691df45943b991212b060c6c8d091650ee643e48b7894e8ec722243b188ef236e493c8b780bf09c643e491c8813068640f49358964a49f46dc47788890ec6490c3dd84e10d7e02fc91c80e106860b2c1318319062d490e3b6916ea36f2224764876291df22243b187e5ab0221823b1c6bf0ec612b490f920712160b6c8db87c322421f94ac189568fcb49ac089910c8ec7253c47787e512ae1bdc93590df062a242c16d87628fcb253c47786bf25f61d34485881101c2481c86f83430fca12bc26894751272048c30a842924f548e69a98910a4631b0c90f511d893a4472916c44909d617fc2005229a59a488637b8cc69e2f0c14a494e039bfa380c13d827f1e2d42ae27190aaa43f13e42569444a43706aca4852198d86481e27f80e128891dc626e836d062a1dc458b4d559aaa075c0e88f609aab359c0e58d549097131442547ab89520bbc3d55201a45a03ea88cc1f3223147fe0458a16a3e3011c14d8154a3d712b437051e98ac2))) (q (q (ReplayFast.packedGroup 6 0x11dc2b0829d193b1ba4355458faa16163a628c45d29f9313605f8b5c964b1a443468b2497af2c143458afe963b1974587c5c90c692c0e33586e8959706847a24a5b808244f24a8c71312a1287601c845908ba01e4a6f4a0d88ba53b24eecc2301d22fe223cc47708f110de1f1843687cb0e9c1f2899b0b6227ea4b9c1c9039e354c3b28d0a92e33edc6b281d51ebd25bea7093e3039a3de24b6d4e11f5925ae4b581d703b60734776496b92d234e40e58d5a92d3073c0ec8d2c92b3075c0ed8c4c92a70a1c4ee49518ab254fa4a7c51d0a3e18ca051c017003a028a4a6c11506c2049a3c6c3a70f19252e4a5902b07ca36824a5c3e307d2366a2eec5dd1b9638041438e44825b1a4c0964949886227124a2c0130032028a3f7d059068910de48583a721361fbc21b49418166031a49fcd51127e3bcc0e68ee6927f075c0e88f5c911f414c44748979102091444b493d80f2105476e493b8cc64f2249cc4e32a8524d609d93f29257033c930454f806e153a077c4a901dd137e274951a88c3137c23049198682348a489c49d25111e8636587a09217152473d490983da42ca483c8fb23b5241635f91ea8e9f17243a748ff893a314247dc28f2a7523be26e8bd68d9f0dec36748e9a81a017a471c1f5263d0ade10182b691a74f0c02f46538ca6017a067c0cf00bd2346069946491934c54a8448c389f6534201fd2e1007d1b3e367805e918313b482148bb853653f245bc2b31fd522ce9ba91bc8fab4cf40b780590fa922be293816e914f00e497c454f8a9e4c1c09848a18a9640da017c02f274e0c02017c02f07ce023205ac293016a4252444c1d903b63472443cfc71fa1114e227941708a5065678a81db1a6505f60be888720ba06540c98cdc910f05f466b8f39032e3d320bec887111205f40bf8cec9113221c67081851f55221e0bd818303023392441c88711063abc0bd81831df1221e4438e89030e063c79e48879db63b5c0ca8ede910705cc0bc8b0290e313bc189486d86ba0982212c4251439206e0ab81550a3e4692130d43910350286050943904c1217e6888d1904fa343a414c54b1add098613080a11037047c403c0f7037d0986050835d287250041304805900a3d641118dbc900b087410d8dd88ffb076c3fe821d043634123fecd4b044633e23e5c7cb03b2077469f8d6b046a33f23e5c7cb0fef3cfc7e582351b8d1f2e0eb8d49043a367a06dc0db1dc2087479640db9dae3bf411a8db4814307a40f187cb27c239f40508f01043636e2050c0db0f96078c182830903d2028431c448f95862af49f88aca81434f8430a813d0022002400c801d01ee41cc136907502360d04050847f092206c473486e91d4e2af45658ac9158e0b8c254908b091d036e3e581e31bbe4f84713821b1b5102862b685d3027a0d0431c863b21c2002400e80f70142197c06d811a8fd30384a5647cb83c63a7c73e821d1da512ce7618e8d044a39e2233c4dd22990366132832b01b20b54aa193810966119a3e4c7670a811dd619d928e8ed30524843476381a2283236fc4eb09a51a4e27681270a2918c623e91588c43115c8c592d288d71fa44328e34884f1ad406987fc8637117c68d410f879613cc36f4109862a0422085c84711ed02b605f923a80e3201c3b3405f815a226c444810b00be128426e831b085a14144088813211e44ec87c842700e24a144ac956124d223fa038c05f09ba2224085810f09420c6c21685051026448487c80ad0a56148c03886f32a264784907868b0e12238c47b85db060a2c8c04394930b6e11ac30fc587203101c626e807112ad11ae4698b1d11a1111627e8692884f1bd4958431b821e042c444805f084e230418d95610ed225b218dc10f0636017a213c4a124b243a44b68811211e46f44f09269063725ac2228b1880bf1f24087805f021622240078531004214ac18d896b0f962544063863112da02fc3108e58863747544a8405f9112042c18d810f0a6214ac02f863112b21acc30b91fd1da6049445d405f80be042c18d87cb12ad017e444831b00be1bcc27484f312b24af42358863128a13ac3fb431ba3aa227c0078021018e043c08580ad111214c429587cb0c620c6c21384ab20c62c2430f88b6884f52cc05f8e531cb2161430b894086371f2c27183cb084e0c6c3b187748f9713b427c92288ec713b427c84ab1612331c3b186ed0dee229a3e4c531021e256c0858889001e008429587cb0f9218c44b386b30c2e031c4a780bf0f5a23ec1838e428fef13a41bb837b21f2448408091cd0e110c6e27986f52365043e087831b11251f2e4b291d5129d1f26ab0823724d222fc18a891105c639744a7476989ba1da218dc10b11120c6c44f87a3963a001218dc4dd09420c6c45087698d665014408913b14b10c6eab0926910e20c6c43f8887084a3b2a3b1d22111911a4eab09220821f043c39186930216221c436800f0042031c0028377017e37b41bf88828d2713e444481050e461a4c66384ed000a475444f46938dda1a4c37b8763129647544a2476389e60f2c00286df29cd1a4e474861fa6e22532222c9510d1625aa12cc68b04b1043e1bb800f06f2005c25587630896217a085c10f021622041bb8379088a001444984ab05ea45bc05f87690ed6469c02e92ae8b7f27840698692888b0014087935b1051043e056810f12ba) (ReplayFast.packedGroup 6 0x211c127861c908f1bf413783410dfe0704397d00f14de3f9230ec72f108e3f9430e8fd4908f4fd459e472f8e5e403c7fc8fe505620bdc55e472f85de3fe20bec7df0dee0c4c1b181e30fbe0d0437e93d704e6506a0a2c4910d521cbc356403f94fa295c3ef803f12ae05f4966834f017a211c3b587f5028a2aa487f8b9095533f545ca83291ac929f652b87df007e255c966834f0dda47cc39084a916422e3a52bc7df007e255c0be8341069e032452b8b3d06522d7c05f8e4c94af47544008b38920b1bf437f914f27d92006171935e82fb05f435bc34f051b211c3b587f5028a00120bec7df007e0d04ab1862b00be1afc08986fd0dfe13441469103229e05f41b382530cba07041b4872f0dc6057c091856111aa19ce97c800727d505f635f87df007e0d04ab186fd0c56017c146914f2206255c31386f70626094c5548f6f227e1b8c037868302fa0c8e4308ac0851b1f7c01f83412ac6189c4ab86f7027604e44788329051a0c4c1298323119616bca2a432386520b7c52b428d82764cbc74b8f50807f1adc37e803f04de0d3c064828d017a38ac1328e8114f90a3626687df051a2e6c35f86b7069e13a437e86f70dda2dec197882319a22c5c47a8773211e440c87c91cf1022040417f8323010e06e44008253041617e4356914f0dc22414339849525be2d6a146c03f069e03241464d4985c63fe235bc7df0dee0c4c37e803f04de0d3c27480c9051a352474080bd0d6e29f69d28a7c9a9700dc3bf4d4996f60cbc2668b9b04a61bf437b86ed162e208c3b988f521f2473c881810105fe021c0dc86e3296a1ab25bdc4cd17361bf44558a6d2206442c371428d8dee1aa41468b7b14ce29b453982e30d1602fc71e4b7b930a2cf49a48b5e930b4754002428d8dfa09bc37b828d017a1eac06c8b911aaa2182146c6a9130a02f47188e3d05de3f6201fc7df067e289c3ef95090c4e13345cd833f0d961bf437b914f051a11fc07187c10d5200fc0b580dc95db3ef46ea821b1ea51e96346869115d90e2656091d5158d00fe3ef95090dfa453c19f86f704aa4cbc2cc83130bf2052c33a8565036e00fc1c483b500d10a362668b9b0f4a0a345bd8e81069d2dee3d2834f09862dec8e28d4914c62d7a6a4d1d5065e48bc5ad4b7b8fbe0cfc36586fd217a1b2c3ef833f0dfa0374a84914f0c4e1bdc009800b02d62dec12a932f25b2052c189428d869e0a3468eca7323aa29b23d2c7df2a121bf4313833f0d961bdc9c4810d2206417c06e86e30026002c8f4816b04aa4b62146c7df069e262c19f86cb0d1a02f417788470ed61e948d1828c85930b249074d119e3209ec786446d886611b49cf4bdfaad2085c76947df82262f7c3ef4cfd82ca0b3a5efc0bd0dee0c3c04447df8fbe2d248b38b468fbf044c3ef86bf095a2d1c95d886093df211c3b59195101627ba3efc6f7069e044c5ef80c9017a1f7a5efcb4b23aa2d1a5cdc37900be028c315841e96f716640b54aa9829651524b2c36906da093c18949618dfa1bdc9b18d9f0d591f2619f86cb0f91255ea84862b12ab0cfc36584d101c21f24091955320bd1f5617780c10d1e38f23e0cd9b21f91cbe23f8d9b21e90d3e3e087d5069e02f439786f712c2255455780d9172e0cfcab1895717d525564b2872f0faa0d3c05e89552ac60d7c0444955aa1202f437b8b7b12aa1bdc5418f4b15512dee05e8ab901b22e6a4b2c72f2a121f541a786f70986420c28980c90d5211f424a873d062a259417782d51735259605e9381130a38f24b0c7d5069e02f408986f709862efc548812721062f0c4abc4a905de53ba3eac72f069e044c37b87d5061e44e437b86fd04de2deca938cfc8fab4b341a7872f21ce0d0437b956312ad1f2607082ca8e5f1f0437b87d5069e34445ef86f712c2259439787330dfa134424e85410f9221843b5908f0d0646548698a55155e2e5c07081230dc6037494185a91bad344637b87c10faa0d3c4abcbeb095247945ef495581b227923eac34f0e661bdc3ea8d1112ae25549384d118dee12742a088610ed61a0c8ca936314aa27923eac6f70faa127400247df8d520c3c4458e448fab28f48f280048f83439c1a7c6f713a50c7e246873c82271bdc68889d31a22044c18f92fb05b6034c9c28b5a863f344468e831902261bdc1a6830f16760d3c89941138dee0d34187811305ea3fe2089cd1d1a221bdc1a6830f0dfe1bb40898b3d16f20c7c7f987331fea352c3e041139a3a1bdc1a6830f0986420c3ef84c3210612b435f8319099613f48078d49022604543ea434fa2860d541a783569a3b0c6437b834d061e403c68e834d0686049a3eac7d5203e375411a8f528fab438c3ea4d9f8d7e12b49688d9b8aa61ba26b5c27b1c8d35968fc9387062d356e2ad84030c1d35563468691172135469778f529a231bdc1a6830f05ce3fe21a7c6ff069e352480f8217044634447c54d498e66403a3e0cfa706323fcc7548351129a1f046a48dcc9a97085c1118f7708e237326a4c7b7258534fe79d82351f7134e66eb94749a5b15742ac85dc9a4753ac3074d1d8dee533a688c1c7010237524cfc45d133d343e21d83cf2556499267ec2651fa502be37980af05fd33b60ed8c8e994330a4655845f194133960e4940099c332bc615903f194d33762bb816b19af004431c4c5984363162663c45b0906)) (q (ReplayFast.packedGroup 6 0x24de49b8f5c949302d42694a479c2a382c0ec8df89487011474d48cb9c4e1f8414282891e02424c7e848b785de02f42549200914b36340ec8d36914708e4a1181d903ae368242ac8551cd6072c0eb8e8d038a34a23f9c51d0fe5215600181c51111205676883631f991eae25b830506d118c6318920881ab03541828ec087130b1c2bb83888f530cc442a40d581aa1e961ae8ec08f1714a485a4749949e0cec57d4495934610cc4cd438982d205ac365953083c70b5c8e540d5849e08e41b481f30612078c3a483890d121e2c24a8a2b01a9125624a923481ab03547928145050e0a1481482991c991e2e8eb8a4287130da43c588cb157a2b1c1c4832927ae347c06a8f5504da22da3c5c78b15a60e249eb826d28351e2e1b4878b15ee0ca416b80d48f171aa43d28ed48e93093c76284b70a8e1b0c3448a2b092a1ce2344d3d701c204843f490d521591a1601f94868a8f0cc41948ad6896f1afc01f8738857b151c3c540ed896e445a05cc7ab149602e452240bb89b64e7c21992f28173136c25180d30172293405d922b14a102ee25186bf149202fc94288610ed643e434191950fea204c37280ed2492141425783a7148d02e606984db0de6228c45286b529a62c64171881110262054342868920821ea43db90f92242202c8ca80b901762c8c384924d25260ca417f82bd00ea17143a44aa9a39e0c5a3a4c0510ad61d223d5c7ab15a2459c56747ab865653944118aea8de309144f043898da21bc41c48ac88de31bc455487ab14892aa616b84e90d6a12a459946f1949e1ebc56a45c38de2170c38448d1895a50aa3e9c96b1df63d8c0e88d6881df465446880b701dd17a62a480310fa617a253ed4dd06a129be5ca93551721295e5ca903d1721259613c827d1e5d25861ae823692af03244a082a491f30d7c11b48f19e3a3c6a017c1dd005d22ae45588f11f4609e477f48f1850e09f477848ab9f5e3bcc1408f9c8dc312bc35f92528d6f110c93c459b81861504236d06f0bad114e029841508a50dce14b946880631524018837288a7020405243f5882a113a1f7c545032240da1a7c51d1fbd079e227845307ea0fbc23c4113800634a474681d11cd5042e2ab81a90b6d04062ae82010ec900fe3ef803f02020cfc5134101807e1f7c35b88f10652040447c9133102643e494288f482034b34455882311e900fe35b87df03ce4b344e687df12ae1afc0f3803f0682044c1a784e90dfe134426686ed0986128c899846d102643e4890928502160404a8991530e122d540438aff0d06176c4b084af0b361b824b0c409078e082423890f50245255e0f387df259a0d3c3e48955a266252640990f9250a00123e4cb6523aa2d6a01fc7df259a00fc1a784e916c644cc40990f9189a03fa0f3c97903ce0d3c01f83150fbe1f24399811309d21bb44118b170ee643e48e7912102020bfca898709010e06e42ed8aff17be0d7c10547c989d2313466841e783ce25e4397c8230009079e0f38113065e1f7c39789610c391cbe68e834e83cf079c317c329065e299a0f3c1e70c5e04a43978ffd13a20b8c4e0462f8fbe1bdc4b241e78c5e044c7fe81e71f8a3c940c3899283cf1f7c0f3861d82520db20f3c6f70dfa548439787c52051044e3ef86fd0dee044c189836306ba078c127849504de506a0bec2fb2829051606a8f2504f23faa089c7df02260c541b082392ad21f7a089c7df0dfa044c30e814503ce12540be462f865e0ca44bd44958dfa1b2c06e95090aee05ac00980e321790516760861d0226051437e8129092a07d4397862f0f9223262ee94a126a11f2637b86a88c5f4074094872f069e021c591876b0fea00fc317472f895a2322317c4e90dee133426183890c5e1aa42ef872f20c616f43e489490a1a10041be89129293194c37e86ff0986143c1fc856527da14ec2bb8724892b18740a28129022600fc1a786ff0dee133426184950a1a232441b83890c5e40742ef872f0812418c853820d038e004400483910a3a05ac39248c989fa1afc938896101c920de06486a9260200123e4c06f106d12562878407092a12b4255806f0f922c7c41bceb719e11f26317872f0bbe252480a472f96ae47545aa462f906e29ba30ec113007e096a089c6ff0fbe093c0e086fd022605f6137872e82271f7c0a2817d02521bfc12781c1007e044c37e86f70d960374a848165033618d430e82cb08fe50ac307809711aa057a30ec03f0fbe044c37b84cd0986417c00c800b00420244987815f11aa156c5b6860e82fb1bfc3ef824f03821bf40be86cb01ba06846d794a121b233120bec6ff0fbe093c0e086fd04de36ba0a2c7df068200fc08986ff0dee134426684c302fa051436587c9259244e4070905f12aa3a3c09180130032002c010862f119210540b58471049e066c0af80911ab623520a2c0c90fbe4b341a0803f069e044c37e826f12ae187437e826f06821bfc37b84d1099a130cab18145246643d437184af024615b42388635082a2aa47f18a5726a229f44e74aa98ada15443a7824f0b7129f626684c30bb617842ef815f049e16e42aa8401138d05161378683028a1ab42af81230a3a15642b084710c6a3f8c20a84012ab229bc2ef886116a929be4308b5c92af1bf413787df06821bfc268895694af155c9714957823e11c46d748479ff2391c0748cf08c3b) (ReplayFast.packedGroup 6 0x2d4567836315ee4e4c0808afb12da2b2413e8f7116f7076c7ad4af786c62d7438980bd15ed2d765ae8e0f1ef60a0c7b44b5d96ba385c13d8f7296bb0a2413e8e0c90af215c3dd4afb959e353c4b6827d15912bde70a8e0b03b6342a564cf651aba076c7cb48a9816a0d8c18483071592073c57b8e3b1c5e345c13e8b3d11512bde389934310bd27264e481cd03aa388a4e4cd0d039e345a454ce251a32073c9a18e5490af0cc405a836306be0c241838acf15f62bdc42b88a913923ff45bd827b167a35c257dcacf06c60d7c849876516f6300c57d8b5c9807300c7fe4b7b959e3ff45bd8c039f1e0a247094b7b95f627223b2c7650a4252825aec1cd03aa38840808fc095f72bec0e68fa905123f0a57dcffd05123f0c6c781cf2686408a57bcffd1eda09f413d8afb1f1d2b3e0e081bf0a3e47424b7cb7b11f605724b6c96f12d92b2670e8e1b1a1a09f459e8e2491534e4c0808af7039e22a24e4ce211a2a073c9a18e4891533fa47fd827d2045215e0e681d515ee1c4c7e047bb86120c1ca1489c1060e23e405a830906be1ddc4e891971592215c11f89d5139e1bd435986d90f76473c3b688630ef229644e388a913912b2647c83070662275242bc36306be3f123bbc777159e0b1c84981c48eef1b0c37186e9212611fc08643938666208a0e2c6c321ea0b3a05ac309069a057c05a81c50eee215c0eb83928eef0d8c1af8309060e30cc81246818bde41248c88680872707141b1835f06121ddc6068d5b181e2e3a0e2c0b5061207141c988cb18663e640ec8eee9197072c0e78f2a8727071405a88cb04260c2440c87130e2e23e41838c5d18be3e6c6448e1907263e4c22f833116c1071605a83091146071440c89018396075c6af40b5816a0c1c1af83631592409205ac0b506c6300c0db836312022b24638830918e62d745ad4c0386c6240456488f916ae3d9c1168fce96db0cc45b74b5da15e488a5adcc6b1e012d5e2e48659219d2b26480870f0e2e0d8c1848c0892030d8c7e6836315920c8c5ae47d38fa62d5c0ee890096af34bc0e98d4c95932b241b18f011ece074c40a4b3999363bda564c3091865250e2fd8096927f250c5ab48cb86c60d7c49f88cb1efa2d6c7fe48cb96da0c2459c836315923f4414c88ca95932db459c893f06be300c1428ac90426386414c8f9a9593393414c8ac8980724fc1af8eef04263c925b6c93f06c60d7c3418ac916da0a1ca104b6d86c60d7c3418ac9127e3df45adc2131f612d5e77381cf1e292ce649f836306be0c243f08b391fd6084c7ba4b3982fa3c940be82791ff924fe1848307037e070400c852f04e64a7c53648f791ee24fc60148db83b2236ca3b8e7694db55746888e04932707646b982791af124fe49f81d918f609e4641493f98ca09e463048f7a0b623dc62781db188923de13c81dd18f507161b183091a12228c6298c55171d02d647c8307038a02d44ea48f58d0643f2472c8e511ea387413f8f9c91eb0a1413c8e1a91cb3bcc4728dfa914b1de4836946e90af0d7c6258c4906c60c2469b8777171e2db20e2c35f038a0cc479241c586120d340af80b5060e264c0e288a503e21c3c38b830910ae061c0e5818918b631749128cde90af071445280b516b60d8c0ba818d18e61c3c389871706c60d7c184830711ea215c634922519c5215e196833310ad23d638b830714b6322242bc393110e3d0467388f714da2ce447a80550072229c42b48a5838a1c3c38b8363061222945ab893f030e31ae7b381d11ad92d5e5ab8c0998e231cc4ff4b57830e075c6048c0713fd229605a830713251bee7e6832383ba35b20e2c32306620d8c1af8309038a484c37d80971ab51bee5b681dd1f8107161b1835f06121bec0e281d716ae229403e9076838b3f040ee81d31ab607147b04323816a0d8c1af8309060e1c543868cd1066231ac1918187031a31a47e08ce303ba48946ad43238d060c8a6adc8a51acd326e7e081d31ec12d5e0ec8b5698d7326c0ec8c6a99a30d8c66840b5816a355618380c89a7b01f486d4d099a7a3c040e68eee99131c3c184924a96b70d8c1848c871e323ec464481cb16b63df45c7c7170e1e27fa564cffd171e40a205ac363061202d4684899115923c647d8904702e606247a78f4519dd342605a8bdf0e260d8c68480bd27a23812631c1db18c529264cf8a489a133424a11828516b6358a68ec0191a392b261758990816b0c1c1848bdf0e2a1c346aa8363016a264446581870326314c62a922519a502d6183830917be1c5438687131aaa0d8c05a8279050a2b24523807d0122002c84a8e32959306e40e58ac8816b0c1c1848bdf0e2a1c343898d5506c6314c4658e051e56315413d81cf1e863bbc05a949c9aab3c64aae8c871912425481c8d1d80160242668cb5b1f6133160ed8f1497bf396c5c8cb91050e0a247024b919c7e0a2c78c4b8f850e3c925bdc51f0a4249b40e14b6d83ae076c7914b63a43a46f257bcaf71f512d761b18f0096b740140ec8f1890af038442b4b5596aa3c8c5abc1cb1f192d560e793dc967b15842d54b33801240e49c8896a9643121424182ca963f4f6c0e04aff813606fa57dd3931c252bde7e1827d1f3d2b5e3f08f7d0396073c0e68f19200a4d0c6be4acf833e2382263c26f04da14bc9ea44bd897a131c38c4ac9926e0a1470581d31c45))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc63b590f9232a1f0c91d86f081af0c5c06b91f88b4b17e42d286748d2711243494791824e4182208c41125721c1a3c7c1491e2e4fe410344a59552218a0efc08b0bc606ec11f81df0f1e1e443db87e325ea318221fc00717690ebe21f851681cf0ebc07384a4981b094c342830528b911461cb845096c70cf46064a778982133438e4a43a6fe1d9a35ec6e30d7a1ab22dcc255080a303c1e043d194ee19c42dc83cf07a10a9e153820b016e489a1b2c33d06c9241619e83668b7319d42008a43080d14b60dd8b62835f2414a174015895a49c435f8d9f002a14b409d800d02721ba42dc8069035d31ee7de8361201d31ce3db8c6098d75004634d54525cd2a9637a8aa522553196198900e989b03249e0463b989a4b221e8c3d10c75313e35d8aa692570c2476040f7837603da403d43305511fbe17b8ff8819f1b0c27780cf24b6195434f847f1f66313a351c4ef0612181ca3145d9aa0a0c2ca79869b0d461bdc27e80cf0bf613bc495942f229e120c8e387ef07a2176440384d298c30ca436c4c5f807e4b9a62dc1d31f991bc6378835698ab107c02f4c4fa13a1b8a626c4d121bd312e2238eac98930c14a2f4c0d860e1a7c87a8c0c981f55ac9114c0d8d86496c99f869f28761b8c1b382cf095e55cc68340f581c20cf436182cf021a452c07a8121231a0db484a8ee29607499c25b411d823a1244581836c98130c647624bdb895a467a5ebc30527891d0e8e184b50e85186e30c861b17b52c965928bd69807086c6d34b9d932206466788f21032240625c9cd89203a07547c54afb85ce0b54566488395f6220a5c2d5072aed254e5c28b6d03b2254a5c2c27904fa34ea4b2c9651fb63c341438ff096db34c477881db1e112d866b58fe492cb259478c828120110266003801101312d7e028856b279d2d5623d847d0af92ce66ea82151f0e088c6e0493f9f7a086649f8f8a842708647aa82131e6d086610882191f212cce5998f671b92089c7a04b339baa2cc610a8f8a95f72ccc57d8f8316623ec40b98f4e966305d45984b339e323c040c9817b19a63e0c7704b1f95f63c64780819319a52bee57d8cef030e339a57dc18d2615105e1bc837b082e017a57bc4172536425c20c4ac9a34a0562084c0d111fe1fc41b3908f02112b0640c95450e3d29de338856d0ce929262348c330eb125c6006801f018e514a07ecec701f925be1978331156125ae7dd8d87039a3e2249fc1cd1b1124de4b88937127e07346c1493f9f0a24de0ed81cf1aa5245600c800b013123e61448e6c91773d9c0ec8f98915f3bbc4658f0091130cc4436c3291731036605e80d890af41bca034689927e1a223e5c1bf0382004400c85270a5e05ac13982c681b749a4a1c81c11032500461981bf159e149c008816f0f96036a42ac07d228920367ce8f0303b23f5a3f4c0031d611a2649b8ef2899f2d5459c40df800603dc06f8e9881ef000c74640df839639aa050c0b506120c1c0dd80a112c203dc06f8e910e2e133a07bc307016a02844b081bb06124ba4a0080c91cfe000c6f0823f04763a3405f8c4d0e264b2c56040df8376028418380b50dee0c247488819163e1c62050c1bb014202d4184830701be03dc1ae8e8710322b3c6198ec31cce077469340f7816a0c2418380f71032133e567811f9866045e08b88891cd6075c69441179cbe455c69040f7837602d474840df865e0cc453b40a1860e558405080df067a27447558aa713a9037e05a836d060e0c2405a80a127ae558408b811f024203dc07081bf01be3b1208bc0a1061250e418380b527ae55840018ec501be133c8a580e1295a550445d804121a2045c08944cf861250e405a93d72ac20c1c06f80e10d1252b486881a1290a045e38990c716d9037e1368ea10662523c5b740a1861202d418380a110da0d749eb956101be1fa4136938d10a9037e050835d09fe02d418380df229645240708689099e134408681a314921b8a06fc13b061202d418380a110da0d749eb956104da347c42a81a306621b8c00187131d85028618380c9016a0c2408b880d01420db419e87bb159e207406f8a52901b045c18380c9037602d4406485581922d8405f8de51bc20bec6f54117860e032405a8309022e028402a836d067a22bc0e04117816a13fc184830706da22a40dd8c5d10ae43d408b87150e1a1c4c9998e7f09fe2ccc4b58039237614cc42a4857816a0c1c18488a910ae00e4453957090af02d444747d392d61f4a3ddc1bf2872020c08d47658d662a9a340c0c9276d02d63408765065a0c1c064835f016a38dc3bbc0bf000902d63bb830701921a041578309016a184c1af82e30f76215c07480bf16be22a466d82b319d122a601e900b27221b8a42bce2d056638223ddc30706be03243dd80e91c991eee1838309016a2bdc1af8cf28eef1d943dc86808ecb23e434082af060e0c244ea80bd019202d4309835f27a51a0618494290f760c2418380b511f2215c3b28613017a2e4c3908541173a1dac3fa910b122a04e437188e10aae16cc2ce82d9170a175c5c4868124251d9647c8309060e02d44548765017a25bc1af87770376383c1778a3e915302d41b18309060e2b246aa88a90e262cf405e89c891530d8c05e88a9039a386c712827d1c392bde01e819d02a92b261838309016a2b3c5648b3d01922d72564c3070612) (ReplayFast.packedGroup 6 0x2a54036806119850c86190834485cb022c42842db8116283a125c1dd1a49023e04784ad05ce091409b824510c21a0c09a82452596092a07dc46d01f5092e76489db13b220d44ca4137826a0f12047c24504ba04dc27180bf21f6023a123d10b0d8602fc9659263048e4a1c504424795d2205c5e540cfa21617ec277849d09c6485c266916f08c643e41be881325be1002056c68327bd023e172808f221602b406780c9048e17f4361849d017e138c1a6926325960b6c55b846307ba04bc6f84247817e0d34766408f819e0324056834d048e0c3488581c9069a091c2fd84ef07b6038436180bf0e0618f4271921724c6133426880ff0ed61fd447f891306fa1534204812f03fe07e40478df1023637746f192bf0bd632f44168189028e35ba123c0bf025e37a2067c0ad0d8602fc271834d0d3e11cc96580cf24c6092c07f876b0fea0b6c04585d715c60c74178824714f90b6e5e4881715c902b624e834d064a0d5c2fd80ad05b62cec18691ed20f10d5e24e84e31d922cec5c38ab708c6166c1e5837d17022e2c2d684af21510b6e2fe89df015b13bc05f912901a602b416d868314ae1d7c90b837d21f21334a808408864b0d3434f84732596092c7648ad1063a45bc178824716290b96764886117321a0c3619263259617ca16ec0bf1c8d04de12e835705ca09741228357026e258c4af82dc826f1bbc27a863d09c6115c05f849d10c21a1c192916f026e2ada1adc31d1ac90d664308687093a1bbc27a84e308ae243c486831d22de2adc231876721f21dbc3db913b0f86217426f43578c9212744628a34848b127c12284ad1d922784173c8f510c1091624f825d06ae09141ac84ad1d921c9c173835a8e4f02fc5a08605893a1b0c43e4357893e0d5c12e824506b244b4393449f893e09743028693864a1bd434943398d760ce23a5c01102dd1c9e76489e687af299455842dda2de2adc18e86f510c21d9c3b590f90f6e44ec3fa87c305fe0b7417e435784ba127c3938bf329b20c741eb83568e4f127c12e86f30e9628ea349c69322dd19de2758d0e8b8f10ec93e4583a26a25d2249c49321c6160a1bac7c717dd0d563dc8b6685bb171c33b849d09c61c9c1aa86b905b904de231876721f21dbc6b283750f6e44ec3e1885d026e137e17f927f06ae137c2e181cf0d720f7415e474ba2de0c74349c76721f21edc89d87c3233919268b38bee8c0b459c5f445f397a2205c57945658dca1d2c3744465a3ba1192056c49d01590c8619085648b33394472c86491c4d159605f849d0ec10f3601f90de87931a445f54351a8020a3c3e940d78ee643e48e780d685a318142f9425d9552291c12e834d05a21f7c1e4916f0ece1dac87c908f0fea1f0c47f868322ca29cc18c890305ce13b438c916306a20c3412285fd15650f261a687df21bd0b4624e8aa9148e09741a684e311ba447c16883c914de45ec8ef831510461a4c54b83cd15390f26271845722de1d9c3b5908f0f6e1fd48b2891306322a8c1be86f30db213cc530880307920f2c9168a9c85a32aa412e9237147a2aa452388dd0d96038486f913906861344091911f00be0b440d786ed017e1274271916f08c608f43b7837d0d06217438485db11ae375c2cc814f0ac92376556825d22de1d9c87c908f0f86459446e8ab2955b2aa412e9237155a127c5f84aad955203841a180bf0d962ed21adc3d706b52aa612e8ec913c529e621d92648b4b09442d24a6f94ca2ae2523ca4704ba4d9c5564a4784ba29bc1a18a4694df09749b384e3017e29bc36580e1246e0b2c1318a7915522faa556ca6509c62ab453cd35b0a0d29be12e8a47948e02fc16d8a6e94af138c90691131225291e8b7938521f2034c4098a56948b068c46bc6cb06864c622f8d1590be2471a456cdc522fa3d7a43fcd3f1b89160601c956d012509763f2825c868b291453c883514f509761a6834501920974082923884bb0d1425b825d06860d34095868084bb0d1412e8581017e1274946834d0fbe4b9c25b86e325961984826887f05ce0bc416d8abc90ff02fc0648de71c3a381c08a8c028b0303241a6812b017e379c17382db14cd0d1612e83450b02041443f4581869a04140958c08868b09742c0834510ff1c1488585978552165a382c37b1735165e37185970b42440c8c292a6868b1afc1a694cb068a22b443f92668b0309742c086bf01c20d0c1689139160618ac02f458184ba160412e869f25d211cca00954b00be0d3446b86e325960aa42d087050cb2092ca8390a3052202fc0dd8a46918b4d6c3a6458190fe442c2c048bda2461d322c0c6bf227e1b8c96582a90b0121fe44f889325f621fa2c0c5a10b023a14a83831504c622f47648ad5102e2e0a45ec0bf1ac90aa609f800d003e04e406382a8915b22f446292fb1159201e2ed8806981f4c1405340d7a242035a43ed2bb221116fe05c8af0853f02e4527425d981e0d3405f825d024e0a7a12ec87d04ba16fa43ec4ad0de31afc070834324320b44938425d84ba0c5424e80bf0de245ba12ec0bf09c621f412e887e90fb02fc24e916f0ed6465491d887d24e1303e8b38c0f093e320a604c3451811320e5328aaa981f0d34097863b181d0a7e6fb80c91d820a7c968425da47e0972607c0bf093a45bc18c86f0976b0b2c1318aa9863235923f1cec915051d8616d87612475)) (q (ReplayFast.packedGroup 6 0x157e33583bb08a9153e01c8fb487c70f8c2a744258a3a05aa1dbc42514210ec67908a4319e10e9e31f8ed8870718f433586632032407c1d48ed8806b3c8421083a72026011401a819107060edc1d89440806b33c441487870f7e20f42aa855f2032408401a8ff8874f3c8467883a707c6153c521c18d1ff125a62ae81f71d7d258e0f0929a91bb24ec78388dc886b067478241ab8ada06ac8df4433886a10cca28495f8a02115480b83e7086b284421a89fa925f088c80f492d845e407a489c7c71f15243e110900e91d7021c80e820f07d223aa486c22d1f15242e12f83610e4a0352481d0130972405a47ac2311ba901e603c8dd491d7428480948dd85e23752469c41520f923161298be0916f335c93a487d843a3d4a426c4ed28c5192680986491b110ebe25583ae886310c4507483b842e3e2a41cc22f1f1520d61bf897e906725346ea483192fe262c2c28988902f08bc6ea47e783a23622349c211042a085c34947e3a86e3e2a272c4e52a351f7e7fc8f210e4a06347838cf08f8f085c80f44b3800612ca3e0c08b142917562ea870084b31acc37782588f5b03843dd476180da139c2748baa820702fc22b84e9273e214c42d88030eda1fe408183df09bd129688b832d09491d7e036897c84973af41258e6485bb022416e475d80723aea393c03925b1022604481c90e4e1d74050830c8e4f02f4393875d016a45a23aec32b01111c9e1aa80888db3075c66246918392028418946818a42413a328cc7b1d81181e13c8d608a8301b404589ea86ab0724186432b83920c4a14cc5e51b4103d605a910c811303d4044832b05322c042a0835516091506120913510f62bf21aac29916022c4c120432b965a2c1c1468240811303d404482e786661cba12bc4e90eee4d72083d0eb020d022612b80f501122da4173835516e10b9e173800510c2208c341936306562d02173c98516dd022612b808905ce2fbc74080f48113022443d800510c20d543484089817a0a34002849d0a821dac8ca8a55173e0c24044425781ea01b4303825716922ecca5b893884af01b412b8393168d095e3288681020a095c03690ab176d1946068806d05321942303c0f5020a01b45e08b4f0c0e2f1436c8257178d1b6603686d9169d181e05e80d100da0bbc4f788b7264e2f1c043875d0ebe13b484790f901fe139c5d6860714f21c1c5d8468186761132328d4bf16950a66855800484cb28fc9508a4081eb0a64132868101ea0d5458040f58532099434080f505ce297207ac29904ca1a041738b2d0ca20cf463280b501ea2cac17787c68ca30a64132868105ce1942366c2151ba91a06381824106ab0c2416e42fd85c6299a173c309189909960368265169201b45a78b4709c602fc17384ad10c203fc34187672276445c87e8b3485cf01b45a78b47017e138c5a586b3148603fa132c29904ca02f4097916885a7265c03089e884cb01b44d78c4d04ca01b41698a9315161eb454784ad05cd0b4e13280bd05a60bbc1aa887b05f91816361886f0dc90bf606482ef05d6038427680bd00da2b7c497892d000a1bd424e910922de1a0c5c8827d0ece052c10087b70e320bf416c83150d990d560368bc5177212b430242d3817a43ca132c34704ca0cc41694265817a01b45be82d504ca1f0214cc7270d02273439386810ec20a345578bef06aa1b0c19e80e10596098c05e86f50fbe0cc417e91cf10c644ac5f38e4d05324b2a3efc35515e20bac3e3c33d26f11f0e9f0901e8f8338fc8b98fda8ec31c9c340876117d61f045f7476193de1d845f646818d021f0c4bc42dd800a032416e47c38d020a344c647c18f5a0012340c1250d0200123d6c6b30f591ef621587428e4f01b439389c28e87129c35d87428e4f01b44fb87270ec31bbc88e80048e87185c1ca87428e4f01b45e386d9a74a2ee2328c65116591a46348868f17e91b363668cfc8d27407c6a88dd486ab0d545cb465196161ee4580464987d24072313c4e30009188e4a78676863302fc6d942f589361a2c232406d800a01b418c82f5107645ba288c1770a2117ce1eb8902886f00ac21b45eb83b625a22cdc6c30f8100be039802e8a9b1b2c74741ef83de34f21f7c02907dd00c61f480308a770a5ca2c44df89c6244a25cc02b12150e3e022838e893f189c311862b00be14ea236d2e90c46189caa5805f22010c9e64f832688c702048e444278952109a1ebc6d111d50f168e987e686a70d4c33488d286b70de41bd8c5486b306ec595435789d21ef21a4d375162d0d163288839106612e48c74325873a4202036c06d00090c8636186e6863b089c7c542f1844e3d4a12ec41900bd091e09e9402848b172c30540cf8db24e1c3bc408f8bfa2304128946080db1a4c036825d147d01b6122808f04ba01b4532834d04ae04ac067831d0691033e1a68257064a0f5c067824680db299412e8245011e0c841a286c306ae01b42568135078a4aec178406da2ce01b21abc0bf04ba09140478321068a1b0c1a685af1f7e218434186e708fe3c2c131916706b62aba1a2c6c3157645bc24e886121f21a0c40992630e9a2a6c1eb88171f7e2942190c08f0fc6097419282450c7a21848b3884d0d060d6409b813525960c82192cec915090bc647f87f510b220c454c8a4f106a2a7a036c34d0256292c05f886105e2379c34188fd24c6) (ReplayFast.packedGroup 6 0x404c25c901711a606aa099c051203a3c840148fe1105101ae7de901d0c7a058c368806b203219d4337856b0a7e05fc10d858d1baa20843df87890f3604cc229838282673ef40bf856b00da33c409982af0d263e2c94d81c9049901ae7de901d00da16b4113817b13220784678806b084e1f1c10544279f7a0e8ea1f81aa83c316b40bd82270c7a087480f865f202e09343cb8147213620a425c8f21078e404a0b1cfbd203a078480c86750cde05fc0b183a3086a36240ed8991107a082a1d1cfbd02fe407479081d9132220f410341638c7a078480c86751f7a05fc2888cf100a2108480e853f1926325c03685671b1200940ed89a513422d7c12684dd09420e8c3cb85050e8a204421381628acf010c7de821b1baa0dcc97c451199e2407429f8fbd00da3c840ec83e580521dfa0f0cfbd203a01b40f083e519e201ac10d8dd5203a3ef4113865f202e15b46d590130a2200f4a44451193224074790820f07c60e84a1f406ba03a3ef411389910ce20eec10d8dd500d650fc01e820e87cb089c4c8863d00a2087480f824d0f2e051c4148f210b7624ec6c4837383d60e0a113c1c903b607646c4907b1e4107867de817b82f63fe20c0d3f72261050e1b98181028636247a9901d03c20dcc11386d1030201b40a18d891ea6407479081dd060226443c187b51216403c7fc82b505f209dc6264373844e060403681431b1240741b98f2107ca265c129857486e701b40ee87251321089e0c08143044e0dcc6c48f53203a078611c851103c23e2c12f874701a914464c890990116268c4cd85e102ee482c4d3449580a218b21b9cf530302050c6c4901d1e4207744c8820d06021df43c487850fae089c1b98cf11216403c119901f04623754229901707ce5224956849515c90dce4c88f210a963d4c028890b201e3fe411982b5203e14440b182310ace40646ea85b711a615544814227a03a050c6c481810b1e3c844d283e5143200f40368f531ff2195c2b083731d7e46ac7f282531f160acc1138ec1159a37544a682c687cb18f46c48f53203a33c401283e5203214fc20282532132555c5af440580da265a1f2cd890cd6231480b804b202610141f248c580da155c0ac872584a6265a2c7c1dd118a26420c0cf530b1e2994392818119e208e42ba81e11f163b0412f8747844a31ea2c7ca651ea60604678872511ba155c3a3858e94cb1c947a9818119e2286446ec8dd2031286633085570b1f46ac50c418183023fe22bacebf2016158437144379a8635dc0c08cb8874b425c31b90e1253615d20bbc4c32589050e0a1817703ca096a0bcc06d177505de0a18f531f16096c0fa890b0b1d050e0a18f530ad2407c80e807d03ca025c9b9809107b63c8402280390a96404c6788177074e40643359017086e0ec20a1c17903ea010c97c81431ea505e650c86610cc640747a98f8b1e42406480b81d302f200041d2822720264fec6ea4a6180b21e7a3a5c5790e9606fa4eec5570f9d18964ee8c7e8ba3174431945758aea10620bac17519b23d220bac17502ee18947874175999e05d46754a51879e3352525ca4b14a236ec1128dc094a308c41158f34949737447a882271efd291e856944b0a3a0562521c16902ce147400381589143374c67f81dd1b6d20e6aa28736905f551439d4441a87e1104aaf482ba0f605540ac86a10dc51f660e481c08e8f155c3a347cd8f421f322ddc56d0aae16ea0d8c1b10aee5152393c727036d1cae01e872a8b8f171c23d942a8f0f11ec23e857d26391e066488c8b08be308a1d2c3a507c51d562a587811051153e11388391ba9050e18e8dd480a73e2c115900e800300040268cf11e0e23747a9404d83323fe2000c0011e4207d42b48f8b009a33c47838f53044e153a026c0011e4207d402183db009a3d4c2b48f8b044e4be46ea404d80ba15dc0cd816b213201348099557144a00ac3ec875500c500062b48f8b0b8a0f6c0e983f919e23c1c7a981791e0e3d4c2b585691f16074c2e2853f044e375402993eb082a405c32585e7105620b43c48147104a22840a1858d0002058c16b8ff887f314fc1ed83ef0f0a1e1c3eb882f144a179c809864b07f2405a49dc3a10ea218b241ccec1129a163e112900e8ad3174c40743fd8ad233c41ed83fb07fa405c80995570c8a150c2c78a24903f207c41c43a799e20e9c80948dd83063fe240bd0d1102d229e11a83b08a9f229c6ea44358a9e3ef421a8f5304223e2c43ec1eb21c9153e7de901f10fa00f402a819d00cd01ae029806a812b0eec04a4173822a52c201bcf21006e40747de81d90a96153c7a9817311421e1c4178f57203e0e0c41ec4530355153e02a81a50a9d1f1e10d93e11ba90ec6a1c8dd4874f555c512950b074d0e0e1088f8a826304c47c541fd83fa025a024c0491c8d06ae10d8dd4812b197c0d54079812a01e201ac09703ea07947c581c9047214046788035202e0ec41c18dd504563b0463d812e8707025c0e481f51e4220a43c387bf0a9607947c593fb1276404c80f8383045211547a983a121a20e9c80c455f8d9a375c1dac7c71f7904c61088f52812b157c80c817926723d4a03cc03928f63e2c0e9854b0abe406403c83a1076a404c46e8131203e1e1c3df83a680f300e4a3d8f8b08aa01e4a1f806b1baa01541784079807251ec7c581a104a23d4c04a822700f1))) (q (q (ReplayFast.packedGroup 6 0x40740178fbd03b200040138cdd203e00d401c8991041e0884111900f1baa07ac1b740399e4201447de40359e4240747de81d919ba01b44d7820f203a3ef40ec854b00da407c321803515ba19bc338838f1a96404a01acfbd0312062c03c402f9e4200040138035008a15dc017824f04aa1f34870402fa03a000402285691b12009c0d08cf1034640640b8803927c200bc6ea4045804e068c80c81710002407480f863f008a051c1278098808b009c0d19019203a407c31f85c102e2000403680391776050c6c481dd19962e341ed83a112bd00e60b8806d04a200e402a89ae806b009c0008cdd00023c8480e901f006a016402290190c7e038c4d1414383ca00e2071c2531322026601c8054808b009c000901d193232548688acb209a37546788045035a147c407802f1b1101161298045132201560ee8d88806b01642024001a03a326464a8027006a18f400080551f7a193480c819f031d015600080350c7a3e2c80e8c99192a009c11c819b00aa407c2bb8f071bae33c40c7816b1baa40640718099009a264406a822b18f5038e0cd825e80ab066c31e8c99192a18fc0c79018800300d431e8f8b00da40740138f2103a600047de82070c9e193432189af202e406480f83670286375485c833f145901460c38ff880033c8401a863d203a009c00081710346068480c8cf10c7e192c80f901717c2093c0bf8d89005e375420a8934800308e47c5901d1e42074c013805500a2264406a820d18f6243480f857701c605ac80c8001087d01667908059004d015601a863d04bd014602887df203d01467c5901d006a009c31f8817203100d67c5806d203a009c01a805102e201540cd819d1f7a21a4678836f06ce050c6ea811503d6362403a8025042e093480f87950eae02341f391d9202d01560288035203a3e2c0138f2103a6051c7de820703022ca426e8217203e06940db805506ce49d4482833f14be495c59741a580da3e2c0b8901d03a6152c0d28fbc8303009c80e8f8b006a014479081d3028e3ef42a5822706de0d9c0c086cc844f05c403681a5834a0f946784147849e09544dc405180a23e2c013855f1f7901460a380351f1640740138051044e268a04cc1c903aa36240008098844f326464a8ff9031e40640cc872b19e1063e2ab8173835a4132028c5c504a642648a3817300a2404c80c8cf11b1254e42a481d507d242c20a3d01d1f16009c79081d3028e3ef410389910312062c67891272031051e7c58f21006a051c80f87df006a3e2c80e8f2103a6051c80f80271e0e063c67885c513222bbc3aa82270419063e33082531739051e80e81d3004e016411c8991027703541168c7a80b33fe40c6818f00f100d67c5806d004e016401a819b033e21a44d78143041637541da893d0cea27ca01ac059203a3e2c2e2806d004e3c840e989af041a081c0d181a104a240646788bbb07f200d202ccf8b004e01647de813b1bae1b3209dc05912263ef203cd0191e8a33c202cc079004e051c2bb8f0702d605a402d80591ff233c40368c99192a08d456e813b046508d6678806d0cc240640cc8996828f051c7c54233833240620a3d01f1d8208b41178833201d01e680e8f8b0b8a01b40138f2103a626bc106820700f215dc783816b19e21f7c119407980da3e2c80e8f2103a626bc103820d0a96171401381470bce0f6c7fc807904bd08ce3aa83db087d089e1ed803480f301b480e8027087e3ccc80c866d031e01e401a8ada828f407c80e81d3105a051c1178dd521a2097c80c866d08820fbc678421d8e9620e210dcf6b1ede2ce445641eb80ae0454a5141e1822a53520d6c5711e66016c53041ab80da27aa0b9c19b1d7e14747a3413b8aae1e7a028c0511fba004421240e391c6068c8688571027619847b78f3301c6001c00b805b087e05cc365930f067e1ce42c58553007e0e6c4a082ac82e7253c31b90690f9d01160d18f330063001c75240279ea6009c7de8031008904c60e481c2808b009c0988fbc804f2f847a9901d004e08e40b9901902f63e2c022863f203e4f846ea82310ca101160b8824f0072362412a8239008a3c840d58963203e08cc32841ab9baa08d4a00901e808b07744dc40398a7e439404b907f203e0f6c0228039074d05ee0bd8f5282ff000404b417b84720894328417397c2009c12782551ea640740b881a9035a3c84678854f1f1605cc6c4802f076105ce87288a7203d058e1ed88ea82872cc47de402f86021e143a9875b03ba00a4017806b202d04ce15989c0812b01f40f5937280e7134c041863880d701cc69a808d07420f6c22a405183ea4dca01bc06d13e5009e0a18f5300d6009c80c8fbd02fe407432689a28063086c10e87c31ba9009e0a18f5300d63ef480e806d044e05ec4c8802719e200c401b8add00a2082c23181aa80a301b456e836706de26440f58173166500de3278643202e025480f4031804e33c480e8fbd044e05ec4c88f21041e00c480b83bb071e160480983db006d00c611383a307420ee41f19012804f01ac7de817b203a04cc0139017043a407c4ee83a10766404c0288d89092a23b40184051844e05ec1b98990804f01440bd822700da193c577821d049a407c3cb89dd0ea224ec1d08063004e46e48994133a03a3ef4113817b13223c84103813310520e843c287d7043a407c2b687cf0aaa) (ReplayFast.packedGroup 6 0x1c48b7412d8952044402692cd000a138c05f812d0e060c24934823704820c54050882305de1a3c3d3897a825b04440268005259a418c8ea845709522884503898d09e60e54430808d01a245bc36984748157475453a8b3f0119013608884eb20c601340968703061202d412090a50a2a4824050842108fe001451f8a0501561ee44f1833d0242027450f8a3f146e138c05e83950c2e0f14209412d809a04b450f41eb81a2065a096c04d022213ac280800509c628fc51e812d024a429428a8513146e108423f846f05ba214c1829513137504b60558004809b0444280804d01cf0c1c044404d809a2614510404da0c60444096839509e612a4275800508ae02fc0f590a50a2a108413286b3009a28e42c2846b10161f7407387fe83d7001409281eb23aa29020f5c0bf09c60bd40dbc393131904b64c28a06822313ac83184f9036e07ac0f685c708760f3ca158515025a11dc23d847d2102045408891c116a2188a0f6c06d13ea01b40fb8127000a06dc0f584eb20c600dc0f68b2721ee0c5441193b5150d07b6036817f03da27b20fbc06d03d606dc831817f13ea00dc4f681ed000a01b491b89d70d6a034c4f6839509e6129c31041ed88560e542798585094e01b44fc86b308d6202c3ee86dd2a3a1ffc25a93b083d706dc056c44909d6001460b85fb09be23fc1be80ac83cb07644fa41e180da00140ecd1d513ed06de03689f7034326144fa419d96ea0b7c56c4197893a45bc05f9110831f01b448d417f80da27a20bdd3711319058e17189e0827753145bc40ed8a4a14dc35282a881c7466c8fc405780ae22ca055ca3f0726262a052c88b0d52032471e408d81a24e1203ac0bf0db64832035c9f913d603b44eb406385220b2a02bc68b0009014e2ef84e4809f149c2948700809b126c345804989c2119201ac061140900a624d8258804b2f84000ccf10002029401280290cba19a412a866704a6407c80b9019075601244c88035199a015c7c58f2103a205ec6c44035a03e375420680348093009400080290cce40640268cf0806b2664833899c8053009411c80a5000200a4a1b8f8b006a375c8688057203e064409d825a806b000401294371f1637544968029014a00042e48cdd02c6014a014c025000200a46668f8b013a02940cd8f21034640641278171006a407c0bf8d8903a226e44db86450c3208b44df900f08ce0d044bb4035805202940128ff9034640641278cf10002172458692ef0316405c93483ab0e82182c37186570ab60f0450240299baa029401280010052207c80f40299baa009405281a32032066c7908545049e05c467880010b9215dc0c586350f9a3e2c01480ab14a208ac28d816e805300a400081a11b12074456287850eb61d4c035402599e23ef401281931ff1009601280a5006a37541b78dd7203e3ef402481e1121d012641d8fbc806b009401a8fbd19e224bc027863d00da000432d8659202e40641d580630ea61e641268215039250047c54025804a407c0fb80e2804b038c0b880350c7a3ef40528cf100da000432d8659202e406499783ab1ff206dc1b7818f03d63e2c6c48219004a01d412687970f2a209484d87570a323ae40468657202603a41ed804881c700d47de8cf11baa24bc6ea8fbd01c640640b8863d00da000432d90170756065c7c581f11b1234d43a9879919ca09320cbcdd5042a3ef2071c0010cb207b201ac0a503b233c401a90191f7a00040ce901f0c8e065c03682171f16432c0c781c901c63c820cec19d06cd07667de8dd5125e3ef46ea80a5000217242bb821f042a18cc0ec900e806b02940f2901f006a07de7de8001210a20ea01ad01f006a37520f6c035203d07967de800106ce2d5c19f88b70d263e2a0eccf8b067e22da0d2c1f704b506861fd81fc80c7000431680631b1200a415b8f2082ff00040bdc3fd012d0296052817f000233340bd8f8a82ff02947a98fbd000208448428f8a8157405c67880010b22025c2ad8d8920260f043c640a59ea62bb46ea8001286e0c7202bc19b215a15ec293855d03ee05640048dd700ae02ac30586110cd249f405240ab833607dc52190ad0af215740ac80ab00124264868805702fe096c3348a47014a0f04070862909621324249419d8b9215dc319833f25dd063e0f690ca8317172486b41818a3a06020c4ca3d13c6262c379852c830f0edc51741818a4e18420bfd14726d2209a0b1c577216e3dba0a3cd1d01f1050e7c08e1108be3e22071c54507c90266036892480f30de41bd825c80b300449a7405186e201a2022cd131b02117c6c340398bda4562017c6a71a49009e30185f08003009c80e806d000200bc84f8fbd007205c40cf819d203233c4326804510fa36240ed824d0f2e1e543a8875727c23754a0080251f7a40740ed8d351e260e840b14045805e009c000909f1f7a407c022836f06ce088c0f08dd4808b00bc0138039033e406480e8001213e19bc7de864d006d00e6013800119ba009c0178001203e00e46ea90ad0a4e11c201cd09f006b088c7de402f800200bc01a85d306d500d601c8035005e3ef4013901f008a45541108223201e37540f594aa808b00bc0008fbd203e088c1d840399e4240740178fbd03b2000403689af041e01f431c802f00da3c8480e8fbd03b226bc1078027203e0884111900f1baa07ac76040359e42)) (q (ReplayFast.packedGroup 6 0x30c18941ed90c2208c19a93be8187014c01c80e70392005405a86af01422584318865b012e00140649401018606de4e48d0a81b7036c02980e7036e028411b81df862a189caa140db80a600e401f80e7290e4b340e48015153a29ac53d82d7036e02d435789610c62196c04b80db12d906de01c832a83631aa406487d481cf0d5401cc1b70362001422b83070072139c029911f017e077c4308319280e1a0c3b392d101ce2f4ca388bcc83bf06c40028053259a00e488f81df095a55fc0d592330afe16b445882191171077e0db81b1000a014c966803901ce0b9454b41b783620014183803900a61b4407384e7223e02fc0db831923aa041c04f8bce836f4b3404590711319039e18380e725ad06c601c81c900da0c448bd800505ca27a207ec0d305c603f201cc053002a06c49668005007206dc88f88610d0645bc3b392d1211e1c1c5ea41b780a6447c02f8015153a22d45ed4039800a475401c41b180721c0c0e483108357014c88f805f17b500e601c8015060e014c9668a9f14c6001201cc06d002a2eac002910b002a01b4029911f00be063c37b84ed03921c648d485f506a617b401c9175170a530ca00828f0caa06ec0d88f6704762b620ced4f516e9024e1af92790cbe1ba200dc4ed0bfa1c64973928b08da198c00d800d027204f4049820882ff1c0c1848240823b014c841957f24f2130c32f92e682070e24a8440f5a80220ba073d1c50986014c22584ab223e017c1b1835f01da1ce40d7848d0b461e72057d57f25d21a7c8ba871880d712b4378805380a6001418c810280a7140404480af00d60c148b580e7000a115c00a862724f2108402980f523fe040c5208a090bca0ebc37983ed144502be2808089015e01ac029834d002a0c140af800523fe214408140af80a603d40578a41051a2752057c10300d60d7c02980f5015e039c1a684ad002a0c1404b815f23fe0474307898f0ef21d9c847817f0bc63634302918682ff18148de89e0823b04dc504410380a6005450b40538a02022408e805301ea039c0358015060a0674002845702064ebc93c842109ce45ac045817f0c1e025c14c8a0682ff1adc50389fd0dde17941f6410380d6039c002801500a60674182811d015e0d34256835f012e057c045817f0ef21d9c847903b020618144ec417f90a225fa07ac06b01ea039a081c37f0666362a029c4f5023a001402986ef020605fa029c05301ce44340d5405380d602d408e834d0a0205fc0d5805305ba1ddc42d83050eda501c0af41ab815e06dc002417f815e089c10b411d800a02bc00a8393130102be073806b015e04740929083098a452c5a684210a0205fc044830513ce28ec0ef89be82ff1404044806b024a4b5c08e80af000a0c1450482e5137d0476057801500d604940739083098a452c5c484ad16122f64002919316b20c1404b8b1b23fe34aa057c501011206ac03580e7002a0c140929083098a452c0028457169a10842568b09017e1274110817f015e04742eb87fb0fea1dbc42c940700a626e208ec9b113b2077c50140af89ea049484184c52296001422b84d5169a12b48b0811d062a02bc2eb87f10ff644ec3b7940725ca26b2057c9b1015e27f20bfc9fb13b626cc35d80d303da13d4092916102fe282a110ca1529b6088412040af879606ec05741ab8a020224035812525ae0e8407384ad1612005418280970c1e45ac0d594d703db2a9450841ab874201ac092830522d6039c2568b0925ae005484184c522962d3421089e51472077c50a419da5fa42fc371417f872a4bfc52c406b80da27e40358501033a02240368015061626bc0d5800505ca05fa0cec06b03da13b45f1806d002a0c2c4d786270356001427a806d08ae27b41e586f524ee1de2075c06d1b662dca035c0eb0446005403689f700d600da075c22301ce089c002910b002a4b2c03682d3017e06740bf80eb132e0b7c4eb419d817e1d84036819d05e5089e09b80e6844721ec07342198d061182073c2230a02039c10c8a3d043228fc37780151426088c28082dd060a478c4dd42238432087e03689f4843301b428082dd04320c1c4fc850105ba08641858703043d088605f885709bd087e3b282408433140416e801504320c1410f8a41137e00cc50b421f800a1ea4359850105ba08641828aa70481086603689f9000a01b43d489f6842337dc29e8ed4825b01b45e1404d80da2a4200ac4eb009a12b4289812d06be04d4831942b00be0d8c00a850105ba418c09a84eb095a144c09280b50422143c210942b060a086410f8605230e1cba10fc98f130626344bb86170dde0e5427485e10f7a0d148af897a843328ec10bc2e71311084650482e712fd04b602681f7025907f65b98b431742034c16a911483ef1f94002412d825a07b62808088825b04b4026912d09d612b428784212856418c03681f702fe27b44fc93bb13ae129c30b83950dea0cb40f641f7826a00da0f6c0d30d761cb443288670ffe1fac207412d89d60134256850f084250ac09a906300da01c40bf89ed13f200dc3778743022318144eb407180da27da026c4eb20c61404088804d087650ac28a847b08fa04948408071025a0222038c35f079e1ce4a25803f060a01c2096d42b08f64204275843b0a2a04941e79063060a512c038d2f925e10136088804d259a04b450f898b000a) (ReplayFast.packedGroup 6 0x4ef41a080ec81b7036c093c683023b0014270915310b61fe404e40db800a0c1491992cb05521b8c87a859d0b52036c3798015023a29fc3758b0a823b1bcc2708015021e0474429951300e104763798c72821f00549a48a5c81fb255407dc01513e103b6aa293aa81d71bb482b40e7800a135c24b88bd1379036e00286bf277a46241a084d1230a0d8c0918021001e0ddca1c90b9018e084c44340878de61374899881110261edc87c912123f22c8c9078709016e021c3418806818701b4368803301860054a748bbe809b4d5c02640c389ba12844a4850681774cec90740afa8021eec248883881270724019831080e31bac5554033860a024c01989bd09ce01c405784f12266204440990f9224221dc43a89bb16321bcc591870907d20f844018c41194a0d7c64281af0daa155465440af802a26da038c015136e44cc4099121273e26e2019c093006601c451e80151462128c3bc86f3114a1d9c50f87b70c56542463089e280e300cc51e80330126005451b80bb146100ce0498015095201c40198a330ef222943b58a21232a18aca8482e113c901c600a84a9012601c45198a3927fa41b43bc4071860a024c1ed860f0116025c00a85e51a520d8c09480711af2014c0b14093860a024c05789bc8127024c18280e7018603ac07d80db062a0cfc1a0818881b7226c44c84a309ba036c0d78a1f01da17dc2238c4b070e168c2dc40fb860a261407d835d067e0d044f2898d03760b8c3b88e831d2a076c40c94012872087440240fb930a227444f81af01f600142d1908b10c1030e1b1835f01b6017c06180eb09ba128c07d8a1f01db03b450240fb8946137406d87a31442281c076c42912921412075c0151466261451840e7802a23bc5098a15141e534c379881110261edc87c912116461c240ea81db05fe0c5407a81fb06c63d9a06dc62b063e4caa061cc4b01da06ba049c305012626f418280af802a26dc3d189ba8127024c51b89851471024e04980ab802a02964aa8a32813b23fc0024093802a2614518938b226501c62f0835f06c60c147e68da1039a03d47cc4053860a54241a892c6802b014c0fb801480d70cfc513932280734d245c1401580a600e400a84f900d613b437b8309016a25840bf85130c6211dca08905080d7014c01c92cd000a01ac01f948700e202ac0f6407181921aa42f980a5157229cc8c98a8080d700e40028053259a0054182806b00e202fc04980af01f6022c4bb40938c4e0c6405f810722de02743b590650fea137ca6d91d5140901c603580390036001402992cd00e2024c05783eb130502be035801500720c1404b801b0c1e001402992cd012602bc8b5808b28ad02be0298039259a0014035830500da057c045898d20e2262a049cab323aa2ad2038c06b0036005401c83050c1e01c400a801b089e025c002916f0ed61fd44a584de80e301ac00a8039060a006c30784ab0742005401c8305012e001400d8053104602fc0f5916f062a01743b3876b0fea137c1be80710e721cec241848d0d920efc1e180930a160db48b5810b2802044a049c039060a01b427c906128220d8c0af87d301160a6c0db407189ee001422b86270dda200c1ee83df1b4101ae00a800522de1dac3fa8a13221e285201cc07100d6014c01c910d007e049c86f862700da024c4eb8005093a4e0c52a407180d6014c038812721ee001418a88230ebd024e03689c280e300e40028053007e437c03689c313ae3d2c4fa406b861e00e603580390616014c37b84ed002a02ba01cc039043d01ae01c805300d600140828127043e208c18a8a2880d70014049806d00d60c644f4406b80e200e4036805313ea25f4abf806b0b66275c4cb80d305be01d2049c03900da014c00a81f7175100e60028039020a014c00a80c309da1e4404980bf011a208c171831523be03aa049c06d011a208c171819c807300143af806d00a600540618703061648dc120854101fa275a00dc0db00360014073809300a600fca43803902fe4b340f6898a8127006c06d8053095a1afc25b809318bd039e02980db003600e40bf803f290e4b3400280e70157491c05540e78da21aa406483d7014b1b4405f81b105fa38f200dc0050036039c06d8053014a12b492284ed061d02960368b4b151e24e4430808d062a222c8ef8b788037043c0368039135e014c06d801500360294002401b80da00e44d7805301b600fc00a801b061d039e002810f00da00e44d780db00a6047403680e7248e0c648bd8b42823b005402980db00da00e44d7810f0da202943908a68814b032405f803f00da437c09d80a509da45ec2fe87190d064bf471c837f03f9043e06d8053223e017c0368015031e043c5d481bd061d043e00280db002a01b45a282ef00a600fc0468a8921be3d2c5ba40db807201b406d8305021e057c08e410f8072036c18289bb000a00e406d830523aa090206dc03900a6447c0368015135e0c2c06d957f035615fc2d6818f1262245c48e891f072a0dfc21184990de6043c3ed83ac81b701b400a80db1752014c88f8baf079613cc01c89af061604b43b080050de6115c60984ba81cf447c02f806d1046023418c91d5062a0bdc4988ba5035e2b8422585a481b700140368039135e0c2c061c06d03b100e602981c90072039c06184ad096e0d7c9048312818700e40e480db0116)))) (q (q (q (ReplayFast.packedGroup 6 0x398a0d2c69f26d250ec0c7915103520692038cff900e231ea11dc33f0f5508d601e803b031d08ce34f82a8845741e44bc4227850e3772111c52b0a6218cc20b42218b0e1a34164421f8a521fcc0e2421da59616bc12a94550ac20574454800702de502210dc9d52256273a0a9c0630a3e054c10cc5f92789085e32b8ff884270d041b34209903a086a0fec34111ae34e4358414780f6051a0f6c043105503fe0ed80fe838b018c6bf41bd80c650f20dcc063220d06de03186908113018c04441b180c60d920d5c06312e1068e0318366833b018c438419780c609ca0c9c0151181063e03182ac831b018c152418980c60a8a0c2c063062505fe031830c82f3018c187417380c625420b8c06314b5058e03184d882a300548b1413b80c61e3a096c1c915ad048e11c895281df018c077410f80c61da2047c06321b9006e00d808e821b06145af40ff92e617aa019c033266103ee03194bc81d700cc84340e78066251a06bc3e90bd1033e0318151055a010410240ab8dde018c0558316815f0cc463d40aba1da546c17f82630d06176c0dc82a6810f018c4824071856a3d4a031c01512aa00cc183806d061626bc04c806300e217645d387790ece1dac847919521a62a3491b8b771766218417292d30d062e8c3708bbc80e3018c00a895500660c1c036830b135e2f0437a83310dd6033c5468ba70bf604bc0dd808701ee1eb41a3406380660c1c00a812f002a2554019830700da0c2c4d781bb00e22ecc8b78767211e434c0318a8c80e30054019830712aa05e4036830b135e2a945e04063815e3a42019c0ab00e200cc00a8063146901c6038806d00c603ea038c07100c60c1400a89b7002a1d94518407580da2dda038c06d00c601d431e801500e2035c5d9801500da248c49384e909ea115c430868722de1d9c3b5876f22764c0c3fa885d09be546c2e183dd057a1ae48f7407180c601c40828015006600144b7882281af005418289b680e3018c03a801503920c444c38071002a21bc96586e301ae16b41b1835f00de277c19691171ffa3f146798863032643e48b78aea81af072487a80d680e30054070833d00e24e24086836305260a3c965806f163e2682071c1691105036e0df811281af1eeca0c40c3a846228c191881481730724049881911461beca11409396b62404684408da30e263a043c2611d0d01d603a801512aa00cc0438bbf06ea2f9a043c01512aa01d418289bd17ce00cc5528bee80eb01d4019801512aa28d203ac955002a01d4517407181c20cf403840758eee038a038c6c3059e043414981211dc60db2031c4db2266204c87c877701fd013617b9210806701b401940398d423a12019c04d00ea00cc03180710e0a00e42cb833f0526040a01cc0750066018c038804d011a00cc35f913f000a00540438af100722aba046c0330d7e44fc0028087018600e406b40878e0a00140439267062a218405f86831aca1b8c131917f2205021e88582a880e30c1463586bf277a0d0426895630c56017c93381391396233448c812306c6057c23f87d30cb24baa031c07500660014182804d09fa018c19f80872a12521c046874f09961e840818291052607140b9855501d603dc00a812880c7255403a804d0126001400a8071172e2bc40318aae80e30c1400280db002a1bcc0388005002a02e418280db0bc2092488583050066001406d92330dc612bc087874f13ba096c073410f8afe00cc182956325ce31a409686ff22f1039e00a8fad1df60b7c0c681eb14fd036e00a810f1615024e4aa807500661afc182804d002a4ef41a086ff01ea039c1b1815f01b6024c149829d252238a4267868905620bec4f0813b172d024e1b183412ac61afc9de84d1099a130c91986e321ea12bc3a787cf13ba048c3e98555082a024a075c15f0421039e1a0825b06d9036e1a09563060a1afc9de95450dfe134431a856d11221b8c374829d08fe462409183630ce61f4a01cc0d1007201840cb40d7a6922b52061c01515061c4414f40938802025a03ac01512aa01d4546832f002a208c5d9407580ea0134046c8d72272375c3584075802a25540268bbf002a2ddc56d82df01a601d45d9406385be0232029c2df2695013600a80db0d9601341828033067e558c51387390dda1bf437f80870e9e4adc031800f11ce014c37588be810f0cfc36586e30dd20a4c1cd406381b61b2c026833f00661ce437f86fd144e558c182874f256e003c02986ed000a0054031868301ce03ac37588c680c707140d1861c80a70c14522863b0d624be4029815e809b036c36580c3002a021c049804d17662efc27080d7002a2a345d982af02e209dc09580bf1046218404681eb01fe0c5434182f90ed60c8486687b30fea11fc5d187d109be175c0318a251bdd013602680d781b6024c04392c705261b8a049c0c3002a2ef406d82b90125021e0438163002a2a345df831102920cbc06b90d282c7005404380c3177a24942d4859d1252461486f80da810f021c026c4a3009a25243a6409381862f0c9888a8e810f036c365834301c2235c9638a4500c6289c0cf829304d6437c37f808725964adc1bb8921112e221a043c0c301262f0c04389ae827717848b8412d860a0d7c07687e900060a6ca3e40ed86be0d7406f40db802a255407e830500661afc00280db137a2e5c1948823155e) (ReplayFast.packedGroup 6 0x23f408740af80ae00e412780a5015e0aac19f80bb00c6052c0a4803b051e039ca4180d4817700e4057805700c60aac0528149049e040c01d40af80ae03c4052c0510149015e02889d300ae00e412782bd024a01444c68039049e015c00a81df06cd015e15886850562014401c80af00ae25541178b66815f014405780bb068219fc4aa8b9717d60a7c0f140bb92aa086455740af80a225545b34071802a04941b2405180a201c400a8039049e02ec0a480af181a517c7df803b2906054c14780e701ab29c40e3915a815f00e4127807100a202ec08e8149002a0d9c19f803b0356094408184ad01aa457434c80af031229c4058813b0b9e0b448ad413b8072052400a84f9049e3c5c1038a0d206a175404286de815f00e41278071002a014405d814906ce00ec08186990356047419f8251095a03548ae8ee909f20afc134900d00b203e4a5780af1e2e081c9e385d5010a13ac2698c1b18b231c2057c5cf015d040e01c824f0292520c5eb80fb28f223f48318102823b04940d840cf8292093c0c7805b14e2255ca7680cf291a3c5a081d2a3292d00ee0c7818d12ae0b0c16082bf0076450205dc05100e214041524051807202ec0a48071002a093ca168367024a040c02888fd0696043e12786bf14a60dc49514051849e50b4092801506ce05240de834b0027002c009824f0d7e0144529410380e202ec078c0390292087c1279455021e23f452992a3007616c483180390292093c09d947328f2071205dc0710a0202ec16e40e384de4c3433e86e48177001405d87e500e102ee0388015106e27444e087c5017503562ce951e81a72d847fc40898d7a1ba2043ccaf194e117c615407180e2034c01c824f0112015c04382b08113255403880d3007204a411d896f0562052404440d3807201c44aa80d501a6015c0a488890111034e01c80d5049e034a02bc34100ad035606a895500e200e4071805705b9038e4aa834105b903564aa82b7044102de19b826080e301c401c814905560c54044c0d5016e022206acd65047a098c341818c81a704a4a164089831202240c740af840a0b449e340898d06098c1ab407185621a144aa87c9056a27bc06982d504d5016e0c780b30319015e15584b6807300e44d3805700e221ec0448071024a015c02d8c0d007202aa038c05700b600e41718955067a31241468ac280b7015c02d887b00e102ae4d489a526e225d202dc0390112015c038805b024a26a44d289a326ee25d202dc125067e521c261805b0206542423f82c50a1e476400a900f11ea3d4a02bc039134e015c0448071024a00e4164899480af0224038803903ee265409289a500ae25d2038c03905a5014e08480048073022401c801500c60d7c4aa82b1096e28c44e689ef146500e601c808900e2049402987ef10f6262a029c071015e00e443d80d100a629048fd8a3c80a702ac129805301a902ae27482ad06ce0c5458b877321f2473c89080ab01ab1fbc51f40af807202240388125181a0cfca43950900b6289c08184c308fe0b1428791d9015e03549b192710d06047444f40d596220bdc4c540af9ffa3d3c1188dce80a71bbc1044039811201c409284f901aa094c01c8053095a038a029c039024a02ba01cc0d506c2049427c8dad00a612b435f92d101ca00e4374405381aa0d84092805301e2084c4bd40d5824a07f425680d506ce48cc73883150d06014c4f2834912f507f60788ff881c70abc16f8c87293e4d2a06ac4ad06ce0c5406a8135026e1b0403780e3071a00140fe89db294e27620fec0d305be3e5452b883513010356157828705be090c7d840af815e0352078c2f705be278a06aca3d148212a414940af855e096407882b880e30b8c03881fd067a517c4aa80af011101c64aa80711466255412e8a34815f09944aa80ae80e30b8c4aa808905da0d0406a84b721de36b413281ab00e22444745806f00490bb63f782e592aa28c212ec25d13bd02be0578a3485c704a4044405ba90e1bfc26684cb2a121b2c27e854d1bae3b942bb849300b618d4286841884270cbc7fe4039896e06ac01c40d584a6084a044c08901aa0af4169c955134108865198987089a2732104c0d106761d8c82a86b3146d02264aa808904120cfc1698c0d047625545188a3305ee08840318ea885a700541b442c9934e160c4d442af93ca279c37789e10ec625ea104c2af05a60354164895515a22bc457987b9091e018c1048ea91cea0acc25242c985a60354164834106d90b4e16982e192aa277a169c2df1d6902260448ec08443088417689cc859325542df42bd802a0dba078c6b501e10ae612e8a3e84330ae45f5414b8a3e052c10c42b98f5e2e5a117cb9701b22aba0b0c161048608ba15bc329065e29fa15ac9ef17290ac64aa82dc855f005476042ad8a020b72153ce5d000908864e68a2f044228c2152c68505b908be1178f4085470cdc436422f903a3dbc7b58f671f9e08bc6e4429f86522e5a14eca371316287c2088a1285370e641ce844e85332be4526833915a50a4e143884313c90a4667b8cf508be32fa12cc98f12f6263412c898a851f418c22485ff09d60f42143c9e11472097451d426b96ca2f749398bea84cb090c5174261867625ea12ec84f066e1ec49724259909e0cdc8cc88652501094605188e8849b26ac5638b6b0b122d4a124ce6104f6)) (q (ReplayFast.packedGroup 6 0x558438240798386017c1bd837900f101a600980c300d5019e27784448037006c01dc06d1101006e01d806704a223a4009800f0042148c063806902ba0564031801b034a4da408a81a906cd006e2918013001e01a401080c70076019c1288531003a070c048805f0c16037475f801b11a2049446f9484803701a429180130a6200740e1800f01220574031803b00ce0944474806b00360cc43c98115199101a60338531002600740e1852300d2182c0514069801e00ec033822304a214c4009801d0386017c2918017085e028c306843900d2000406ac0630561028e009800f003a024403580d501b9019e009800f003a024402f837b0a620de40e1806700f31b3c05180e3083d019e2988013003a070c007809100d6148c03c806701ba09540ac80d581aa03861b1811280cf019c334865d082d019e009803b001e14ac29181a302ba019c2d7821d1dd24b62033c00f0a56005c033816b01ca199407040e5802e14ac0b5800f00ce105c5ab80e18a1221ca03cc531002600740e1800f012201ac2958523002e0cf40b780e101c601e49a3811500d250240ac80e50cba223a072c01301ba0d7406a40e38cb6198c06e40e18026003c00e809100d6017c27d837b08b2148c00b841706b6330421e811900d250240ac80e101c60d745a887d281c700749d4866901a903862988523030a184406a403b8a6a14e4291803b093e1c141a095628077017c35f84fb08b2008400e803b2ac21bdc93480f90d9e26d4aaa80e48077007400981bf0d7e003c04885310a46182c06e803b0e724ef41b080e08077007400981bf001e024429885230c1603740c280d51d7e1afc12d81a90dd212b41b8837702ee4b7401d901681c3004c0358017004200740079145000614c429187050c163b4206ec01300d6003c29180d30fa6018c0ae40d98026061206ac531003a070c06740d3926e082c03540d187f64322067c20d11aa01ae06a895500da26bc06880cf11ce034c031800101b20cfca84806b06ce3c1c20540d981a6018c03689af01a2033c00080052216018c37182352016016c4ab81bc81a7033c068806d135e1afc01f8b010d0a4ef458580d914b9033e00a80ce81a3034c068806d137a057c3548b251da9034e4aa80d100da26bc381824116562c0406a926901a62c2a06ac95501a20b72069cf4b0009034603180cf80da057c76040bb81c20cf409040b7aac20b72057c06d11e502ae0b2949880e306dc05580af0006037c7358ec304aa01c2057c0ab002630cc08b82550f9502ae009835d023e03b2054c013128502961138de6813b08e4046c3612ad101c60a08a2a80a7045c02980de80af155c054405380fa4aa2026ce6f1da20774695403b886628042188a2e804f13b43579061089d006e4aa89668027004c00d80570612009c092803b225a4d8c0028683093a08ac02682530211013602b8027024a004c00d803b225a00149b18683093a08ac34b84ad0d861ba42cd84f9061201341b08108809b0d9c06e824f035a267c590403b80ae009c092801300360c2401d8071069609441b3824f00c212b4029804c80c302dc046404d809a0c9a029c1ab04cd01367fe80e30192034c0998fea807712b427686bf02a211148da930d262e03240698878804f004c00d8057004e49a40948b630561009e009801b015e558401d802708e60ac201dc057015e0b840099561049e0d844aa82a326f62682013c013015e558400d830905c2255451782dd0d3e033c0b089a08037006c0098027009a015c0929269147e262c19d80d1162e1dec43586f504121dd439482530bfa287c30a83808037004c013804d00ae0494934801b04a6093c1b084ed015612a417b8ffd065e018200dc01306120134029803b0bfa064c00d814b0e361be40a486aa807712a402b804d0026009c934812500a60c241b3831509da02744c7929910c6164c03082ef007625e2030c98f131218648fa900700c220c204ec013004e49a4029830906ce0c5458b87730ef6164c43582a705de086c01dc149013a00ea030cbe30c6d014e009830900ae009c934804d024a02ac17b8fb100a617f48bd871b00de00143418cef021201844bf405380a6090c9b8898880a7090c51d404d815e0134013833d144e004c36b80e124d20c244aa8bed12ba2f9430c83312256218c2c9809d0e36409c822818b059d013601380af12aa004c9348a350d660cf436b8a2f06120b74895886310ca164c405809d009a033c4d04027804e014c0528057024a25ea052c05305c10276341809c80a7009c02b8053024a262c00983091a91014e172805312aa28d419b936f095246540778a551399014e0138013061255846a4898a804f009c082801300a60d2c36b89e1014a278a029c057002608dc1b082bb02a21a0c009830900a502964f393092481009e082801306120294013834b271e1b5c1b38ffd049e0b7c57a8af90c320a62013c01306121bdc35180bb09da05440c9844528c6180c0828899053a009c06c93050d362742052c105014a0d2c40040bb820a02be0948056814b015c0098105025244140a8407186961b5a026c4a90099015e495801280a354b40518c0e80734e745b283c917b9004e01c824f00a2015c03180af0026029403893630d060014084898c802702bc02b8039049e029415e812505560d2c0a48013037a) (ReplayFast.packedGroup 6 0x68e0e4940a832b0724a1c419383924e4a0c6c1c924dd062e0e491828313072484c41878392425a0c2c1c9212505fe0e4827082fb07243094167840201aa0b2c20300d505760e4815c82c307cc035415f83fe01aa0acc1f500d5055e0fc806a82ab07a403541538392056208bc1c904b5043e0e4860e820b072430840ef841e01aa06fc20500d5036e0e4860a818b07240c240bb839205fa01bc037016f28bc08780b7139e004c0358a39112a28ec09e8765146d02de05b8a3b04ae262205bca2f016e2784009806b189e28ea05bc125002601ac00a80bb28722a82054cc5d18ce072c62340a18116266a029c0170026014c9c985611fce211a029c01300a615740ac800901e64264023801701420012052c03513490286009806b0376050a029c0170e3501064b58e1f008a0734708845f1f01005e03180b5002e01040528017016e02d4031801300d603140298c2f185a39840508117171e223a050c0b5185a30bc009806b0142025c0a380a9033a37746d887130e1a527406f40c5802601ac263826d1a3a223a029c017016a004c03580a1018a3a4c140827f1d3a378c3898052818b004c03580a1002e02dc05a81d72ab602d4009806b00a61c3c38b80a9111e2ffc5fe89fe815302d4029870f002601ac04b814702e207c461883fe80a7004c029806a814b018c34280d48083004c035940b1e52206c4784017814a02a4020801300d6028400b8964814b031433c852f0152010405a801300d6028403180a5253e070c07740c58152010405a801300d60284031827329420064052871301b502a602080630026055c0aa94ff018901c603180c88083018c0098f29016a01ac0508d1d00e2010405290950209017e009805e80e3004c12d801300c63ca44b080b7016a01ac05480710152004c68e803110aa0d7405a806b02ce12ca04bc013012d02de0318955016d0316009806b0142018c88c80a3281653dc5ae80c5000a0754060885e8297387c02281db1c82404422f901a801f003c3c34149801e4ffa0a2c00f2321050600781ae827f003c89b413d801e099a09dc00f250504ce0079270825b003c4674129801e167a091c00f2609048600782d8823f003c8c2411d801e19ea08dc00f2091008e0078022802f1c4c00b411982360d2a08ac013149201aa089c96522e62f7a087c27705b904261758afa814b0294084828511f10426759828b1cc504160828ea7049104166f28de704f23772052c0a51be9036606c81788073018c00a8038820731b48f38c1e81ff221c07f81cd1b4a0c6c6c940ff9f36386422f8f9281e3317463881cd182903be1b18013003e01aa076c1f503363f72073c35d002601ac02a80e50fc500761ae8013003a01aa072c7e71e41015679080552039028e0098ace812302440098063159e0384009806b0006028a071c0e301ca09ec07f8e0a81cb2dec6a740e39392073c0ea827b1ac103764b680e304f60372062c0c501ca3f5c141900281cb0314144827b1fd9038e7d08d73039a3dc2051c0e101463b42070c0b501b103764e48e14818b3954717827d1c75024604880c3802601ac05081848123030c04880630026245484a918317bd030e05180168123028c009806b0122030c07087d28187018c009918314d9024606e8013212e0314071806b01460394a1c940101da039c1b180c3002a06fc0e08083030a1c54269848107aa11440488c3c81cf122c24482cb01cd03b60f7955c81cf028c009806b21e2121a071c013212e0054a1c9401072e11440488f26818b030c00980a300d60d740c287150e1a039407380c51866004c0358b6d01c63812062c01300d60d74072909703de23dc0628afe81cf004c84b8c43188a2bfa072c0e503de039c07681dd0c0e358a076cfa104f23eb2073c1d71325039646d88e481c709ec0ca40dd80265512062cc4312b23002061c5030026018c94f81be815f22ac091880d0db235ec1408d328147004c40c80130c1e01ac0508713275a018c05182732942002ca368bde8147004c307806b01421c4c0dd8b5d02022592048c187143602442168a0e8123286c505405f81ee01aa006c9550019007e7488e6f03a234aa006c09100be02bc09c813f001a007c06280152ab1026633480ce8123017c04c408d827a04e4a4d939b00d501e6103875900d5017e02f8079002601ac050813d027204fc4b28713011a08e41ae814501223c347ba81d31fdd024609e813902f9023603c805f002601ac0508139027e2594389813d025a1f8471482791196509203cc0d900bd019e2f08fe280bf004c123806a809b18bc328403b80262062010c06d169100761b0802e803707140dc869502b1005e009806b00d20d8c026400f80da005c00d8933002601ac010801500be003c1bd853106f2148c00e84430e462bdc308884501a6235412a8158803b006c00b89330026008429885230c16194c46f803a8037007400d80050d16226a00ec021002a14d400d8523002e007201dc5350036148c00b86a520662124031901c803b1a9481040178076005c0338013001e14c400e809100f2094200bc0170043255444940178076004c035805f001e14c4010801d0a46005c276812522da14548a2843b0c1a03da033c5310a4600ec009806b088a019c93482372ac2070405189550c1a211427682b701ba256c11f808c8147))) (q (q (ReplayFast.packedGroup 6 0xec0a08097002602cc04941439012052429981048127025c01d8093002502e62ae803b012e004c04980130aba00ec0a0809701670d8c111405b820e016c05993510171050601d8013012e07ec69541318e6a15ca087c14707fd03ce07994ed247a063c1e0824c820f063c2ee80b881e709dc9a890c50bb900be017801281d708bc2e48b1d079e07e2072d50d1319000e001948481c7332400940a18aba011c0a9409f8026043c11b8361013d00760098ff7003a004c00a883e813f038c318402780aa07f4abc401d80521b4400980150142082400e8125004e16d410c81ef1dea173c0538ff704463fdc0458a0b1302039404f8dc2804f004c0508ff7005200540738303004d039e6df8012804f005410b401d802602847fb8029021e00541b49209004e038c23d801d083e0f5453b85590c810076666801c81c7043c0f4855902a2253a050c013002a038a04cc01509da041a014c029002a0dbc01a80131fee026405090c70cce092a050c099005200541b780a10cce431a050c029002a0dbc04c803500263fdc96b82550da2431ca218557041a332204cc029002a0dbc01a80131fee0954368809900a605040508cc8813300a400a803500263fdc368809901420152056ca070bca27ea050c23b28cd026601a8013002a1abc7fb820b0132037a022c5cf0aba0412014c6d10052011400a8035011b004c7fb81bf127d011600a803500263fdc069804519ca19ba022c03500263fdc00a80ad071a00142ab80d3011a0114285817b01ce520c0a58a711ce501160098ce50ce100a601a80131fee1b4400a82550142199c00281dd0e3606c40149443217e03ac2ab8153041a011c02281d5028503ae3689443002a033c0988a7101d606bc13040a184aa004c05081b70142098c01a80131fee1b4400a80550b9e03cc0828a711a5a03ec05c41418ac2520c10640a184c60d8412a803500263fdc3688015042e00a403780a10272158429d86a502821fcc11d86c70f260cc42a3816923fe10da131c255006a004c00a917b00a60282111c0e51abd02860378ff7032202846c4420b89da004c00a820a83bb095401a80131fee005433381dd09da014c38f81cb019d077612a86d1005232ca0d8c2170cce4072014c0350da2004c00a80290476199ca3382168053112c00980351fee00540d88029203906c600980d3015a19c433a85d30b62168c1064029802600d47fb801504aa00a46bb81d503ba3ddc0db8f0e805309541b0844b000a471426a84c3002600d47fb8125002a0bdc01487931456447c39d9487014e3dbc525402985ee00a40d88661001255ac2ca8656805319b4111857f0052293c3a48822805317940148ae884c302e436885bd049a406204dc1870396026c73941eda806004a0ddc5592a51041e0e5871e817301b401089c3002602e44bc8107006a04944e38ff7000a4b5c04589c506fe06ec4e985e51b0653346c041bb800a271c4e2837f0026022c0108abf1b01041e4aa89cc81cf149c08340b980da270c0098021065e06ec8078f8b040207f407380b8820f14bc083410d84ee2322015c02b021907ae0f68012835706ac006417b8fb2004a09fc131002504d6154800c811f0aa404740df927e037a083c13f01df048438f40ad88d203ba03bca1f013e262a01ac06d09d604d400a807713ea471400281071316208c0f58315006a4cbc4d24077930a01dc03680ad13ee041c0bd407780ee04d41308985147d098603b80ad1481097662e8c67039e323a0ecc0d3040601e2083c125214901de0368107026a02b44fa8a3d00264b3403b898a820f001405681d9017e138c88f92cd23aa2634a86810684a740e410141af802a1aa42ee40e39fee015206ec41d083611ec9a040c5818a038c0f8800900c6081401081930e260614aa380dc81c706bc2ed825300c6081401081930ac20614071425b92aa2ef20d7c1f10012241c1298063040a064c01081af03b6096a0d7c1af0041096e6ba827b1a3509666af81cf1b41095e6038c631901094e12987130189094e0f880091ce6018c102896c84a3024405d424f85d20b5c4aa8b76849325544f8418ba426062a123d3b90041091661b8c3504f63072121c9650041059e19889f882af03640b380210e2601c45ef40c382ae07f4001402180c600544aa80c3004109062ae80da804b00940f18fbc847f157411e410d8a860ea408641c99aea346c1418da4806f255401b401b8392006a11ec1c9217508ee0e48680846b0724794406b83924ea2009c01300d506060e48180846307243ae40f5839203d2117c1c9112108ae0e49222844f07241d24223839220ba110c1c9119900c60e48030843f072441c421d83923f9a10dc1c91fb9051e0e48146843307248ba421383920d620f6c1c903d9083e0e48244841b0724564420b83922b02104c1c9069d081e0e4869c840b072459e420383924dca100c1c9159d07fe0e48d1c83fb072461941f98392348a079c1c901e506760e4819c83eb07248f841f3839223820f8c1c91e6107be0e4838483d3072496d41e383923afa0efc1c9232d023e0e4808e83af07242d341d3839222320e8c1c90b55072e0e49544838f07249c841c3839251b20e0c1c9294906fe0e48818837b072480541b9839241ea0dbc1c9211906c60e49090835f07243f041ad83924be20d2c1c92825) (ReplayFast.packedGroup 6 0x6fc00785590056418c01a85510aba156c00981f7002a004406f873f006207fc1fd872701e50046007855d005613ac30092cd03ee0044015801309fa07fc1f9803b028e53b426980fb007d004601584eb006a003c300855d0a3e1474009801106c21cf431a843b01d5004600a802e801f06ac007803500263fdc966911f014e07dc0148077006a004c00a906b19fd003e00791c1062a027400784ed03ee0054a31802b20c62c9c8ac8013037e49a437b92cd09fa00440288203127d014603580a9021d0046009801100b249d40da80530152081c06f400f8026005427e8087001e0d9c19f805119ca1ccc069825d03b23fdc275903880a307dc00a8737043e1bf401f80d303b207fc13a801b94e200ca007c013010e006c275806700a21cf4045836101da238c007851280a3015c966801501261bf4399811f0aee014452540938036019c009802309d6015c043801509fa1ce41b0801304a6038a045d0630e6e0f1c0bb406780ae004c043801500ce033a043c0db047a1bfc39b40678036418c27580570026005403383610a2a0fecabc406780261ce439e86fd023e04ec2bb8117046206ca00dc05700260054015801b1fee033a00dc057012e006a02bc01319ca087a00dc067002607dc02b87372a121bf4352803f003606a40cd800e80af00540fb80670956015c009808b042e4b34835808706c2143439c86fd011f048c028908900ee340a045c01303c600ac0fb87f30326047c39c83610005019e01592cd002607dc00a808b06c23fdc39c873d01ea033c37e811f02761e4c09180510aee023c29d8d891d46019c3e0408f9fee085c835807719f2089467d408b8026144c26187371fee021e00a801319ca00ac664407d853615f2032c0151099012e119813c8047001464a804b00ca05cc01183c7010d019602581011929012e22e804b00ca008c1e3807d097e1e04265804b0e3e47a203ec04b00c6267a032c047052a0332025ccad011e012c0cd909f18ba3254010816103ea44640ea809280971174025804700ca018c0664065811e019401183c7099212fc204808a80cb01f40258483090a0b3426484bf00460f1c047840918ae31d463f81930566302c6458c9117f20fa413e8b7f166e0ea40328c8c80fb012c26484bf00460f1c047840902c6069c150809f037a01f204fc16300460f1c045404b899212fc01183c7011e102404f8163034e012c2b0821d0115027e04784c9097e008c1e38409013e0584312409f89061214166862500c600840eb809f0182308204fc2d5013e030401183c7184a309c5fb83e907522dfa04fc0c117f5023e50681590086008c1e3809f194207c4047409f811e00540618363025d023e01183c70f025204312404b80460f1c67040238046012c22d845d192a0054031802103be004c13980cd025e0912045c013090612141668c8b18fe31d46058c5707d20acc0368b7480fb120c23b86e71916324463f8c8d1816315c1f486d503062b9a032c557011d00f66058ced18cd008e05c806500fa3144011803d0116071c0e1808d0042052c002408d84ae032c0598bfb05123042045c0650046486c046815518ba331c62883a101150236011921b08b6120c23b808d0ac23272046cc510f020012011c02300260232011c47709020f0c01180f101ad0236628808d013e035c0108c5108ee12041e1855708b61aac2d9815b000e02f206bcc510c49023664a847709020f0c011801501e2040a045c1570026008422d845d02f209cc381808b011a024c2e280d6817b120c242899f017a042479982cc817b02f46104103802604ba078c1f30b620942065c25718520a2465540b38bb6076c12b8c1f051231ba049cbfb18220a0c602408d985232ac1418c788117328c612828318ed01f6240847700fa0f0c1df866b03ae06a4009825e80fb120423b921b034a069c0b183bd002630e4097844b04bd0196240847700ca238c0ac81a507850196240847700ca0f0c2ab81d1011901960118ff702be51ac62e8139143a319c0af82151831008e09c845d090211dc04980b90116010c9a18205046a07442ab83c300ca069401180cb00fa31740028ca1039e040a045c0b90126022c22381390992116c24084bf08ee10240e181a3007a0f0c0eb81290bde02ca05cc063192902ce48480f0813f30ec61f903f1839024e26484bf011a10240ab8c94811b057c64a408b8992120425f84770802100c1df83bd037a059201dcc95004205cc0b88bde8057050404683630076025c049802b0026022c0a0808d06c20494442898101663e9404f906b02664c948ff409f80260504015808b024a260404f808c816700ac0a08013011604944c0808d10f641ac04fc029013e0b9c8ff4093802600044b48dbe811b00ac009808d002a255416d402b8076050404b8013017202cc015865d0b92041405a893e805705040708013012e00ec49f803b012e357c00980970076024c059814106c60d8412a80b90286014c0828153000e00ac2e6823b0cce19a405081a3006614ec6ce800900262554109812528960e7c03b8d05045a3402015c18102d6199c0c48969034618f499b8297058e05a401582291b0900ae6ac8cb70056355a0b4cd411a8a351c65a81990a8d02ce00980910076050404b80b306c224fa059c013017207a401d80971abe368c1168d908127)) (q (ReplayFast.packedGroup 6 0xe2c002800d0056004c02c80ad093201243248a14809300ac00180590d06004c2f28a17017e0122016c00d1fee284c51e906b0059015e01481e0809700340098065009641ac02b4059801a407202bcff71b1101160228035121101460098ff7001a016c0018501006a418c05b805700a216f430f4057801a000c02e90630a0200d405b805b00ca004c0f5804b095a05d401880d10322015c02c816c80b7000c0328013012e00d401b805b00a2012c25689a701a2015202dc00d20c600d436885bd289a406202bc00d00ba01544d38191236205d202ac00d2a21014604b9063014900e600688688067003438d401d803a1b8a017c00d2af100762d7801d03720034083805b29d900860068cf0803b007400fc00d00a9007600d85a10b5e054c0048e72803700345c94015aad608aa006c00d01c200ba006c00d002a008403180d90032004c07b801f0e26070475a8ed5051237da00cc06d003500560318015002607fc861805100c6005400981ff21860d8c05a8019040a4d0c019801d00710066010806300322f7c0dd8a6c80a3004c006802100c603dc9a188d8802b00340318015025e01c4028815f268603da028c8d9004100e60068f9b2066073c7e84019801a22bc00c88ba805f01b407e4019801a22bc4658c5a801b003406c80130042018c00a805101aa1bdc1e68019005e4b9c01c402f801a0364028806301aa0f3400c84ff02aa008431c929f00d600bc281405180c6032400a800d002604ac1234019801a0554031930d00e9005e039902f205a190c7e4400d837e00340c38ce5032a02ec00c87d91ce607f40e5808300a2095400b405186c602440ce83d3080e11e446181e70a4e147c03183b327b60144374401980ae1f64739852f0032065a02bc0630146090a006c0bb037e00340fe80c500d100360fe807700c60034010818701b2005c25e805725961b8c06480910b521674046812c80ef036403187d9031a072c10093db00ed00ce009806300661b8a03bc0210a06018c0c580ae80eb0084031811280e740c47e6863f0c9a3f3a035c02118fa314c13f8c2a80cf395c72c863f1ca5019600182b080bf005427680ee80b312b42cd400f801e3ef202bc4c50c110146244848300c60034044814502420f62026c04d0ffa21fa026c8050fed0106212821a807f365c6ca863f1b3100ee0118252802f005c06c403980da0ac44aa825b258e01d412794268067010c2ab815c801f228c019823903b6073480e8f99004203148198039008e23ec007403983b640740318239018a40cc01081cd1f32057429095491fde09f48024033914608e412c8d8900c600840628da50066057429095491aea09f46be40338042011c47d81c8805f1c54386808500e500764aa80388037006c124802f03ee00744fa402f800a09240fb81e480370924019802f221a006c4fa403393f200ec4eb8033222d00ee4fb803b26c6068201dc12713ed00be4fc812f007600bc4fa403b895a27e40199117022100be002935910c600ba019c86321f245bc002402f82ce4a6200ec0050492054434188ff0fe2423c76789d7246e434c4be401b800a092400d89f90d664d64a3f401b90de0542008c043040606b4ab7400f9fde0a0c72b4003802607dc00a800f08fa1b1436486cb000600ac06881bf0022039c2ac813902fe064c08d80330d5900460018013001e11f4015942b0d9200d458781bf09d6144c86483f701a21b2c3628483259a005427e813502a20014008855d041e05241b0804114e202c2008c013272a0714086804c8007000c007847d0d961b24246848309224b3400981f7002a13f400882211fee00c40a3803509d6418c864816f0462412c1f887ed023a0d9c2b081b3022d00460fb8013001e1b140018065002a0042001c003001e1b2c362848d090611f4966801303ee005427e81c5021a0454317801b030e065404d90c119ca107c27588a1003a01da00dc013002a033c8078ff706c2505a001c00f08fa000c27585130906004c00a84fd0136006c1b0873101a640e40ec401b8006003c966847d2856029c01a86c903ee00541b3810b042e01dc6ea4003801e004c7fb81510d8a07dc00a800306ce034c73982011082006a001c003001e11f400986cb0d921b1424681f7002a0d8407a803b0a1e0e34261873b005e00a40858216805f00540098ff70f2604d496681f720d600bc01f932f0352053c1de808e807f4b3400981f7002a045c88f8661014e01dc1de806f014a32ea01dc00300263fdc96681f70a1600ec08b8029223e471483580a700ee01bc0528cb0807700540098ff703ee06a410b906b1b1100be009862f02fa03240e44003801e11f400986cb0d8a123496681f7002a0dbc1b485130a2e0e3409884c1005e09540d481a70786113c20f944b032a25140638002805f004c7fb8015036e3322008d4830d4a1f642b080ce801f0054007851f02f64b3400981f7002200ec39c803f00a215842ab8563029e015c7fb821720d600bc88f80a700ee33fa017c03b0026003c28f817b00221ce4017803f00a2053c08b4057802a418c0bb823119e2085c052405180260054abc40038006004a01dc00f005e0d84008851f02f6017a017c011002a003c28f817b0a42004c0fb84fd06ce01e4069825d067e158410181ff04ea3fdc0a8801b09d600fc81c40118026) (q (ReplayFast.packedGroup 5 0x4c0fe80590026007c000c00f00060014006801300a607ac0048001024a00d4256802b0d82018c00e83610ac247a402d8153000e05ac16380608013000400880050006014c009855d02a6002c004822f048200ac00684f9024a12b427590630aca120c07c85ca8023001400181eb004d001600980030002001400a8051004100160098003000a005c02980110036062403180a103a603fa008c0010026000c00b8053008a045c00280130312008c036804714e2054c28f80108047014c00985612906054c00480108037004c0018117002f00040098035005241ac7fb8040802304fc031400d801e003400980030312014ca0f80a10002004ca0f802b006a4b5400281d30421003e0098003036d0036001800100a2025c831806f0041000e000800f001a010c00180130a0213e4032814f035a080c7fb807f00f613ac831803514e200141188391016e00441fd80d1009e11dc00d85991ffe03a414840118026003400780950071003e0008065029e005c0078361001a13e412a80230086004c0d682031fee01ec2758513007611fc008804c801b003c00683610f49005e032814f001e0d840cd82550352000c09c801309da4824357906108fa11fc00b802b00be00cc02e807d030a0fd40558118802f015c21d804a801b000c000800d002606fc034400380060002006c01300c6061c012850109f2026c018850b024a00b405b8227002e067c00680810add006e269870b041d003e009800109f201940018055007a053c0a680230352069c12a819b006e012400d819519ca06fc04d800f013213ac28587c1071a037401f83c12111006e024800100aa0494009806b014e4494033802b0035019e275843b079e4bc2030c00100060182027c139047e18dc3c583250235012601e802300020154092800309f204e400981ad03fe051c7fb84eb0076013409080c7009e0fec06880490095013e000800520c6000c01b86770c6e02fc033404d800213ac001803709f2004c107800f009e17442e380e50c36376a006c00d009901b6006814a80d700345254069801a24fa031c00d01a50176006884a80b700343c94055801a0da2020c00d1b1100f60068366806300341b740278036004a012c00d0079003e02a80128003003402c8013000221a40fe800e800301640138025001a004c00d8043035a00046ea8f8b034e00c402082f0804b003401380a3002608e40db814f0049009e0068059004e004a02cc013037e00340f64057801a13bc09080570d361c7202bc00d0242046c905404b8c6e2d52024c3cf2a3100b600c80350052012c01a80570032004c7fb802b00ca00b409b801d0d42) (ReplayFast.packedGroup 0 0x3201640008013005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29842 : (runProg 6 (evenMask 217) (s29842,get4 s29842 0) p29842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h87 h92 h93 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u1 Z3 1)⟩,⟨Z1139,(R (R Z4871 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨Z2777,(R Z7193 u30 30),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4012 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z5255,Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R Z6554 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7321 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),Z4460,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5438,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,⟨(R Z3153 u93 93),(R (R Z7433 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z997,(R (R Z4776 u8 8) u72 72),Z997,Z997⟩,⟨Z1754,Z5675,Z1754,Z1754⟩,⟨Z2633,(R Z7002 u30 30),Z2633,Z2633⟩,⟨Z3491,(R Z7598 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u23 Z1157 23),(R (R Z4887 u8 8) u72 72),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2049,(R Z6194 u92 92),Z2049,Z2049⟩,⟨(R u23 Z2807 23),Z7230,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z341,(R (R Z4048 u8 8) u72 72),Z341,Z341⟩,⟨Z1353,Z5294,Z1353,Z1353⟩,⟨(R u43 Z2248 43),Z6638,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,(R (R Z7343 u16 16) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z775,(R Z4568 u106 106),Z775,Z775⟩,⟨Z1579,Z5491,Z1579,Z1579⟩,⟨(R u113 Z2508 113),(R Z6920 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1021,(R (R Z4794 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1837,(R Z5755 u106 106),Z1837,Z1837⟩,⟨Z2665,(R (R Z7033 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3561,Z7639,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1206 23),(R (R Z4903 u8 8) u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2081,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2843,(R Z7261 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z475 12),Z4240,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1398,(R Z5346 u106 106),Z1398,Z1398⟩,⟨(R u109 Z2315 109),(R Z6766 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3033 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨Z1608,Z5597,Z1608,Z1608⟩,⟨(R u49 Z2524 49),(R Z6949 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z7511 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z4826 u8 8) u72 72),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1886,Z5782,Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7098 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3614,Z7663,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1253 u72 72),Z5219,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2176,Z6452,Z2176,Z2176⟩,⟨Z2873,(R Z7296 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z557 107),(R Z4346 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1422,Z5380,Z1422,Z1422⟩,⟨(R u45 Z2335 45),(R Z6819 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u23 Z941 23),Z4702,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1659,(R Z5642 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z6971,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,Z7570,Z3434,Z3434⟩⟩,⟨⟨Z1122,(R (R Z4845 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1953,(R Z5857 u106 106),Z1953,Z1953⟩,⟨Z2749,(R Z7175 u16 16),Z2749,Z2749⟩,⟨Z3675,(R Z7700 u30 30),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z20 65)⟩,⟨Z1144,(R (R Z4875 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1994,(R Z6064 u92 92),Z1994,Z1994⟩,⟨Z2781,Z7207,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4024 u8 8) u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1323,Z5269,Z1323,Z1323⟩,⟨(R u107 Z2236 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2957,(R Z7325 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4484,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1560,(R Z5448 u106 106),Z1560,Z1560⟩,⟨(R (R Z2460 u16 16) u64 64),Z6902,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7440,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1001,(R (R Z4780 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1776,Z5686,Z1776,Z1776⟩,⟨Z2647,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3498,(R Z7603 u30 30),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R (R Z7817 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u23 Z1161 23),(R (R (R Z4891 u8 8) u72 72) u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2054,Z6218,Z2054,Z2054⟩,⟨Z2819,(R Z7238 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4196,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1357 u92 92),(R Z5301 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z6685 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z2995 u106 106),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4572,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5499,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2512 113),(R Z6928 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3235 u64 64),Z7484,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1028,(R (R Z4798 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1853,Z5765,Z1853,Z1853⟩,⟨Z2669,(R (R Z7052 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3572,(R Z7644 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1214,(R Z5202 u106 106),Z1214,Z1214⟩,⟨Z2089,Z6318,Z2089,Z2089⟩,⟨Z2850,Z7268,Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4252,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1408 u92 92),Z5350,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z920,Z4640,Z920,Z920⟩,⟨(R (R Z1622 u87 87) u93 93),Z5612,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2528 49),Z6955,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3325,(R (R Z7522 u30 30) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1095,(R (R Z4831 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1890,Z5791,Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3618,(R (R Z7681 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3885,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1283,Z5237,Z1283,Z1283⟩,⟨(R u43 Z2214 43),Z6462,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2882,(R Z7302 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u12 Z579 12),Z4354,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1426,Z5396,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6831,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7414 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z4712,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5646,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6978,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R Z7578 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z1126,(R (R Z4859 u8 8) u72 72),Z1126,Z1126⟩,⟨Z1962,Z5865,Z1962,Z1962⟩,⟨Z2759,(R (R Z7179 u16 16) u30 30),Z2759,Z2759⟩,⟨Z3683,Z7708,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R Z7778 u30 30),(R u65 Z24 65)⟩,⟨(R u23 Z1149 23),(R (R Z4879 u8 8) u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2020,Z6094,Z2020,Z2020⟩,⟨Z2785,(R Z7218 u30 30),Z2785,Z2785⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4028 u8 8) u72 72) u106 106),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1339,Z5275,Z1339,Z1339⟩,⟨(R u107 Z2240 107),(R Z6594 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2965,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z752,Z4496,Z752,Z752⟩,⟨(R (R Z1569 u78 78) u93 93),Z5453,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2483,(R Z6907 u92 92),Z2483,Z2483⟩,⟨Z3201,(R Z7445 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z1005,(R (R Z4784 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1781 u106 106),(R Z5695 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2652,(R (R Z7015 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3533,(R (R Z7611 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R Z7850 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u23 Z1165 23),(R (R Z4895 u8 8) u72 72),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2061,(R Z6244 u16 16),Z2061,Z2061⟩,⟨Z2834,Z7246,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),Z4218,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1361,Z5306,Z1361,Z1361⟩,⟨(R (R Z2294 u76 76) u106 106),Z6713,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2999,(R (R Z7358 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4582,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5507,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2516 113),Z6935,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3250,Z7490,Z3250,Z3250⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z4804 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1866,Z5773,Z1866,Z1866⟩,⟨Z2673,(R Z7065 u16 16),Z2673,Z2673⟩,⟨Z3579,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1240,Z5207,Z1240,Z1240⟩,⟨(R Z2099 u72 72),(R (R Z6345 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2861 u64 64),(R (R Z7282 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4292 u106 106),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1412,Z5358,Z1412,Z1412⟩,⟨(R u109 Z2327 109),Z6788,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3052,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z926,(R Z4680 u106 106),Z926,Z926⟩,⟨(R (R Z1646 u16 16) u30 30),Z5621,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R Z6961 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3353,(R Z7531 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z1101,(R (R Z4835 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u109 Z1924 109),Z5810,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R Z7137 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3633,(R (R Z7687 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z3984 u8 8) u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1304,Z5243,Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2890 u128 128),(R Z7307 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4422,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5410,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 Z3113 45),Z7423,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z989,Z4728,Z989,Z989⟩,⟨Z1678,Z5652,Z1678,Z1678⟩,⟨(R u113 Z2605 113),Z6984,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩,⟨⟨Z1131,(R (R Z4863 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1973,Z5869,Z1973,Z1973⟩,⟨Z2769,(R Z7184 u16 16),Z2769,Z2769⟩,⟨Z3707,(R (R Z7732 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u23 Z1153 23),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2044,(R Z6134 u30 30),Z2044,Z2044⟩,⟨(R u23 Z2796 23),(R (R Z7226 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4038 u8 8) u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨(R u43 Z2244 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R Z7339 u16 16),Z2976,Z2976⟩⟩,⟨⟨Z764,Z4556,Z764,Z764⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5480,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u49 Z2490 49),Z6915,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1009,(R (R Z4790 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z5701,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,Z7024,Z2661,Z2661⟩,⟨Z3550,(R (R Z7629 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,(R (R Z4899 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2076,(R (R Z6258 u16 16) u30 30),Z2076,Z2076⟩,⟨(R Z2838 u87 87),(R Z7250 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4226,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1383,Z5310,Z1383,Z1383⟩,⟨(R u45 Z2309 45),(R Z6722 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3016 43),(R (R Z7363 u16 16) u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4600 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,(R Z5592 u106 106),Z1591,Z1591⟩,⟨(R u113 Z2520 113),Z6942,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3260 u128 128),(R Z7502 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1042,(R (R Z4809 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1879,(R Z5778 u106 106),Z1879,Z1879⟩,⟨Z2677,(R (R Z7081 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3591,(R Z7657 u30 30),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1249 u87 87),Z5214,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,(R (R Z7291 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z531 43),Z4322,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,Z5374,Z1418,Z1418⟩,⟨(R u45 Z2331 45),(R Z6797 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3074 u64 64),Z7400,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z932,(R Z4692 u106 106),Z932,Z932⟩,⟨(R (R Z1650 u16 16) u64 64),Z5631,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6966,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,Z7561,Z3375,Z3375⟩⟩,⟨⟨Z1108,(R (R Z4840 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u109 Z1936 109),Z5837,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,Z7167,Z2731,Z2731⟩,⟨Z3641,(R Z7695 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3998 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z5249,Z1309,Z1309⟩,⟨(R u107 Z2227 107),Z6518,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7316 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4450,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1435,Z5416,Z1435,Z1435⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6887,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3137 109),Z7429,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z993,(R (R Z4771 u8 8) u72 72),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5669,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6997 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,(R Z7593 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z1135,(R (R Z4867 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1982,(R Z5994 u30 30),Z1982,Z1982⟩,⟨Z2773,Z7189,Z2773,Z2773⟩,⟨Z3713,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R Z7764 u92 92),(R u1 Z9 1)⟩,⟨Z1140,(R (R Z4872 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1991,Z6044,Z1991,Z1991⟩,⟨Z2778,Z7200,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4016 u8 8) u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1317,Z5256,Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R Z6556 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R (R Z7322 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4464,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5439,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R Z2456 u64 64),Z6895,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,(R Z7434 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z998,(R (R Z4777 u8 8) u72 72),Z998,Z998⟩,⟨Z1755,Z5678,Z1755,Z1755⟩,⟨Z2639,(R Z7005 u30 30),Z2639,Z2639⟩,⟨Z3493,(R Z7600 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7813,(R u65 Z34 65)⟩,⟨(R u23 Z1158 23),(R (R Z4888 u8 8) u72 72),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2050,(R Z6198 u30 30),Z2050,Z2050⟩,⟨Z2815,Z7234,Z2815,Z2815⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4189,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1354 u92 92),Z5295,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6646,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2990,(R (R Z7344 u16 16) u30 30),Z2990,Z2990⟩⟩,⟨⟨Z776,Z4569,Z776,Z776⟩,⟨(R u23 Z1580 23),(R Z5494 u106 106),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2509 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z7464,Z3211,Z3211⟩⟩,⟨⟨Z1022,(R (R Z4795 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨Z2666,(R (R Z7035 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3564,Z7641,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1208 23),Z5195,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨Z2844,(R Z7262 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u14 Z478 14),Z4244,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1399,Z5347,Z1399,Z1399⟩,⟨(R u109 Z2316 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3035 107),(R Z7373 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z905,Z4624,Z905,Z905⟩,⟨Z1617,Z5608,Z1617,Z1617⟩,⟨(R u49 Z2525 49),(R Z6950 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,(R Z7512 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4828 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,Z5786,Z1887,Z1887⟩,⟨(R u49 Z2687 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3615,Z7665,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨Z2177,(R Z6454 u92 92),Z2177,Z2177⟩,⟨Z2876,(R (R Z7297 u16 16) u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z558 107),(R Z4348 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u12 Z1423 12),Z5385,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6821,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7411,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z960,Z4703,Z960,Z960⟩,⟨Z1665,Z5643,Z1665,Z1665⟩,⟨(R u113 Z2558 113),(R Z6972 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3437,Z7574,Z3437,Z3437⟩⟩,⟨⟨Z1123,(R (R Z4846 u8 8) u72 72),Z1123,Z1123⟩,⟨Z1955,(R Z5858 u106 106),Z1955,Z1955⟩,⟨Z2750,(R Z7176 u16 16),Z2750,Z2750⟩,⟨Z3677,(R Z7701 u30 30),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7771 u30 30),(R u65 Z21 65)⟩,⟨Z1145,(R (R Z4876 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1995,(R Z6066 u30 30),Z1995,Z1995⟩,⟨Z2782,Z7215,Z2782,Z2782⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4025 u8 8) u72 72) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,(R Z5271 u106 106),Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R Z6574 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2958,(R Z7327 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4492 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1563,Z5449,Z1563,Z1563⟩,⟨Z2476,Z6904,Z2476,Z2476⟩,⟨Z3189,Z7442,Z3189,Z3189⟩⟩,⟨⟨Z1002,(R (R Z4781 u8 8) u72 72),Z1002,Z1002⟩,⟨(R Z1778 u106 106),Z5688,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2648,Z7009,Z2648,Z2648⟩,⟨Z3501,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R (R Z7839 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u23 Z1162 23),(R (R (R Z4892 u8 8) u72 72) u106 106),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2055,(R (R Z6230 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2821,(R Z7239 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R Z352 u87 87),Z4202,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1358,Z5303,Z1358,Z1358⟩,⟨(R u107 Z2273 107),Z6694,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2996 u106 106),(R (R Z7354 u16 16) u92 92),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4576,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u29 Z1584 29),Z5500,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3236 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1031,(R (R Z4800 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1856,Z5766,Z1856,Z1856⟩,⟨Z2670,(R Z7054 u16 16),Z2670,Z2670⟩,⟨Z3574,(R Z7647 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1219,Z5203,Z1219,Z1219⟩,⟨Z2092,Z6320,Z2092,Z2092⟩,⟨Z2852,Z7269,Z2852,Z2852⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4262,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1409 u92 92),Z5351,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3044 107),(R Z7388 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z922,Z4644,Z922,Z922⟩,⟨(R (R Z1624 u87 87) u93 93),Z5614,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z6956,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z7523 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z1096,(R (R (R Z4832 u8 8) u72 72) u106 106),Z1096,Z1096⟩,⟨(R u45 Z1892 45),Z5795,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z7118 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3619,Z7682,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3886,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1284,Z5239,Z1284,Z1284⟩,⟨(R u43 Z2216 43),Z6464,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2885,(R Z7303 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4356,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1427 12),(R Z5403 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2357 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7415,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z4716,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1675 u128 128),Z5647,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2579 49),Z6979,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3454,(R Z7579 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z1127,(R (R Z4860 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1964,Z5866,Z1964,Z1964⟩,⟨Z2760,(R Z7180 u16 16),Z2760,Z2760⟩,⟨Z3684,(R (R Z7711 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u23 Z1150 23),(R (R Z4880 u8 8) u72 72),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2021,(R (R Z6097 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2786,Z7219,Z2786,Z2786⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4032 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1340,Z5276,Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2968,(R Z7332 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z756,Z4504,Z756,Z756⟩,⟨(R (R Z1570 u78 78) u93 93),Z5474,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),(R Z6908 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3202,(R Z7448 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z1006,(R (R Z4786 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1782 u106 106),(R Z5697 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2653,(R (R Z7021 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3540,(R (R Z7617 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R (R Z7851 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u23 Z1166 23),(R (R Z4896 u8 8) u72 72),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2063,(R Z6248 u16 16),Z2063,Z2063⟩,⟨(R Z2835 u87 87),(R (R Z7247 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5307,Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z6715 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),(R (R Z7360 u16 16) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4584,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1588 29),Z5508,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2517 113),(R Z6936 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3252,(R Z7491 u92 92),Z3252,Z3252⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4805 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1875,(R Z5774 u106 106),Z1875,Z1875⟩,⟨Z2674,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2674,Z2674⟩,⟨Z3582,(R Z7653 u30 30),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,Z5209,Z1242,Z1242⟩,⟨(R Z2100 u72 72),(R (R Z6346 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2863,(R (R Z7286 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4308,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1414,Z5360,Z1414,Z1414⟩,⟨(R u109 Z2328 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨Z927,(R Z4684 u106 106),Z927,Z927⟩,⟨(R (R Z1647 u30 30) u64 64),Z5622,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6962 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1102,(R (R Z4836 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u109 Z1925 109),Z5814,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7141 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3635,(R (R Z7688 u30 30) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3988 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1305 u93 93),Z5244,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2224 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2891 u128 128),(R Z7308 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4430,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1431,Z5411,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6862 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7424 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z990,Z4732,Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5663,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z6988,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩,⟨⟨Z1132,(R (R Z4864 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1979,Z5871,Z1979,Z1979⟩,⟨Z2770,(R Z7185 u16 16),Z2770,Z2770⟩,⟨Z3708,(R (R Z7733 u30 30) u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7792 u30 30),(R u65 Z29 65)⟩,⟨(R u23 Z1154 23),(R (R Z4884 u8 8) u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2046,(R (R Z6166 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u23 Z2797 23),Z7227,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4040 u8 8) u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1350,Z5284,Z1350,Z1350⟩,⟨(R u43 Z2245 43),Z6616,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2979,(R Z7340 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z772,Z4558,Z772,Z772⟩,⟨(R u29 Z1575 29),Z5487,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2505 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R Z7456 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1016,(R (R Z4791 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u107 Z1819 107),Z5705,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,(R (R Z7026 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3551,(R (R Z7632 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1202 23),(R (R Z4900 u8 8) u72 72),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2077,(R Z6266 u16 16),Z2077,Z2077⟩,⟨(R Z2839 u87 87),(R Z7253 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4232 u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1384,Z5312,Z1384,Z1384⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6739 u30 30),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u43 Z3018 43),(R (R Z7365 u16 16) u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1592 23),Z5593,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2521 113),Z6944,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3261 u128 128),(R Z7503 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z4810 u8 8) u72 72),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1882,Z5779,Z1882,Z1882⟩,⟨Z2678,(R Z7086 u30 30),Z2678,Z2678⟩,⟨Z3595,(R Z7658 u30 30),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5216 u106 106),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R (R Z7292 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1419 12),Z5377,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2332 45),Z6798,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3075 u64 64),(R Z7401 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z933,Z4696,Z933,Z933⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5638 u106 106),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),Z6967,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨Z1111,(R (R Z4841 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1943,Z5852,Z1943,Z1943⟩,⟨Z2734,(R (R Z7171 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3653,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4000 u8 8) u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1310,Z5250,Z1310,Z1310⟩,⟨(R u107 Z2228 107),Z6520,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2930 113),(R Z7317 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4452,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1477 29),Z5417,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6888,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),Z7430,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z994,(R (R Z4772 u8 8) u72 72),Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5670,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6999 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3467,(R Z7595 u92 92),Z3467,Z3467⟩⟩,⟨⟨Z1136,(R (R Z4868 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1985,Z6034,Z1985,Z1985⟩,⟨Z2774,Z7190,Z2774,Z2774⟩,⟨Z3715,(R Z7744 u92 92),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z18 1)⟩,⟨Z1142,(R (R Z4873 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1992,Z6058,Z1992,Z1992⟩,⟨Z2779,(R (R Z7201 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4018 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1321,Z5257,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,(R (R Z7323 u16 16) u30 30),Z2947,Z2947⟩⟩,⟨⟨Z724,Z4476,Z724,Z724⟩,⟨Z1556,Z5440,Z1556,Z1556⟩,⟨(R Z2457 u16 16),Z6898,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3179 u64 64),(R Z7435 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z999,(R (R (R Z4778 u8 8) u72 72) u106 106),Z999,Z999⟩,⟨Z1756,Z5679,Z1756,Z1756⟩,⟨Z2645,(R Z7006 u30 30),Z2645,Z2645⟩,⟨Z3495,(R Z7601 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R (R Z7814 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u23 Z1159 23),(R (R (R Z4889 u8 8) u72 72) u106 106),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2051,Z6206,Z2051,Z2051⟩,⟨Z2816,Z7236,Z2816,Z2816⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4191,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1355 u92 92),Z5297,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6649 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u106 106),(R Z7349 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z813,Z4570,Z813,Z813⟩,⟨(R u23 Z1581 23),(R Z5496 u106 106),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2510 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3232 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1025,(R (R Z4796 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1849,Z5759,Z1849,Z1849⟩,⟨Z2667,(R (R Z7036 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3566,(R (R Z7642 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1210 23),Z5196,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2086,Z6304,Z2086,Z2086⟩,⟨Z2846,(R Z7263 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4246,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1400,Z5348,Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z906,(R Z4628 u106 106),Z906,Z906⟩,⟨(R (R Z1619 u87 87) u93 93),Z5609,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2526 49),Z6951,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R Z7513 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z4829 u8 8) u72 72),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1888,Z5787,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7109 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3616,(R (R Z7666 u64 64) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,⟨(R u29 Z1255 29),Z5221,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R Z6456 u92 92),Z2178,Z2178⟩,⟨Z2878,(R (R Z7298 u16 16) u30 30),Z2878,Z2878⟩⟩,⟨⟨(R Z559 u76 76),Z4350,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1424,Z5392,Z1424,Z1424⟩,⟨(R u45 Z2337 45),Z6824,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7412,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z971,Z4704,Z971,Z971⟩,⟨(R Z1672 u92 92),Z5644,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2574,(R Z6973 u30 30),Z2574,Z2574⟩,⟨Z3439,Z7576,Z3439,Z3439⟩⟩,⟨⟨Z1124,(R (R Z4847 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1956,Z5863,Z1956,Z1956⟩,⟨Z2754,(R Z7177 u16 16),Z2754,Z2754⟩,⟨Z3680,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7772 u30 30),(R u65 Z22 65)⟩,⟨Z1146,(R (R (R Z4877 u8 8) u72 72) u106 106),Z1146,Z1146⟩,⟨Z2006,Z6070,Z2006,Z2006⟩,⟨Z2783,Z7216,Z2783,Z2783⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4026 u8 8) u72 72) u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1330 u30 30),Z5272,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2238 107),(R Z6582 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2959,(R Z7328 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R Z749 u16 16),Z4493,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5451,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2479,Z6905,Z2479,Z2479⟩,⟨Z3191,(R (R Z7443 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z1003,(R (R Z4782 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1779 u106 106),Z5690,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2650,Z7012,Z2650,Z2650⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R (R Z7845 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u23 Z1163 23),(R (R (R Z4893 u8 8) u72 72) u106 106),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2057,(R Z6234 u16 16),Z2057,Z2057⟩,⟨Z2827,Z7240,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1359 u92 92),Z5304,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2274 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u106 106),(R (R Z7355 u16 16) u92 92),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4578,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u29 Z1585 29),Z5502,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2514 113),Z6933,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3237,(R (R Z7487 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1034,(R (R Z4801 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1858,Z5767,Z1858,Z1858⟩,⟨Z2671,(R Z7055 u16 16),Z2671,Z2671⟩,⟨Z3575,(R Z7648 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R Z1227 u8 8),Z5205,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2097 u72 72),Z6334,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2853,(R (R Z7271 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4266,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1410 u92 92),Z5353,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),Z6781,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z923,Z4648,Z923,Z923⟩,⟨Z1625,Z5615,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z6959,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R Z7526 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z1098,(R (R Z4833 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u45 Z1904 45),Z5799,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,(R (R Z7684 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3906,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1301 u93 93),(R Z5241 u106 106),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2217 43),Z6466,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2887 u128 128),(R Z7305 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4358,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1428,(R Z5405 u106 106),Z1428,Z1428⟩,⟨(R u109 Z2358 109),(R Z6843 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,Z7419,Z3105,Z3105⟩⟩,⟨⟨Z986,Z4720,Z986,Z986⟩,⟨(R (R Z1676 u92 92) u128 128),Z5648,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2602 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z7580,Z3456,Z3456⟩⟩,⟨⟨Z1128,(R (R Z4861 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1967,Z5867,Z1967,Z1967⟩,⟨Z2762,(R Z7181 u16 16),Z2762,Z2762⟩,⟨Z3686,Z7728,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7783 u30 30),(R u65 Z26 65)⟩,⟨(R u23 Z1151 23),(R (R Z4881 u8 8) u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2032,(R (R Z6098 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2787,Z7223,Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4034 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2242,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2970,(R (R Z7333 u16 16) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1572,(R Z5475 u106 106),Z1572,Z1572⟩,⟨(R Z2485 u128 128),Z6909,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3203,(R Z7449 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z1007,(R (R Z4787 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u43 Z1789 43),Z5699,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2654,Z7022,Z2654,Z2654⟩,⟨Z3546,(R (R Z7622 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1167 23),(R (R Z4897 u8 8) u72 72),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2066,(R Z6250 u16 16),Z2066,Z2066⟩,⟨(R Z2836 u87 87),(R (R Z7248 u30 30) u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),Z4222,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1365,Z5308,Z1365,Z1365⟩,⟨(R u45 Z2306 45),Z6717,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1589 23),Z5588,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2518 113),(R Z6937 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3255,(R Z7492 u30 30),Z3255,Z3255⟩⟩,⟨⟨(R Z1040 u92 92),(R (R (R Z4807 u8 8) u72 72) u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1876,(R Z5776 u106 106),Z1876,Z1876⟩,⟨Z2675,Z7070,Z2675,Z2675⟩,⟨Z3585,(R Z7655 u30 30),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1245,Z5210,Z1245,Z1245⟩,⟨(R Z2101 u72 72),(R (R Z6348 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2864 u64 64),Z7288,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4318,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u12 Z1416 12),Z5361,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,Z6794,Z2329,Z2329⟩,⟨Z3067,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z930,(R Z4686 u106 106),Z930,Z930⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5626 u106 106),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),Z6963,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,(R (R Z7545 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z1105,(R (R Z4837 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u109 Z1930 109),Z5820,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3637,(R Z7689 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3990 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1306 u93 93),Z5245,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2225 43),(R Z6498 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u128 128),(R (R Z7311 u16 16) u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4446 u106 106),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1432 12),Z5412,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6868 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7425 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z991,(R (R Z4768 u8 8) u72 72),Z991,Z991⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5664,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2613 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R (R Z7587 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1133,(R (R Z4865 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1980,Z5872,Z1980,Z1980⟩,⟨Z2771,(R Z7186 u16 16),Z2771,Z2771⟩,⟨Z3710,(R (R Z7738 u30 30) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u23 Z1155 23),(R (R Z4885 u8 8) u72 72),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2047,(R Z6170 u16 16),Z2047,Z2047⟩,⟨(R u23 Z2802 23),(R Z7228 u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z300,(R (R Z4042 u8 8) u72 72),Z300,Z300⟩,⟨Z1351,Z5289,Z1351,Z1351⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6626 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2983,(R Z7341 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨(R u29 Z1576 29),(R Z5488 u106 106),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2506 113),(R Z6917 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R Z7457 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1018,(R (R Z4792 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u107 Z1827 107),Z5706,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,(R (R Z7030 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3553,(R Z7633 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1203 23),(R (R Z4901 u8 8) u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2078,(R Z6270 u16 16),Z2078,Z2078⟩,⟨Z2840,(R Z7255 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4234,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1385,Z5340,Z1385,Z1385⟩,⟨(R u109 Z2313 109),(R Z6748 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3028 107),(R (R Z7366 u16 16) u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4612,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,Z5595,Z1604,Z1604⟩,⟨Z2522,(R (R Z6945 u64 64) u128 128),Z2522,Z2522⟩,⟨(R Z3262 u128 128),Z7507,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R (R Z4811 u8 8) u72 72),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1884,Z5780,Z1884,Z1884⟩,⟨Z2679,Z7091,Z2679,Z2679⟩,⟨Z3596,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R (R Z1251 u72 72) u87 87),Z5217,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,(R Z7294 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z554 107),Z4336,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1420,Z5378,Z1420,Z1420⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6801,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3077 u64 64),(R Z7402 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z934,Z4700,Z934,Z934⟩,⟨Z1653,(R Z5639 u106 106),Z1653,Z1653⟩,⟨(R u113 Z2555 113),Z6969,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,(R Z7568 u92 92),Z3432,Z3432⟩⟩,⟨⟨Z1114,(R (R (R Z4843 u8 8) u72 72) u106 106),Z1114,Z1114⟩,⟨Z1949,(R Z5854 u106 106),Z1949,Z1949⟩,⟨Z2742,(R Z7173 u16 16),Z2742,Z2742⟩,⟨Z3654,(R Z7697 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4002 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,(R Z5252 u106 106),Z1311,Z1311⟩,⟨(R u107 Z2229 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4454,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5431,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6889,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7431,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z995,(R (R Z4774 u8 8) u72 72),Z995,Z995⟩,⟨Z1731,Z5671,Z1731,Z1731⟩,⟨Z2626,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2626,Z2626⟩,⟨Z3488,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1137,(R (R Z4869 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1988,(R Z6038 u16 16),Z1988,Z1988⟩,⟨Z2775,Z7191,Z2775,Z2775⟩,⟨Z3716,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u65 Z19 65)⟩,⟨Z1143,(R (R Z4874 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1993,(R Z6062 u92 92),Z1993,Z1993⟩,⟨Z2780,(R Z7205 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z247,(R (R Z4020 u8 8) u72 72),Z247,Z247⟩,⟨Z1322,Z5268,Z1322,Z1322⟩,⟨(R u107 Z2235 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,(R Z7324 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4480,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1558,Z5442,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6901 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7436,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1000,(R (R Z4779 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1769,Z5682,Z1769,Z1769⟩,⟨Z2646,(R Z7007 u30 30),Z2646,Z2646⟩,⟨Z3496,(R Z7602 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7816 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u23 Z1160 23),(R (R (R Z4890 u8 8) u72 72) u106 106),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨Z2818,(R (R Z7237 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4194,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1356 u92 92),(R Z5300 u106 106),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6650 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2994,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4571,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨Z1582,(R Z5498 u106 106),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z6924 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3234 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1027,(R (R Z4797 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1850,Z5763,Z1850,Z1850⟩,⟨Z2668,(R Z7043 u92 92),Z2668,Z2668⟩,⟨Z3570,(R (R Z7643 u30 30) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,Z5199,Z1212,Z1212⟩,⟨Z2087,(R Z6314 u30 30),Z2087,Z2087⟩,⟨Z2847,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4248,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1407 u92 92),Z5349,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3041 107),(R Z7379 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z908,Z4636,Z908,Z908⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5611 u106 106),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2527 49),Z6954,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3324,Z7517,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z4830 u8 8) u72 72),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1889,Z5788,Z1889,Z1889⟩,⟨(R u49 Z2700 49),Z7114,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3617,(R (R Z7672 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3884,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1278,Z5235,Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R Z6458 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7299 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u12 Z573 12),Z4352,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),Z5394,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3102 u92 92),(R Z7413 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z983 u87 87),Z4708,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5645,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2575,Z6974,Z2575,Z2575⟩,⟨Z3451,(R (R Z7577 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1125,(R (R Z4848 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨Z2757,(R (R Z7178 u16 16) u92 92),Z2757,Z2757⟩,⟨Z3682,Z7707,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1147,(R (R Z4878 u8 8) u72 72),Z1147,Z1147⟩,⟨Z2017,Z6072,Z2017,Z2017⟩,⟨Z2784,(R Z7217 u92 92),Z2784,Z2784⟩⟩,⟨⟨Z292,(R (R (R Z4027 u8 8) u72 72) u106 106),Z292,Z292⟩,⟨Z1338,Z5274,Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R Z6586 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2962,(R Z7330 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z751,Z4495,Z751,Z751⟩,⟨(R (R Z1568 u78 78) u93 93),Z5452,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),Z6906,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3193,(R (R Z7444 u30 30) u92 92),Z3193,Z3193⟩⟩,⟨⟨Z1004,(R (R Z4783 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1780,(R Z5693 u106 106),Z1780,Z1780⟩,⟨Z2651,Z7014,Z2651,Z2651⟩,⟨Z3527,Z7610,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R (R Z7847 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u23 Z1164 23),(R (R Z4894 u8 8) u72 72),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2060,(R Z6236 u16 16),Z2060,Z2060⟩,⟨Z2830,Z7244,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨(R u107 Z2276 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2998 u106 106),(R (R Z7357 u16 16) u92 92),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4580,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5505,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2515 113),Z6934,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3248,(R (R Z7488 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4803 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1862,Z5771,Z1862,Z1862⟩,⟨Z2672,(R Z7056 u16 16),Z2672,Z2672⟩,⟨Z3578,(R Z7650 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1238,Z5206,Z1238,Z1238⟩,⟨(R Z2098 u72 72),Z6336,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2856,(R (R Z7277 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4268,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1411 u92 92),(R Z5357 u106 106),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6784 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3047,(R Z7393 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z924,(R Z4676 u106 106),Z924,Z924⟩,⟨Z1630,Z5616,Z1630,Z1630⟩,⟨(R u49 Z2532 49),Z6960,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1099,(R (R Z4834 u8 8) u72 72),Z1099,Z1099⟩,⟨(R u109 Z1918 109),Z5800,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,(R (R Z7686 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z3950 u106 106),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1302 u93 93),Z5242,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2222 43),Z6486,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4364,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1429 12),Z5408,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2363 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3108 45),(R (R Z7422 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z988 u87 87),Z4724,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5651,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6983 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨Z1129,(R (R (R Z4862 u8 8) u72 72) u106 106),Z1129,Z1129⟩,⟨Z1970,Z5868,Z1970,Z1970⟩,⟨Z2768,(R Z7183 u16 16),Z2768,Z2768⟩,⟨Z3691,(R (R Z7729 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u23 Z1152 23),(R (R Z4882 u8 8) u72 72),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2043,(R (R Z6099 u64 64) u128 128),Z2043,Z2043⟩,⟨Z2795,Z7225,Z2795,Z2795⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4036 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1342,Z5282,Z1342,Z1342⟩,⟨(R u43 Z2243 43),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,(R Z7338 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z762,Z4554,Z762,Z762⟩,⟨(R u29 Z1573 29),Z5476,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2486 u128 128),Z6913,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3204,(R Z7451 u92 92),Z3204,Z3204⟩⟩,⟨⟨Z1008,(R (R Z4789 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z5700,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,Z7023,Z2659,Z2659⟩,⟨Z3547,Z7628,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1170 23),(R (R Z4898 u8 8) u72 72),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R Z2072 u8 8),(R (R Z6254 u16 16) u92 92),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2837 u87 87),(R Z7249 u92 92),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z459,Z4224,Z459,Z459⟩,⟨Z1371,Z5309,Z1371,Z1371⟩,⟨(R u45 Z2307 45),Z6718,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3011 43),(R (R Z7362 u16 16) u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1590 23),Z5590,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2519 113),Z6938,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3258 u128 128),(R (R Z7500 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z1041 u92 92),(R (R Z4808 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1877,(R Z5777 u106 106),Z1877,Z1877⟩,⟨Z2676,(R Z7073 u30 30),Z2676,Z2676⟩,⟨Z3589,(R Z7656 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5213,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),(R (R Z7289 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4320,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1417,Z5362,Z1417,Z1417⟩,⟨(R u45 Z2330 45),(R Z6796 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3073 u64 64),Z7399,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z931,(R Z4688 u106 106),Z931,Z931⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5629,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z6964,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,(R (R Z7556 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1107,(R (R Z4839 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u109 Z1931 109),Z5830,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3639,(R Z7693 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z3992 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨(R u107 Z2226 107),Z6506,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),(R Z7312 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4448 u106 106),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u12 Z1433 12),Z5415,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6883 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3134 109),Z7426,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z992,(R (R Z4769 u8 8) u72 72),Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5667,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R (R Z7588 u30 30) u92 92),Z3464,Z3464⟩⟩,⟨⟨Z1134,(R (R Z4866 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1981,Z5962,Z1981,Z1981⟩,⟨Z2772,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2772,Z2772⟩,⟨Z3712,(R (R Z7739 u30 30) u92 92),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3773,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u23 Z1156 23),(R (R Z4886 u8 8) u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2048,Z6186,Z2048,Z2048⟩,⟨Z2804,(R Z7229 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4044 u8 8) u72 72),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1352,Z5290,Z1352,Z1352⟩,⟨(R u43 Z2247 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2985,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨Z774,(R Z4566 u106 106),Z774,Z774⟩,⟨(R u23 Z1577 23),Z5489,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2507 113),(R Z6919 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R Z7459 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1019,(R (R (R Z4793 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨(R u107 Z1828 107),Z5707,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z7031,Z2664,Z2664⟩,⟨Z3560,Z7635,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1205 23),(R (R Z4902 u8 8) u72 72),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2080,(R Z6286 u16 16),Z2080,Z2080⟩,⟨Z2841,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4236,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1397,Z5343,Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3031 107),(R (R Z7368 u16 16) u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1605,Z5596,Z1605,Z1605⟩,⟨(R u49 Z2523 49),Z6947,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,Z7508,Z3263,Z3263⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z4812 u8 8) u72 72),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1885,Z5781,Z1885,Z1885⟩,⟨Z2680,(R Z7097 u92 92),Z2680,Z2680⟩,⟨Z3613,Z7661,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3880,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5218,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2175,(R (R Z6448 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2872,(R Z7295 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),Z4340,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u12 Z1421 12),Z5379,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2334 45),(R Z6808 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3078 u64 64),Z7406,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z936,Z4701,Z936,Z936⟩,⟨Z1654,(R Z5640 u106 106),Z1654,Z1654⟩,⟨(R u113 Z2556 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,(R Z7569 u30 30),Z3433,Z3433⟩⟩,⟨⟨(R Z1119 u30 30),(R (R Z4844 u8 8) u72 72),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1950,(R Z5855 u106 106),Z1950,Z1950⟩,⟨Z2748,(R Z7174 u16 16),Z2748,Z2748⟩,⟨Z3671,(R Z7699 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4004 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5253,Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z7320 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4458,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z5437 u106 106),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6892 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 Z3145 109),Z7432,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z996,(R (R Z4775 u8 8) u72 72),Z996,Z996⟩,⟨Z1742,Z5672,Z1742,Z1742⟩,⟨Z2628,(R Z7001 u30 30),Z2628,Z2628⟩,⟨Z3489,(R Z7597 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z1138,(R (R (R Z4870 u8 8) u72 72) u106 106),Z1138,Z1138⟩,⟨Z1989,(R Z6040 u16 16),Z1989,Z1989⟩,⟨Z2776,(R Z7192 u92 92),Z2776,Z2776⟩,⟨Z3719,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29842 ok29842)
