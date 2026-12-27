import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s26643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314844) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 116011228626964) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 1062952875682791438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676901)) (node (node (lf 9731907719) (lf 9664200720) (lf 9731907719) (lf 9731907719)) (node (lf 11812520072) (lf 1004417077522071594) (lf 11812520072) (lf 11812520072)) (node (lf 112713566560397) (lf 93469226237994) (lf 112713566560397) (lf 112713566560397)) (lf 16577880243)) (node (node (lf 113809185431687) (lf 900806791725056030) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702993) (lf 1099009165123027054) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 9002803831672416895012) (lf 64327135043605) (lf 64327135043605)) (lf 3178773)) (node (node (lf 46731190542357) (lf 116562057658446) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 765699906978791436) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826971) (lf 1098981674983522352) (lf 1826971) (lf 1826971)) (lf 3359055))) (node (node (node (lf 1597579) (lf 13087637548) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 14966833312) (lf 105014166282383) (lf 105014166282383)) (node (lf 6912794631) (lf 87970863185940) (lf 6912794631) (lf 6912794631)) (lf 197919140249672)) (node (node (lf 2885787659) (lf 7822194189957278826520) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 1071979318672736304) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1071953479075741744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023543)) (node (node (lf 44533509398543) (lf 11543248940) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 801728703729385480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974937) (lf 1098981674178215972) (lf 974937) (lf 974937)) (lf 3408159)) (node (node (lf 954862087250813074) (lf 1004417075240370184) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 32439015923739) (lf 9002749775282748817420) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 1071954575231877170) (lf 6241755165) (lf 6241755165)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1335360) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 950357388916310052) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 103364025581588) (lf 110514274869385) (lf 110514274869385)) (lf 1941613)) (node (node (lf 24740957921293) (lf 116558433779736) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 14966833340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 12752224416) (lf 1712209) (lf 1712209)) (lf 16846315707)) (node (node (lf 114908697059465) (lf 12080382004) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 792708304966385672) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 9002812842170206535722) (lf 2023623) (lf 2023623)) (lf 3309873)) (node (node (lf 10671546503) (lf 122604942589964) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 8781532961585907662860) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 129755124301932) (lf 942181) (lf 942181)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 6346364587667236257808) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 122608164323366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 1062939682751217700) (lf 13893197963) (lf 13893197963)) (lf 131407344877774)) (node (node (lf 112711552835717) (lf 113254932676636) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 129756533604460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448465) (lf 6567788577942053109796) (lf 14027448465) (lf 14027448465)) (lf 3326211)) (node (node (lf 7674638256168252850312) (lf 927851479636181056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996881045) (lf 7674728314962298044424) (lf 103915996881045) (lf 103915996881045)) (node (lf 761931) (lf 846774598292095024) (lf 761931) (lf 761931)) (lf 3440961)) (node (node (lf 119307817394313) (lf 122608298344462) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819284126) (lf 855774098683625486) (lf 12819284126) (lf 12819284126)) (lf 1990851) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 109964249595932) (lf 155655) (lf 155655)) (node (lf 1279072873654468628) (lf 116009483894820) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377215173) (lf 882783599270068238) (lf 125908377215173) (lf 125908377215173)) (lf 1892455)) (node (node (lf 13490004103) (lf 116557896908816) (lf 13490004103) (lf 13490004103)) (node (lf 3020251147) (lf 1062972119015325738) (lf 3020251147) (lf 3020251147)) (node (lf 114912724033677) (lf 936842191719497770) (lf 114912724033677) (lf 114912724033677)) (lf 7852679253)) (node (node (lf 711647915559436422) (lf 109961766567966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879686289) (lf 846753704886501384) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 7674647265562168016932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326229)) (node (node (lf 83417800140907063963435012) (lf 1004379691844468744) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220161190) (lf 103364831576076) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 936846584397103154) (lf 2056395) (lf 2056395)) (lf 3424597))) (node (node (node (lf 1089541) (lf 100059853537315) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104910) (lf 14161281128) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 738671706507608084) (lf 13490512007) (lf 13490512007)) (lf 7315742763)) (node (node (lf 10403029131) (lf 810731502253277208) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 950367285460631602) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 882803394237464626) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023655)) (node (node (lf 44533509398537) (lf 116559775957036) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 936836692550746120) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038938879508502) (lf 9003083054849314373668) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3178789)) (node (node (lf 1237015) (lf 122606285062156) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 7674638245168773726220) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 114361826410552) (lf 1826911) (lf 1826911)) (lf 3228003))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 122608164306980) (lf 1351717) (lf 1351717)) (node (lf 972891882211819716) (lf 1098981673104474132) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906726093)) (node (node (lf 42334217805837) (lf 10603446300) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 114361826435152) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 129754989854828) (lf 53331750412361) (lf 53331750412361)) (lf 208915397509228)) (node (node (lf 97316510998665) (lf 112162400469046) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 7674647250169005228040) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 93465468141610) (lf 6510288981) (lf 6510288981)) (lf 3277107)) (node (node (lf 31337759285257) (lf 122606285078542) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 747685508603494414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942147) (lf 1071964476071067716) (lf 942147) (lf 942147)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 79169132396560) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 1098994318696153126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 792724804620124198) (lf 42336231399437) (lf 42336231399437)) (lf 1958065)) (node (node (lf 918828891648401546) (lf 13422362652) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288686631) (lf 134154580115572) (lf 3288686631) (lf 3288686631)) (node (lf 14027399313) (lf 7231889378995314442276) (lf 14027399313) (lf 14027399313)) (lf 3211529)) (node (node (lf 3422773267) (lf 13690830912) (lf 3422773267) (lf 3422773267)) (node (lf 846776247694688404) (lf 9002947931467330224136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007691) (lf 103365904629808) (lf 1007691) (lf 1007691)) (lf 3547567)) (node (node (lf 972861642219094152) (lf 1062965520066510862) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926222979120) (lf 846767998940528654) (lf 175926222979120) (lf 175926222979120)) (lf 7315726437) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 116009886548010) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 747685509006147604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047)) (node (node (lf 110511187370117) (lf 83567178907672) (lf 110511187370117) (lf 110511187370117)) (node (lf 129205167038635) (lf 103365904850992) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960629957) (lf 801737501433020464) (lf 130306960629957) (lf 130306960629957)) (lf 7852433461)) (node (node (lf 927828394321764486) (lf 116558836432926) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466419) (lf 846754804398145544) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 936838887815708708) (lf 134704470204565) (lf 134704470204565)) (lf 3522841)) (node (node (lf 117108257235091) (lf 1004396184519131144) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 87970326315020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1071960077353467954) (lf 6510321749) (lf 6510321749)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 4630585349) (lf 4630585349)) (node (lf 88521290481808) (lf 130856044986478) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486430125394151096454) (lf 765693304271880212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726091)) (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 14161510456) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967695) (lf 1098976176351641650) (lf 131405666967695) (lf 131405666967695)) (lf 2023669)) (node (node (lf 10035389090457605750792) (lf 100067638165556) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133602945163411) (lf 1098966279136378888) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023641) (lf 936852087726800934) (lf 2023641) (lf 2023641)) (lf 3309861)) (node (node (lf 3691241495) (lf 1004396184787566604) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648923) (lf 103363488710668) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 107759119401016) (lf 1827023) (lf 1827023)) (lf 3228009))) (node (node (node (lf 13221798021) (lf 13826023502) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 116009483436068) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 972891882211819656) (lf 792723705108496420) (lf 972891882211819656) (lf 972891882211819656)) (lf 15906676909)) (node (node (lf 81000834017453136196747268) (lf 819754091852234780) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812916909) (lf 129757338894444) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388905489) (lf 1062957274937262148) (lf 44535388905489) (lf 44535388905489)) (lf 208914994790492)) (node (node (lf 114910844559501) (lf 12214599734) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864341) (lf 104466222219272) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288921) (lf 882808892466692138) (lf 6510288921) (lf 6510288921)) (lf 3178809)) (node (node (lf 10330573028832560988168) (lf 1004393985898496014) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399665325) (lf 104464343220238) (lf 103916399665325) (lf 103916399665325)) (node (lf 1990885) (lf 129754989428840) (lf 1990885) (lf 1990885)) (lf 3309941))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 116009885696042) (lf 11879637157) (lf 11879637157)) (node (lf 59928820162573) (lf 882796797167697958) (lf 59928820162573) (lf 59928820162573)) (lf 15906513073)) (node (node (lf 43431850270727) (lf 14227767324) (lf 43431850270727) (lf 43431850270727)) (node (lf 7449485351) (lf 1071979320014913604) (lf 7449485351) (lf 7449485351)) (node (lf 942163) (lf 9002776810074652622884) (lf 942163) (lf 942163)) (lf 3244301)) (node (node (lf 12013707411) (lf 786496) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 6493893502061884063756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 1062946276330897456) (lf 1827037) (lf 1827037)) (lf 3260741)) (node (node (lf 2080612379) (lf 116009215361044) (lf 2080612379) (lf 2080612379)) (node (lf 614467) (lf 846773496498749454) (lf 614467) (lf 614467)) (lf 7852630117) (lf 878288798956634136)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 88521357615255) (lf 14966587448) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172895966150788) (lf 87970862792724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 197919140266084)) (node (node (lf 13490135177) (lf 83569326391320) (lf 13490135177) (lf 13490135177)) (node (lf 1053944578930204834) (lf 950367285326413872) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132676) (lf 882802294725836848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443547861)) (node (node (lf 26939175854093) (lf 7822230229749414133804) (lf 26939175854093) (lf 26939175854093)) (node (lf 63225610002451) (lf 738678308946083848) (lf 63225610002451) (lf 63225610002451)) (node (lf 9002984002601856041108) (lf 936852087592583204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3473693)) (node (node (lf 117110136316053) (lf 122608164077576) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 6493992581253686394892) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 8781532982476628590642) (lf 6241820749) (lf 6241820749)) (lf 3408225))) (node (node (node (lf 2483200005) (lf 109964249595968) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 1004393987374891044) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 801722101290909716) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787)) (node (node (lf 7453250302387237781643) (lf 109961363914776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 129756532932664) (lf 103915728511147) (lf 103915728511147)) (node (lf 8191291231262545068174) (lf 114359947362360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1007731)) (node (node (lf 97316511015053) (lf 7822338320538517733428) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 7674593206973476683784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728663) (lf 846773498377797674) (lf 1728663) (lf 1728663)) (lf 3244331)) (node (node (lf 10268893319) (lf 116011228561420) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 882808890453426188) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348688) (lf 130849266532408) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 786467) (lf 2617319431) (lf 2617319431)) (node (lf 15369347237) (lf 950352991003951142) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 104464611803172) (lf 13893214411) (lf 13893214411)) (lf 1957999)) (node (node (lf 112711552835723) (lf 100059853537308) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 122608701390916) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448525) (lf 129753110380648) (lf 14027448525) (lf 14027448525)) (lf 3252619)) (node (node (lf 6493974569610265067656) (lf 112162668904506) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702859460787) (lf 1062952875280138248) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368537) (lf 1071960076816597034) (lf 14564368537) (lf 14564368537)) (lf 3391803)) (node (node (lf 88520954929289) (lf 116008006647822) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309471) (lf 1071944681774759950) (lf 105015911309471) (lf 105015911309471)) (lf 1892515) (lf 3187075))) (node (node (node (lf 9740205143286557491204) (lf 100065222246416) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 122608298573866) (lf 96768164659336) (lf 96768164659336)) (node (lf 100344827939109294114947084) (lf 1071947981517602854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255332403)) (node (node (lf 5301854223) (lf 98966650126366) (lf 5301854223) (lf 5301854223)) (node (lf 7449436175) (lf 129757338239080) (lf 7449436175) (lf 7449436175)) (node (lf 1990867) (lf 7231916400593078714404) (lf 1990867) (lf 1990867)) (lf 3408145)) (node (node (lf 1220629) (lf 13422559304) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 8781289767206029213708) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810587) (lf 936852088397889584) (lf 1810587) (lf 1810587)) (lf 3424585)) (node (node (lf 3959676955) (lf 950352989795991572) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 103363622928398) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 13087473688))))) (node (node (node (node (node (lf 90117) (lf 100060054863900) (lf 90117) (lf 90117)) (node (lf 12550627467) (lf 1062965520469164052) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 1071960074937548814) (lf 117111747322053) (lf 117111747322053)) (lf 16443547845)) (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (node (lf 11812503688) (lf 116009886089258) (lf 11812503688) (lf 11812503688)) (node (lf 130305886871693) (lf 103365502828586) (lf 130305886871693) (lf 130305886871693)) (lf 16846315699)) (node (node (lf 113810124972175) (lf 918821190502973470) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477585) (lf 5239505895649074839560) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 801730897383931940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195157)) (node (node (lf 46732801155093) (lf 13825212494) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 792721504743063564) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 1098975073887125552) (lf 1728715) (lf 1728715)) (lf 3408207))) (node (node (node (lf 1335443) (lf 98966985769012) (lf 1335443) (lf 1335443)) (node (lf 105014032031887) (lf 116011631378500) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217785703672605851654) (lf 1062937482922655764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1925227)) (node (node (lf 2885804043) (lf 94568200896536) (lf 2885804043) (lf 2885804043)) (node (lf 26941055131685) (lf 122607492333618) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 1098975076840013872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986896951)) (node (node (lf 26939175837705) (lf 7527172396562072010796) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619602099) (lf 87970057486344) (lf 102816619602099) (lf 102816619602099)) (node (lf 729111) (lf 8781532974780047196196) (lf 729111) (lf 729111)) (lf 3473695)) (node (node (lf 7822230218758660702340) (lf 1062972116733624328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1414197357163462682) (lf 8781397853597086302220) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 761885) (lf 9003074055346641010738) (lf 761885) (lf 761885)) (lf 3539297))) (node (node (node (lf 11074084997) (lf 548928) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 1004400584444756004) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 936830091722686484) (lf 114912455614601) (lf 114912455614601)) (lf 7315742797)) (node (node (lf 42333143965709) (lf 10201333784) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 107764756668484) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 107764757299268) (lf 44535523156041) (lf 44535523156041)) (lf 16846250171)) (node (node (lf 97317584773263) (lf 102266795671606) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339638579221) (lf 846773496096096264) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 103365501976618) (lf 1630359) (lf 1630359)) (lf 3162419)) (node (node (lf 12282224791) (lf 1062972117002059788) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109995) (lf 8781587004781436207116) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 936856487249707076) (lf 876647) (lf 876647)) (lf 3162479))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 116011228774438) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 1071946882005975076) (lf 15772246155) (lf 15772246155)) (lf 1958125)) (node (node (lf 774698310208405636) (lf 6442975260) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 129757338910828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432137) (lf 6567806592340562624548) (lf 14027432137) (lf 14027432137)) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 954873077803057216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702859460773) (lf 936823496263729160) (lf 134702859460773) (lf 134702859460773)) (node (lf 1007709) (lf 7231925414389403238448) (lf 1007709) (lf 1007709)) (lf 3473729)) (node (node (lf 720660063086346376) (lf 950367283044712462) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926222979120) (lf 7231862345302922264590) (lf 175926222979120) (lf 175926222979120)) (lf 1990819) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 122606553661476) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111478853765) (lf 936826794798612494) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167)) (node (node (lf 84122371432581) (lf 9664462864) (lf 84122371432581) (lf 84122371432581)) (node (lf 7181131819) (lf 1071972721200316458) (lf 7181131819) (lf 7181131819)) (node (lf 130306960662733) (lf 93469226631210) (lf 130306960662733) (lf 130306960662733)) (lf 7852679221)) (node (node (lf 7600770206283894702214) (lf 112160789856286) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450157) (lf 7674476113383164837896) (lf 1450157) (lf 1450157)) (node (lf 134704738771093) (lf 8781451909986754379812) (lf 134704738771093) (lf 134704738771093)) (lf 3375385)) (node (node (lf 83418980840614172431630340) (lf 950337595827666952) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220161174) (lf 104464343203852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1663131) (lf 1098976173398360114) (lf 1663131) (lf 1663131)) (lf 3490133))) (node (node (node (lf 872488965) (lf 100066497396790) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 14966587496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 846766899831537684) (lf 15503843527) (lf 15503843527)) (lf 7449960491)) (node (node (lf 11476770955) (lf 98966247473176) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 950373882530496562) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 936846589766008882) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2023607)) (node (node (lf 10035244958226898321416) (lf 11543511084) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602810945683) (lf 87970057879560) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777875) (lf 846770199574429734) (lf 1777875) (lf 1777875)) (lf 3195173)) (node (node (lf 2080579607) (lf 1004392886252634124) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 801717703244398604) (lf 105016045559979) (lf 105016045559979)) (node (lf 794719) (lf 129754989428792) (lf 794719) (lf 794719)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 116011228758052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7969930299079227113608) (lf 7674728321559367811092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726061)) (node (node (lf 80999653353768227677749252) (lf 810742494416699420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 116012436914256) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523123217) (lf 130854501482606) (lf 44535523123217) (lf 44535523123217)) (lf 208915397509212)) (node (node (lf 114908697043081) (lf 113261912113206) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 9002812823478508863496) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385289) (lf 1062942977796014122) (lf 5973385289) (lf 5973385289)) (lf 3309875)) (node (node (lf 10330428896601853558792) (lf 950349690858405902) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 765699907113009166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 114361826607184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195253))) (node (node (node (lf 11208417415) (lf 927820693310242832) (lf 11208417415) (lf 11208417415)) (node (lf 12282290311) (lf 950356289807319082) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710733) (lf 801732003874881574) (lf 59928551710733) (lf 59928551710733)) (lf 16040730801)) (node (node (lf 918828891447050372) (lf 13690830876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686607) (lf 1004417079266902084) (lf 3288686607) (lf 3288686607)) (node (lf 941365585509941392) (lf 7674611236765148987428) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 82814444134824463330082835) (lf 113256140750912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1098981675319574692) (lf 720654015100207116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 614427) (lf 882802288551723056) (lf 614427) (lf 614427)) (lf 3178821)) (node (node (lf 972865490711134344) (lf 1062972117136277518) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 175926222979120) (lf 8707610878401625505806) (lf 175926222979120) (lf 175926222979120)) (lf 7852597349) (lf 1597475)))) (node (node (node (node (lf 1335429) (lf 900827138461597726) (lf 1335429) (lf 1335429)) (node (lf 1288081172555055126) (lf 122606956314666) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 7822338331541218279556) (lf 765699907515662356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015)) (node (node (lf 10268844169) (lf 900803493189877784) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498123) (lf 116011094638640) (lf 129204227498123) (lf 129204227498123)) (node (lf 121509793800333) (lf 96767761121328) (lf 121509793800333) (lf 121509793800333)) (lf 13724904574675183108148)) (node (node (lf 927828394254614662) (lf 10603986974) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 32439284441139) (lf 7674485120582419595272) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406084) (lf 1071946878650089508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375389)) (node (node (lf 117110136283283) (lf 1004399483054063624) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1062937482385784844) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1098981675117740082) (lf 6510321741) (lf 6510321741)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 10805821592) (lf 130856850292846) (lf 10805821592) (lf 10805821592)) (node (lf 1646665) (lf 846770198366470164) (lf 1646665) (lf 1646665)) (lf 15906726059)) (node (node (lf 13624270987) (lf 918817891968090136) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416781) (lf 116011630624824) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 12617777208) (lf 113813078204559) (lf 113813078204559)) (lf 2007257)) (node (node (lf 10035389090457605734408) (lf 102266661453876) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 846766899026231304) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777815) (lf 103365233934374) (lf 1777815) (lf 1777815)) (lf 3326245)) (node (node (lf 3691175943) (lf 1004399483322499084) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 76972793724940) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826975) (lf 1071964470836232248) (lf 1826975) (lf 1826975)) (lf 3260777))) (node (node (node (lf 7231862348606289805445) (lf 116561319559252) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044026257412) (lf 1062965521542905892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 972891882211803272) (lf 801730904363253796) (lf 972891882211803272) (lf 972891882211803272)) (lf 15906480301)) (node (node (lf 81000834017453136398098436) (lf 98960341893148) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304007577741) (lf 130856045215854) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395921) (lf 114359947558992) (lf 53331750395921) (lf 53331750395921)) (lf 3162371)) (node (node (lf 97317584773257) (lf 954865381221597242) (lf 97317584773257) (lf 97317584773257)) (node (lf 64324987297813) (lf 882808890184990728) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 936852087995236394) (lf 5973286937) (lf 5973286937)) (lf 3211577)) (node (node (lf 10330573028832560971784) (lf 950352989393338382) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685099188) (lf 882793497424855054) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 130854501073000) (lf 1925351) (lf 1925351)) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 6641602564839673528336) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532105) (lf 116011094589482) (lf 11208532105) (lf 11208532105)) (node (lf 59928551661581) (lf 936839992696242214) (lf 59928551661581) (lf 59928551661581)) (lf 1712305)) (node (node (lf 2080514063) (lf 786460) (lf 2080514063) (lf 2080514063)) (node (lf 7449485327) (lf 122609505992784) (lf 7449485327) (lf 7449485327)) (node (lf 679955) (lf 6567833613938326896676) (lf 679955) (lf 679955)) (lf 3293453)) (node (node (lf 12013723795) (lf 112163608428616) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 846754804666581004) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810643) (lf 1098975073886732336) (lf 1810643) (lf 1810643)) (lf 3293509)) (node (node (lf 1946378259) (lf 122606285127700) (lf 1946378259) (lf 1946378259)) (node (lf 1614019) (lf 7674638246268285353998) (lf 1614019) (lf 1614019)) (lf 7315693637) (lf 89620398735384)))) (node (node (node (node (lf 1597575) (lf 810742501865848876) (lf 1597575) (lf 1597575)) (node (lf 88521357615247) (lf 12617777235) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 103364831641620) (lf 1630279) (lf 1630279)) (lf 1621353597059760200)) (node (node (lf 7379382255801213173892) (lf 10200776728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 1004410480854859824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 936845490254381104) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547829)) (node (node (lf 44531361898509) (lf 98967589650476) (lf 44531361898509) (lf 44531361898509)) (node (lf 92484965266054652776169490) (lf 747685508200841224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002017000365523092) (lf 103365099716644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 117110136283269) (lf 122608298295304) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405154423445291032) (lf 6567779557548658819084) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 761941) (lf 936846586007912498) (lf 761941) (lf 761941)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 116561319460928) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 950352990869733412) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 846774596413046804) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155)) (node (node (lf 1155085) (lf 112160387203096) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 130856044576824) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 10738270264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1007723)) (node (node (lf 114908697059469) (lf 112162266251316) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 765686707202113544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827015) (lf 801734195918815274) (lf 1827015) (lf 1827015)) (lf 3260715)) (node (node (lf 12282175639) (lf 122608298328076) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610995) (lf 936852085981970444) (lf 138001528610995) (lf 138001528610995)) (node (lf 1585320401457315920) (lf 107764891746372) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 1335392) (lf 2617368583) (lf 2617368583)) (node (lf 12148056197) (lf 1004396186532397094) (lf 12148056197) (lf 12148056197)) (node (lf 15772262603) (lf 882795697656070180) (lf 15772262603) (lf 15772262603)) (lf 1648378493627318350)) (node (node (lf 95117487743109) (lf 12214255644) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 122609506697296) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858316945) (lf 134151156957288) (lf 114912858316945) (lf 114912858316945)) (lf 3285391)) (node (node (lf 7674566190327676371080) (lf 116560715481146) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517816152213) (lf 1071960074534895624) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777865) (lf 1098981674580869162) (lf 1777865) (lf 1777865)) (lf 3350935)) (node (node (lf 88520954912905) (lf 116011094360078) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844192414) (lf 6125057700878335901710) (lf 105015844192414) (lf 105015844192414)) (lf 1990891) (lf 3219847))) (node (node (node (lf 9740205143287027277830) (lf 102264245534736) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11812520100) (lf 950367284923760682) (lf 11812520100) (lf 11812520100)) (node (lf 114912724082885) (lf 1098969579281874982) (lf 114912724082885) (lf 114912724082885)) (lf 16577896691)) (node (node (lf 87420906365067) (lf 7822239229252087496734) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449403407) (lf 130856044576872) (lf 7449403407) (lf 7449403407)) (node (lf 1728659) (lf 7674638258362913259556) (lf 1728659) (lf 1728659)) (lf 3457297)) (node (node (lf 46730922074131) (lf 113263388508236) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512781245968597014) (lf 720657313635139596) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1827027) (lf 103365905023024) (lf 1827027) (lf 1827027)) (lf 3391821)) (node (node (lf 10671579283) (lf 950357387842568212) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 882808890587643918) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 107212987154460))))) (node (node (node (node (node (lf 155653) (lf 107214597963804) (lf 155653) (lf 155653)) (node (lf 1279038238836817932) (lf 1071972719723921428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 1098981672701820942) (lf 125907840344261) (lf 125907840344261)) (lf 16443547813)) (node (node (lf 10268778631) (lf 112159850332176) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 122606955855914) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 104465014456362) (lf 121510062301381) (lf 121510062301381)) (lf 9224480056519836713138)) (node (node (lf 113810124955787) (lf 10603724830) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605713) (lf 720652915320127496) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 846774597486788644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3277077)) (node (node (lf 46731190509573) (lf 14227865684) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322663) (lf 801728703997820940) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 8781713125362212110384) (lf 2056403) (lf 2056403)) (lf 3457359))) (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 122608701145156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 1098966279941685268) (lf 13893181639) (lf 13893181639)) (lf 7449976939)) (node (node (lf 5033517067) (lf 7379508360984463310872) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 116011094655026) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 97867272749106) (lf 1695823) (lf 1695823)) (lf 7986798647)) (node (node (lf 44531361882121) (lf 7822338316140471222316) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617462112403) (lf 103364831543304) (lf 100617462112403) (lf 100617462112403)) (node (lf 680007) (lf 8781587017975575740452) (lf 680007) (lf 680007)) (lf 3490079)) (node (node (lf 954862087049461892) (lf 1004380791624548364) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414197357163397146) (lf 846770197829599244) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 14832804045) (lf 9003083062545895768114) (lf 14832804045) (lf 14832804045)) (lf 3162467))) (node (node (node (lf 13221568645) (lf 1597504) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 116009483042852) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 1098959680723943444) (lf 114912455598217) (lf 114912455598217)) (lf 7315497005)) (node (node (lf 42334217707533) (lf 900806791724777500) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059277) (lf 116011631607876) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 114361827065936) (lf 53331750412365) (lf 53331750412365)) (lf 138004951548090)) (node (node (lf 114909770817679) (lf 12214337590) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864371) (lf 7674638242969750470664) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 882798990016839722) (lf 2023575) (lf 2023575)) (lf 3195187)) (node (node (lf 12282159239) (lf 1071979316256817164) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 846758103335731214) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 107764756840516) (lf 942183) (lf 942183)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 711647907975233552) (lf 10134610055) (lf 10134610055)) (node (lf 3691307015) (lf 122608298541094) (lf 3691307015) (lf 3691307015)) (node (lf 1679437) (lf 1098968479770247204) (lf 1679437) (lf 1679437)) (lf 16040960209)) (node (node (lf 918813498284261508) (lf 524316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 130856045232238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724066449) (lf 765702100364902436) (lf 114912724066449) (lf 114912724066449)) (lf 3547567)) (node (node (lf 1204243) (lf 109957605818432) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 8707800026287440527368) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 801737497674924080) (lf 761883) (lf 761883)) (lf 3506497)) (node (node (lf 7969714099905612644488) (lf 1004417075643023374) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 21475369016) (lf 7674584203072756809742) (lf 21475369016) (lf 21475369016)) (lf 8929278100447367282850) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 13087014940) (lf 1106053) (lf 1106053)) (node (lf 1279072873654419468) (lf 116009618112550) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377247941) (lf 8781713106670514438158) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535)) (node (node (lf 9731907717) (lf 810731499300290584) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 1071979318270083114) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510062301325) (lf 1062942981286101034) (lf 121510062301325) (lf 121510062301325)) (lf 7852564565)) (node (node (lf 927820697673220230) (lf 113260301500446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 720654014831771656) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206597) (lf 9002812838871671652388) (lf 134705007206597) (lf 134705007206597)) (lf 3408153)) (node (node (lf 83418980840616371454885892) (lf 1004393985495842824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 882793497290637324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 103366039240754) (lf 2056347) (lf 2056347)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 100060054945846) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 129756533358700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 7674584206371291693076) (lf 13893165191) (lf 13893165191)) (lf 16040960235)) (node (node (lf 13624254603) (lf 819738701508034584) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 1062965522482430002) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 97867273142322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880247)) (node (node (lf 10035389073414974177288) (lf 7379517383576880857140) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 1062937482117349384) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827033) (lf 846773498109362214) (lf 1827033) (lf 1827033)) (lf 3227941)) (node (node (lf 3691192343) (lf 1004393985764278284) (lf 3691192343) (lf 3691192343)) (node (lf 138001528627387) (lf 801717706465624076) (lf 138001528627387) (lf 138001528627387)) (node (lf 778319) (lf 130854501072952) (lf 778319) (lf 778319)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 13691543628) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599370608674) (lf 122608298524708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 936859236700815496) (lf 747687708834709540) (lf 936859236700815496) (lf 936859236700815496)) (lf 130307900154029)) (node (node (lf 81000834017446539126980612) (lf 954857684640038940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 14161510504) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 134153036365940) (lf 53331750412305) (lf 53331750412305)) (lf 208915397443676)) (node (node (lf 97317584773261) (lf 954863183003811894) (lf 97317584773261) (lf 97317584773261)) (node (lf 31339638464533) (lf 103363220275208) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385241) (lf 1098971775351849002) (lf 5973385241) (lf 5973385241)) (lf 3326259)) (node (node (lf 10330573011789929414664) (lf 1004392886386851854) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 792721504877281294) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892581) (lf 1062963873886077008) (lf 1892581) (lf 1892581)) (lf 3228021))) (node (node (node (lf 13356032135) (lf 9663905808) (lf 13356032135) (lf 13356032135)) (node (lf 15503646887) (lf 1004399485335765034) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162629) (lf 91270202982438) (lf 59928820162629) (lf 59928820162629)) (lf 1941713)) (node (node (lf 918828891648401540) (lf 113256140750876) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485355) (lf 122608700686404) (lf 7449485355) (lf 7449485355)) (node (lf 696403) (lf 765702103586127908) (lf 696403) (lf 696403)) (lf 3326217)) (node (node (lf 10134659219) (lf 13825065024) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 6051171644292049518604) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1007643) (lf 936845484885475376) (lf 1007643) (lf 1007643)) (lf 3195205)) (node (node (lf 972865490711117960) (lf 1071972719321268238) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 565315) (lf 846770197963816974) (lf 565315) (lf 565315)) (lf 7047258181) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 1288081172555055118) (lf 122607358967856) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8412634141899923931268) (lf 792721505279934484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959)) (node (node (lf 110511187435657) (lf 918817891967795224) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167022219) (lf 122608164405296) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886822541) (lf 103365905481776) (lf 130305886822541) (lf 130305886822541)) (lf 16443662549)) (node (node (lf 1187857) (lf 810742495222071340) (lf 1187857) (lf 1187857)) (node (lf 30240126951443) (lf 720657313366704136) (lf 30240126951443) (lf 30240126951443)) (node (lf 8117540287063797563540) (lf 1098968476816965668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3391773)) (node (node (lf 99516071190661) (lf 116007603994632) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 1098966279404814348) (lf 31339772813337) (lf 31339772813337)) (node (lf 794717) (lf 1098982774629367858) (lf 794717) (lf 794717)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (node (lf 10805821584) (lf 134154579869812) (lf 10805821584) (lf 10805821584)) (node (lf 57729796874309) (lf 792714902036152340) (lf 57729796874309) (lf 57729796874309)) (lf 16846282987)) (node (node (lf 11476885643) (lf 927825091357048856) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 116012436029496) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 12751994936) (lf 131405532684431) (lf 131405532684431)) (lf 16510779608)) (node (node (lf 79724190736521) (lf 12080119860) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 7674584199774221926408) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728711) (lf 1062952877293404198) (lf 1728711) (lf 1728711)) (lf 3162407)) (node (node (lf 10268893331) (lf 116011094343692) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 1098955282677432332) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 114356189265976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309929))) (node (node (node (lf 1105927) (lf 14228414548) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 1071972720797663268) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 90170691354660) (lf 1663051) (lf 1663051)) (lf 130307497500845)) (node (node (lf 95117487743115) (lf 927840484519739420) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 130856850522222) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750363153) (lf 1062963872007028816) (lf 53331750363153) (lf 53331750363153)) (lf 3187075)) (node (node (lf 114909770817673) (lf 12482773050) (lf 114909770817673) (lf 114909770817673)) (node (lf 103915996995749) (lf 936852085713534984) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368585) (lf 103365502369834) (lf 14564368585) (lf 14564368585)) (lf 3277113)) (node (node (lf 88520954929301) (lf 1004396184921784334) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685099180) (lf 87970460532750) (lf 12685099180) (lf 12685099180)) (node (lf 1990887) (lf 1071986466303623276) (lf 1990887) (lf 1990887)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 94567664025616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 122608164356138) (lf 11879637129) (lf 11879637129)) (node (lf 100344827939109294114947140) (lf 91270203375654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130857723101360)) (node (node (lf 43432789811215) (lf 94568603549726) (lf 43432789811215) (lf 43432789811215)) (node (lf 2886000655) (lf 1062972121565462608) (lf 2886000655) (lf 2886000655)) (node (lf 1745107) (lf 792723698129174564) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 12013756563) (lf 113263120072776) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 7674485122781442850828) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 104466222546992) (lf 1810635) (lf 1810635)) (lf 3342661)) (node (node (lf 1946378251) (lf 950349691261059092) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 8707655914397899292686) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 900827138058944536)))) (node (node (node (node (lf 1204363) (lf 819749694678155308) (lf 1204363) (lf 1204363)) (node (lf 105014166282395) (lf 14161510560) (lf 105014166282395) (lf 105014166282395)) (node (lf 5302198343) (lf 104464343269396) (lf 5302198343) (lf 5302198343)) (lf 1621353597059760200)) (node (node (lf 1138699) (lf 7822131139562495524888) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1004417077924724784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 96767761514544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443416757)) (node (node (lf 26939175854089) (lf 100067101294636) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319406406334308386) (lf 765699906710355976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729171) (lf 1062952877159186468) (lf 729171) (lf 729171)) (lf 3522845)) (node (node (lf 810731505810817156) (lf 1004410478170505224) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405158271937314840) (lf 846766899294666764) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6241820701) (lf 8781587025672157134898) (lf 6241820701) (lf 6241820701)) (lf 3473761))) (node (node (node (lf 4630814725) (lf 10939531328) (lf 4630814725) (lf 4630814725)) (node (lf 352291) (lf 1004396186398179364) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 7674647256766074994708) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15772246187)) (node (node (lf 15944059559947) (lf 113259898847256) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577771) (lf 134154579509304) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125265038) (lf 129753110380600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1007675)) (node (node (lf 88520417992841) (lf 113261777895476) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 846770197561163784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023647) (lf 7231925411090868355114) (lf 2023647) (lf 2023647)) (lf 3211569)) (node (node (lf 10671546515) (lf 1004410478438940684) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 103363489103884) (lf 105015911211163) (lf 105015911211163)) (node (lf 843877) (lf 114361961513040) (lf 843877) (lf 843877)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 786499) (lf 9597689991) (lf 9597689991)) (node (lf 15369412773) (lf 116009617260582) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 936838893184614436) (lf 13758980235) (lf 13758980235)) (lf 16040943823)) (node (node (lf 112709673787525) (lf 12482723868) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 14161526888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448521) (lf 1071986464424575084) (lf 14027448521) (lf 14027448521)) (lf 3293443)) (node (node (lf 7674638247921714299016) (lf 12483035194) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573477) (lf 1098981672299167752) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 1098971775352242218) (lf 14564270233) (lf 14564270233)) (lf 3375425)) (node (node (lf 119307817394325) (lf 122608164126734) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819316918) (lf 6567779558648170446862) (lf 12819316918) (lf 12819316918)) (lf 1925315) (lf 3375485))) (node (node (node (lf 9740205143287027277828) (lf 927820693310537744) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96768164659336) (lf 1004410480452206634) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082829) (lf 792727003643379754) (lf 114912724082829) (lf 114912724082829)) (lf 16846332147)) (node (node (lf 113809185431691) (lf 100066161770526) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 1071986467847127148) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 792723701350400036) (lf 1744981) (lf 1744981)) (lf 3522833)) (node (node (lf 46731190509587) (lf 116561923440716) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512780695877238806) (lf 738678309214519308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827019) (lf 1062952877964492848) (lf 1827019) (lf 1827019)) (lf 3457357)) (node (node (lf 10671579275) (lf 116008409301012) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 936852086116188174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 98960543219740))))) (node (node (node (node (node (lf 90119) (lf 10939269148) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 1098994317488193556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 7674728318260832927758) (lf 112713432342661) (lf 112713432342661)) (lf 15369543845)) (node (node (lf 110511187370119) (lf 113259361976336) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959791659) (lf 1062965521945559082) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 882798996190953514) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 113810124955783) (lf 7822320294045380313118) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369129474381414416) (lf 6493884492663606050824) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762974726248130400632852) (lf 855781796741529636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293461)) (node (node (lf 46732801187861) (lf 14966816851) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 87970325921804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728667) (lf 103366038847538) (lf 1728667) (lf 1728667)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 122609506451536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 6567779561946705330196) (lf 15503794375) (lf 15503794375)) (lf 7315742795)) (node (node (lf 9597722763) (lf 7527082313574408159256) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416811) (lf 116011228872754) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 103366039699506) (lf 61028331806735) (lf 61028331806735)) (lf 2023667)) (node (node (lf 44533509398541) (lf 112161729380396) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 104464343171080) (lf 133602945179827) (lf 133602945179827)) (node (lf 581655) (lf 1071946878650482724) (lf 581655) (lf 581655)) (lf 3522847)) (node (node (lf 954862087250813060) (lf 116009215295500) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104749883086422042) (lf 846773496364531724) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832795852) (lf 12752224312) (lf 14832795852) (lf 14832795852)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 954873085252239432) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 116011094540324) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 936852086518841364) (lf 119310502109321) (lf 119310502109321)) (lf 13429720636300764741676)) (node (node (lf 42333143932933) (lf 927828389891653660) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304812884139) (lf 122608701374532) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523155985) (lf 12617777256) (lf 44535523155985) (lf 44535523155985)) (lf 8255348845)) (node (node (lf 88520417976457) (lf 109963377180726) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 846774595607740424) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 936842186350592042) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227955)) (node (node (lf 1253401) (lf 950340894765252622) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 738678309348737038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 1062957276816310340) (lf 942187) (lf 942187)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 810727101253779472) (lf 11208351879) (lf 11208351879)) (node (lf 6912663591) (lf 1062965521677123622) (lf 6912663591) (lf 6912663591)) (node (lf 59928551710789) (lf 765703206855852070) (lf 59928551710789) (lf 59928551710789)) (lf 1958097)) (node (node (lf 7527046280383705464964) (lf 918844280247222300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 130856850538606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 846770199440212004) (lf 14027432081) (lf 14027432081)) (lf 3178761)) (node (node (lf 3422724115) (lf 13422362688) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 8781587002582412951560) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 9002812845468741419056) (lf 778267) (lf 778267)) (lf 3522881)) (node (node (lf 972865490711134356) (lf 116008007041038) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 21475369008) (lf 738668411193950222) (lf 21475369008) (lf 21475369008)) (lf 1876069) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 1335324) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 122606687879206) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 738678309751390228) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527)) (node (node (lf 10268778629) (lf 819738698689249304) (lf 10268778629) (lf 10268778629)) (node (lf 102815948431499) (lf 1098994318964588586) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323533) (lf 1098971778305130538) (lf 130306155323533) (lf 130306155323533)) (lf 7852564533)) (node (node (lf 927828394321764490) (lf 954849988864278558) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450129) (lf 6493893499862860808200) (lf 1450129) (lf 1450129)) (node (lf 134705007206549) (lf 103365099323428) (lf 134705007206549) (lf 134705007206549)) (lf 3424537)) (node (node (lf 99516071190675) (lf 950352988990685192) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220062870) (lf 936836692819181580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956932425629850) (lf 1062952878098710578) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 900827140072210486) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 129757338665068) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503777927) (lf 9002749779680795328532) (lf 15503777927) (lf 15503777927)) (lf 16846266603)) (node (node (lf 10403045515) (lf 100065759117336) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 1071972721737187378) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 1062947379332612146) (lf 114912858267791) (lf 114912858267791)) (lf 16577781943)) (node (node (lf 10035389090457605750796) (lf 7527091336166825705524) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 1071944681372106760) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777863) (lf 8707655927592038826022) (lf 1777863) (lf 1777863)) (lf 3260709)) (node (node (lf 2080563207) (lf 950352989259120652) (lf 2080563207) (lf 2080563207)) (node (lf 103916399648939) (lf 9002812825677532119052) (lf 103916399648939) (lf 103916399648939)) (node (lf 778271) (lf 134153036005432) (lf 778271) (lf 778271)) (lf 3211625))) (node (node (node (lf 13221666949) (lf 13691805772) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 950367284521107492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 972888033719779464) (lf 765702107344224292) (lf 972888033719779464) (lf 972888033719779464)) (lf 15906676941)) (node (node (lf 81000834017453136398098442) (lf 11543085084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915728511117) (lf 129756533588076) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750395977) (lf 134153170583668) (lf 53331750395977) (lf 53331750395977)) (lf 1711434936395595868)) (node (node (lf 114909770817677) (lf 116560447045686) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864357) (lf 936823494652919816) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288969) (lf 104466222497834) (lf 6510288969) (lf 6510288969)) (lf 3359031)) (node (node (lf 10330573028832560988180) (lf 950350790370050062) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227823600260169882) (lf 103364831592462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 1071971073140834384) (lf 1925349) (lf 1925349)) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 711647910256951312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 950357389318963242) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 103365234393126) (lf 44535388872717) (lf 44535388872717)) (lf 1941681)) (node (node (lf 1171471) (lf 13825064988) (lf 1171471) (lf 1171471)) (node (lf 3288653839) (lf 1071972722945146948) (lf 3288653839) (lf 3288653839)) (node (lf 680003) (lf 8781415881189735350308) (lf 680003) (lf 680003)) (lf 3195149)) (node (node (lf 10403094675) (lf 14227767360) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 6124958620587021942796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584825608356753915930) (lf 96764003024944) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3227973)) (node (node (lf 1269787) (lf 1071979316391034894) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 792711603501269006) (lf 581699) (lf 581699)) (lf 7047258149) (lf 13087408144)))) (node (node (node (node (lf 1138823) (lf 107212987695134) (lf 1138823) (lf 1138823)) (node (lf 1288081172555022350) (lf 122607493185586) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412670170696942895236) (lf 801728704534691860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365720617126)) (node (node (lf 13490069641) (lf 927825091356753944) (lf 13490069641) (lf 13490069641)) (node (lf 837764100167843978) (lf 122608298623024) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629901) (lf 104465417109552) (lf 130306960629901) (lf 130306960629901)) (lf 16443662517)) (node (node (lf 9346855575561) (lf 7527082324569524437036) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 7674512142180183867400) (lf 63225878470707) (lf 63225878470707)) (node (lf 9003002018649834406036) (lf 882808892064038948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3440925)) (node (node (lf 117108257235077) (lf 116011094310920) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558553) (lf 6272631652368769122316) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 882803390479368242) (lf 6510321693) (lf 6510321693)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 13087752250) (lf 4630618117) (lf 4630618117)) (node (lf 10805772432) (lf 950350791846445092) (lf 10805772432) (lf 10805772432)) (node (lf 44535120437257) (lf 846773496901402644) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819)) (node (node (lf 13624500363) (lf 10201071640) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 14160822328) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 107762877497400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056315)) (node (node (lf 88520417992845) (lf 109963242962996) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273753084066) (lf 846767998537875464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023635) (lf 8781713119864653971494) (lf 2023635) (lf 2023635)) (lf 3162411)) (node (node (lf 10671562903) (lf 122608164110348) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393259) (lf 104466222252044) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585320401457348696) (lf 1071971067906097208) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (node (lf 11611185285) (lf 1071979317867429924) (lf 11611185285) (lf 11611185285)) (node (lf 5302231115) (lf 103365100175396) (lf 5302231115) (lf 5302231115)) (lf 1067481769849749676)) (node (node (lf 112709673787531) (lf 12080021532) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 116011631624260) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858317001) (lf 1098992669026058320) (lf 114912858317001) (lf 114912858317001)) (lf 3227907)) (node (node (lf 114910844690577) (lf 109963645616186) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996995733) (lf 103363220668424) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777877) (lf 1062952877561839658) (lf 1777877) (lf 1777877)) (lf 3359035)) (node (node (lf 84122774184073) (lf 1004399483456716814) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685050028) (lf 1062937482520002574) (lf 12685050028) (lf 12685050028)) (node (lf 1892547) (lf 1099009158747635816) (lf 1892547) (lf 1892547)) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 98965710602256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 116011228807210) (lf 11879620745) (lf 11879620745)) (node (lf 100344237589254090412032012) (lf 1062940782262845478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679219)) (node (node (lf 5301739535) (lf 7822230222052832739358) (lf 5301739535) (lf 5301739535)) (node (lf 7449436199) (lf 1071979320820219984) (lf 7449436199) (lf 7449436199)) (node (lf 1728707) (lf 846773497975144484) (lf 1728707) (lf 1728707)) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 639588119879991308) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 882808892869345328) (lf 2056413) (lf 2056413)) (lf 3293511)) (node (node (lf 3959660571) (lf 950350790772703252) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 9002812826777043746830) (lf 1663171) (lf 1663171)) (lf 7852564549) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 105014166282391) (lf 14966816928) (lf 105014166282391) (lf 105014166282391)) (node (lf 6912860231) (lf 936836693356052500) (lf 6912860231) (lf 6912860231)) (lf 197919140266056)) (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (node (lf 1053944578863022218) (lf 1062972119417978928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132620) (lf 1062946279820984368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1103514964915290292)) (node (node (lf 44531361898505) (lf 102266124582956) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 792721504474628104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729159) (lf 1071960076413943844) (lf 729159) (lf 729159)) (lf 3359007)) (node (node (lf 954846693886673028) (lf 950373879711924232) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1531963) (lf 8781388846397831544844) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 9002947954557074407474) (lf 761933) (lf 761933)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 524323) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1004399484933111844) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 9002812830075578630164) (lf 114912455614661) (lf 114912455614661)) (lf 9224444023324234301610)) (node (node (lf 15944059559941) (lf 954846690329395224) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059301) (lf 14161526972) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 134151156957240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255266875)) (node (node (lf 97316511015049) (lf 116560312827956) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 7674611221371986198536) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 801734199140040746) (lf 1826967) (lf 1826967)) (lf 3244337)) (node (node (lf 12282159251) (lf 1004417075508805644) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610987) (lf 1062952875548573708) (lf 138001528610987) (lf 138001528610987)) (node (lf 876645) (lf 12752224360) (lf 876645) (lf 876645)) (lf 3309933))) (node (node (node (lf 10134560903) (lf 1597536) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 116011094556710) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772278987) (lf 90170691747876) (lf 15772278987) (lf 15772278987)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 112155286831132) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 14966833256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858284177) (lf 1099008062188847212) (lf 114912858284177) (lf 114912858284177)) (lf 3318163)) (node (node (lf 7674638256168252850316) (lf 918844280247222336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322573461) (lf 936853185225162760) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777817) (lf 801737494453698608) (lf 1777817) (lf 1777817)) (lf 3408193)) (node (node (lf 119307280490633) (lf 116011228577806) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819316894) (lf 846766899428884494) (lf 12819316894) (lf 12819316894)) (lf 1925283) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 79171280175120) (lf 84122371432583) (lf 84122371432583)) (node (lf 11141415048) (lf 950373881993625642) (lf 11141415048) (lf 11141415048)) (node (lf 130305886871749) (lf 801734202898137130) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 87420906365063) (lf 102265185058846) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477613) (lf 1071986468652433516) (lf 4362477613) (lf 4362477613)) (node (lf 64327672045589) (lf 8781442902787499622436) (lf 64327672045589) (lf 64327672045589)) (lf 3358995)) (node (node (lf 29139004497941) (lf 13690994764) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 747685508469276684) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 1071960077219250224) (lf 2056415) (lf 2056415)) (lf 3490125)) (node (node (lf 12550660251) (lf 116011094409236) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 103363623321614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 100059182293020))))))
set_option maxRecDepth 524288 in
private def p26643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef21dbc2a1078e2c5c1c18241076e2c2c024826106c60d545b48b491bbe389c232849516c217dc22984909c4f0f1c58b8049048209841b18b691bbe0d8c5b48355169219dc1c186570c5a2d9c5b185eb0d26389c3e587db0f5d377e27e850116c210661f98495083112461f685f70a0210021dbc2a1078e2c5c1658b4504820a9459f8633076e2da41b18e5d05350f1e120804d06c209821dbc2a105962d141528b3f048218cc1e38383133e26846ef826106aa2d2471a8b610cae0edc23fc49108fe163a1dbc63304820edc14c4e398daa1d0c18f4e3585420fb471a4ddf85962d141528b3f05420e0c120800f00a2377c14e8b6116920e7c1f685f70a0208fc33b816706421d0c36a87010ed6063406484009c6b195c2fb850108ca114c20047118fb21d0a372c1d10dca1c425a7c589093d1f3e1f984188e7b01b42a346db8f8a1f3a229c6770ee21b6c3e78692870b1f6c39e43839c72114c1cf833f04820e0c5a78e531692142c5b483510709142e1208e34870b2c5c026817104c2174419d4383969e0e0c5a48e551c72114c1cf833f059609041c28b6906a22c5c0b88e5a870b39541c18b491c72114c1cf833f0596090433f8e59066d0e0e5a7834516d20d0c58b8e55167e2d7c12c833f05962d14120899f1342387417582ed16262d9c033861304de0e0c1c2850b0d3e267c4d085db0cc21acc733c4b50a8d1f0637187c09ccb1f6439a4e39847a2cfc72a823f169208f471c8b3e9cc702842398e2b051939863dc86469cbb0a841658b450482003c0558261161618041598b6488a7114c5a48e5d05422d3c729c33f04820d0c1a28b171ca62da272ec45316920cfc1208e5d167e2d3c5b18343068a2d5458b8b69009a181413082d505ae2c2c5b280a10bd218a414687370daa1ee43238e5f88ca11cc7068b609cbb2d3c19f824106860d145aa8b1716d20afc729c04d0c0a0982285c50b0a22151c2268e1b87ea01a425a86110861114e19f82cb0482114c58b804d02e2394c13085d11bba396470d8b5e9ca739747298b548c6318bc318858e9cbb39542298b1702e20cfc16582411cb70cd472cce1d06fe2d7a72bc1c5071d114e2298b3f1c72395615f8b549c730cfc1208e390b9e17445aa83af0676007414e4e39867e0904130800f002238e419d85db0539377e0248b0b001e0b2c5a2824105662d545b283af1bbd2ce612086050cfe0984008833888a7114c1508b5505aa0b5c5858b65014218a414687370daa1eb43dc8b630bd2191c232847316c2392c219861e88a72d3c1a88b5516d20cfc1208e54859709041658b4f08a62c5c59c833f06860d445a48b5516d239563028261002238f4729c3a916bd2ce61388b389ca31ce41464e4f8c660a6a726c16706351d2636d874896732d7c59c8b690cde2d545b28605059609041b18261001e01240288b0b16c212742398917055a2cfc1d582968ea31d0c3ec87509c5309041aa8e289c970fcc02886070829392627e850116c2390e1f980510c0e105a6efc63305392ce659c82cb1bbe2d245aa8e3386aa0f5a718c5570a311c1e3d686188dbf062c36f87069c5f1f6439b4ddf969e0ddc11d867708a62c5c0b3831f0e861b543d68b630bd624be306861888a7114c3378b648e8b1f6c3a244539c86114a004c23f06ee0022229c453161601341658271167224bc59f8ddf01c605345944ddf814e38ba497c2cb0482377c2298b0b094702ac14d44538c82013416582410176128c59f8e4304c238cc2e886070c0a09c45b0849d16aa11cc7188b4f16722d241bb8e49125d00262298009063d3926355838d1c8f14cc35a4e45802e0a6a251c2ad0946390e1b08b54894702ec320804d05962d3c12082610ba2181c302827116c22da42398b55093a245c1a28b4902e2377419d86ab07521ad4299838e893b128c2ba849c85970b2c5aa4e4188ba127a71fc55d08a11efe3df86f38f2a1bca3b7c6f10faa1dba71ec67f067538ee3de872d8faa1cb271bc5f50072094a719ce33162e38dc5a74e39875e2d5271bc34306a22d545a48b69075e38d6302867f067600441304e33809a09842e88605169e2da41a28b55169238c61d78171067538be17a8b128f531b643d485ca9c5b18e414d4e2b8c8e1cdc3ec87b89c530ea419a8337002217441304e2786c62d8c5b485eb1c4b182c30c41118fd21c7a087c10f002e0442711c0b70b1d38860588633053d387e309862d0cc1387659c8b4505d22cfa54dc0ab0576038a54cca9b1532151a4dcc9b91376151a70dc24707720cec2ed82989c3318ec14d4e17879a385636186c10bc9384e6f7822d1c2307f40134e0f884e10a413744538c1a09a2226c4530a5e1132706c3f30a22180c20c4e0b8c6e18d42c74e098aba07a2703c55d03d538163cc86218fc21e1a30fc6210b7a187a701c1fd017138063c487d70e2d37fe38a8dfd8fc21e626fdc45708ed37e60cc81e89bef16c4212845909ae12e26fac639053d1c2e38f87e90e1537ce2af81ea9be307dc1d141ed878e0a741db858e83c707b429981e2878f0ed405a829c878b0f1c2c683c49bdf06f40fd822c9bdb16bc0f88de49bd707fc1134de987260c4c1bc4de78b5615242c885b69bcb06c41094de38b26134c23b4de1815202b42c74ddf8bbe173c02682609bbb05c419c4ddb8472093a6ecc04701c9) (q (ReplayFast.packedGroup 6 0x6ec0f447898d96061c3c44e5b8b56396a77dc0fb01fe009a38fc7e90e3e3792737c5a31cdd16de2d585b69df316bc0d582129def16740c08e9c9c0305e475247798fae1de2282c4ed03023a7470085049deb3ac40e5470f8e1e1f5c3b083e48ed33bb41f1471d8ed21c723a3c7d50e8d3bce06e80269de313b42824eef8186082a3c3c1810f0d3bb638a875e9cdf061c7374eeb830e0822774c34b04113b9e3a586dd80161e5436e4ee58b2e07c4393c5af0e4d38b61228e2c9dc713b40bc85069bcb16bc6f24e4f8a86079237ec7690df91e063f4878083a7091472741cb83a6148c0e54ee18ada158c1044edf9d5e1d8276ec4cd0b2e16ac22b8edb0dee1bec3f487c70f021e74255851f0b690dee291852106f5144e27a85129db7030c263812e9c5313d47144ed9836e16cc117822503d6079c07d818f1d853b5e0c082089ca716bc7294e5d8b5e0c0c0798e5d07cd3b563ef875e8327066c0c980269da716cc0e181ff04593b460fb8eb69d9f11642c743898b1612821c3c3870a8a0e22766c71b0f421f92765c1bb1d9315640f34e7b8b6639ea763c5590a2d3b1604a8e069d87022c03f80268eb31f843ac474f8fd21d3a1f4ce8107d11d9e3b487668f0b1f1c3c24ec180e6074275fc1f10b5e165c2db87970fd21c7c6f24313862637c275ec4f90b1d3aee6f080269d73138425e4eb782fe082275ac073039939de2a784d50b69396e2cb8e768f3f1d743b287e90f421c7c3cf8e5a8e4f39dc0d587a304261da43934eb38b2e154473b81cf1d631e6c757c7d70e1d3ab635486a70bc93aae3ae87650fd21e8438f879f042615942db4e539ca6084a745ce8b0e3d39fe023819d003a03aa718c4f51c611c963928e7f07cd3aa617c8d7e8a2f13d42d285169d4f36a41a68d189d4b13d428b45138806144a751c1b10fc539763b28e5d04293a8627a85129d3f1e843cf433582e20cd274ec1f7041139260f881ab1c92084a385c70b039d3a6e0d587e29d3310a42a34e9786060f9a74ac39707c93a4e18183e28d2f1a5c34d85e49d230604737c4ed1cdd3a3e35e86ca9d1b157c0f34e8b8fd21e5a744c55f1cd53a1e0fe80fb04491e1e2a684ed0f0d3a166f38e8387ca3a063cf8e7f8f421d9273ec6ab03860c8c1c54e7b87b2070c6f54e7987320f9273bc5510b6d39d621284508fbf1f843ef47e38b5e07e410947898fc61e242834e738f32379a3c5c78b0f421f9436547898fae1e22738c4ed0a92141c7028de68f0f141c0e787870fc21c32737c5070f121f5c38b82089cdb1b2c2db8dfd9bfa1f7a735c1bb03cd39a627a86991c16179272fc6870d9539763d087249cb716dc29182129cb337fc10447158fc21c5272acded1ca70f9438f87e90eb939460f88ded1c930824722c71f0fd21c4a71cc1b71bd5093e01e824e9c53169420185148e6b02ac71645df80ee1cd43ec86e687071aa41c141758bb6177c0ba833a9c4f011c0754e1d8156038a706c7110e512da609c80e2870b0e1439540ed816a163a074c0e9001e03b25b3c6130c7239141374b658c660a621c0c1b707020f6a5b1c24702e20d7c71e4b6184420f6a5afc6ab1693156c35a4b4581620a6a59fc3ed08e6100258bc58f1bc212040754b0b9c5e1ca23b9c7950ee5268624184970b1d2456213845090e705c43e9c04703391f26306861c8f73124c2c747438852009a39bc3ed0a020ffa36cc2470ba6176c137801906791b561238017003a09bc2ea833c8c57027c08c80ca8c2b15542a344a3809e14440d243838c2a151a165c04f1c1907b616584a31c4e39645a48b3f168a2d7c1ba82eb162618ac12b8b63047a07b41c189a116aa0e7c16b82d516ca2c2c31485e901420a3439b87390daa1b643dc87470c8e0c747268677162e397c5b4462b89462cfc3a186290c562d943318b668dc71b8c3e9474396aa1d0c5b085c509462cfc11e81ed07060b2c5a282eb1c4e2d7c58983751cb22d2448a830313422ca4439839f026e0c74585874701421b64728474396c217142de8b6309462cfc11e838306aa0d841b18b49162e2da40b38e2706ea0c7c3a186d50f5a1f24724861e96c32d7c5aa8e1d16c6128c59f823d03da0e0c1658b45048238a45a482ed05d6389c5b38b1306ea38e448a89a106062ca41cf88730cc604dc5b28b0b0bd2398c5b080510c0e098271cc4a3167e08f41c1836106c62c5c5b481670cee38e4729491583da0e0c48a4e5396c617ac1c187ad0f921874724c69308663922714c37f1c511ec63ea87b09c4f38742518b3f05962d141208e269c6b080c10080269c4f0bb41758b671626184c033826e9c3b128c1658e1c9bbf05c40ce46ef8fb61bba369c6d300152686594899f84420f7a251c2cb16be2d541d58e5504820a6431986390ce90ede033829b0ba609ba1dac23b06ee0c720f6c2cb168a090415081ed0b9e18045b282b3054e2c2c2518b3e83db2d5415082cb168a0f1c58b83b5005200cc01d8b0b16c20edc5b282a703da2cfa1dbc4951c4d07b6120899f134202ac0f680ea876b0a841e38b1705962d1412083b716ca0acc1538b0b167e01240558261076a03aa3e6c63b0b1d0ed61aa8b4906c62da40558241133e26843e6850107691f362328b650be202ac1c18241133e26842298491076b2d840f6c493090207b431d858f076a0a5a2fbc7cd0faa) (ReplayFast.packedGroup 6 0x3fde1558d7c9feb0a945ce4f11801a3c427f9c04d1fe318141304fef809e1f3a7f6c5910a0d3fae30082d904c13fa60818224839f06b40e74fe787f63bc2340c6811bb93f961e48e1907893f8e16481d29fc30a442f24fdf83ee168c1054b6b96d62c340918bcc9fbb109426e84509fb706c43eac7d507c93f6604c81bb1c0d3f5e0bf87d69fab1d343e086469f8b05fc7e241a78e2a39ca0d0c1a7002206827e9c1810fad3f462ad84489f9f139c0ae47e58fca1c6c3e14fcd865e0c8c34f400b818602f41fe877500153f2e02480e288d311a42b74fc98162009a1dbc0b1076d39660c0859d03e2396472d4fc79bfe396a7e2c395039d3f0e055829a9f83136425d4fbf808a1f3a7dec3f70b1d3eee07c82109f7316442da4fb79d16379a7dac6911d1d1c7e38f87969f6718f405b829a9f6307e410a4faf8c023eb602482609f5717f431685e48f1b1e343b983fc8edf1dbc1fe4fa981ea08427d3c7750e653e962ff84149f4707c41094fa18862151a7cfc0f304293e7630184109f3711742504f999e0637fc2db4f978a221ad27cace9f0b6d3e4e05380e29f2306ec0f54f8f884a12da7c6ce870fb53e2e04281b903c93e263cc8f218e2a1f7c7904f878ad211e27c2c08503723db27c1c4570add3e062a281e69eff162c24f4f7d8096180c20b4f298b22152426783fb1e513cae79585069ef7105c2ff849e9ef3019c1374f7781ee12aa730c5cb1cc1189e313856e9eeb3a2c2da4f73812607aa7b8c32f0d093dbe297854303d13db62af81e89ed7181c3e74f698a8a07aa3cec7850f393d9e26284a89ecb0fe42274f638d4e0cda7b0c06104f53d7e2018e3688ef0fe423b4f5d809610527adc4e31ce13d6605380e69e73137479c4f578ef210f27aac58909413d4e02e809a9ea300640ce4f4f8f0a1c8a74cc0651d313b8e3438ee29e9b15ac23b4f4b808e038a7a4c45b0bc93d1e2f28f4588be197425b4f438f221eba7a0c3c30b1d3cfe0ff822c9e7b010404d4f3b803a067278fc1bf1e3d38b60588e2c9c031a1c7004f39884a12e279bc45d09353cd620e84aa8eef18643bb87ae9e6701142094f3188b6163a59fc0a701d507160e28b3e9c0b38142814f2f8b2e16dc0f88f2d8f2e044410844df812e156c26f4f2b8c421e642db4f299de21884793c7990b693c960de80269e4708940ff83dc9e433b843654f1f864a05da78ec60308290e166ed8385060d3c6e22b84aa9e2715ac2554f078b6a38142834ef9837a05da75cc61304dd3ade36e878c9d67168c7474eab827a02343e34e5784d6395a748c0510c0e0982254c457095111d623a85690d9939de22c84b89ce3100c2264e698ab6113c2a086b49cc707c477c4e4d8506097412d87ce9c931aac35a4e37884a1122709c05d00c612e26fcc041008a14525b3c0630a8d2d962068ea0967f06fc01347e98d2a39a23f0c5ad1e251f6e2ac8f068fb317cc73147d78b563aca3eac5ab1d5516be2d78e488f971674748479f8b561e7a229c34508a51f1e2d98e128f8b164473847c38b463ada3ddc5b11d711ede2d58e76849f17ec12743b7848a0eda3d5c24516c91e9e2f98b3e8f4b09145b3423f847e39323d0c2391c6d1e562ac8df8842b16bc10a45bb8b5616ea18fc23f063d0c7611f831c864308fc190431b847e0c6a146c23d05190ff61f683fc87ff0fb41ff440187da1002126c2390499094e11c8252895716b4255450789da141a281c4ed0a05142627685088b7316ac2dc42118b5e084210bc5af042d12a62d684a8895b16b4256425184720942125c23904951c6e3d0871a8daf1f5436b47778fb61dda3c9c7db0f951db63ed876c8e071f6c381472b8fb61caa3c8c7db0f751df63e3877c8df71f1c37d46e18fae1b8237fc7e10dfd1dee3f0877a8adf1fa42b7416b8fd205aa3abc7e90ead1d6e3ad87b68eeb1d6c3ba44238f2a108a375c7950dd51d563e287548e0b1f1438245cb8fb2172a369c7d90da51e3e3ec87c28b971e942e5478d8f56172a3bbc7a70b9515be3c8856e8dff1e4c2b745298f1e14a2370c78d0a51108e3bb842282d71bfc0b5400b8dc2002a36bc6d700153c663068269847609a2109c5af042516d62d585b48a2715542d28512866b091c19a4e398b6638e2248c03b09212d161228b448e6b091439a4e21848a388271ec2471c79142e1ae850a96730d7459c4e0f8486383a70cc2451c3137d61228df484c30904130441187e6104220bc3f3082d1a1627c868482ef13ec0bb426f848609ba14bc245052d146e27a851a8a2b13d428a451989ea1462209c3f3082510561f98414897316c425c443187ea10c214fc245053d0a661228298853b091414e429b848a0a6a25dc5b1097512de2d884b6897b16c425e44bf8b6212fa59ac1ed16690cee123833a867b091c19e4339848e0ce219bc247066d37761238ddc9e2f06ec6f9422b8b6608aa112c5b3044937ae2d98dea844f16cc11342298b6608a2769c3d91da537be2d98dee845b16cc1164f15884e151a789c2110ad612aa26fc42509be1142788c01903453c3e22c849e8dcb1b943d14f0d8b6210942a34f0b8d0e1ad2784c35106a6343a783c1e703d606447614e878b663a1a782c3d903860e2a3c4c6910f113c0e0f882089e03168c74e4eff8d2239ba3bfc7a10efd1e2627685a30f1139b62d58e6c9dfb))) (q (q (ReplayFast.packedGroup 6 0xb2401a833f0542420439886f313460f4409f89d10b6214ec29e853f0a5a264c56a8a3908ca11c42398a9d15321114275815514292b8e29e852d001e105456fc6030d6928e62d98a3901992b5604e809f14c2275a4e8c2b9132229e4509413f8c82092405d85b3050a0b841ef899b027e278417a827514c904fe2d885b3027e043a4d1c2d313a22a7c4d18a2f14f316cc0a9823493a30b2416989d101420cfc15090810e621bcc01a853b0a7a14fc2d9852d05a2264c53c80cd08ca28541198235011602540aa8a9d08de3e9454c4a798b6628e608a8235142927464e882c705a229b24e8ca9f05722a22169c3d11332270c2d982d2938716cc16383df14f1266616489990176092417e828505c20bb42d88ae705d2387c532499987a22632169c3df15c50b2616483d10a7614f429f85b30a5a266416982c907a20b3c4dcca97131b16cc1ef42d385920f444c682d30b660f7c2d885b314f20bac17489e1213e29924ccc3df1371263616282d38b660f7c4dd42c994720954150833f0b620b4c17e89c3131a00bc12587330eb6266416482e7138a18cc4e085ef0cc2199430489d5137d0b2616989c3131a28e412a899905922742507c05904d10b2631c85b10cc218240558df5212a0cfc150802f04961ccc3ad82c893ab10ec30d42c9859214f429f85b313aa0f841dc838c93ab2b8c8518ade93a3270c56a499985fa0b7c16e85b10b6627440538113021e019c09b8a0f05d2284a4c6c9c305a60bf412a85b10b66266416f82dd13a2029c4d681131322019c174898c93a316c45468e1f203a275417489d0a03b0bac8424a8d951a0bac4f749ad8b6216cc84d499993860b4c4cc82c9138a26242d885b31c3e26b417789a5016240724ccc9c305a60bf412a82e701562662851c5f50c3129862d885b3203926662d885b315aa266484a8a6105de277480ec05d0225270e16989c3203a0bc417989dd0b6216cc087813720fe283a80ec2d314b6270a126c5ef0c16407412650a18c16186a52dc5b10b660bb417882f314b6275484fc067014e044a84cc11501c9270e16982fd04aa0b7417882f3135a41fc4d242d394720954150833f0a7614f429f85b30a5a2a5416987290e6639943e09099057a0aec4e189b90bea427c4d69095138a18941f0837f06d20dac4e1857d0ae219cc32389bf093e11b416589bca13f0aec2d9909f134a016c4e08f1906ea0f8284fc5b10b664276186810ea1332a542d885b3211226ec53c866915ce0be484c89e0a11316cc84483e0a13704d408742d3854209342f785f515f20b4c4e050998272043a844d08907bd28e612a8a39135628f42d98a0b046a053409b8a3f05d6273284bc1470505295e32685e4947309544d582bb147e28e483f89cd212a0bcc52b50958b62421a51cc2bb0b6216cc51c89cd021e04dc5054a3994720bbc51f50878c72421a849c0b11be942460f48232a11316042bf9088a11f045411a508d8b6608d2845c69d20d93ee62a48fb8a1130c8c1e650878c26198281bc46d206d42161778a5aa10701740855081806a092a83fc5b10b6641f60588067022541ee1a68d20a0f301b403384b89c7717d483a8e3b0c8d41de30585ef203a41d601a8ddaa0e7111472545bd8b7a170c3235037805a10dc2488d8980ee34463ba86ec9a13107426484aa988719fc19c4c2d985a310c68883471b1130f601f8135206d30b66168c3d069a3422616c341068630b2838c65f085612da837c5a508b21364327840d093141b62af8e48a0d7153c26485b4a0d3153c2dd506789c20c3433a50658a3e149c2da8e8b0425418e2ac808b032e0792830c59720bf3a0c2db505d974e33dc15a8d7ca0b70a6414f80ab05cd0ed633b83b4a0b30b0402480eaa0af051c0aa849a803f004c00f80e2a0ab346c5de82af1af53f4e0d68fd2a0a70dcc0b8833ca0a341448238ba505562e72823c2ad208d41465df8d1d0552355a827c2ad1b994136007801d033d3c1e2a48f06a0971bf43d150499a322eec1578d78a08f0ad467350458e2a0812821cdff04153c9e38a8f269b1718e414c4d0d8556308a61fcfc71da130e600e81a4984f30e461f8d0d06a2309a61fc34f069a30fa61ccd8b18720d4c6814f79808e0692106c6131ef108161028565041941062b085b4a07f05e4714503d8b2616d281dc107207304140135037814e039281ac7b50c3540ce02680510a2940c62aa8fdca05f13a4228502d89d2392a815c38304dd37be6f781c1045a1f1c2c5842d097107062a181c1097240a623080269c5315547144c7985de31e2813c0470096145277dd00d1df63846806822b045207047085025811a02040134feb80923faa811c0a7021940862a885b6a03f025c0b0501d8c36406e3ad87329f6f06c40f88fb7042540663bd8f26a02f162424c501583fe08a2809c5330a86113a6f2cfb71bc9404621681010971403e04b8ffaa01b07ec0de8226a0171a443e24f2b8b223caa804cfa707f93be60fd8ef8801702fc00550078c3601dc802c6eb0f69400e0d68fd6a00307ec2c747d7835a1f5a7ffc03f01c93c960e08f248e1706042a681f10e151e1e2ce81ad0f0d1c2e0d8870b1bc91e2e3c585068de31cb43784ffd8c8a1b327fdc4e908993fd67fa8ffd1ff634e27fec2a3055e2e927fdc2a9174d3fd667b8ff519cd3fe615182b11aad) (ReplayFast.packedGroup 6 0x31141a08c2e944b404c70343bd877a163a510d05b05bd28566bb8bfb05d63542509c3f307ea02542ae844a93e70fcc1fa8fd093df16448218fb893d7155c28a49e58abe13dc1fa86ab0376151a405c18302fe202a4f0c1870b3a39424eec84f10960fec42b49d787a209541b540fd81fa118425c46cf8e2a1f7c77086ce9357137471b47cb8a22105a368c54d0f951b2636485630da1268e04c8282930f261c5368aa105f2275a4c9ca95135629d220cc04b0bfe106233cc4871c95054e57989b6827f19e450f81531346177433c8993027e16042bf89dd05360f324eec67915ee2b020a9c6791582054c05590889347268c33c8ac1132627740a9853f0b6614b48468147026e278401380472121278629d853f0b6601bc13583e09347264c2c0853f0b660ca44d1817693bb16042bf89cd848e09141e649c381563f8a4d6ca7505562b4233cc153067e14f429686b506c60d9433c89c3135a19bc3348a0b145e28ac4f98a330bea00e43058ae2935b054c4c9852d0a7a1ad41b2867913860d8c14189ad14420eac4ddca1513920bac509446988d228524dcce0d0641267621d84351339264e2d983df132526ae1518a4893532b4454a82b11491264e83b8ac092471a5c35a46798a7e16cc2968a3903cd05a61f48de682a7248c0a989a9137205a44eb89dd055e27341b18a2682d326e44d4816902a619e4560853d0a5a2a5c1579083149919e609f85810afe16cc4d58993148619e480e49938a7e16cc2968992937326a40b48153124604fc29f85b30a5a26944db89bb1356264e1b08233132608d24d4c9a902d216cc54e8234935305a44918a3c82d3054c09f89a9144a28545468a1e82a7248c0a989c91352288450f833f0b6214f429f85b30a5a0f841ef8323071a09ac1cf83ab048609b40898a130042027435a869706c6188c505828d161642020a9c5b10b6605a44dc8169124627844d28153139a19bc33989eb0cd227942388a6113dd05a656d8168947f0d84141416992462b9c4ee8a43203a2b042c0857f0b6605a433cc35b131a0f3483f867907c105a60b49088947b42340a189dc9373050c08749b18cee0c824d5c9ab137226c451f82a514ca28f24d8c2af0552299453649ab936626ac15189b714ca26c253cc9b7137326e45244a5b806a296a4dcc2af1529054e53c908d02a640741ad898d04e226e253cc53f0b6614b41b08a78a1070d8c35a5077827e0f5280dc6590ce92b6e29e852d0d6a0d8c56d49239246406c84685b315b214f4296901d06ce1ad280ec53f0b6614b4848501b92462b9c56dd08d0b662b6a7dfc09305052bde2d9898d06460f8253cc23314f207a2579ca49056a2b42573c30f21192b8e30c901b04a12b6e1418ad9812608ca563c6eb00e92a8e03b86eb0e612a760a9853f0b6614b48488365144d248e4d48a9d124628965108aa3143d248e5128a9d01de04fc2be85710ce619bc513892302b6127c34d869d1f7d2a760778a2502be285409f8a1f14420f541d5866708d311a45094a278a7a14b435a4a259352287c54e8a15158e289408d8673144d2b1e4d48a1f153a28545108aa3827e0f541d5866f14260ab45174a9d827e04645128a8d854a284c5108a6587560f52512c13f10e9248e51289a90afa14ec2b8852d0cde19cc5158449145e1284513843508e6248a52dc31b04a5290e09e908c947308d40a381e893a30dfc1b746798a7a14fc1c7838d0cf242224e1c5b30465261e52d8a8c88d30bb451942c980ae01da0b4c0b102d10af608b805700e905a62d885b320fe09e409e9082827f05a409f82c90176095415e82dd08d219e62d983b907bd0af609f82bd21120c3433c42bd857a0c3484642bd857a095416482a11416261c3348a32930f28bc31289d08cf3423451045a98a9e258a0b4c169138611a609f8ac086371bc4065416994720c6c29e853f02d20e2a18dc37505920954150833f0b66290c840872f0eaa08cc0e3839b154505a62d983df073e04fc84483751472095416482a1067e16a429e853f06d20dac1c6817920fe423408a8a49130e277401a9081013e1ca439887110de60c7418d80cd019619e40b484650b420824165871308d22b1a530c6251c7528e609f8a1e93a319cc71d8471144d270e2d983e0937316042bf853d0a7e16cc1e4838d07c1268e0c7823293371e5c088899981f208524c9c13d03d104fe12a813e85a70f7c1c5413f827e0f442d983df149904fe16480bb05420cfc124803521021cc4375813f1326266418582e10c820b4c4cd89d6933316c42d9909d13260b2412483d101760b844dc89991385264e1e882b9132626e24cdc5b300ae045c03a81c7046628524c9c3d10b660f7c4c98ae71bea42540588a6505de27824c9c2f305e2278483f8a64827f0b241e88993027e027404f85b307be29844f049938b660f7c4cd413f859202ec12489a30c8200d419f82a121021cc437983d1027e274417089930b6628e405883df153a1194238847315b62b6422283d10b660f7c5718ad8953b16cc0668115023208d44e44a39867e420439886f3006a16c42d98a39019a045408c82352106272251cc46508e211cc51c8aeb008a2bcc54e8ad5886610542e7829e953b41dc6fa8af6947311cc2328a390866111457690771bea2bc251cc5b10b6613ac0a083df1bea27841798ae69327)) (q (ReplayFast.packedGroup 6 0x3fb60c085ae9f8b06ec3558a2e87c70e4c1f14f71842e085429191069e2716542dc40f5899a3c4c3cb80f496cb1a642ab8b649e9f15247f64201840244822c8c5490b211b6627490e28c7b1ab47b845998a96166205bc63d016d1b561bf83b90daa1b6414f46cf8b461b3a0e0c1bd03811f6611e87d88b7716547e290c48acb0d742b0c67f0d3d03d607a84cd228e16ec2b285610a3e08547a7901e881702c42054adf808a2b7c20b514989aa41a28a3c4cd0b723c4c3cb5145884e11223f0c4cd01ea153c3db841d0f2e41043c087e09fb70e4c7ed51438c0a1a7a8a0c2b3173944fe1d4838ea27b17f434f440d9fe21034130513b9c2a1aa435a4bf387ee0fcc2504b7596ea048c5f9513989f613e419c51378d0e1f1289ac551072e3f6a899c79d095544c62ab85169e271e0408880f5042e08542938f12a25f154486250138132404a896ce810b753f8e0248fe2a027157480981e8a257194c24f845b016e0c2c1714fbd89ee3ef2894c2ff07cd44960bc9124a24f076c1405125a16e255a891c1bb05a544861968176a23f116425d511d8e0a1dc22c8c5910a05446e22c84d9093d44662718416a22f01c40f44fc188b23f02859c4f50b62116426c907121653b3e2d88ecea22b103c28a51138c360ff4888c76d0f5d443e22c84d71f1d44360398130a0831c8c08887850f2e4104255510b92ea38a44c051099c52220a859d06f21653af62f28e151d79441e2b285b49f33165c7cc4f5789923d5c835471f8e3e16d275dc53903723aea882c42b0a8d3da66ff84228a6314c47b440138026008c0ce50cb812e0c2486551039d4a146c2aa8e4aa203116480847cf8bfe1f3a87fc2ab190543f601785f504a143ee0b890f9809a069287bcc4502b11f2e02787caa1eb1e7c1f350f38c0e105a878c4c90cb23d9a877c1791d393c7628a8f1d1d493d9e20e90690f2e1e047b34f959f2a1d92876ce8b1d3530be0c78c2e80a715740cb80528e571cac1284391848e090c1c850eb82221f8a579c30f15e50f1612382450789432e27290caa1d3194c18682e6a1cf16c422c906f20e238542c790111c6904060808c44a1cb17fc2fe8ea09cef168c73b50e38a8214c42924e778c8a433c76686cc89b7136c73b447788ae11da870cfc71fbd437e049830f02c54376207849aa157166c85550db89ca100c24d4e4d812e403c1878e4c8e4f165439350d980ba009a86bc3e71dda082a86ac3e11969434e0178250985f08046174f7b9ef6126a868c2ed0749433e2d080c9041501fe03f8c4502bd40ce273849c8dbf059c36f440d881a146a813c4e702bd393e17f8c948b830c842e082528dbf1b7c3a54df98182082a3bec09702c5102e033810880a7102c6fc90272066014a392c72504251c6638c871d0efa1f9c7274f3d81de02ec0af4f119e223cf2866c4030aaa1d0c041844aa197037c0b14ed58d7a3b5436550c99c6a163a7abcf570f35431e0538162a18b16542db45638c8a03142b18ffca18703e451c44758b3e11d27b2c41b1ec939760f88e5ca1830bac1d24f1b898a3c6a856c457215942fe12a82e6a17b095414150bb81323f727f1c2c11fc542e62ff8410a16f06ec85ac0991c113ff62cf8ffc898f131c6fd50b39c2a163a858c285074942be72582e6a15b131c255474387ea1d0a75bc6410d91190e3218eb6a157060c3c5442f8d0e0db2037c06f004d10b6217861680df07141358081020210b403750a9850a0b72292c09708a112a622b87810ade149425450a79a1e361c1a38c40897f09bc2158613097d42963098280a1470034073509f897e199c25c509d814e424284dc2c1079942560dd838ea1230174084508d888a0a0c844c0511ed5104e2098e4b008a0a0a842c17920ff09541b95053a0a60daa83dc0a7021141de0b8833aa0b310b42a3406b80d60e0a05bc0b7053d410e120824505b914ce2988533071940d6319829ea05319f4362501f81ea12aa80ec8c107f622e265eccbd18460724596438786fe0cf20dfc387071e06fc19d4f7384f63dcc1414ff785763f8a7f9c60300961f3a296c52d0b1d10a621484509fdf131481e4fe78c0209827f1c0ab01cd3f4632082e28c2b16c4212861487df0fbc81a4f619ec20a0a7e2cdfd1d1d3e0635685e31f013ee632585e49ec33d8404d4f878bfe3fba702c4cf07f638142da4f81884a3c3407e81c49ee701841374f07850e0e9276aced507cd3c0e006800f02113bbe7a784aa9c9f1b342b1c5631f0d09e612a82789c770a742e782609c1b0fd427b8546988b035406d8026985f0ca40bbc1b502ed2c2e2988f80945f091c121838c900b14dc27c833b071920060dd8a2f03d501f62978e4e80f720144008026800301ec000807c95ef06ec7b94af389d2407a573c58b044916662cc8fe695c70ad471d4adb8b423bba568c1ad1f890ed61a283b4958316447834aa186a241ea279c2a31fed108e2cb8f0282d713cc0b543ef87de108a3e5c6030f952a760559058952f02c414b424f8472093a3d3c0370f4d2a361b38ff294db0c441d3828505c60d541704a3d830e28f225ec4bd097610b4814461589ea1852530c5430a66199c22847899dfe15b43c44a4d83fe0892521c22f036e07ac7438ec2947b16442a48f989473115c6844a338a8a1ad2517c53107191e2e348878a9457075c2a34a27984e) (ReplayFast.packedGroup 6 0x322a453c645114d1d1e8c48491191211943a344d78ee207241a690fd0e621bac15582b517021904645817900e2078c01c82a109ae10cc21c843b23ee3224244917689af01c403c8001114a015402b811517963e4c81180e90096135c2264b39a3ee316a3b8cc55055632022f3c2a1151a18147f88fad0052014402185e7193e47cc1388b93191a308c668877119b232f463b823d01420fb4306805900f21b9c73286d3141e059c1ba8b39195d2e4e1568c13190e322c6408c67087245340e480590eea1bb403c45e796f647945c98b8d160a09c42f98b9116fe2e1c21c860d00b207242f351f98dda1d6c30d47058e0a2e2266fcc8f0556337a8fbccd10556321a686cd0d182547d664582ab19b143fe87f8cc8a3e72cb41568b1c9273176c34f45e78c3a401403c40c585420f1c2f38601005609c43c982ad19b233443b88c770c1a016430e87af0f6a1db437583fd018a01da3c9cc8d1916321c633914d087218348d5477199b210e4668470599920ab464142a9854a320a0c6d1ef23d60a8463e8b83055232546288601078e305401986570c5a32848f98ca3031a392c0288f6b08663f9c27e8c9d067e0d542f5860b1922186c33b87af0f261a4a0c6c2a1192a0aa46288601078e3054019865723e6328c64c850123ea222406080c509221dc4382818d12720d44649418d867e0d540c68167192147d61548c51192a0a8430083c71c6147ce2ed836323d21a7c028804309fa326458f8c9d0bda10e41ff91f1a222187a8f7c2a101d147b6219809aa3d70a8464f80e923c947a61b18ff0a3cf09cc0f14c9f993e0acc1568c7c993f32341528c9ea3cb2e0c5c982a71701478e0498df2a3c31adc72f4fd787323f5a7a2c1f10b2e43d2204c425135618547a284091d593b367668f00a3bf17ec1ff8fa79f4e093a8eec237046a06dc79f470b872e1c2a8edcf250a8d1c960fc8724a3b30dec28351bf860246fa8ebc59701820c148b651d583023bc28e9c3111ffb09541b74f41a19e15b47fe43c187823d0276fc40308911c5e0bf83991dbe081438b87151d5e1d7c0e5812907d53b7e093812507d63b7c0e551d18aae3a828e7c179239b1a7489851cb82f21a1c89851c989963cd2263c5a10186131a8e3c1111f45089e0ff81b7045e089a8e2c55f1db1470e04781e8a2db45b42dc4131a22e04c28e0c11907cd46fe0608132a37b024c0f451bb82460faa3c5c59b0a961e2a86dc3dd1981433629190c4880f06d47464193880e162c2bc84e51c52436c79b816f22a6035c8668192880f162c2bc84e5080e037424d514b8e2a3a72699c55b08a1302e2f6914a980f355469982f517fd2c4e6058b130872301a8dcc5a5080612623a8c3450ea146de04c8e06a36b06d40c78e8c9deb3bd42db51b39d06396a072c0a901c9368e1a08da2a1a713e419d4ff9836e0892784c0b30219110e5c18117163d018e221806308613aee2fc90d29cfb06d475d4daf87b239f26c3c557082d339e0a68139044913ce6738ff909e634e2673ccf71a3a0a9c67341fd83fa0892620cdaf1881343e6878345069e3412687cd0f0692361a6d7cf091b5d46c632e8f8ea35f0e4c72a50eb83e23bfc775852321d61c4a775c59d1dd51d461cd8751230146b601685eb087214041ff91aba22218728d4c5f5056a41d28d3ce891e2e01040d251a58b9a468e34f86b4a15307dc7ef83a5017642a28d0c1a503d1467e35e8f069be31af46f8519d87260f928cdc55f0d693e567ca83e6a3333acc0bc83110d0e0dba860c1110eae3ec68608fb0a32f3cc42f2519585c60d8417051938b2a15447ca8e94a25b0e642a8912d07c9464629c852b03d1463e32785e49eaf153c20e8f56a31b03640708026a07b131481e8f830f2d1e361f6878c937316fc2e389b904a5462e60d8ccd06a232ca8c4c46d086e0ff23a3c15101d1170639c872d0e8e17028c3c62905194616329849c8dc71b8c3494f239e460f8263cd185194231e45ec5185a30a0bcc17d8c68a30b2f341788bc89b270bec5eb4d219b2630ac690834b1a09364e6c98c3b069231226c9c353068e364a8c1c1670315460633b831ea2ff17bc128517d86ee17120e7c397039d3b062a98ec0a2f715743a18027010e112a8bcc05d204541960fd82249ddf03e410a90651ddd3cde04a855d0b4a100c71484e500a6112c0c8874301ae3cda88ec18b223a10028bbc6031eb945d61af8ddca2e7006400e810ca2e311cc5714f2d83e23cb42dc51218d2244828b7c7150f3216e28b6d04b025d17167328711141e171418f516b8bda10e40008d1107f945a66ff8f00a2cf13ec27a81a49e4f167c0618f271fbd459602b802b022e01da4eac5e90c1a27528b1c0b1053d45862668f12a283003c086505da0ba45028afcd931a420d046d74fed8b363fb28aecde71bfa3aca71dc9eb0d3d0a761aa82bf075e0a7419d801d1c7530a6614834b1a2941768ae905d055e2efa8aec2b505622e9a8a0cd1d228241728adc3831f41456631d8298a2af05fc2d74e3789ae38da8aac59309a616e27c1c5ad0b263e0a80ed01d1175454e0b7819ca2a313d427c869ea21b1354886514f8a86089214ec011001e0ebc15f829d0bb60cea8a6c02b0bd211cc8a5c43907f9451e1bf820ca24307dc7375107836207c43924ed99db207ec52150e38c662d1280fc5970b6d)))) (q (q (ReplayFast.packedGroup 6 0xbd45e3428982d60fbc15682a704ee0bd418c416b855a0a9c6288b1f04e60a2417a8c68818b0024153838102d618341648c5118d209cc0628b1e85930e040b5860d018a0fba0b5c40d0be6002415682a707020a84164816b18a22e0c1448049063247a465191ad0c3a30543d78361190905ae164816b0be6002415682a108ce09c45bf8bc90c3a012405381390f5e039c3b68b3888cf0e04164816b0be60024156862916fa2f1c626813900ce408c88984a5178e17cc2368c5d0c3612c43d68c630f1e196a164c5f300120ab41c082a105ea135c3d787b50eda1bac1fe846505920fbc02b8077022a119c13880e916f9119e0748b7e85930024153838118a231a40c68273022a0b2458f43ef87de2c6c1388b1887df09d413b8c4c85130a846288b83179a010c36d416b8be600241568629054e08f41c082a105120bd417b816b0632186c3d7876d07fa119423683ef031a2e0c0a58c9a87df09dc5be8bc7007e05247ac431985422c6458f8b05161a01243a3416b8be60fb402c84d70f5a1ebc3da8e650b961b4c3b686eb141e13c48c48c0b07fe01e403b81ad06321a8c233854d02f604bc37b86fb0f0205ac256856707de14a226bc5f30c3910362f98009054e0e0432082a118ae1c1464a804904ee09c45928cc718de00c421c860d05ea2f3c053813901ce11948d58c0a818b17cc01891f10c8a0ff2004cc830012321c2f980c508660e0462786410542103426b85e704ee09c46478c8b163a319c30687930c3a46b45c087af1826012464244d78702313c0048c870be60314219840d0c820a8464f91e5009247a46478c8b0c3e1ebc3b684d718261b8c58e8097013247ac28981a089af00ec39b440d914e0d8401d8c12801303142198381189e0a84303805104c20cfc640840d163a09cc6458c670bd2183430d8c830f5a47a41aa8e650e22323c63f8677001110366408381189e01441508607018a10cc320840d18ce09c464f8c8b23ca320c30f83c70f6a304c375802d03922e4a206c381189e0144150860704c20cfc062843300b21034609802d039201e437384d718fe0d5464144d782ce45f2206c381189e0a843038bca818b0e0462782a109ae2c74206827118ce32040628c870c0e1c045e5c3c719051c0602882a10c0e098438084172262392a380c33f00a2181c20b84fd0f960d746098c7f005a07240b3918322fa1c02062c40d0702313c645827118ce183426b85e90c82320c58e843900620fe415088a70bce323c5e5804d018a18745c087af190b1db437148a786c20d8c6098c8f114e1cda63ec0591e312f2e6098b1d1902078c0e483511149229e1b18c8f0a020d5463f8453190110361508381189e190464f91e50092320c8f48c8f0be2135c58e840d078e0d843038c8b190e10e48f886e3806210e41ff8c0b09fa11940d2801d1c4d10361508381189e190464f91e50092320c8f48c8f0be2135c58e8c13005a229c6438e4b21e6124c27e840d067e0d5463f8c8102ce19dc0e4818b0dc61c22453c02d05420e046278641193e47940248bcb0eea1bb464081c9114e2e4a5e5c02d05420e046278641193e47940248c8323d2323c2f88737114f10e464544d78702313c32082a10086135c64f8c7d23ca09cc63382ef17961b6e09a8f9289af0e0413b8c4e87030ac41558c7d056a2e0426b8b1d029200fc32090ff04920a843b886db0702001401c8c1306ca0d5c07480e319be31fc00e88a70a2602640cf48a7802e026c13a81c718ce0f6e1bb875087031b6c19f82490ee20aac26b8b1d056a2e041588c7d0bea190487f82a104a21ca43998e650eb647d41c08433114e186a1c0c149007e0e0404d801701c50e0613a8c67029200fc07180a9014e2f2c02d8f1906ea0ddc63f8c8507520e0411283da967311941fe48a78c1a09d463346db854219041eb90fe89af0aac15a8b81056231f42fa864104920a84038802f0db62ce43b88c8d09ae304c0238caf1912462421b8773114e1cc407480e304a2007422e834f034a12642878c8e995f011c0a880e901c61194246801d034a067427e8559080207ac750877303761cc46218251068231fa646c2490c821b6c59c802f05560ad45c082b118fa17d419f90fd0e621dcc8c48c8902a232346058c8a991b0a84611c46501d1229e08a813902a22f2c64480571b12462236dc6410556229c36d8d0d039232025b4c16713611b6e150864121fe0ac415582b51702229c025802f00e231f42fa8caf04a21ca439786db16d2323c1b28c8c96d31c440e38c2306ae31fc33b8b6909fa067c00e816502de05b407191810642339c1ba839f07b63212611c1c70342067427e817118fe2da633b8692914f0aac15a8b81009600bc03882b118fa17d432082a11846304c5b48caf04a21cc437588a700e932be19f8c8d19be0d3c6404c8d809614443e581a5034206d47034c2385560ad45c082b118fa17d4611833f09ad308e025802f0542094439886eb114e01d45b4c115009603a47c984891796047c64448a780ae2f2c3a3c0a716d1135e1248771069a43f439886eb0ee605e403881e3039200e415582b517020ac463e85f50c820a8426b8cdf0e8e47dc02588a7172701e40008057022a3e4c5e548a785560ad45c08641054217d41588c7d00720d340e490fd0e621dcc66f874723ee229c2448c890876) (q (ReplayFast.packedGroup 6 0x21443f8859511961fd683587f50b71232e0fc899a8feb1fd426089f28bc313147c187971e250cf640b88510ff2165435e85b3073e1784012855f13ca0cf446587990f461c543ef87670d9a1b2c34388cd10ae3ed441388110b2a3f7c74e83e7056605e47fe8820919b0fcc28c90ef1021232e2ca906b0b72458426087ef1426212a429c4e913e507460d6839703a1205e42988cd12321fec46587991cb6205a48cc5b31232070c3d98856923320d48c9885e919b204477b87150f32396c42f48cb87e61c543ef8ef71e023acc465881490a707e43938e9b0e421f7c38a83f3101a3bdc7808eb310a6232e0bc86871c61229e77683e4900320348c9807a8fa31a740ce47b58a9a42aa3d9c5570d5638323d6c551218a1e8c3b38e788ba3155c2e845c58d3a171228ac5590a291e4e2d981ff1f7917162ac85c48f1f309c5138343068e34523c3d0ff18ad1dc6355876d8b66070c706476b82f23a223a2c5850afe151a39bd04b22191c7e0a780e88e0f19447dc47058bfa1792381c34f1d751c0672d817f1f11159630285648ddb088484846e782322c12371c1a5001a450236dc0a72146408a351c1991d91196e3cc87151fbd18760bf8c188c370bb46dc45e7836e478a2e8c69d0a31119e23391548b97030c8aa8dff040917160cc85188acf05e4746452983324732283c5b70a461f8a143c1b71d89060e143818289ff154c75a44f18486090413d44d78b3a3b5a258c5410d4e3d1a256c73d22b512961cb8786842707c42118e45042511b627d900088cf37fc56d445383e237b4390871515b50e762cd839c881b19fc8ba43ef8e9e37a21edc0a71bb10f1e2cb81f10e3d0eb60188c0a8743024c11a439d8a96141a17acd2d17e20bd469c41838306232a1c0c5a521650c7e2d19156859313747c7428782fe0a1a144c47115c50a1e0c08918831b1c5477b4183830605fc46641899d62073a0b5c05708720c7c03b40c58bda10d4889400985420e040c48c5700120f5a016c04b162d00261c08009055a06245be80c518b61dc41538c5118ae0a840b28c5d031a04540a4813916322f1c143805702d631941648289067e00140168c0f06ae26c46294289851201dc62f831f8dda1d6c30f42c98e9a1d6c144861f18bd0a2621d8c5e82d7015c19f835906ca314c6078167039200b40b58ac70e9505ae02b83210b9205ac3738074831b0e0400482ad03122df40628c5b0096315c5058a09054203a407184931bc20f541d68c5883130314004818905420a9c64c82ad171a01243a38bd304e20bd46384189881a002415682a707020a843038051078e09848f4833f06aa06245c18c931946305464885f10cee063464d8c9d02ce19dc2f88289163e09cc634860d06ee186418f87450f5d0a2621d861f0f5a1c445b48269873e0f520c6c0510542181c130833f0912392c7b59073031a10cc27e8b1f022a1a4c0e480010dd61f420c4c0510542181c130835523d20f1c156827704e206241448165160a2e1c5ca8b7b170a09a45bf4289997232ac66b8b35183e09a46394189854209c4303827700a209841aa91e9078e06246108cdb195a2cac65d8c7504d307240b383da83130a84138860704ee01441308355067e47a41e382ad054e09a41f78c1118f631ac636843b0c3e072401681670f5a1ebc3d987110e061d545b4818b03120e741d084ff21ad09a62f4860d04d22c8c58a8b2105921c1a134c60d087601644ea87ad0f6a399438886eb04d20a1c144837718322da465f4289994a0a2460b440d818a0024153864105421c146618c951966181c13b8fad04e22c946638c6f0c1a01640b28cc5087627543d687b51cca1bac1348377194e0d6c60d8289839200b403c416582a2122407440c5818a0e040b28c5e82d708f405180570da505960b5803100e2031420685f300120ab415382a1193a2e4465d804923d2336c14483c706c217441388c7508a632b41a2837708ce068473f819d09fa11940b284010b8a1daa233cc75197632b41bb8cdb068a01c41fc8a25100224b421b8cd302a203a4071848d003a0c640d2445382e2377483b819d075214c484a4289854201248f48cdb197600c461081c906a20a247198cac851314042f981670c8a44720b5c0c500120a9c0b58b2b04ee32720b5c0c50702317a062c40d07f2002415682a707020a840628433087210d40b5845318a22df414480471f262f1c17a83ee88a70134546836108a62e0c58f8c9b029603a4071848d002e007404d81a503be3a82229c361151a013413b8b0516520a2407480e3091a00740d2819d06331564750416b818a10e400482a7070205ac6078b1504ee3052164c71107de0ddc143823e82d70e04004816b018a10d462e82a70ce631420b5c0c5086a10e42f98009055a0a9c320816b0bce0b2418c8b83163e326c0a5827323d631a4232860d09221dcc3da8618863309dc3398b2882d7031421c840d00120a9c1b1816b0593328c13b8b3082d7031421c8009054e05ac5918277192505ae2068355018a10d421c8009055a05ac164827716090b2614482c904ee2c82164c501007617cc150845318461002144c14902a22ca20b5c5010076031421a84390be6002415682a70c822e0c58f8c9b1922052c22991eb08ca1002062c009055a0e0415080c5005200c40b583ef05122df458c81491f26) (ReplayFast.packedGroup 6 0x29ea452c071048613dc27d85350a56019c0538027009629ec541844f0872229241cc84f017627543019150800f13d427d8839034a0104027898f000e275653d85fb100226bc01a82510e621dcc543914d1505001e40084f50342071c29c852b09f6069402081eb131e013c53d85fb107226bc01a82510e621bac37983d7057a274c27a82a105a229ac09180750002001c21b80cd14fe0fec5094917909e2a1c4d785830ae645443018a7b094211cc48b4801867e0d341a7834113f22a3c5378839135e13ec25189d514f620044c74839808e459a400c84f150e2a0c21c82b5107100a61318a7700520cfc1a08a0f100229cc1d48a6e8053277401449d589ea13ec020835f034924be27a84fb00822752014c92f0051289e1cf83dc94270514444492f8e661d6c4978a82805300a44eec5ef150500a61288029005e00e44c789f913ba2842507c33f068244e453749f3807e13dc27d80a721b1277627a84fb13ab076c0cf49c993fe07244cb452d8a5614b24c3c5a5093d0ab66be8ba7055a34e249cc2af0566294a429c221028608d2428c34f1b4520de41b86b4909f17f48a8484b8aba026473a48479cba23e2259c5b10a6a12cc2c7483b98822a84615834f189120e6239878c906f1aac1f043bd877e0ef2418c03122d520be2cb8f2c904f134c793478d807a1e3215ec02b057901ce2a480728ddb02c43764821807a477a40cc54d23a9205e2f99188902b164c40b480189f620023ecc2ad0fb110062fd840090270d2c5b4480d826a4272405c45f236120262d28b648b5b0c0c180892087db13e47c0400b87da002a254c5ad095120168468412900314e440247d98c521f623a9c0df21d11cae04b902e800b17ac3a8839b000a1cac3a9436186c201340ce47fb82e20d5c0d14401807a1002392c5970e491fd60f88df88fd707e42ca90f48fc300fc7c946c19156060446b463d8d8218f23c9c03f0156052c071478d8bf6402412747718bea376a378c7710de246a23b8c03508e2046c06646b98b4a4452349c5cf127117de2fb8d3705e62faa2fbc2f105de30322eec2b30bba0bc41778b788bbb2e8c1798b6e8baf34bc6c282fb17e90d1e1a386928ba310cc218450381263db219ec65309ce19d2103c5411a6502fe2ce80bf030a081a0c4c5970e01026e22b84c51ddd01ce0c08f2a8043477480a401b83e2085200ac85f10a20fcc00a85dd004a175c039809b0a0616cc42784c5067a21144298661003639ec3b88daf1da627942ab8827033a05143fc89dd1016312a00dc593098a214c425854f0bae006c41a826f004208bc2da87f903122042010c593098a214c425854f0bba00847b385b50f2e1e0451c80ef05f20bec63c8c67061a0a6a0c4c5d1031115a604a8e088a07206442880730136214c425854f109e3fbc3cb87812185107e74f9160813701cc42287ef109e214407b885110220c0c76e407380e6026a085ce8b1e25026e3fa87ee80e71fd4039809b046a006c3fa80210136042c42880f7139227941f08bd084632034425409b867a214426685f70b721e643ef855f08ca1fac40888450136215c2a48789104e08c434380f7108a13342dc87990e2a1e5c3c091d710420f44406884b1a1215ac84282088463152426685b90f461d9c3cc87df0c421e5c3c0850315821b2c364803b0ada15a435d86b90be627bc8e08d090956107c3c6409b87e6169475091e10f2501ee0bc911680e71fe440687f500360cf4118802113aa21443e887f5002a00940cf801b013600843f0882f00f620c40398181046e2c523f0c551099a17dc2da879b1d5e20440d685510fc206044238ec1072e20ea3f0c1ad09fe073c41c42318fea21442fb87d1101a154426685b50f2e044400a8025033e08c400d809b0ff606ac7d487e103e220223fdc8130ff620540398800901b138c4f9480183022c523fac7f5067b0cf441b47f5902220343fa880113ca15c40dd855f07e60fdc744905703d12006406880114261fd42af89e5141e175c2ee86610042006c089857107e60fdc513849b0932270c4c34a2782f217dc2608f690b71283e2b883f307ee2bdc0ab814d09351fd642885f7142620443fa87970222283c3fc4a2583024112406c811142617dc428880d106a06c407c8f2c9427200440c47d187e6005401285570b4a3a843e889eb8b4a27aa400c801108a204473d88351412179c3fc4801908a0fcc11785f710a22004819864110221fd43cc87150fbe1b343fc85d11dc11fd672d87f4900308bc00a80250042006c05d81371da61fe44008e5b0f321c5410285d182fe17444134a0f835607c47dd4a09872e46ca4eac10d1da526c62cb8ed6933705e4343892c850f08bc143492d9d9a3aca48cc7671d2d23367e38ef69197139c06f9184883b130c22b841d1eed205e2a48e048ba30fcc0bc81810ba2215a406c4c910a6212a3f8c41d099241023c7c78f184e0d141a48c28867b0cf442243c78a9e13241e347e39a1e457a392cf751f451a4e1a68ca48bef16542d1880c867b0cf442f45e7845e179a19ec851067a1fc435e8595103207e43cf85f707ca148c0d890c5106a1e5c3cc89e50eae1f7c09f83a31d1e0d1441345f78b2a1af40fc8e530fc61c9439081110eb21f7c3cb83a3074a1b347478de70b7219dc1a28629054e17c426286930bee191a3f8c33d102e))) (q (q (ReplayFast.packedGroup 6 0x49c3148471019a1bd43e08acd0bd2191a15ecab908e22ad2129c663047d083611f820d13f62a9415280330142060c52082bd0e621bcc27a85350a56094c3338aab024e03342328471155a1f3c85c804508a10af619f908084a702841528183148200cc19f8aa90bf6094c39886f3057a0334093866715550af62378473155a1994555423f841a0ffc11f82bd06b20bb4580428589f213ec1d48386847f1a1c03c420d847e0e7c18885bd05da14dc29c82eb050a0e2c1064285847e0e7c18e824906220da41b785bd04860bb414282fd01760c842df8a3086430bac11f839f063a0924188836906de16f412182ed050a0bf405d832113da16fe30985c709f213dc7d54321847e0e7c4cf431d86420c741908311047e291c1cf85bf050a0bf405d85c10b8f0b841ea45c18c8218b433b432186420bb42e0823f073e0c4415285c70bd709541ea45c9844208ca2e3c24109f213dc27a85350a560db456986050c26179412a82730c5a2b348c8899713922b3c091823910c22b143958e42841b277c1068ae48b8308fc1cf85bd862214dc29c838d05d20bac53189cf16c22832190c5bd148a090c11f82a5067e13e427b84f505da0a2c17589fd15622aec4ec816706c6184c1068abd04ba095413983750bca2adc8c88995230218b42f5874d157217e43e0864702f62aca18ec2e9146d08fe11f82a501420cfc18e89fd148a00cc0b383208b7f0bb452a432193721704146431d847e27f4124823f06220a94050831d05da1c0c55d431d9026095412d8ab123d22af211fc311054a028411e833f0b7e1b4c3949081063a00cc0b3870310260c8411f85c90b8e0dd41bb828d0e721b5c02a8eb90c111c0e29b85390e921cec8c3828d05d6188c1748677071a283453189cf04420f8233bc4f909ee090c30985e504ba0dbc2fe8a52863b0cfc15280a10b7e1b4c394908109f213dc4ff89f504820d8c18e87490e76461c1468a030c460ba430089f70c26179218eca070cee0cfc1da831d13ee0dd410682eb138d1b4e7178711051a0bac2e382e9063a0c841ba8167138e08344fb45bf85da0a94050833f140a2b4c0b385bf14aa42043948e2f0e220a342e383208b7f0a9405083631602204c3a687490eb61cec14685bf0b86186457d460994be29a41b18a368bf302ec2b983f90b06128427a8501114224940e48473157116f61748a5c87ff0bb455742bd85da2b4a002c005147629cc03c825189f213d430283630d3d08e62398830830714ac29b908282f7119484440f189ea13ec29c852b234103a627a84fb21f100e630286b4805317bc3e440078876187a002ca7114e603a4078804700720b3c27a84fb033e05ec0718017038e001c1b28a8f0bf20d5c53788010052296413a898f15061c0c002873306ea1d6c13786090c3105ee29c852b029205340f540f1942200a452c803901d2053429c852b04ea07a411b40e98072001c40089af006a03a44c78a8322fe1cc437580f113f2072415e89d31422214c53b40f18a6e14ac07840e9907200e203ac60b0bde186201cca1114d6200427a807502f624bc0a389f90072060c15082b101d22a1c232848f083229fc53d85fb04a21cc43b983fd086a2a0a0c1c92f13f200e4400824b0e661d6c0c1861f1505060e49789f90072200412587330eb61f040148a590486051c4f98433150617bc11c8a7b086a29fc1ff84eb150e11940c1407780ae047403b43ff85b6123c38f4075935e00d44008a6b055e092c3988773000e09242c385850b0615cc541807502f624bc4fc83ff14f616f436984910f1a2a3c21a835914fe055411a866d05c212841ea84eb04420f3a369c46f08e629fc3368a868b7b2a0c15785350a5610cc224824d0cce2a2a1ffc02914b201842f789af006a2004157824b0e661d6c3e087310de6090c2c3858309f213dc27d8045004e027405c813d047210cc222824d14fe2a2c0938613019a026423888610e0e2a1a11cc04509ea3ccc20b84650bfe2a1c0c1c5bd0c3105ee124828280eb2a0c53580070a6e14ac03a898f039227e4078c3650d6901d60e389af0052296412185870b0613dc27a84fb00c201d40788a7b008a009c05c813d1ea62224222812714fd03c62f789af006a2004157824b0e661d6c398877310421e9c21a8a8714fe19940bd4075925e27e40e385ef006a2004157824b0e661d6c39886f3000e00a452c81810c56274c09e8075008a29ec2808a8f06b203c40bdce25151503c629b8539041a0e2c1108f0280eb00d440082af04961cc4379862b13a600a452c8061048613dc27d80271ea6027421980cb01a209340938a8b14fe11143328a7b08e62a1a003c5370a561ad400389f90072275450888a514d62004124802914b201d44c78a8322fe1cc43b987290bde071c03082430472160c27b84f509f6213c54382b1122e00fc4f98147004e3d844e98183013a10cc06c80f11fe60ffc53d40f1830205ec4338f3911aa03c43fe86d2922f213c170891693ab001c45289f90072200412485370a562a0c8bf872f0eaa1ad48a885cd07360dd47b944eb8b0614d484f84ea914b01d44c78839805209d452c407580ea01e629b852b0d6901d6400852b000e14e403881e913f2072401c802914b2213c54390fd0e621bac41c89af114a274c02b807900ea047c08e8a7f14d60b3c0b28a830872) (ReplayFast.packedGroup 6 0x418c0ad8f7900f91ff60b0803f02bd1fce3d2830f204a05823f2c7fd07ae040c3f287a509c240940ae82d505050036808845900191f963f2822f0fe51ff618683d68fe70f4c0818ed3100220ac411883d100e1fcc3fe900290031fdc41283991066203c801885a8ffb20ac41183950fe51f9608187e50a8606dc3aa845910b62bcc4208825109a21243fb84cf22591f9608187bb844a2934115858b07ba1d542a08a2e8977040c27084bb0f76162c8a741c18206009c0e08ae720210036006801701d5183602c860d200d1f3e6ac82f317d91e961fb87a48f9315d42bc80b88f830a946aa47af98ae320c1518c94896f0fd41fb84b700291e9e31c86608f1b02ac3c647a587ea1d5400a4725899e1c923d0cd69186e0d0c6b04791952a29d415289b6855b0ab43c887a1054a2efa3d0cd570f230acc1538ba48f1b00fc075477f85de34aa3b9c35118c91d5627084b88e9b077c8b38a2a8e97006400681a48e931164838473b801e30e239cc1db0e6f01040ce472f8c0a3eb2394c2fd025204745ba471f88b2384a38dccb318ae0d3460d47098b4a4742189c5f11cc1062e3de864682cf0c4c066919c806706c41098ea30e421d646f881670e2a3f7c01986bd03e20e9408887970fbe168c8c98f131bca3a3c3668471031617c431486470f821c22217cded0e421d646f883110fbe168c7288179085e3a3a388c5a51f351c1632988cb01be139c3a982e31c8602dc4c346e3a2e61b8a35dcee10d99189e35d86270d991c0e2ab8e488de33db40f181b704691b7e3cc91548dbb030c38d877f1e9a2b6a369c4ad0719080e14d8fb30532080c2c74685856a1bc233bcde11c4d187630e86771ace0d046804677869e0d14679461d9ae633d41a48d5e8c131e7c1f245f98b463c822f4c0b10219171e64d8b2902462e3a2e0c277090e114472145bf8bde376a195c32b0d0916f62ab854689ef169478743ff873218721dac59722de08121cdcf93001a408a1c3c7130a46471a1b1c00d1ea10d760f0828286b3194c06f849e86ab152477f432184da0e3a18ec00f1e750af607b8d08853b100c71b42859bfe093212ec597187d094e39b824d8b2e1eda125c16700661b7c8c042498c2210c211fc1f70fca3aca106c0672055060e2d186b70aee1c543ef82091c021b2a0bdcd2d05f635fa066c7570eb901e627d90d280eb12b41c7404580f208340028075075601141ea405b8442051411a404580f201d41068005075608fc19f817b063a060c022824b0e661d6c2c384f50a72016c1ef822501620a7c2e78623145a2b8c8b8846514461044219861f1451016e03c8075041a00141d5823f067e05ec18e8183008a092c39887730de61cbc3aa805b133e09341ee833f0a6e14ac1ba86b505fa13d4124839b038e08dc19e84e902aa3e7412981150199094e4f4898b13c645344f340cd813e0bcc0668afd08e62bba126c23f00b60bf433a423f80f208340028633058e2d14106800500f208fc02d89df05e62b9211fc2c714c901e60bd805b041a001412284f909ee14d429b80790c6601d41b486d50c2e1c141b94075867e05ec18e8183008a092c399875b00b62b9403a8adc80f32b3c0c182fd02f602ec173833f063a011412587330f82016c106800500f20cfc2fa84f515a62b344ed8625047e09345718ac50866119420885cf168908ee1cf8e20808b09740bd805b14aa060c1068005053a0b1c529823b14a217a4305824505fa13dc27d80b104a6019c0138283008a0a14527429d82f6083400282fd06d209ec36a8a4a84bb05ec523817b00b608340028a5505e6272c54b83ab1495060e157817b041a001449c82a100b62954871823a82f7016c1068005030609540bd825d053a2b4a0bdc2550306016c106800515a605ec14ed0e305e6276a142c23f1e8618620bdc4f5159e2b4c56686250c1617a430c87af0f2208fc323817b158909761598ace84932aec17989d8847f1894239864684770bcc4e5407985e62b4a02dc07900b627f203cc05b041a001403c8e2d21260f44558407984760a8403c831d00b6083400282fd067e13d455882c7148a276455c809f02321e8439886f3019a119415e8473100a2aca11dc05b041a001411d8ab114ba08fc142423b80f20bf4131827a80f30834002805b09f22ac415f829d1c5a0a144ec82ef14b9016e106800500f2092402d82a1056638b411d8d8b07560ee456789db0b820c8211dc20d000a01e402d82a10b0e161411d836306ba0f246c5423b841a001403c805b054238b4159835504760db452f8d8b06461e9211dc4f9053a0a143318a6680b701e4106800509f2097415f829d06c638b41428d8b0a6e14e41c6820d000a0e7c1d58a6313be28045748aa70476027c02d8033076a0ddc0b3874b103a1b72142c5370a720a1212ec079041a001431c824509f213dc1ac861304ba17921acca5f00f2083400282551c5a0bbc4ed435585de277a190c2ef14bd01e603c82fd04f6083400282450c7213dc3098696850b1e941c583ab1b15094e17e827a847f0ebc6c5420d841a08fc190820d06aa094c11f82fd09ea0d64142866514962b843148ae308ca11cc4028ad686b30bac174820d14c6273c1d4899f14190c8617482eb157e297c8a389da84a70834129835900f10c7601a803313e9094e4ff82a5014200cc1298acb159e)) (q (ReplayFast.packedGroup 6 0x22924bec6910bf122b638a87591159258e32a8a5692730acc366492f89a6030c4f749258b9a3dca46ac25511a906560ca91c2923306042a6870e90430e441c588210505245e5f88ea91a7105ee0bd8bf0920f00640da8fa0818b182c06247f181f21fc44cc438783e23bac1c38e6e8803100438948a5903616da098c55f0262229435a48d587ce1d743af87570e2a22b63ef88609153061c348892c914b05e489b48a1830e402a386ceeb1dda0f8a26dc10309b51aee1e890be839f06042a6859d039e1c3438a87df0d75219e45691af11511c3e1cb870f039d21866f891991e0121360fb90d688bf117c31f484b84aa3dca41cc1b903d5162e8638160879316242c583c890571f7c38a8f4090430c94812481f83ee433a3fec81b2189142e860879687db16cc7e289e5238900ce285881f00660fb44b78375038e1ff42f388888ffb3a5c3ae88210ebd142e1f68033103e0e7c28583d512de07dc2cb839f0fca222449487e781820c1486b47e5845e436a285c97d07da207c019896f073e142c44485970ff9142e32981b709ce232c06f822f0a151f7604c86f08067207c1f6803312f91c762bb85890935141e389871502221e64283450b861a3b143ee882a80670e7c3f280330e3a1aac2af912301261ad4187850b05051f96019896f129e0e7c48883d5085e0fca1abc75f1d2d00ce01983570e3b08d40fb85970abe1aac744817904121c743f38f0b1d650d5e1cf83568fbb1f740af435781be0c3427381bb0ca61f941ab80950ad205748ca87dda12619d21abc6ab0abe232c06f830d09ce06ec7218adf0ea63c5c7b6815d06ae267c1c5403383ee165c01982350abe20e438987dd04123acc0bc8687107b2c2c35a4033929e0a840fb8597073e157c3f2833f10721c4c3cb87dd041216dc75981790a9e1a1c0198a330ad100ce4b18033120d20e64a781111d4624423f2c30d07a61f92415ce4305c120960fb8df890471e5c3cc88218eae1c543ef815a903f207c1f645f18be21af40fb919f1be20e948c0828b1fa9207e40e88c11cb61e6438a81f70b2e08240bc87df0f2e1d5c35e86cb1be21a1c188836f04aa3c1c49440cda33e0334894481d927e097446043ed87da23c240dc9190f45204e1b3827e8e7708bc73d435f86be1ad225dc20f084608d43b543ed92b612ec1f6873a900f19248c7473b92de165c39d87fd1111201627180991a651ff63fe8e9690031a1c2fc47fd8eca3a7c2dc914922c213044bb884b13011eee3ae87650e9e3a7c1bd85b68e77179c48843ed89760fb44be43f3a35e24fa1f6c3ed07e625bc0f885970f3e1aac2af8e5d07ce222417e80930d6a3bf41b3828287e70fb40f8859707e60f444b7879f07ce0bfc49443f3841e0f841f681f10b2e25bc3cf8cc107ce08d417e82ff01260a0c12a892887db1ff43dd86ab0abe083c4b783d71cba222427388cb01be0c341f980930d6a0a0c1408efd1f9e180c12b8e4304d61cec08983ed0d3d1ff64b781f10b2e1e7c1f382fd1cba0bfc44489290fcb139c2af865311961d4c06f80931c860b8c6998fdd0cea18e430886608f7724fc4b791af129d1d5638a87df04161b3405d8fd08e5f138c33a44bb91e2256c46084b312de01be03791b289672304772891088271e6480f440182223e7a1f7c0d71de5092e2a28e468487150c79f422b89120b9a112c6bd215105ae1c9906107ca148c29083ef0eb9059e35e816682b707dc6f885a31d663c047ef8ee9049501f6856807d0a3e406203ed0ad1eca37ea037c3970732253c6d7893e80ab01a429a858f09663c2201dcfa70801003627081030f4a0034187803b04823fac812815c80770c3c08187a50076090c812828280770c3c13d400d82b61f9408187a509c20c3c33a865f00de003420980550505003603784e1061e056c03e87e502061e94006803b00ab051c812905d05ce206a01dc4e102061e943f2807d061e0a0c006c103022a0904812815d0092067401380552022003426f84590582392c3aa803b1aee0bac5fd403b844a0bac6bd8c37168600ec0b5422598022f145888bfd206e3012037c4e1061e19d432f815b00fa1f9408187a5044a1cbc25d824100de40940ff815d070201240ce80270456440a25dc4e102061e943f2807d02b60c3c33a865f0e5e12ec3e9883a8e5f040c20990970977057482e82e7103e4092112c4e1061e19d432f87e502061e94112841309764094121827a8977138408187a50fca0c3c33a865f044a0a0c209c103048201bc30290251da607fc70a815d1886426c397422580fa068418787e502061e942708413204a057441d8049004e44043f2807d034220ec844900f0449104e12382411a4108ae2ba9010844b01f40d084e1061e19d432f87e502061e9408a822b1da6104c41d8241204a0a040ae826f153a015411284bb0eaa0bac6c08351186d1d566a88d571ab630cc6a99037167912ee5e283511809089620984bb044a35ac61a8d711ada35cc81b8b40897735146a58b3b1a8e353481b8c30845720ec037c103048240940ae80491bde01bc1ee422585d62fe20e0c4cf20d1056e08184e10976056c33487fc82b7138408187e502b6150c3aa85890f4a07042c589cd03860f74114415b89c2040c3d287bb038101f608187a509c208bc0db82250456162c3aa807d03823f14791407d8116) (ReplayFast.packedGroup 6 0x152c47c435f80160e8c0f98387071606ec355855f22460d7c2f8438b83e60e2c0f8859d1bce1e7c1f38de50f2e250c08887570d7a3ec21c5c1f312ba25446f687210fbe1d6438a85eb085d0e1e1d1800b0a110d961d583af071507ce1b286bb0b321aac2af86b50d0e0e1c45087c5108e05e40f9869b81263bf21c3c38712810d9635d813f052b27940dd86ab06460e346178fc50abe0654135826d0be21ad471a802712460d9434d82951c2d1aee2cc86bb1372228436346bb8b321aec4a88de70f2e1e640888715084605e42f881a91f451aee0f8859d1bda394439081790e2a1f7c10580bb0be2092c34386c9220e190415982fd0d7626622f8c55f237a08d474645998a96142447c454b9142244a284c59d1226152486287a30ece3e5417e8e9705fe21c447a8093217913f635486a70e0d0e8e2a584fd00163fb4458870b06ea1af40f8800b0b3a14246f38e850a0e45743cb8f010eae05f43a883a28a9713f400588ff113e3bdc2a687150f3243144d744fd8016152c11984fd0b32068436087f918320e6477288f88b331c2c19185490b3a379c3cc86211f2a16641e889948b33166417f88a28b33379c3cc87df0e2a16740c08e59040a3b8449c88f48a97002c284c9131fda230a0c6c2b5171104c617f8f948017063400581310a12271c28485e703e514264a088a912b912860fb875921621d52210c55f07f71ad43438ed487c715cc2c184a08263002c0988549031a167486287a30ece179c74b90c50f321f7c38a87970eae21ec7ca886104aa17c2098c18d0016167442f885b238a222c181895d11aa2132005c18d0262002a1cec08f207104c61ec8ed3036e1aac1c780670e76157c1ce84fd1b5e379c3d186fd0e7607cc3558f050abe06dc76980ef11420c0c35a81311f9a13542668603126e26ac49e439d8d563c1476980ef1b5e13f444589410f1225f428f854b0f0625e45a48fcd0c0617f44d58983215a25fc27190230939002e1fd8421001607cc132c5490ff907ce450887680172504445885912a21a441c981870b3a0c0c1f1870d0ebe261c0f987150c421b3c13282050a120e742f9800a88430fec0c6859d0dae10842cc897f10b6217c61781b70abe065481d820f185e157c4db830300420f9c4c5875f105624aa210c4210b3306dc2af85490b66167437b8549218a1e643ef86211f2a0bf42f883d1109609544ca86a907721ad416f86871d6d10862ce81b7041e10842cc46d78dc21b5c617885f10b606dc2af81952076116426c90711f8212e432e854112451b862ce86e108421b5e2a481b70abe16cc2ce86d70ded1da635486f98616212a37bcf9505fa17c41e8825510962afc282c38304f510860778c2f036e157c2d9820f136e260c181855f0a0a108449583d104aa0c2c425827b15260e0a370c1b7041e167401085990daf15242ce90c51f2a1e6417e86210be2194c1e882550da30b7c1dc89948be30c0c17f88748b3330bc2af89b713060c0c07b8505084224ac1e8830b17e1141626084cb12f2026485a8d330a82383c4098b488843030409786f70df21e0438a8df9040a15ac0bc8f35216a25e21fdc5e70319094e30f90050001073e3b48e9c831b073c12987f907f6152486288a10f32063449943fb918625044ae854d22410af605d903284a7073c15e833f0b3a13b412988b1118607dc35e85ab0a9243143cb87990eae15bc38a87df1fbe3c0474786cd08d617c2129c59d030215341fd90c500e6267c3cc87a30d0e1aac38a86210fbe1d9c5a48ef71dc2081440c86cd12ae166405d83f90c8240cc43d91c10606094a1fdc54d0b3a25444ae86ab03ee3bdc28286d10e2a0fe4343875f169225e41fd897f03ee033474b892b1196222a0d9c6d70f5206cc21086e08bd717ac43042bd8b3a246445888c303ee1af42a490c51f2a1e5c3cc87570e2a1f7c1d28fdf10c20a9412a88a2839f0af40e787b50ff322ac45088c28f6b1b042ce854d0f12250449890c51da639ec3cc82370e2a18843ef8137028a3b8410288190d9a0fe43208473093a24ea0e7c2bd039d12961cc9002839f073c45084a4839f250446181cf0f690af63fc8daf0b3a25444578549218a06043cb87990f021c5431087df1dc2082410288190d9a15ac05d847307f219044a49033093a21e426c84e312960af44a347f98ff2167448c88c3114a218a3fcc59d09fa246446187f90fee152486287991f2a188417e82ff11460f444ca825506521d4c1418e4d204a3ccc80e80fb051e28524e3c3030a9216747ca46d3836e16cc2af822f14861b4c0fd8fe8909b257449580c11099266647a8fb712551c2e38589989373250448989e112a126de445885b10be290c48949af9fda244a4cfc951119a250a4ccc8c3113e3edc457470b8e16254472c88fc8e171c2c1cb89131fa623f22f8c17d0be1258e4b18405893a127c2028f48932f1bec3b183e6932b09544eb898f9dc60da24c5c25507a20f9c3af87df131605e41b983690d0e0ee436486cb0c8215b417280bb21ad262e12a83d10fbe1c542fc8ee1040a1a1c36680bb13ae19041dc82e492fb061c4be46c1830e1b022ccc9590b32255a369c1b70abe1aac1f68e89234e0a1c27d81710da5261e3ae875f0e9e18848ec498184da09ea363c1f11282379449844a5923222aa0e7c8c3039e1b1c25248a58a92))))) (q (q (q (ReplayFast.packedGroup 6 0x14c0e5888b0186155c0c980ef06060f9c3b186fb1db604bc095898309a201c47ee89788327222c06185a10606435c1f3856d0ebe1d9438a877b0fbe081436581790d0e146475283f90aea131c36e898309a23ce44bc40538396064c02985970aae12a411883031d2e3e543b2854f1d3e25cc8b080991fba25ea118c1cb032612a40db80530aae07fc26d84c109aa1334118840f07023d7c424440f881e46dc4ba44db8b2e206c2dc44c988360faa207d10b081e25d2254c4a9141222ea254c23706ea07fc3e8837b0bd61aec1c091730d92138c71487371ce10dee3e8855703fe29342a185eb0d760e04364831589c63b7a029c5970aae13d40ff85b3110a1fb43f78315101216941c081b70a52141c443854710ee106c1c9837b01de0fac26084c91106144c714840300a6109c34a819122f638544038de10e210fae2cb85b90f2e136c3cc437b83fe1fbc3f68381110e06dc52683e50eca3a7c2dc906b098212a44414193839625fc2d981ff09ea217c42d88090b4a141c1c089831116155c1bd80ef032606dc29489410726151c02a83031c2a0fac213875d0ebe25e43c083792391141e3548ead1c2a3cc226dc78106f212aa254ce29081f100c0ed844c83270dd40c9437b83fe217c42d83811306222c1ba830301ee064c294894107262fe45f7830b07ad064e35d8193207e1b021bcc4f50ad611540c1c1830b1d0c7676786c31c2a3ab488243159116221443181ad0d8e3f5c0bc91cd10ed072e44484a1130a066e40d915481fb1a74063c5570d6901d634386ab0aae13d45af807480df1a74125400d81fa0032009c0130b66002c03780c707a6072c0cd81b7045e3a1c3f281cf9f8a27943ed419b80de072c2ab85a30dae099c0e786ab06ea1ad43438315116207dc0cd8823117a137c2cc43159cb61e643ef854a84cf25044ae88c31da20e6445341cb90ae261442a893f12b620740b586d3129d031e005801300de168c0e585570d3a031c724815b0d3a155c2d1830f0d6a1aa436c85990f321c5412181790a32392c7b942438d9e3a7445840c78026168c005806f0396056c0fa869d0aae257446180c71c922542063c1f70d7a39dc495830d072e0f943ae80c70ebd07d634e855712fe22ec5048e491291072e2508857130a21544ad91c503ee1af44608e771cb624a43cb8799061a031e3ab87150fbe3f7c74e8eb30d9a02ec0bc86870c8229b47fe406f839601bc2f3855709ea031c35581c31cf60f64769839103e9031e06385a30486099c45588af233a1d9474f85b90b32131426f88bc84cf141c1cc91b2848724ec45d84a51291031e2d1897f0bce031a0bbc19102ed031e42d855709ea031c73d8ed303eb03ec0818143028a04f40e185b30d56151c1ec8f05071e0a0c19684ad0e86014422640c79282230c0bf839910ba21644a881ad018d01be4c285e700de23020e5cdaf03ea155c34e815b0486072c133823f0d6a228c36c882b0f321662133ce5b0f3220ac11f8a091239072e6d781ca848736bc4bf895111860e5c1f2875f105624ac11fc7690d6907d66d78857130a21544a791c5141223020e7c93b12b2097445d41cb917628244a4419b8d7a13142f085b90a3a1e5c7ca875721a212a20adc1b7045e1a8a063d19d0e1e1d743af87610a421d3c38a87df0bf23abc1bc837b0f860814770868f0d16072c18a805904ce07d406386430d99033625c80148027002c23284a10aae004c0cd83d3019a06dc1178e8721b61aac3b68fc50fb5033623284a109ce1b5c1ba80cd0b2e056c72d8599116238a44cd851282b71e5c3cc87570e2a1f7c0e791310d0e17e426d817f02b622c20e7c179063a0f4c2d288090e2a1f7c2fc82051dc23a7434380bb0e1244ac366840f04c20a5c823891e819b0f4c4ae88c3047e25040fb85a30d0e05fc1cc81cf019a144c17e87051255066e009855709ce473434e819b0a5205e428987d11c920f742a985eb0d9e090c0818dee8d9f165c36746d782ce1b8436b817f0a0d1b8645888af02d622aa36bc6c712860974498416792ba25440b389408d9f396c36387992296250a121c597116222f445c8e9d1bfe41aa009c5e70aae07fc27a84e70b661aec00986ab038639ec1ec8ed3048604f4738807480271f440098e29032617ac1c086c98d9e1b24457817f12611b262cb8a090d91064e461894102fe154a009c7d11012155c0bc801307021b0436785130806142434a8e1503251b3e36788af128e252c49884c922591b3e2cb86c70d9322e445e88ab20d63a048ce46c7872e1f5a360c9511282154c8ce851310021d7a35dc7d103fe16cc6d791cd0d3a05e428985530bd61a742d288090aae13d42f8d13b0d6a163c22d8eac8bd71fdc50488328aa7230c4a889790aa61c3a2ccc5971cb616dc2a788b88a9717e40bf8e8f1265064e2d288090fa2155c27a8e290806142400985e503263cc2284c4e52289141e504893089b73acc499423f92ba08fc4a042438206090c26d44a18066261203dc07b025510be832800c8747263c1b543a18aba42ea1c5c6ab0abe448c35a867f20ee3a241c3c3a11df90d7e04a84e91a6507ce0dd86ab1692266c2b4400b8746002c1af81f3070e0e2c217854907a607c42ce8a3d1bce3e5428387970f320bf410586bd0eae12841d282a5123510be8758940871725744508932870f) (q (ReplayFast.packedGroup 6 0xa54029887908ce252214ac86308ce22ea121c8c312a2222c2d1845306f216ba10ac1f111120854118c467006508564a68053117d082e105891310e223f444f8231052a1b1a105c89d11f6282448741678abe1a740cc883c80df004c0b3806f063e090c10586ab07ce06ec1fd8fc503e20e2c0498703061e0a0c28182810d0e1a540bc8191032e2a34136826b0bca17e40138c451c6a0a443908463042a03bc05c4243863e004c0b3806f0416090c2a28409081e140a121c01302ce01bc1f0831f03e2082c2ab8093061e0a0c14086b50d0e0fcc209841f07fe0f5c16b824302f23e141ab826f128e184c2a787f120ce252a20fc5971bda0e4c728811102f21e5c1ab85b70a9e24da209c59703e21822207c95102f2168c72844098a8a165c36c850302f2394421189470e2a153c20943ff838e0454049828316a236fc129843b087210cc6de8dbb09ce392a1f9c951235e250218fc01302ce01bc18f820b07e6244a1fdc0150b621eca1f9c59703761c0c28186870a2205e480785f912121e642a785b687cf155c34c86b4863f004c03781670416244c009831e86b3139c1ac431f861e024c14082630b2e23e447e83930f764672105c23307ce0c7c2cb830f03e23b947a282ff1146082c86584df1176026c45e420b8b2e07c42cc88b90f2e1e642a787f102221c5445e82150416138479e43eb89863cd21f3c2850e061a1c489839d8b2e227c38088f8850b0a141ce83e7115646bc45743e7835644d47eb8930863f250418f88c2873b219c18f8940850b244c44f88f9094a23f2037c1670aae1a74724816700de0a121abc0951ede0d7a037c1990aae01bc8de428582ce004c142835706f61b6407e437b8b321e5c0888ded1cc622ba1abc89f06ae0e5c47e4357a366227a14ac179239a242a142c01312260a144a8839711850a1672a895083e7065c35c41678026002c0b389850396157c0f9891101263bf40bc8213884607d6109871503e9090e10985f903eb148c20941f392220fcc4a741cb8466072c460816b127d072e0d088f707fe22720b5c1ab1fad059e009800b02ce05ac4c281cb038e0dd44ad81f3104625dc2a7901e839712cc4c2416b82ce04fc4c282950965059e4c2894f02ce157c2cb89111ca237b40bc81110f2e407c2dc854f098225dc04a8f6f08a1059e4a78911226a2302029c3971ca9004e02980130396059c0fa816b036e165c2ab800b04860d5c0fb8467050a1aac1818420850b25241428687125a16ec0bc854f1c52251a142c5970a2e144c0bc8947050a3a721abc00b0026014c0e5816703ea06dc0b582431286165c381868706063a5c7ca875f0a9e44942fc4243838e165c43d8879048622144118408848721ec12182678d0e1c0a121c92d0b7605e42a7910882d7004c02981cb02ce07d40db82430b2e0dec13381f702d6119c49d83570e2a1f7c74e91cb1d1d099e0db837b07a60e720c9d1550b96119c133879902f215b41fc87df03250e76499839306ea0f746d3437b8b2e06642e2852907f2099c4ac81f70fce249c12a90b5115a25cc3cc824c84cf030c8aa84670f3215ac3bd8de28487165c43d816b10ee14a41f3888483eb004c02981cb02ce07d4121823104ce0dec1ce85970e061a1c1818ed4873b165c45889330aa2396c38b817f07321e8c1da8ef50ece46ea1bdc6ab0d3a2d2440d859884cf22bc36b8949239e1b3a121c87b10c621e412e86ab01fa21da0fac01300a6072c0b3826706ea165c36b869d046207d48e6851302f216646ff824284cf464c431416780a6072c2ab80131116099c0b389510d5625742d1830307f5059e445895d06ea168c0fb81670fce1a740cc8529125625fc56d87130eae474c6f8426780a6072c2d180131116230c1bd895104ce0e4635580fc86f70dd42d1895d03ee059c74a875f0e2a2b6c74e8379a39e25fa18ec5511f290c560ba8e0a8397014c009800b111212844c2895b0186134c32d8f12825f3a0c8aa40538016004c0e58053025e0c54118831d036e0c542cb855709ea16cc43c87ed0fde102435583d91da61e5c3cc854701de3c141c787811056106c19783831e3621d44438707096a12bc1858674863b0c5411b8e7b046221e218ac31506f603bc1bc81b70aae13d40ff85b3063a1aac1ec87b30722151c782838f00d20cb4197839d020a009c04781970de10e7627a8557070604ac2a3841b01de25ec25684cd16920fac28787dc863b155c27a88351066252440485a5063a141c4a58547099a13221bdc379036e155c27a81ff0b663b4c41a8833129220242d2831d1d2e252c20f876486f306dc2ab84f503fe16cc44288790fda1fbc35583d91e0a0e3c197838302550c562ab81ff0b6608dc73d883510f222bc41989491cb616943cb87990f020de41c0837b129603bc26684ab1e6a106c18a8946825f072c2ab84f503fe16cc42f885b12a21aac0e18e7b07b23b4c2a3823700d23c141c7832d07061c0c34c8e1500aa143c3ee81e9073a12b2095c4f51012169470a919680a7002c00981cb00a604ac0cd812f036e16841f3c3e708131fbc3f685570b6e16e42a784c1098a220c204888687cf0dd42ab87990f4620ac3b38875233a21dc34e823e825f04bc118c0c30b42155c8aa85cb0f3205e438a877b0fbe2b6c2b5856d1bc60fe40c9ce5f0a3104be50488628257) (ReplayFast.packedGroup 6 0x119c4b444d784d223942af884510823b6444086a5128a20fc42184d7017f07dc4978549051616ec0be8689017d1a96355908b084225ba1f6c1f707da1aac845812f084315243e142698b2a09a4352800b11362324876902084d309a4352800b113621b42a887fc84d309a435e85950d4a002c44d8551232643142dd88db0f321a1c31087df0d9a1904005889b0aa22044407830d0d562d2447482550e0609ec21088f113a205e47948ef111d60fe406f90328d4b22dc13488e50aa223342dd896f0d0e155c381823e8b8725bc2cdcde51289142e15083d489af0a841344423801623ca1c4c57907110fa61e88954872f15441cb83e921890c760f890210f321c5426b842302f24734019428ba2d243120d7c2ff0639062e2858de6814b07dc35e85ab0426407c2dd87970f32208c08887570b3606140be8fa3074a37c40529181035e3b9a05fc54909da07dc35e85950b5616dc2dd87970f321e6c145868d0eae15bc38a87df0b861a941d280a5017e1b340d9818a8b5315242d447c38abe1ad43ddc6870b750c5e1228fc90f8d0c4e2ca8e6c851707dc35e87970f321d5c3ef8df105163a3c366831706251ee672d80730f321bfe415803289df00cc0fb89b087e30fc4277856e8ac745546fe915509a61e643bd85628b3713b42cd86fe8f6f0c147ca46df90561b7a2b7c6bd03ee15ba3dac7b5111a0e4c44747b5872e0e6446847b38d561ea60dd838c8f4b0f841e7479f84e60e323c4c1b11f51100649088e5120a22040f8840105391dfe437800b10c91dde480800b11891dbe1f7849c8edb325c5c58123164d11d63bd87df08e91da62e985d50d890cce19983ce8ec72c7c64c843919391d86090812716051d7e0928b708eb30024596475588762a8c1ff47378356154479746c18d821cda261c4c3099e13144b04751826a45e239bcdcb16aa10e46e143f5837a4192066c3f507ee0332392ca4715260abc4da4045808a2a4a261c965098625aa19dc39f06751c8609b872087e70fcc48b472180ce088483d46438442102a2d7c5af0c862d0a38cc74b1f0912961198cc885370a8414d43fd87fa129238bc1471ffd1c4e05582c11f951c462a787248c87190c6bc470f887247c41d6470d859a3eb2385c43b04a51c166a9904f177517ae02f8b6685eb17ac17a4701828e3322071c2a101c51bee0b887368def2c945c4812519891bc62ab855b1c851bb62bb8b4e8dcf15dc7aa46e18af23dfa116c1b704591b7611b82288daf12043dc46cf846a1e1a19bd053066d1b2e303805106160982364c45920f11b1e68f82ab1ab11b063608dc508762d4a360c435086e2d5a35cc6b91ba11afe5998b5905562cf235dc6bb1a0a0d0c61546bb86820d3461d465b8cb6373235ccd1b05563552351cbdf05562fb22dec4f50b791a166e68d19056a2eea32dcd5305563462252c4a5174d190e08f8bf089ef392c27b8e4285330a8414c46098b66476a2fccf25045917ae2f58bed05d22fa22f5c2eb0efd16be2d78b5502422c422f0c27b0c263dca1dfc67d077e1472069c1c50719033e067800301a5172e1538dc0808b01144da43fd87fa2c2408c8b1087fb04740918b7287e71f3c17682eb180500f61f98cc8805317ec01e83fd222200a22dfc4330829154e21c85528b5f04a408e8bfc8213045408445a185763f0a2cfc149007e2a6a2cec2c10e691666110880c8aeb019c2f44553806217b403b9005214115368fc91648a9700dc093846f0ede034a29fc5ff1eb9148e2f690a081cf0a84073452181ee238205bc0b70f99147631d86c489ff002466e44db835a073427f80711cd2259a268c00b10de030c48144c980123322263c2af18ad0636664818d18ad12f60b88f78848707cc12144bb92da37dc4b344b7861a037c81343cb9c2a0f2a259c54d0f1112c6356832f1e0912be00589208957002c4b843218d5e0c821c3c259124904062ac83871d9501fe27090df020201fa254c01502061e92252cb43022e2fc203dc0c100f6081222fc2a105460a9462b8faf1711114e7d282e685171afc14583a48887199c0ae44219cae070c41082831d563a1a03fc07f02c1107e85b84ac882711747bd440f900e12621e5cfe10795102625b84bc8463035c118409f813e1a121ffc02f0b7d0fee09a87e087e704f437643eb8b3a20621cec031102d07ce2ac81f287171374405437b8baa46921bcc59f0e310ca635484b0863f14fc73e429d8b461fd214acb6b08860474373428586523be2100c1910401090e27181f5237108c62738e40842b1974148845e841716c4357910483eb1174714840309c606448bd41cb88ae0faa0b5c54f218901be305877680a70c2487b40139c6a04aa005c013001601bc029816b1cba004c005806f00a6082c0b58215039608d40fa8e8902f2165c3818fd90d0e17e43cc87b7121107d63818687073905ae1058215046a21c443b816b10c63a2425d817903e9072e10a820b046a222401985cb02f23a240e5421592263974445420b841608541c881f1025d085635580fd1221082e1c88984825f08c4444405380de004c0058053025e397443b91af10f104be1428913122221c447e85970abe23e41c9919d025e1d944858e9f0f6e4584484829d1219014e009806f046a002c0298167111224444c281f10461014e105821504861a740f8837b0a26))) (q (q (ReplayFast.packedGroup 6 0x379c2dd87c30f2e1e643cd86870d1a1a24350875707e21c543ef836d104a3f7c3668627062202f432383a70f7a08f40d98944835f00340fb8073025e152435587c282b700340b3401580e6003400a81670ab2165c0ad854f049a1e6438a8e9d02f2002c0fb846712d21eec28b4167801622020adc00b12cd005600a800d01f900560398015017f066434e85c50a52392c1b94015802a002c2d4800d12d2209c4404015801616a42cb85b70f321c540068015110220942328033128a20fc42180be802b0fb4039400d80e60a1c039822f02ce056c0068015036e418c05281af144e3bea0d7c00b1081059e039800b02cd03f60fb800b126a03f409741a78b2e08240d3812e82ff002c42240a5836e08bc74385b3039e279415e40758d523c52039c07300ea08dc73d80a5001605fc1eb41ad84b217920c3c56d035d06063148e2b051903f60c38597034e3a7203ac07500e701cc1eb85511cb61e6c75780fc814b01cc0c04075838601cc2d983d7014a3b4c1ec81030302002c259818900ea25ba0c0c00b126905fe12e817f201606241338952814b01cc05283d6801b13840c08543037a00320c0c1031d0e10ba07ec00b126a2b444a240a5801624d412e895480e703f40d682371cf60f5c052800b128a2204039828b12dd01ce72d879b1d5e1e643108551001601cc0c083eb0d0e0fe426d41ad814a03f46d783d7035a0a2e34e8557047d06b60d681cd801625120d6c1ad1cb61e6c7578551001625bc0c081cd00e209541848282844b04f411b410b9c96114a07ec00b07ae255405280fd0aae1a7472d87990fbe1e5c2a8808b0b2e002c35e90e105161b340bc91cd0a3225a432080bb0b5611c423583d114362b2411b815709d242ba07ec08b03ee396c3cc87df0e2a1e5c3ab85970b561af487088cd0d9a13bc097846508e611ac18683d1044a422456140a58216002c49083d71cb61e6407e869d1082211441580a512d103f61eb8e5b0f32002c49086ff001624841eb87b90d0e396c3cd8eaf0f3218842a8810b1b5e06041f583f9128a03f426d888082170f5c005892112aa396c3cc87150b2e002c0fb881f021608248e7896887af002c45b425f8116173c12f83d58ca228821e9c0f7099a165c060830122d90f462d1856e83eb0fdc0fa43a3819a37ba1cbc00b0f690856361821486fb022c83f437b8ab614221b8c08b06e10db6045836c86e7022c1b9436b81160daa1b4c08b06d10de604583d686df022c1e94357892a14fa18ec08b109d01f62c9807c862b2fcc20241f583e607d2182c08b0745073e0dd81ce857b3f14369429d89f6241a134c0410e99084e354837a80f301e418a40558a760152102c5c1211106be2d18df882cf16a411781f7036e165c2db87990e2a159c104410b903e13ba045c08b0846022c4b840c98ca6037c27386e0818f160c83840a58aae13d40ff85b30b4a20242f8408b8116002c06381af0b2a042c1e888cf014a08d4436816704c50296045800b02160f4446781af014a23c40cc85290b8a0d5c47583f911d219142a784cf218a11d43cc40a58116031c132810b001616540d783d1119e029446d85491bca3e542b682fd06261a1c10240a58016422c47885490261022e05280c704ca0fa44aa88e5124206bc04580c9110208d414e81670e2a39cc4b740c983e2084c4b781990a520d5c4b489670c8a032486784cf06f1084e7db89448117157c4728c2f1242211442081bb0d56422c1b2896f1bce1004109879902f220ac7358efd0ad225a40458155028e04f476187c9082506be2ca810b07a209a4005889b035e233a134c10b018e099447288b707a224842ca90210f3220ac18e896884cb2324125c00b1209062e0c58954840b024c1258a3f0a0507e612590b4818f042c1e880c703f2002c467820510da002c2b188eb0b2a14a4131c8f10a921eda102c00b101e20448e241f9818e042c1e888e503f2220403dc55f124203040db86df12d214a44b78de70f321e8c38a86fd040a05e47b68071124216b48df807b099a135407784ba83f3211442091c4818f042c1e881f9046e39ec063800b113621b446788db060a0e5a063c8b703f2220408583d1124223940608e5b0dbe031c3cc8a25006507e608581f900160f44467889b1b5e236c17f839683f322dc0fc896f018f1a7427a810b11ca0f444908845108207fc2d98e5b0f3220ac063896883f3042c45b88e507a2248407ec1810b2a396c3cc87150c421f7c4158ee112d203f4366410b814a042c0c5c00b11b9042e0528954818f20242d28507018d03f6320818107d608141fc82bc814b09a407e80a500162324085818b046a059c478410b801623240c588f12116066429488db06ae23ac75188e9099e042a0c5c7eb03f21af40c540a581fa09a448281f9014a08d435281670b85029647280fd120a09a4052908b033214a44a2835712d206c43888966814b03f448288e503f220fc421826912de166c2a48375038e0cfc05240fd84d2157c1cf81b707aa135c005880f10223b64436842111b6099447881990a52171434e80fd1eda23ac1fc86a100e2134c8aa87970f361d3c3bc82550616268c13d836f11d2098c188854f087a149c1be42658016157c408880f1db20994436442180161aac845842111e1135e134855f11ca210442281f71db2220426b896f0a52) (ReplayFast.packedGroup 6 0x10e430643d1a1ca11d219ec15f15b205720f5c5a520de138422c901120e216c41f483d103d6437214fc0f3053e3a5a034c069004d08f62af919b1c923d8a104c20904790a8619e823c80eb01d411e41cf8542073a0bec17d04790e1e1c3823c802b005411e445588aa08f21acc359047904b6096823c8217042c11e425f84be08f2064c0c9047916ee150878c803f0a8400f45b785423d2a10ac215047912de25b823c80ff01fc11e43cb879608f21bec37d0479014e029823c887b10f411e41d38542074a2d6c2a1167d16ae15086768b530a847e542038542080a1fdc2a107f50e6e150839a8b370a843c94421884208f22c8c2a10db515be15090e28adb232c11e456b85421d1a0b2c2a102c900b6150802c8ad30a84748456785423eb22b1c2a122b114fe1508fb28a371d4c11e451985423f9228bd12b0479144e865823c8a130a847f3450785421eaa13cc27904791006200823c89fb0a846c544f3854238b2277d067047913b61508f9289d70a8454b44db85422a321dbc2a1076d135e150873489770a8470c44b38c9a08f216bc2d704790b6616c823c84af095c11e426185420982168c2d104790b6e16d823c85ab0b5411e42c1858208f2162c2c504790b36166823c859f0b3c11e40e181c208f2163c2c704790b0e161823c857f0afc11e42b7856e08f215dc2bb04790a46148823c85730ae411e4293852608f206cc0d90479095612a823c852f0a8414b44af8c9608f2185c30b047912a6329823c88eb0a8432b40eb854203aa173c2e704790b86170823c88d7195411e425984b208f2230c65104790b7616e823c86f30a841bc4309861208f206ac0d50479036e06d823c851f0a3c11e40df81be08f20fec1fd004d117e21486b48547001454982a3148d0db61b68ce319e20d1467242879b9a34641588d7883d70a1c0f54209850e082203ac28700e901ee143807a802b0a1c00a4455850e4632229c28720750c5e143831681a70a1c0694447850e1822220c2870bf101fe143807e87970a1c1e54243850e090a207c287081d004e143801280a70a1c029443d850e13f2095c28702550fbe14383ee885f0a1c4034429850e3ab2210c2870e0d1076143902486530a1c1944413850e3c9218fc287063d1026143913a880b0a1c75e4381850e0e02200c2871889071614381c487ef0a1c71a43f1850e38421f6c2870d2d0fae14387e887d30a1c70a43d7850e1f1a1eac2871c2d0f4e14385e4804f0a1c01343d1850e139c2d284f521cd0e9e0da8df286a7024c1404347850e1dba039c073068e0d343b94347997e0d4c62a40c3874e0d1c06143a7982e30641a08c0e80e701cc612438f8bfa15821bdc37b176a0d245d5437b86820d3c5d7436d86da35341a08d4086db0d3c1a48d3a86970d2c65f43618a1e169a18cc00919a90c4635583dc85bf0b7c420430d8aa20e6482f42e59c76146a171c671047d0b7e005880e857b091412090431fea08f2156c2df09e608f214fc75d0eca044474f90cd042d0a362bb901685170a1c1228fc8850f2114005881084cf0ab4171823c84bb32cc1a28ccc849b00246648c8308be325211fc2e520a208f625788ce845711042238546841309147f041f98d5e17541c7838d075241da0fbc00d095501ce0398c1883eb0d2462a40cd82aa04f4066902483d713d42d280dd2191073e82e8e1d09e506f60b88360836715442a7889280eb037c2d28074835f169418c41ad8d2a18f2012c69d0e110046008802502e2034a07bc0f301ee231a0d3c5d50d52468a0ccc2131ee502de05b829e832b02242144193810a20e20c2c37302e20daa0c1c52f0a8607aa0bfc459213d05f62e7825907a9056e0b98338825b121c1154107898a23ba082c1990d3a07e405f40fd8932270c24d40c398a60d0c62a407d856635e203ac4030a260dec272869512c501ce1a78c0e802b1c1c10a81ac801b002c420801500e6157c006800b020a2554422893503fe22844b7807d12d20e0403a896c80fb165c0c9407589ea002c42280730abe06dc2d98597099a03dc2dc87970f461e0437e80c312ce01d407e807d12d1030e2cb84cd0b721e5c3c0879901ee13d4006800b12aa07fc2d9841d1a1225a42b584550b4a060a03ec0c3025a01c403e40918b662794048410580e6002c2f388808123157c0db8ed30402041c0828027032e470a03dc1b71f1900560ad807b00e600340058955185e211400a817f02fa157c7ee8091010e009c08284611e7105f6005800d12aa36bc0398c2f002a157c0db85b302fa065412a830b0df2178413d84091f8213ac1c1417f801a002c4aa8daf00e6157c4b6817f12de1a740c2407b801601ec039417d908a05f20bfcde70f3218843cb87810a92002c00689550116165c4b683d31242069c4b3841d02fe25a4010865304aa0c2c36841a79bce1e64310800b001a25546d780730abe061434385911e9e0fe40bc9012830b002c1e9823f124105fe4b687970f02022c20e89690ca6095418582830ea20b9a0bec55f036e041c0828195004d056e0058073110200562af84a91db100360058841001a056c00a81f700e606dc2d9846709ea157403a800b02fe25a407ec4e30b4a100c28981f50d2a103a05ec00b12d1003600680fd035e056c039800d03ee165c2d5800b0d7a119c0d3812f02f205f40c284ed0a92)) (q (ReplayFast.packedGroup 6 0x93c621817305be19fc210838f0aae0c7416382d705a2178413d84690705093e16f8037044e19fc21082d705a22602114c037044e19fc16f842105ae0b444c0840c844f032c01b82d705a20b7c21e919b046604ac04582830df601ca065c1f7019600dc16b82d105be0dbc0cc8229044e0cbc0e183210841089e1b785b3011644e4127827b044e06dc010835d0419093e479812b04931654186889a845300dc1b7808b01960ec416b82d11cf638e46f58229201a03f40d4806506721754137827d00e223cc44d85510dca44ba0ccc1f711c9032e01b80c587520dba05ecb9b068a2e8201bc6630196066425482c705ae0b6c09580bd172e0db467782cb19d200dc3368ceb018a33b205ec2d705b6032c1ba8b9f033212a4685812b1a260d1469482cb1a460924163866d1a4a349c127846f01790dd61768248864b076c11b424f853e33a41768d228493032c0cc84a905ae0b6c168812b173219b43318cfb19fa33fc30e82cb19f200dc062c46f0189032e12483250bde0b1c16b82db05a204ac30e837b06da00d483a80a10e621bcc1278115070a002c065424f85ae0924168819901160b7c21e86b523362d242ab8f1105050926192819909520b1c168812b059619b43318249049e0d046d98d4505da35aa127cd631b320bb469e42498bde093c399875b0c3e186421a860b04910d1e6548341196d0c96192812b068e0d241688d83058e357417686631bad0d1e16382d11aca34fc17686631b410c960cc84a9058e0b6c168812b05960c941a08d651a7e0d1c33282ed1b410c966b78db1176635241928db50cca186a1a3cd9b175a365c1928d648657157c0d14325824e00d42fd846f049e0e14398800b0de6033a14fc4350bda152a142c01700da111a0ccc28501160c9489e867d053e0b1c16b82d106de07fc1e783d901161acc0cc4325853e16cc142831d05ae0b4416f86950aae108419281b70a090c9616b82d109520a7c095866d185a07dc061823711d623cc2678283012e23a208dc12102362c1a07fc11f01fd0c6e5ba81290ebd0a7e095829f04660b5c061429f85ae0b447df812b046a030a142c12b05ae1e3a12dc31b1bb507d665f81f51949034601b84910a021dd437a84a101a109266db83411b3908ae33f8e3a84030804107c00b12d9080647088c700eb01d42114107a27e0e3201cc0430072098203ac379020e01d40dd836f001604ac16f830b0abe1aac1b28e49053e21b41a98503012609ac13681790506402c12b82d704b223c41f481ad0402144400a83d3004e403c2b688ef08c623a447590f10c7d01d603a81aa820f041c21141ab8016236a083c1d1025615440d583990fa901d6095839306ea083c03a823521a901d6005812b0726108c1bc82df1fb63a141f2854f11e21d9447480751d3e137c47581071e2507e60c8802683a3002c44d41c98c062b7c8a8822a836713a43be412b811604ac49a4143811612b40fc84308257022c08bc00b11ad03fe3948b75022e2ea207ec3971122234c1ca88d8819b0a1478f83dc819309042d984e701fe03f418484a90ada032425b80df0656181c0ae812b019a020404b841309f613dc72182a10b4a382c12484290b7903f618781f701f904ae2738241002e007406b8231068e05742d2814281fb139c12080ff06f203f42d984650366184c0e481ff1da63ae413986c900da19842ed812b1a66390c47282ff1af62d0c3878d76839303f433184e701fe03f40d9827302c20904195837909fa074410e815d022a16cc23283a304b62a4c6bc8d7b168635a4387843b04a607246bb8325186d096e153825a8747090423280051aa6355459e8d430e1e10ec12981c91aa230cc192c4930c0e1bc426d8e0b08bd096e60082eb1aad07461d18d4f1aea387c2e541b381fe139c120837901fa0bd426b86390cc6057414d90330462181c37885a5012e10a456f40fd89ce03fc120825b045e0c9476980fd02ba01c404b81f711ca23cc0d990c50f363abc46d81d1113503f607f84e70cea125c241849501fa0de41f9425b89ce057c06b825a864b03fc19280d70a160a5c1f9432589ce090407f832b02ba057c33a86010c9210a4192845d0a0e380a192c5090102090420980cd07ae0f74192879e86570124021815c84b70fd43f94143812e390a07fc0fb01fe12a40e9825b065608840a184970bc90cae07d80ff0952096c24b86490c0216942bb84e704820c3c0b1804304e61074130849b0cc610a422f832b0a5e04e630b83d281ff096c2d280ff06f204e409b81432066099c72184f30e5d04e612d85a509ce04e42498e43061e1df209cc4e701fe0de424e81390cea13cc26440ff84b6169407d80ff048215b402886071c86009c12a85130db208bc0d08ef90ac22d22199c36f057e0cca12dc5c5061e040c07d84e70cea096c23686610b9a184435483590b0617c42b48567093917c6120856d04ae1bc4223435989ce0d642b4849888db03ec07f86370c6a11b212dc10301f603fc12085b30116095412d84f3004e099c27d81fb07f6382c85286608b8b0c3c07d84a903a617c404585c5011612a40fb8e4f11c9171609b82210b8917c607d84a903a6139c7f585090086058c11085e586f217166ba8bb7054a353a24dc3670aca3be2236c5b308da090401383ef0935170e33186168937014424d45c18bda) (ReplayFast.packedGroup 6 0x11413b80a104e600143898173093e170c1e94045807213d429a852b01a21144844824109f601140418455010e0b72022c0e90072181c27c84f50d3e0d9c02280d181d200e4222853901a20d9c704803909ea0b8c84440d1807213ec251803909ea422427284450a72382416e4045808a13d484485830a6a15cc2958205059a127a002c4f5000a060420c80d0814314d429584e50a4900e601c80a106ce03a629b8b48814303a405082db0a6a14ac166844f029247ba074c03901d2022c54940e9814203a400280390116090429a852b05d6276c4f9844e81d30b6c54e408381061002050c52b0a6a113c01c8277008b022c02240398a6e14ac18a803905aa0c5418d82bf000a032c12880e90132025c11b80a086370c5404c85350a560c542248a1d02aa08da18ac52b0a6a113a050c9a7145a288c23980a085ab14d429582d504ee113a16ac5350a56113c29a852b0892052c16d91ef05aa3f8c002824113e62a4c16a82eb13b50b9e00280d1936a0a9454940a189ea269c5118a3513e2028406842db89c60b6a171c4e505bb08dc50e42db8a6a14ac224418585a206140b882d78fc6045a01bc0371a050b461b9883b022d0b3e3518c00858f14fc1de80ec858b0b8c11342978c66180423a40ed8a7e158c07682968573045407142b1891e47ba08bc11712690aae055829a854304548f7421788ae131407c8019042e3dc42939132844b3b4c1128e7a853b0b7c204428f85be117a008c01d002105f6185817c84d30c2c1c3424fa0b60ab2123c0310b8106ce18781b284730c24150407b845e01ea08dc683023508a609b83da842b12bc10a42279fea0b720ebc2470cfe0f4a0d4c3c50795062682e82e68303001454982a7159d05ce12285d30bb618cc18a41439fea19bc11f411b87861472087ca47159e0ac454940ff800a2b3c1558a4680b702f40f6805b02362c3a072c25705cd02f607f831a81732d645a182b1166502b664a84c71711028e058851909d5027e1fb83cc80b7016c39481ec80b71ca43b0405386460da201dc87f001a21a201bc053006e00ec00187e3058a0db4167861d05d233841758bdd18a61c8468340378fc600dc05d805b06160b8202dc0030fc6341c1d5836e8007000c01d87e300a600dc4288341069e1e3c02d8d6705720db404f8bf706820d3c65888531b29027e1a78341006e214402d8d6706820d3c04f82f91b3e19ac6d2405b806a17d483a87310de6028c056838500b6002c3158bf6815b048c65883251695016e2fa90750e621bcc01a83850016033c6588d9508e2016c6cf40a38bea41d439886f3006a04541c2800b019e18ac658847117ee05146cf40038fc6014c1a0834f0f1e0b3c162861d06da000c05182eb17ee04dc65840a387b60bac5fb40038fc6014c1b787e308ca00dc42882c506da18a42fa839f0c8e06043de80030e5a1dc2029c3790fc500ee1bd80bc803304443cb87230f0a3fbc28f8f1a802b1a1c0958015028623942558189116d005600a801900a61ac4185827b0abe13ec0da812b1d1a05c403f8383236e1f2c0bc8df323c6007434380cb053a151c1b7839f015a0b147ff846509b219d470d80a3068e00ec3e280b3895623ca051cc6118b617cc627818101462f1a056c30b01960b841b28f7280ff282c50c8341142d014e00c8015036a3a340c8816f02e237cc139808b228619f433d83330f520f8200cc015003202cc185808b05be01fc2d8855f0326032c16a845504f60a0c61e808f1ffe0394056836f097e085473591a713020d8434c8404803300542af819306160b7c05c82d5058a115413d89a3050630f404786b10116005400c855f00a606ec4dd84ac81730054059c55f03260c2c06582df01660a0c170808f004e0a3c1b740b3802a157c12b836f00a61aac0dd8f9104e6041a029c08b188600542af819305be009c1b7828f07ee0c2c065838707c202e41e780ef014e02cc1f482e10d52014c03f90710856197c26087450c2e06a48f3857f07c2022c0bc84a30dce09a408788e500ea1db43bf410f89560ed441784d080a7014c08740b986160e1c2af819301160b7c095836f22a20fdc14783cf0afe162405c82d504f6030c14181d72055014e2af819306160b7c8f1809300a606a42c580ef0982050c47284ab105e24120a1c07504c900662bd85350a723a341348df2802b08d4119855f002a1a6c0dd86ab0612024c08a81c70196022c140828304d60afc16a860522a20dbc1cf80190a8e0d7c2b8857d0f960d6411c814304520514333822702e6093c54f82ed15fd093e3ec8a9905da2bc211ccaf9150a2bb43ec89c084532bd45758a810fb226fa0a1c5b1133a1ddc03a84c312bd0066184808b0032199c19e8e1b096a403c089801d0945006629d8309019619d427784e90285005611a83090466024c2af808b06a60a0c15f860506de00542a181b503aa06e41af8c4305be0c24141825707ee0f8413783cf034e42942bb82a11e3900560458233046a0c24049828304ae3db48b3840d057e0d4c2af82df06de006425181a51ff61a541148383002a1ac425642298afe16043d2401981160c2404982831eda18141a9855f003206440d3826e844f26944e289bd1366154c4c44173951229f411c89908197022c01b82270452032c1278c4302e60b1c119850304690b1e01b82270116)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc6ea80b1061e35f41788d35076e13ac033873b0226138433a4031826e3322000c015000200c4187818880630054000851b09ce0c3c0f94001802a0324018830904aa35f4000806a806300540188b590192119408a830f1afa02b403581c70002033c6e388311ba1033e2738241061e037406b80cf0a52390a067c72f14c238fc85a818f0e8502b600a830f0062139c13380c50ce900c6064809300d5000600a81c709ce373423281150062037c5df809316b2374421d80010dd21bac3778741019e002c183407785e234d2018c015038e119408a85690126371c8198b59106200c2035c015094901361cf84fc808f00548244021802a136c01082270c6619b42fe84750e4a29e402387cb0e3a01342878202809b136c141801509b60084113866d009a15bc0e9815f03b64132023c047002a136c01082270c6619b42fe84750e4a29e4288850f0e3a080a023c4db008e0a0c026c01509b6008419280ac808f005426d8021044e18cc0238095209a0a6a023c01509b6008411386330bfa11d42b78fce804300544e184db13260a8c0d1813100d617642fe8475008e1ac43599029009a05b401383ef014e030403b87d300420f640db902b05e905b600a84db0546264c0b68504809b17642ea804c80d717642ea85fd034611d424b8047134237840b780270d621acc026c06b0099068e317864906c216aa098c0151386136c2fe847509060a8c24b8993008e13c41e983ed0cfa1a5418c81a4812309cc29b809080ef08d40984031802a0124018827100ee068c2768bfe834701dc54d801501de301a03bc015029a331a018c0150ad237147f58dd11af606bc6e581f9034604dc0a38bff0d822d5c018839d1a2201da0fcc0151fd637446bd82a70e2635520d7c0151fd637446bd82a71aaa06bc38941f5802a331a0d7c015029e331a0d1c015009209842e782ab0499061e00a84c8826300543d740c18d3a1a1c0d180c111ca23cc098854911e104c62ca81308183005411a800b110203045c491ef08ca12844b88de70a921e641898715030d068e0fb88e503ee1a74479859504c621b2074c0150fc603a20a4c015034606bc0a481f3855a07ae26b8674835f00540a481a305a2011c0d78a9b033906be00a8047153613b411b83250d72196c35f82cf038e10ec08f82528293005411f81af05a20dac0b98149233641b43538337077238e40108325076e09fa0d7c015035e06f4168919b20da1a020dec015029106be00a82d68347005426081a3031a06220d1c673002a0ab405585b705a1067600a878682f7155c0d141698f3a070209cc19d035e069201ac03504b504be11980c9046d04ae29d861107d5041e1f6832706d5032e0178754818b13cc22140c3818617740bd40c38bee175a052cbbd0f8235ea045c015192901ee5c482a9192901d66648c9505662e2202ac35b21f50136331842d085d01060cb85590325005602a807b04660de400a40378086142200ac037025600540208c1d199e0d4465a4041806e04ac00a80c503f201046128343196101061a28351182d00de01b8055037a010401b84db002b01ec00a4041806e01d41b7803706f209640268055011606848a9804100f6155c41b407586f20afa020c557053a0f3a01bc07506f2029403d80550506010400a812b011600dc00183350e061fea03ac0750256030c1b783a9183a04ac1a68cb480eb01d41b783a918b101d6061812a806f032c0458315006e21cc03a40a586f20c2a048c53509f204e203dc05500f607dc095824911c901ee0fb88f280eb0ebc170405580ea07dc02a407586f20c8402a807503ea01ec100824b0b62157c25581f506f2032c1b7800b05be04ac0f88a3d08ce04bc27a89690b4a07cc404838109b2446c194858d07ee0c7c82c407b8956002c4a28597099a16e43cb811104ca07c43c4407580aa12ac02a837904ca0dbc00582df025628f403d8075040225bc4a2896703d606c4388896880f70d7c2a0832e80eb002c4a283c712cd01564728075119223cc048805505be01ea02ac09106f2032c47282df00aa059c74987651d3e45548a488eb048623a202ac05511ca0294095409180aa239409585e711e20244052c39311b502460b3830302d10156836836f0d563c1404582df014a06dc08383b300aa1594769832d06ca157c1bc80cb0122114c04781e986160a0a048c0670dc6408c0f4827505c1015676986ab0abe07fc0db85b309ea16f402a80910a1e107a197c01523350c8600a906c863b13cc33a41f9994a0d2c60c405980b2177c63e4197832e07e218dc5f308e6191c3df80ce82cf059c4364037806e04aa18cc16f0b1d07d63bf8075110100de119800383ea00dc0018c64862b04ac119807281cb036c07240699df21104034844685c70bcc6004037869e0d1401b40b5816a388a16eccc319962c946638c950aa62f3a16dc62f0d890b565998b4706922d72128cd69068a3582127c241048a0ab2102c08706d2045a0c6c6730cde1a120c0c6c71ba905ce11a818c829308dc0c640e986d6045a068c31900121d6408f8bd6814302ac07540878d76429a041c24f0c7218b4156405383763db4191805304e61eca022c085004d00e644a800b1165001601c84f5000a022c30384f90a6e14ac8d140058a6a14ac0688451007213d484486070482160c27c85370ae6) (ReplayFast.packedGroup 6 0x43e00a810e831b00540c6436b802a1c121b4c0150f2105ce00a817281ff005407f4181802a06021b2c0150b5d02e600a80b886c3005432d40a3802a028a04fc015013d050e00a8142850f0054143435f802a145a12ec01504b90af600a82bc839f00540e7417d802a05f2096c01502590d7600a872486b300541fe4353802a1bda0d4c01503510d4600a83c8869f00543d0434d802a1c6a133c01504cd0d2e00a918a8693005441d4189802a0622043c015010d0b3e00a82ce868f005453c4153802a054a1a1c01513590d0600a89a88673005482a4227802a089a19bc01507a90cd600a8a48866700545de432f802a36fa196c01517710ca600a8bfa864f00546dd4325802a3542190c0151aed0c7e00a8cc2863300545fe4315802a3722189c0151b9d0c1e00a8b5a85ff00546e942fd802a300a17cc0151b590bd600a8d9085df005468f42ed802a2e72171c0151a2d08fe00a823e85c3005462b42d7802a2cca156c01505590b4600a8d8c857f00546de42bb802a330215bc015188d0aae00a8a1c8553005454842a7802a287a151c0151af50a6e00a8d808513005467b4263802a35e2130c0151a61096e00a8bba84a70054584424d802a2e22125c01516a9092600a8be8848f00546374243802a2cda111c0151649080600a8da883f3005465941f3802a2e9a0e9c015168506ce00a8b72835f00541e641a3802a354a0c7c01517d905b600a8c8282cb005459e4141802a2c4209bc01517f104d600a8bce826300546b44121802a2ec2085c0151699039600a8da681bb00545f8407d802a01f45dd40cb802a2eda03bc015177a0acc6bd406b802a0fca02cc0151989015e00a8227091e0ab2022c01506fe081201ec0151d4d00ee00a82f4805700545ad8b55161218941444007985e0112000c0151992001c00082350076002c4364007802a001c6ea8667005500c600a804901c213cc156402b802a00ac6be8dcd024e2efc0908c0102522d6466485991b8100ae00a80070cd23752003c02b006209c4003901a8057005469a8077002a015c00a80071b9a01ac5ac8dd1087636ac065803d01ca2efc01582f700b2355c1bb80dc81cb005401e8031019601ac5ac8dd1048e371c028856a819700540358b59007a001c6e68031024a047c5df8c01009215aa035c277006100f600a803d1a6a01dc00a8031056e032a01ec015006200f41388d7c807b0054035803d00020bf4133840b1b820884664406b802a00c460082f91aae0adc035403d802a00c41668d7d05820392003c0150ce635f46e08007007a000414082e3002a1c843218266807b00543398d7d007a03961768d56807b0054072803d1a6903961398030807b005417d8dc1007a300206ecdc11b1e0ee427540d78162088c1de80b680ef0bc46be4031802a01dc6be8031002a33244298dc081970bdc6ab40ad809613b203bc01505fa06240188077002a37043908cc880630054600803100d70bcc6be4031802a00c45ac80ad180100c600a806b18023474000803123de119406581651ba2371c2f7860b087246ac1d640cb802a300432c80011b9a447c08f84a710fa002c4354031802a0aec018406b802a34740c4806b005f005401740c588661f2a035c015180201ac5ac80ad85f609d469a406b802a30046e68bbf1ba217bc305843b0a99015e17d8c0080630be46ab402f8ce60622000c01500023742003c0151991000600a830f000e06243808015005e3004187800703120ab40558d7d00022d6401881eb09ae13a46ea85531b8e3d742e7829a806300540178c0100ae001c68e830f1afa04540658dcd05e6199c6ea402f802a0c3c00380310311001e00a8dd1002a01ac5ac802f061e001c1338d7d00020a040568c0102ba13a472580c501b902b618784f3076e13ac06b86751cf6138483e406b802a00bc187800704ce35f41398d3505de300427981410ce900be00a830f1afa00bc5ac82731a6a0bbc600813d199100be00a8259061e03946be8001022a00bc183873f0f6204c46e8402f802a0c3c0728001022a36ac00a8255022e09641cc8dd10216094a003c015022a001c12a802f022e01ac5ac8dab073233240a78dcd0e163742035c0150e01001e00a80070e022d62003c015000e02b46e34007802a01ac18780011c9613a400340ad802a37441878d7d026a04ec6008667015904d600a806b061e001e6be867509ae355c1758007180101ae00a830f05fe35f2017c015061e35f408a83070e7e1ec401780d504b201240008dd100d62d64098c61f021700542198439082a371a035c0150e2e3322017c015061e35f41278001022a34741568189015637442f7810b070a00bc5ac8093083a04d438b83f500d5042e00a8dd1061e0ab40c480ab1afa00042dd80eb000e2d640258c0109ae03766e380ad8aa63752003c015061e35f40008115015a0c1c39f872d000e34740c48c3d16b20ffc6e84007802a02b41878d7d022a0c1c39f87b101ba000454e810b027a05145ac8dcd000e3742085c015061e35f408a83070e7e1ec407280010366042c6e381310cce05046e88dd516b210e42914131802a2efc6e6846f12be10d46e840dd802a0c3c0188266815b00541878001015a099c15680490b5902b600a830f1afa13cc6ea8077015a13cc1db84eb01ae39ec03540d7861e051433a40ad802a)) (q (ReplayFast.packedGroup 6 0x429f80a50ce619a40c680a9056a01f401540a985da049416b40a584e2050203ec1670ce619a40a0833304b610ec03e836f059215d203ec11f01c50086016802123de01de187802c806319bc016c077006201f4025849506ae106427a855501d602a405285410a7608c4016850d0d69029603b803100fa12548f783570832155439540a192d6002c476407d80fa005401882b100ed00c605280af03920dbc01884e3014247bc03b40af8062028403b848923dd0296050830102cd00c6050816700ee0d9405291ef09da00c4887839a815b088c094808a814b01dc050816706ca029c1b780a50b520a1a052c0a1014a059c03b8365014e04a42d480b8814b059c1b28077015a0772050c0a1001201f2050c0a50cea01dc06480a1014a005484485690aaa050433a819507223ae2052c4e709d2028603b807d0096392c050407d80ee005409d814f0cce0b7203bc077014a00040f580af02260dbc060903300fa06141964113815e080c22640af80ee02bc27480c1814a01dc060815c815f02940c480091c9502960d18227015e081c33c820706de068c05281c9022610e40b24207815e080e274807682cb094c152816482270cb41528324815f068c1138601040600548448e4b0aaa0b9c1b4807702ba081c74c8e7502c611d405786310a1a2d22057c0af0436044a118c5770c5e0f42101c0090029068e03b866d034501de0b3823900ed063e091824c80ef099c03b816706b2063c26c8575028101de121818904ce00040b3820306b2063c0a080770aea1374118424382ce08e6336818e84630dbc72581c90872048c1964203831e07ac336800083fb138c1b741d3844607d421c831e8393074c0e482a283d7074c1598252834705742b780c082830504140416d8116091c174816c831f063c0d18263024a07ca0d1c1290246096a0c7c1d30496049c1294141861e059c33980150cd20c2c010827f0ad2422472590310aaa11440ca85430f2a068c0f585910282063c08f82fc83d7059c11b83528347098418982f703460bec2f48318831f059c08f8125049206cc17b804b1fee063a0a0c243060e0bec0a0415982b20a540b341cf836e0522050c0a10559072621c8320837b016418f843503e9069e13182a3086a0c820b9c307062a10e417f415389d20dba0a4c3f503f90226044836e828710941b7410fa10e08e42ba4105861a045a071c1250365033e10788ee818319d42798266803f06442d2819708aa3902004c0090af2161c2c0858d0042030424a8649003e080c113401f818219242ff8487003e15a43788429051e198c34e83ed1c86109c48a82730c2d0306010800901821b840c484e30ad2181c02884170312041409780748193135c15640c180420304156848903d503062b480090912012c01080c10cea16740c38147019e04ba060c0a901c5008600480210152012c06040218cde0324004401f804219bc1208245004208fc187801e819319cc37040c1861e038a010c24f092a0af2004c0090182121c2ff86490cde0af401085690de20a3c34e83ed1c86073c04b891480430304004866f021e050c3378020818300240a48569000a04fc06084e7090a11ec2c784c10c0e15a41b5863b0de2073a060c1490012030418780c904ce0c7419e40c18292181c2b480090de2030414786b508b6150424f85a51c8634cc4028277046e01d20a4c00902a608fc0c4830f070214fc3018149093e06f40b985a5036e03042af86b1034e0724349869f0e3209fc14c84b104dd0526004802e821f0d1c0c4835d08fd03fe288869e817f156c6c340218a0e0f0c010400980121254244830f017e181c0f582ac817f00241878493092a08c407f80bf09760ab205fc4950012124c07f84890ad21bc42bf8585061e093c33a8e0b051e1a741f68f7d0c221caa004c0ff0afe161424a84890926043c12085690c0e052438982ab07d20b3c13882770182181c2b4804b051e1ad470582071c8602fc2768008859f15fc2c286751c1640a414742ab821e181c0a485690ba6073e060828e801308dc00484ff1b2631da0a4c6f1021f125402581cf092a052407f804b1536043c28880e302920074053836d06e6081434e83bb1c79043e24a80ff029219f430180c10d3d03fe24a84810912012c249852d059e14d427d84f5000a03fc0878245015605240138f7d01121142087c2cf021e001627a80051c85043e24a810f029a0aaa167c4950902124c2c7813f0ad20d04167813f0ad20d04025833515360d0a1c0c30f02910dee04a836e86f30fb47244015802a0dde226836e813302641b74375961a2f4c21c8bd486e708b436e436f86de259a0f4c25503d10dbe00588e883bb098c0e984370641061621c833282f7045c8cd8185069205ec147407d85660a8c0c484e91c960c8403e836f00160774473436f80fa0acc151818909d2392c190895f03bb10e40e9815500e901f60c4846508e20774816807d00010dae1b5867304cd0b3e0a682a683030b3c1b084a7030106e60dc873c80f708cc03d41dd88e60acc1904021840a008407441d583ba449c0ea8382802b005436040c3802a030a162c015058901ee00a807a80eb005403a42e7802a0b9a1b6c0150d9d0b7600a82dc84a3005412840a5802a0292127c015049d061600a818485ab005416a4205802a0812041c0150105) (ReplayFast.packedGroup 6 0x57406285a50d2a3e1401580a901be0b3422a8407211e16cc77c8675002601e2019c2550036181c0288181000a03e404c91430286050433e853b03063dbc0d2816f0dae00cc8938675210e099a019c2550d9500ae01e849f08b602a200dc2550c0e01442df81390132422408b81810616029c7b682cb00ee1c0c147919b0c4615040a081530cce03fc165817d0d1e0944345801b021600ac08e8229026d006e1c983450066006c17a806f05a105f6181829a814f06dc053908f02a505ee135826d07ee082419b837f035104e630380510b7e0264298919b0596078a080c60700a20fe4038809304ee02642df815d02f604040e285951eae05f426c8138838b080c0bec30301150406042824109520aec00f810107c105ee3038051013216fc0ae808504ee060412081b7039e079c288819108aa0a2c13384b3051d03360b381f880d308cc2e4821b01f601a205ec3dd0afe15dc2c68585016e02ac31d916302f6047c02d80bd031240a416d811b0ed20b54066811682f715fc2bb8585058e046c2bf85770b1a161405b80ab0c7605f40bd8663205206241398533051d05ee31d81f7205203a2000c00103660ca431281dc801b003452d40af801a02ba01ac00d0069056e00685208277003414f40fd801a03f207bc00d01ed04e600688e08243003444c4109801a23c207fc00d11c9034e090814281730c2c12c818880cb0194084403f82e204e201ec049022e17542e6803d01fe1c3401f80d30baa17342d282e4807f1734024803d0e1a174c2d081850baa0b7c09d85a506160084071803f017104ee2ea85cd0d3e00f425e80e881ff0024185804881a71a7c1a4403d809206143a481170b9a127436580d3010e00f42b08348807b03e4050803c81a7012424e86cb0baa173407f85cd009e1aa42e9817a809317542e682df0cea183c3088049093a062400486f100a2034c09d815d0b4a127c1af857d08ba151c22381c507c2056c1a840498cea184c13d85cd0e9219d416f86110c1e159c069804901be036409d80a1031e157c0ec413b818e04ec07c821283b3111c0dcd08f00b1028626580a0831f059c02c41139f1607940da8112830300c42ac815c829b06e414040e782ce01ca053c54303b2050201fc03f014e1d44073845920e2002420740e3829a0a8407181670ce619bc334802104ee0fec04c8361223e0604050c4d5014103ce079814081c7167c0104073850201cc33680e28253121c2df40e382b2019c141822300e6099c03a80b104b2095c08684d9024216fc0c7876280e701640f880e30252058a001c07302e2000a101c00d11c507de161867483e32c1458f8163024e2ca2071c0e302c507ae055909883bb003418d402d8dda00b425441ab88b206aa0e8c15306ed07360108195050506c62af8efc82c3068c0b04143818e050c0a041ab828612e208ac11523d9039e08a80e6821b04540864167822a08da0b1c16302cd057e0af816682c305840b3415382a6059a04bc09702cd068e1bd816681bf037c0b3419d89ce059a0ccc4e102cd05160a28166829f053c0b3415782ae059a0a6c14d02cd05460a8816682ab05540b3414b8296059a046c08d02cd06561848166810302040b341038206059a07dc0fb02cd035606a816681b7036c0b34147828e059a0c6c22f02cd04f609e8166830b0c3c0b3410796260dda066c5e3020d008e0fd80cc8023008c00840d38ae6034a0b5c29705850596219841082bb10cc20b414188a20dba09dc44906dd0496225836e824313741b74111888a0dba07cc40306dd03d621f836e812f025c1b740f3884e0dba063c55b06dd02a616f83d2801722d40058896813725a400588ea812b074445b405383562512019c82900161ffa00dc82d0016200a006c00d006500660298323060a0d9c836400d801625c400c809b037600340058841018e24d404a809b0032002c0638935211604846f38797022202a40b380f30035031e00c86ab013606ec00681f103ee0d54090861506de02a42a782350ed63e62054c00b0151026e255800b1dca22da006c00d041d025626e838b0d56156c1bc80c71e1900360058199001a059c00580f5120900360058095095600340548264812b002c2d18095024206644b8884104ca07c407c8737116e3cdc04d89688243002c4b74095801606644b882651bce03e43cb81110035006600c8033895600341324019801604ec0b381cd12e207c409280f903620844090800b078e379400c836f006602547ad89688277049400580f581ea25c2092c12506de033c1d081208127024c0b3412583ee002c4b8894504ca153c75f412183ee0482091c36f201e059a090c00b116e002c4b8800b1cb61e5c08882651bda251202dc05b023f05740b3411384ce0a2c0ac403d807a0ada075c073022d038e58f85c7024a2e0a069c583000a1262068c44d03ba0dba064c32d05c60abc19040c18432086c10e83d68173067413b80d0815f237c26988e2815323941b7816b0f2e04446f6894503e202a439388b681530dbc2a781bb1f3205e428140a587be0aea047c6ad0086007419880d280fb02fc7cb8f8680ef05c403b86b51c921a0203bc557065500c62ae836e805b002438e4007811e001a015c1310242048c0854021804200b433980148043008401680310056029411f402b804200b403b81670062))) (q (q (ReplayFast.packedGroup 6 0x92024c01f0046001c0fe830b091a0384015801100920454030827b022a017c1b1806102ce045c12c834b045638ec0fc86a7071a03f2024c01102ce07f401581d2800f007c24780230616093c0fe84d901c20364015801104aa001c02b86670092009c086816707ea03dc1ba404984fa059c3b1806706ea0bcc0244057803e008c008800702ce038418581fd022a018402e866718f1001e011830b04aa015c09f801f091e093c24680e101b2004404f908f0146001c0428027018213ec03e40a3804607a204fc023061609541418023003e0364070848f0616093c04291b5004d00ae011802a81230e7c05e40198032062a043c39f2069001e003818a81070e7c4c6407d873e02da03dc39f010501e61cf823c80ef06b40c54075842a062a039c39f062101c61cf825e80df0e7c849406d9b5e062a032c29d0315018e1cf850680b729340c540559da6062a028c39f16c5011e1cf8df4807b07fc0c54039835e062a01bc39f07bd00b61ec818a803f008c00f846b0171007e26c802d00460044254867304ce01cc00f813501160464126402d804612a4339826700560e2426c8011211e059c01686ab0d521a9c10483dd045a007c0878280805b008c254802b07c600440b3855f004612a4339818903fa136484781b70b6600ac2a38255005a076c03189eb042500b62af85471eda05340ea85d0804b06d420381910a8e084c03140238ce6008401280430482004418080710982008c016803701760fec26c80dd0266265c0ad40378cda099a016c011004a423c0b381b7006e122c31986010cca02440164037802200942cd84d9003e09cc33380c2805b14fc2d980ed058e0f040ff80a30079009602b859b0071008e011866d00e9008e00882b90156123c0c34011833a061402882bd00b600b402780650012127432786490042011c0368043006e024c0408273025e057c07d856f004e008c214802500aa004404f83dc80db0144027800900ca0af402d8021008e010c0368093025e057a036c05d027a03ec806802680d3069c065832f057e04ec193406580a2013c004849d0042024c119807b0ade057a02dc05100b60614027c4a9009d016e004812280a3037c0048021028e06f404b40318062068c092404f809e1272023c047019210d419c404f800a0622017c5eb022900ae017866d0055012e209806480932f64597811d194100be0a98005005e01240a78157007101260028049009619cc01c403d8b660ef479f40398cda0622017c03d000a00bc01c804b058900e601c82ad047e05442449098805f013c002802f00a201a4301816500b60ee415d4069809e00141be80ea80b7021c08b869d06e100be01e800500b6012c81a802e80b700f40028673025a2b5201ec00f0072001402480d50079013e02780390056013c01c8005030a06240a5828280a30014339812c809300e4015c673000a04b4015403d830a062201cc5ff025100ae0c482ad009607aa00fc0b100370174086401380ba0452002c01f0036004c185800502ce02b40c740058026006c00f82550616001433a82810c2600ac0288607017e090406f80d5211216fc0a085430a8201b435a80270d2a1434054812b1d720fdc0fd817505a500ae073826702c6016c3d381030465001618580510c0e02fc00f801b0026001412082d9095212bc21e80e702c6016c2df807d051e01a407981d6803f0954009801f007a090400282550026006c00f80510c0e02fc01c802b0d6203f40b3819505020a142d9902b043e039201ec0fd03f100ae07e802a8073004c12a801f01fa045c0288039046609741a58ddf194900e62d9801b0026095400f80fd00a2181c05f80050616199c14086b50a8a04c417c82f3041a04da00fc0510c0e004c05f801b000a090418582811c92007c01c817b0d2a4464844401f8386007a01cc2330149007e35585b3003e151c2df80f4803f1224073819c8037095400980510c0e0014120827704e6006c83984870912121423d811104ce057400f80fd017e1aac3818695007216cc11281c30bd606fc09780d7029100e607e86ab04660a9c2f58115033900ae11981f8803f03340ce401b8c0e095400980510036063c04b85bf02ba169400f802b01fa0802015c0df044a0d7a00fc23300b1006e30382550026014400d80fd0d5602fc35a801f012e16fc0ae80df0b4a1a54254802a803f006c12a81170026007c05783990242134c01c401f8026059c12a801b01fa1aac3038051017e1ad400f80a10e3e045200fc25504e609dc08b8013048203e404481a122861594047834f08aa049c126401b80260334303825504ee014404b85bf02ba169406f84a92236012413387a70ce9004e00f801b002611ec2428489090e181c028800504820c2c0ce81fd04ce05740628f85007a423c01981b70182046c1df8177062d00f600f8013003607f4062830b0912121c3038051030204040894033a11e16cc060858e803f006c00984850912121c303805103020014120830b033a07f4133815d0d6a0a3c898853d05220a4c05b804103b6423c10d83588027004c30380510302007c04c919b0a82050200fc255003600cc009860700a20604120815d0b4a3b1c00f8085032600f42ed802b01be0b34893806706c900f6303828e806712a400d4013803612a412a801b007a014430382410066) (ReplayFast.packedGroup 5 0x3a4287819e800b0734000c001000a005404b8255027a051c0aa8005030a01a40418a27006e087c139800900e60e3419d801d0076011c0fb40098006010c120818509f21ab4047838d0102009c341867f0e06169c05a803a800300140aa8153029e0514336866702e6061400082f30391001e0038185028e09541134007830a01c4003863907a6184c12a818504f5001e0018007027a051c0aa818500e219d4043816b001e0274004833f030a004400985ef001a07cc17981b280270a2400182f305e22f945f08b6d17b61b5409d820501d20b2c5f14011830a01c400180970b7e0bbc2f78035178210d45e14009867e025c00185bf00120a8c17982fe80132f9c6048b770bf60032003c007030a09540048675029e0622004c1850476270c336811e800f0614023806f01aa199c08f4003800e000c004830b009d002600380230022004c050802501b2006c00484a9049e02640b3808908aa0fd407b81348027009401180110026026426a80b28027000c00480070952007c32e85b1004a093c06c80e10022004c01586b1005a05fc0d58535005d00b62d8804b13e6399a009c0110a5e031c009817e8057001c7248269051d00960048007004a00a60028282804b008c0048003002203441bb84d50606080a011c0030012001c00881b900460094141800503da034408e810704420162012c0030012001c254801f004600440dc818f004a00b42f080230006004400381b90952063c0708025005a00f400282c1051a00e4014835b081a00fa014c007000600440dc84a90012063c06c80e1049e104c74680030022001c0dc800900460b0413982210075009600f8009000e01ec513800504e61ecc836805113d61592011c003057d007e00180090cea001c25440098616001e00380030012007c00a827704ea000c008846502ce091c18f82e1037a00a40fa401f800e002400180150132007c337849c803f000c004800701c606f2003c0030012001c1bb8099003e00440b3808a803f0c04008400780220c040018009034d000e00f8023091e0364185824f000e0124001802503c601041d38f78804b008c00f80e1091e0c2c12780d90022423c20980030092001c08b81fd08fa12340788f6d02f200943a580330d6e1e2c08440258502007c01180e1091e093c06c84131eda157c0158709032e1ac414240038092007c0118007091e0c2c127847d091a038406c802b0022021401384fb0006423c0ed81e10066145477c811b0d060ab48a1825900f20192001c049003e008c06c848f01c2001c26c830b049e0214013811700060b04139830b02d9000e27d8003069a077c0b8807f0d62)) (q (ReplayFast.packedGroup 4 0xfc420980271e4609ac13c8104801b1314000800d001d004626285930002061400880ef001a054c0d181630176004c2da851f1e361e0c0e8877b08ed004e00684c50b261e5c3cc87810ef63c6c6fd841b07f200c2008c001030a00442a781c1001a1e5c3ab821704ca06dc7fc805b03de1af481e83a505d60aa2008c001030a054c0b0400f82a60162006c169039500262628058800303fc004809500060004059818d07c2002c04d80cf0332003426782be8017000c13282170135000600480b3001e000404a818d042e0992000c009000200440c680550206002a008c00f046600443d18767019e44a405980110f3218840008595002601d42a780150212205400c8691022d00560dd855f0d5613d403b83e7041602a2009c185034600a40e84011800602cc0e081a320da074416581b0801f000c04d400d8346034a004c0b3000e000405981c7046601b43d68116800f464c0294005812e034a000c185000200840a38155027a0014133866300d50016031804d0ce900060018185000200140a38189044e021c0078461000e16fc04b4007830a00140aa80070002051c004827a800f06140008005028e06241138087003a0af4003833b0e720812004c1850312089c04380170baa13e41378093012e01a400e800f01221b540418045016a) (ReplayFast.packedGroup 2 0xff0166000c000819b0135000605980030136001c0cc800100b2133c0024007819e03fc0008185002200340778009057a05640058095011a02040a481c3000d0026005818508ae164c26280bb0002004400680ef0012054c0e087990ef611e4320824f029602540c2800101fe0fd401080db01aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26643 : (runProg 6 (evenMask 217) (s26643,get4 s26643 0) p26643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h62 h63 h64 h78 h84 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s26643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4142 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R Z6202 u31 31),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,(R Z7141 u30 30),Z1756,Z1756⟩,(R u113 Z2555 113)⟩,⟨⟨(R u84 Z173 84),(R (R (R Z4867 u63 63) u96 96) u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z6428,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1976,(R (R Z7322 u16 16) u92 92),Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨Z333,(R Z5268 u96 96),Z333,Z333⟩,⟨(R u23 Z1204 23),Z6702,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2175,Z7432,Z2175,Z2175⟩,Z3412⟩,⟨⟨Z472,(R (R Z5842 u63 63) u127 127),Z472,Z472⟩,⟨Z1398,(R Z6919 u16 16),Z1398,Z1398⟩,⟨(R u109 Z2321 109),(R Z7658 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4368 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R (R Z6264 u16 16) u31 31),Z758,Z758⟩,⟨(R u43 Z1804 43),(R (R Z7183 u16 16) u116 116),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨(R u1 Z200 1),Z4960,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z6484,Z1095,Z1095⟩,⟨Z1994,(R Z7340 u16 16),Z1994,Z1994⟩,Z2999⟩,⟨⟨Z363,(R (R (R Z5472 u63 63) u96 96) u127 127),Z363,Z363⟩,⟨Z1279,(R Z6768 u16 16),Z1279,Z1279⟩,⟨(R u43 Z2213 43),(R Z7459 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3462⟩,⟨⟨(R Z508 u78 78),Z6008,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1483,Z6944,Z1483,Z1483⟩,⟨(R u45 Z2338 45),(R Z7724 u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4586 u63 63) u96 96) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6306,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1867,(R (R Z7248 u30 30) u92 92),Z1867,Z1867⟩,Z2734⟩,⟨⟨Z261,(R (R Z5046 u63 63) u127 127),Z261,Z261⟩,⟨Z1127,(R (R Z6572 u30 30) u31 31),Z1127,Z1127⟩,⟨Z2049,(R (R (R Z7362 u16 16) u30 30) u31 31),Z2049,Z2049⟩,(R u109 Z3150 109)⟩,⟨⟨Z386,(R (R (R Z5646 u63 63) u112 112) u127 127),Z386,Z386⟩,⟨Z1309,(R Z6819 u92 92),Z1309,Z1309⟩,⟨(R u107 Z2238 107),Z7586,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3550⟩,⟨⟨(R u107 Z556 107),(R Z6084 u116 116),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,Z7019,Z1509,Z1509⟩,⟨(R u49 Z2492 49),(R (R Z7772 u30 30) u31 31),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4736,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R Z6368 u30 30),Z934,Z934⟩,⟨(R u109 Z1931 109),(R Z7303 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z292,(R (R Z5150 u78 78) u96 96),Z292,Z292⟩,⟨Z1144,(R Z6614 u31 31),Z1144,Z1144⟩,⟨(R u120 Z2085 120),Z7400,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z3327⟩,⟨⟨Z404,(R Z5754 u96 96),Z404,Z404⟩,⟨Z1350,Z6863,Z1350,Z1350⟩,⟨(R u45 Z2299 45),(R Z7634 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3616⟩,⟨⟨Z609,(R Z6140 u31 31),Z609,Z609⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z7074 u31 31),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,(R u113 Z2518 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4156 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z6234 u16 16),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1771,(R Z7153 u116 116),Z1771,Z1771⟩,Z2575⟩,⟨⟨(R u84 Z177 84),(R (R Z4893 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1045 23),Z6436,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1982,(R Z7326 u16 16),Z1982,Z1982⟩,(R u62 Z2952 62)⟩,⟨⟨(R Z347 u87 87),(R (R Z5284 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u84 Z1239 84),(R Z6722 u30 30),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2180,Z7438,Z2180,Z2180⟩,Z3420⟩,⟨⟨Z480,Z5956,Z480,Z480⟩,⟨(R Z1408 u92 92),(R (R Z6923 u16 16) u30 30),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7691 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3710⟩⟩,⟨⟨⟨Z35,(R Z4473 u96 96),Z35,Z35⟩,⟨Z774,(R (R Z6274 u16 16) u116 116),Z774,Z774⟩,⟨(R u107 Z1819 107),(R Z7192 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z225 65),(R Z4986 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,Z6506,Z1101,Z1101⟩,⟨Z2017,(R Z7346 u16 16),Z2017,Z2017⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z372,(R (R Z5498 u63 63) u127 127),Z372,Z372⟩,⟨Z1286,(R Z6773 u16 16),Z1286,Z1286⟩,⟨(R u43 Z2225 43),Z7486,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3488⟩,⟨⟨Z512,(R Z6040 u16 16),Z512,Z512⟩,⟨Z1493,Z6976,Z1493,Z1493⟩,⟨Z2382,(R (R Z7735 u30 30) u92 92),Z2382,Z2382⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4618 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R Z6316 u30 30),Z883,Z883⟩,⟨(R Z1884 u116 116),(R Z7263 u30 30),(R Z1884 u116 116),(R Z1884 u116 116)⟩,(R u120 Z2763 120)⟩,⟨⟨Z267,(R (R (R Z5072 u63 63) u78 78) u127 127),Z267,Z267⟩,⟨Z1131,(R Z6577 u30 30),Z1131,Z1131⟩,⟨Z2054,(R (R Z7366 u16 16) u30 30),Z2054,Z2054⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z391,(R (R Z5686 u63 63) u127 127),Z391,Z391⟩,⟨Z1316,Z6833,Z1316,Z1316⟩,⟨(R u43 Z2243 43),(R (R Z7592 u92 92) u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3559⟩,⟨⟨Z579,(R Z6108 u16 16),Z579,Z579⟩,⟨Z1515,(R Z7054 u16 16),Z1515,Z1515⟩,⟨(R u49 Z2502 49),(R Z7779 u30 30),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4758 u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u20 20),Z6394,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1950,(R Z7308 u16 16),Z1950,Z1950⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1149 23),(R Z6622 u31 31),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u120 Z2094 120),Z7416,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3352⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5767 u63 63) u96 96) u127 127),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1354 u92 92),Z6872,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2309 45),(R (R Z7643 u30 30) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3620⟩,⟨⟨(R Z615 u92 92),Z6154,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z7086 u30 30),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u49 Z2523 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R Z6242 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,(R Z7174 u16 16),Z1778,Z1778⟩,(R u113 Z2613 113)⟩,⟨⟨Z182,(R (R Z4911 u78 78) u96 96),Z182,Z182⟩,⟨Z1077,(R Z6457 u30 30),Z1077,Z1077⟩,⟨Z1986,(R Z7332 u16 16),Z1986,Z1986⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z351 u87 87),(R (R Z5302 u63 63) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1254,(R Z6739 u30 30),Z1254,Z1254⟩,⟨Z2201,(R Z7447 u92 92),Z2201,Z2201⟩,Z3439⟩,⟨⟨Z489,Z5980,Z489,Z489⟩,⟨Z1412,(R (R Z6927 u16 16) u116 116),Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z7702 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4492,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z6282 u16 16),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1833,(R Z7217 u92 92),Z1833,Z1833⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5011 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z6534 u30 30) u92 92),Z1108,Z1108⟩,⟨Z2032,(R Z7351 u16 16),Z2032,Z2032⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z378 u16 16),(R (R Z5597 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1296,(R Z6777 u16 16),Z1296,Z1296⟩,⟨(R u107 Z2229 107),(R Z7533 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3495⟩,⟨⟨(R u43 Z531 43),Z6052,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1498,(R (R Z6992 u30 30) u92 92),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7749 u92 92) u116 116),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4672 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z907 u20 20),(R Z6330 u116 116),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1888 u116 116),(R Z7295 u16 16),(R Z1888 u116 116),(R Z1888 u116 116)⟩,(R u120 Z2773 120)⟩,⟨⟨Z272,(R Z5115 u78 78),Z272,Z272⟩,⟨Z1136,(R Z6588 u30 30),Z1136,Z1136⟩,⟨Z2062,(R Z7379 u16 16),Z2062,Z2062⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z395,(R (R (R Z5701 u63 63) u112 112) u127 127),Z395,Z395⟩,⟨Z1323,(R (R Z6848 u30 30) u31 31),Z1323,Z1323⟩,⟨(R u43 Z2249 43),(R Z7598 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3581⟩,⟨⟨(R Z590 u16 16),Z6116,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1550,(R (R Z7060 u16 16) u31 31),Z1550,Z1550⟩,⟨(R u113 Z2508 113),(R (R Z7787 u30 30) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3848⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u63 63) u127 127),Z141,Z141⟩,⟨(R u84 Z1016 84),(R Z6410 u92 92),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1959,(R Z7313 u16 16),Z1959,Z1959⟩,(R u120 Z2882 120)⟩,⟨⟨Z307,(R (R (R Z5182 u63 63) u78 78) u127 127),Z307,Z307⟩,⟨(R u23 Z1155 23),Z6644,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7421,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3375⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5782 u63 63) u96 96) u112 112) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z6889,Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z7648 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3637⟩,⟨⟨(R u45 Z622 45),(R Z6170 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7109 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2527 49),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4252 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z751,(R (R Z6256 u16 16) u92 92),Z751,Z751⟩,⟨Z1782,(R (R Z7178 u16 16) u92 92),Z1782,Z1782⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨(R u84 Z187 84),(R (R Z4916 u78 78) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1090 u87 87),Z6466,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1990,(R Z7336 u16 16),Z1990,Z1990⟩,(R u124 Z2986 124)⟩,⟨⟨Z356,Z5437,Z356,Z356⟩,⟨Z1270,(R Z6764 u16 16),Z1270,Z1270⟩,⟨Z2205,(R Z7455 u30 30),Z2205,Z2205⟩,Z3455⟩,⟨⟨Z501,(R Z5996 u30 30),Z501,Z501⟩,⟨Z1425,Z6934,Z1425,Z1425⟩,⟨(R u45 Z2334 45),Z7715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4556 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6296,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,(R Z7238 u92 92),Z1853,Z1853⟩,(R u113 Z2720 113)⟩,⟨⟨Z244,(R (R Z5028 u63 63) u127 127),Z244,Z244⟩,⟨Z1123,(R Z6554 u92 92),Z1123,Z1123⟩,⟨Z2044,(R (R Z7356 u16 16) u92 92),Z2044,Z2044⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z382,Z5626,Z382,Z382⟩,⟨Z1304,Z6800,Z1304,Z1304⟩,⟨(R u107 Z2234 107),(R Z7569 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3521⟩,⟨⟨(R u107 Z547 107),(R Z6070 u31 31),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,(R Z7002 u30 30),Z1503,Z1503⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7760 u92 92) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4705 u63 63) u112 112) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z922 84),Z6350,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1918 109),(R (R Z7299 u16 16) u31 31),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2787⟩,⟨⟨Z283,(R (R Z5128 u78 78) u96 96),Z283,Z283⟩,⟨Z1140,(R Z6604 u31 31),Z1140,Z1140⟩,⟨(R u120 Z2078 120),(R (R Z7388 u16 16) u116 116),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3322⟩,⟨⟨Z400,(R (R Z5731 u63 63) u127 127),Z400,Z400⟩,⟨Z1340,(R Z6852 u30 30),Z1340,Z1340⟩,⟨(R u107 Z2272 107),(R Z7602 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3591⟩,⟨⟨Z596,(R Z6130 u92 92),Z596,Z596⟩,⟨Z1610,(R Z7065 u16 16),Z1610,Z1610⟩,(R u113 Z2514 113),Z3866⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4848 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z6420 u31 31),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1967,(R Z7317 u16 16),Z1967,Z1967⟩,(R u49 Z2911 49)⟩,⟨⟨(R u23 Z320 23),(R (R Z5246 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),(R Z6676 u116 116),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7427,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3393⟩,⟨⟨Z459,(R (R (R Z5810 u63 63) u112 112) u127 127),Z459,Z459⟩,⟨(R Z1383 u31 31),Z6898,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2317 109),(R Z7654 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3654⟩,⟨⟨(R u45 Z634 45),Z6182,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,(R (R Z7128 u30 30) u92 92),Z1731,Z1731⟩,(R u49 Z2531 49),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4143 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),Z6218,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,(R Z7142 u30 30),Z1768,Z1768⟩,(R u113 Z2556 113)⟩,⟨⟨Z174,(R (R Z4875 u63 63) u127 127),Z174,Z174⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R Z6430 u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨Z1979,(R (R Z7323 u16 16) u30 30),Z1979,Z1979⟩,(R u113 Z2937 113)⟩,⟨⟨Z335,(R Z5269 u96 96),Z335,Z335⟩,⟨(R u23 Z1209 23),Z6713,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2176,(R Z7434 u92 92),Z2176,Z2176⟩,Z3413⟩,⟨⟨Z475,(R (R (R Z5846 u63 63) u112 112) u127 127),Z475,Z475⟩,⟨Z1403,(R Z6920 u16 16),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z7680 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4430 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z764,(R Z6266 u16 16),Z764,Z764⟩,⟨Z1807,(R Z7184 u16 16),Z1807,Z1807⟩,Z2681⟩,⟨⟨(R u1 Z206 1),(R (R Z4965 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,(R Z6496 u92 92),Z1096,Z1096⟩,⟨Z1995,(R Z7341 u16 16),Z1995,Z1995⟩,(R u43 Z3015 43)⟩,⟨⟨Z365,Z5473,Z365,Z365⟩,⟨Z1281,(R (R Z6769 u16 16) u92 92),Z1281,Z1281⟩,⟨(R u43 Z2214 43),Z7471,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3464⟩,⟨⟨Z509,Z6016,Z509,Z509⟩,⟨(R (R Z1489 u30 30) u31 31),Z6956,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7728,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4587 u63 63) u96 96) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6308,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R Z7251 u92 92),Z1870,Z1870⟩,(R u62 Z2742 62)⟩,⟨⟨Z262,(R (R (R Z5050 u63 63) u112 112) u127 127),Z262,Z262⟩,⟨Z1128,(R Z6573 u30 30),Z1128,Z1128⟩,⟨Z2050,(R (R Z7363 u16 16) u30 30),Z2050,Z2050⟩,(R u109 Z3151 109)⟩,⟨⟨Z387,(R (R Z5662 u63 63) u127 127),Z387,Z387⟩,⟨Z1310,(R Z6820 u30 30),Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R (R Z7588 u30 30) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3553⟩,⟨⟨(R u107 Z557 107),Z6088,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1510,Z7024,Z1510,Z1510⟩,⟨(R u49 Z2495 49),(R Z7776 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4750 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R Z6370 u31 31),Z936,Z936⟩,⟨(R u109 Z1936 109),(R Z7304 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5152 u78 78) u96 96) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R Z6616 u31 31),Z1145,Z1145⟩,⟨(R u120 Z2087 120),Z7412,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z3328⟩,⟨⟨Z405,(R Z5755 u96 96),Z405,Z405⟩,⟨Z1351,(R Z6869 u116 116),Z1351,Z1351⟩,⟨(R u45 Z2300 45),Z7636,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3617⟩,⟨⟨(R Z612 u92 92),Z6142,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z7075,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,(R u113 Z2519 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z6236 u16 16),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1772,(R Z7158 u116 116),Z1772,Z1772⟩,(R u49 Z2576 49)⟩,⟨⟨Z178,(R (R (R Z4897 u63 63) u112 112) u127 127),Z178,Z178⟩,⟨(R u23 Z1057 23),Z6438,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1983,(R (R Z7327 u16 16) u116 116),Z1983,Z1983⟩,(R u62 Z2953 62)⟩,⟨⟨Z348,(R (R Z5291 u63 63) u127 127),Z348,Z348⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6725,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2197,Z7441,Z2197,Z2197⟩,Z3432⟩,⟨⟨Z483,Z5958,Z483,Z483⟩,⟨(R Z1409 u92 92),(R (R Z6924 u16 16) u31 31),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7695 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,(R (R Z6276 u16 16) u116 116),Z775,Z775⟩,⟨(R u107 Z1827 107),(R Z7193 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z226 65),(R (R Z4990 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,Z6510,Z1102,Z1102⟩,⟨Z2018,(R Z7347 u16 16),Z2018,Z2018⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z374 u16 16),(R (R (R Z5502 u63 63) u112 112) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1290,(R (R Z6774 u16 16) u116 116),Z1290,Z1290⟩,⟨(R u107 Z2226 107),(R Z7492 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3489⟩,⟨⟨(R u43 Z519 43),Z6044,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,(R Z6982 u92 92),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7737 u30 30) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4620 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z904 u20 20),(R Z6318 u31 31),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1885,Z7272,Z1885,Z1885⟩,(R u120 Z2764 120)⟩,⟨⟨Z268,(R Z5089 u78 78),Z268,Z268⟩,⟨Z1132,(R Z6578 u30 30),Z1132,Z1132⟩,⟨Z2056,(R (R Z7367 u16 16) u30 30),Z2056,Z2056⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z392,(R (R Z5692 u63 63) u127 127),Z392,Z392⟩,⟨Z1317,Z6837,Z1317,Z1317⟩,⟨(R u43 Z2244 43),(R Z7593 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3560⟩,⟨⟨(R Z586 u16 16),Z6110,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1516,(R Z7055 u16 16),Z1516,Z1516⟩,⟨(R u49 Z2505 49),(R (R Z7782 u30 30) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4761 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z6402,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1953,(R Z7309 u16 16),Z1953,Z1953⟩,(R u120 Z2876 120)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1151 23),Z6632,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2097 u112 112),Z7417,(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z3357⟩,⟨⟨Z429,(R (R Z5769 u96 96) u112 112),Z429,Z429⟩,⟨(R Z1355 u92 92),(R Z6885 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2310 45),(R Z7645 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3632⟩,⟨⟨(R Z616 u92 92),Z6156,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7091,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2524 49),(R (R Z3970 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z6244 u16 16),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1779,(R Z7175 u16 16),Z1779,Z1779⟩,(R u113 Z2614 113)⟩,⟨⟨(R u84 Z184 84),(R Z4912 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1078,(R Z6458 u30 30),Z1078,Z1078⟩,⟨Z1987,(R (R Z7333 u16 16) u92 92),Z1987,Z1987⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5306 u63 63) u112 112) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1255,Z6742,Z1255,Z1255⟩,⟨Z2202,(R Z7450 u92 92),Z2202,Z2202⟩,Z3451⟩,⟨⟨Z495,Z5984,Z495,Z495⟩,⟨Z1414,(R Z6928 u16 16),Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z7703 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4510 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z6284 u16 16),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1837,(R Z7218 u30 30),Z1837,Z1837⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z233 65),(R Z5013 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1111,(R Z6542 u92 92),Z1111,Z1111⟩,⟨Z2035,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2035,Z2035⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z379 u16 16),(R (R Z5607 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,(R Z6784 u30 30),Z1299,Z1299⟩,⟨(R u107 Z2230 107),(R (R Z7534 u30 30) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3496⟩,⟨⟨(R u43 Z532 43),Z6056,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1499,(R (R Z6996 u92 92) u116 116),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7751 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3797⟩⟩,⟨⟨⟨Z87,(R Z4676 u112 112),Z87,Z87⟩,⟨Z908,Z6334,Z908,Z908⟩,⟨(R Z1889 u116 116),(R Z7296 u16 16),(R Z1889 u116 116),(R Z1889 u116 116)⟩,(R u120 Z2776 120)⟩,⟨⟨Z273,(R (R Z5117 u78 78) u96 96),Z273,Z273⟩,⟨Z1137,(R Z6590 u30 30),Z1137,Z1137⟩,⟨Z2064,(R (R Z7383 u16 16) u116 116),Z2064,Z2064⟩,Z3317⟩,⟨⟨Z396,(R Z5711 u96 96),Z396,Z396⟩,⟨Z1327,(R Z6849 u30 30),Z1327,Z1327⟩,⟨(R u43 Z2251 43),(R Z7599 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3582⟩,⟨⟨(R Z591 u16 16),Z6118,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z7061 u16 16),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2511 113),(R (R Z7788 u30 30) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3849⟩⟩,⟨⟨⟨Z159,Z4800,Z159,Z159⟩,⟨(R u84 Z1018 84),(R Z6414 u30 30),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1962,(R Z7314 u16 16),Z1962,Z1962⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R u23 Z308 23),(R (R (R (R Z5186 u63 63) u78 78) u112 112) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1158 23),(R Z6656 u116 116),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7423,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3378⟩,⟨⟨(R u65 Z446 65),(R (R Z5795 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1359 u92 92),(R Z6892 u30 30),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7650 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3639⟩,⟨⟨(R u45 Z625 45),(R Z6172 u16 16),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7112,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2528 49),(R Z4082 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,(R (R Z6257 u16 16) u30 30),Z752,Z752⟩,⟨Z1784,(R (R Z7179 u16 16) u30 30),Z1784,Z1784⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z189,(R (R (R Z4920 u63 63) u78 78) u127 127),Z189,Z189⟩,⟨(R Z1091 u87 87),Z6468,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1991,(R Z7337 u16 16),Z1991,Z1991⟩,(R u124 Z2987 124)⟩,⟨⟨Z357,(R (R Z5442 u63 63) u127 127),Z357,Z357⟩,⟨Z1275,(R Z6765 u16 16),Z1275,Z1275⟩,⟨Z2206,(R (R Z7456 u30 30) u116 116),Z2206,Z2206⟩,Z3456⟩,⟨⟨Z505,(R Z6000 u31 31),Z505,Z505⟩,⟨(R (R Z1437 u20 20) u60 60),Z6935,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7718 u116 116),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4568 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6298,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z7239 u30 30),Z1856,Z1856⟩,(R u113 Z2725 113)⟩,⟨⟨Z247,(R (R Z5035 u63 63) u127 127),Z247,Z247⟩,⟨Z1124,(R Z6558 u92 92),Z1124,Z1124⟩,⟨Z2046,(R (R (R Z7357 u16 16) u92 92) u116 116),Z2046,Z2046⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z383,(R (R Z5631 u63 63) u127 127),Z383,Z383⟩,⟨Z1305,(R Z6808 u92 92),Z1305,Z1305⟩,⟨(R u107 Z2235 107),(R Z7578 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3522⟩,⟨⟨(R u107 Z548 107),(R Z6072 u31 31),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1505,(R Z7003 u30 30),Z1505,Z1505⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7769 u30 30) u31 31),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4706 u63 63) u112 112) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z923 84),Z6352,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1924 109),(R Z7300 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z285,(R (R (R Z5137 u63 63) u78 78) u127 127),Z285,Z285⟩,⟨Z1141,(R Z6608 u31 31),Z1141,Z1141⟩,⟨Z2079,(R (R Z7390 u16 16) u116 116),Z2079,Z2079⟩,Z3324⟩,⟨⟨Z401,(R (R Z5742 u63 63) u127 127),Z401,Z401⟩,⟨Z1341,(R Z6853 u30 30),Z1341,Z1341⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7603 u30 30),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3613⟩,⟨⟨Z602,(R Z6134 u30 30),Z602,Z602⟩,⟨(R (R Z1619 u87 87) u96 96),Z7068,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u113 Z2515 113),Z3868⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4858 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z6422,(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨Z1970,(R Z7318 u16 16),Z1970,Z1970⟩,(R u113 Z2921 113)⟩,⟨⟨Z328,Z5252,Z328,Z328⟩,⟨(R u23 Z1167 23),(R Z6678 u116 116),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7428,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3395⟩,⟨⟨Z463,(R (R Z5822 u63 63) u127 127),Z463,Z463⟩,⟨(R Z1385 u31 31),(R Z6901 u16 16),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2318 109),(R (R Z7655 u30 30) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3672⟩,⟨⟨(R u109 Z657 109),Z6190,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,(R Z7138 u30 30),Z1742,Z1742⟩,(R u49 Z2532 49),(R Z4124 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4144 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z6222,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1769,(R Z7143 u30 30),Z1769,Z1769⟩,(R u113 Z2557 113)⟩,⟨⟨(R u84 Z175 84),(R (R Z4882 u63 63) u127 127),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1042,(R Z6432 u116 116),Z1042,Z1042⟩,⟨Z1980,(R (R Z7324 u16 16) u31 31),Z1980,Z1980⟩,Z2942⟩,⟨⟨Z341,(R (R (R Z5276 u63 63) u96 96) u127 127),Z341,Z341⟩,⟨Z1215,(R Z6715 u16 16),Z1215,Z1215⟩,⟨Z2177,(R Z7435 u30 30),Z2177,Z2177⟩,Z3417⟩,⟨⟨Z477,(R (R (R Z5856 u63 63) u112 112) u127 127),Z477,Z477⟩,⟨Z1404,(R Z6921 u16 16),Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z7682,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4466 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,(R Z6268 u16 16),Z772,Z772⟩,⟨(R u107 Z1815 107),(R Z7186 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z213 1),Z4982,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,(R Z6498 u30 30),Z1098,Z1098⟩,⟨Z1996,(R (R Z7343 u16 16) u92 92),Z1996,Z1996⟩,(R u43 Z3019 43)⟩,⟨⟨Z366,Z5482,Z366,Z366⟩,⟨Z1283,(R (R Z6770 u16 16) u30 30),Z1283,Z1283⟩,⟨(R u43 Z2216 43),Z7476,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3465⟩,⟨⟨(R Z510 u78 78),Z6032,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1490 u30 30) u31 31),(R Z6962 u30 30),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u109 Z2360 109),Z7730,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4588 u63 63) u96 96) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6310 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z7255 u92 92),Z1876,Z1876⟩,(R u62 Z2754 62)⟩,⟨⟨Z263,(R Z5064 u78 78),Z263,Z263⟩,⟨Z1129,(R Z6574 u30 30),Z1129,Z1129⟩,⟨Z2051,(R (R Z7364 u16 16) u30 30),Z2051,Z2051⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z388,(R (R (R Z5671 u63 63) u96 96) u127 127),Z388,Z388⟩,⟨Z1311,Z6823,Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R Z7590 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3555⟩,⟨⟨(R u107 Z558 107),Z6092,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,(R Z7044 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2496 49),(R (R Z7777 u30 30) u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4751 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z953 23),(R Z6372 u31 31),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1943,(R Z7305 u16 16),Z1943,Z1943⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z295 u78 78),(R (R (R (R Z5156 u63 63) u78 78) u96 96) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1146,(R Z6618 u31 31),Z1146,Z1146⟩,⟨Z2088,(R Z7413 u92 92),Z2088,Z2088⟩,Z3339⟩,⟨⟨Z406,(R (R Z5756 u96 96) u112 112),Z406,Z406⟩,⟨Z1352,Z6870,Z1352,Z1352⟩,⟨(R u45 Z2301 45),(R Z7638 u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3618⟩,⟨⟨Z613,Z6148,Z613,Z613⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z7076,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2521 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4172 u78 78) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z6238 u16 16),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1774,Z7167,Z1774,Z1774⟩,(R u49 Z2579 49)⟩,⟨⟨(R u84 Z179 84),(R Z4908 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1067,Z6440,Z1067,Z1067⟩,⟨Z1984,(R Z7328 u16 16),Z1984,Z1984⟩,(R u62 Z2963 62)⟩,⟨⟨(R Z349 u87 87),(R (R Z5297 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u120 Z1243 120),(R Z6732 u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2198,Z7442,Z2198,Z2198⟩,Z3433⟩,⟨⟨Z484,Z5976,Z484,Z484⟩,⟨(R Z1410 u92 92),(R Z6925 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z7700 u30 30) u116 116),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4475 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,(R Z6278 u16 16),Z776,Z776⟩,⟨(R u107 Z1828 107),Z7196,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z227 65),(R Z4997 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z6518,Z1105,Z1105⟩,⟨Z2020,(R (R Z7348 u16 16) u116 116),Z2020,Z2020⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z375 u16 16),Z5589,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1292,(R Z6775 u16 16),Z1292,Z1292⟩,⟨(R u107 Z2227 107),(R Z7503 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3491⟩,⟨⟨(R u43 Z522 43),Z6048,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1496,(R Z6987 u116 116),Z1496,Z1496⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7738 u30 30) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4646 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z905 u20 20),(R Z6320 u31 31),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1886 u116 116),(R Z7293 u16 16),(R Z1886 u116 116),(R Z1886 u116 116)⟩,Z2770⟩,⟨⟨Z270,(R Z5096 u78 78),Z270,Z270⟩,⟨Z1133,(R (R Z6582 u30 30) u116 116),Z1133,Z1133⟩,⟨Z2058,(R (R Z7368 u16 16) u30 30),Z2058,Z2058⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z393,(R Z5693 u112 112),Z393,Z393⟩,⟨Z1321,(R (R Z6839 u30 30) u92 92),Z1321,Z1321⟩,⟨(R u43 Z2246 43),(R Z7595 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3561⟩,⟨⟨(R Z587 u16 16),Z6112,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,(R Z7056 u16 16),Z1517,Z1517⟩,⟨(R u113 Z2506 113),(R Z7783 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z971 84),Z6404,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1955,(R (R Z7310 u16 16) u92 92),Z1955,Z1955⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z299 u78 78),(R (R Z5173 u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1152 23),(R Z6636 u116 116),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7418 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3359⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5773 u63 63) u96 96) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),Z6886,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2311 45),(R Z7646 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3633⟩,⟨⟨(R Z617 u92 92),Z6158,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7098 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2525 49),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z6248 u16 16),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1780,(R Z7176 u16 16),Z1780,Z1780⟩,(R u113 Z2617 113)⟩,⟨⟨Z185,(R Z4913 u78 78),Z185,Z185⟩,⟨Z1088,(R Z6460 u30 30),Z1088,Z1088⟩,⟨Z1988,(R (R Z7334 u16 16) u30 30),Z1988,Z1988⟩,(R u124 Z2975 124)⟩,⟨⟨Z353,(R Z5433 u96 96),Z353,Z353⟩,⟨Z1257,(R Z6748 u16 16),Z1257,Z1257⟩,⟨Z2203,(R Z7451 u92 92),Z2203,Z2203⟩,Z3452⟩,⟨⟨Z499,(R Z5990 u92 92),Z499,Z499⟩,⟨Z1416,(R Z6930 u16 16),Z1416,Z1416⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7710 u31 31),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4512 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z6286 u16 16),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1849,(R Z7228 u92 92),Z1849,Z1849⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z237 65),(R Z5014 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R Z6546 u92 92),Z1114,Z1114⟩,⟨Z2041,(R (R (R Z7354 u16 16) u31 31) u92 92),Z2041,Z2041⟩,(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩,⟨⟨Z380,(R (R (R Z5616 u63 63) u96 96) u127 127),Z380,Z380⟩,⟨Z1301,Z6787,Z1301,Z1301⟩,⟨(R u107 Z2232 107),(R Z7535 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3498⟩,⟨⟨(R u107 Z542 107),(R Z6066 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1500,(R Z6999 u92 92),Z1500,Z1500⟩,⟨(R Z2457 u16 16),(R (R Z7754 u92 92) u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4690 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z920 84),Z6338,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1890,(R (R Z7297 u16 16) u92 92),Z1890,Z1890⟩,Z2779⟩,⟨⟨Z276,(R Z5120 u78 78),Z276,Z276⟩,⟨Z1138,(R Z6592 u30 30),Z1138,Z1138⟩,⟨Z2067,(R Z7384 u16 16),Z2067,Z2067⟩,Z3318⟩,⟨⟨Z397,(R (R (R Z5716 u63 63) u96 96) u127 127),Z397,Z397⟩,⟨Z1338,(R Z6850 u30 30),Z1338,Z1338⟩,⟨(R u107 Z2270 107),(R (R Z7600 u30 30) u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3585⟩,⟨⟨Z592,Z6120,Z592,Z592⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z7063 u16 16) u116 116),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2512 113),(R Z7791 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4812 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),(R Z6416 u30 30),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1964,(R (R Z7315 u16 16) u116 116),Z1964,Z1964⟩,(R u120 (R Z2889 u116 116) 120)⟩,⟨⟨Z309,(R (R Z5221 u63 63) u127 127),Z309,Z309⟩,⟨(R u23 Z1160 23),Z6660,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7424 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3380⟩,⟨⟨(R u65 Z449 65),(R (R Z5801 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,Z6895,Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R (R Z7652 u30 30) u31 31),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3641⟩,⟨⟨(R u45 Z627 45),Z6174,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7114,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4323,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,(R (R Z6258 u16 16) u30 30),Z753,Z753⟩,⟨(R u43 Z1789 43),(R (R Z7180 u16 16) u31 31),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z194,Z4931,Z194,Z194⟩,⟨Z1093,Z6472,Z1093,Z1093⟩,⟨Z1992,(R (R Z7338 u16 16) u116 116),Z1992,Z1992⟩,(R u124 Z2988 124)⟩,⟨⟨Z359,(R (R Z5453 u63 63) u127 127),Z359,Z359⟩,⟨Z1276,(R Z6766 u16 16),Z1276,Z1276⟩,⟨(R u43 Z2210 43),(R Z7457 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3458⟩,⟨⟨(R Z506 u78 78),Z6004,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6937 u30 30),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2336 45),Z7720,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4570 u96 96) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6300,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z7242,Z1859,Z1859⟩,(R u113 Z2726 113)⟩,⟨⟨Z249,(R (R Z5041 u63 63) u127 127),Z249,Z249⟩,⟨Z1125,(R Z6562 u92 92),Z1125,Z1125⟩,⟨Z2047,(R (R Z7358 u16 16) u92 92),Z2047,Z2047⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z384,(R (R Z5637 u63 63) u127 127),Z384,Z384⟩,⟨Z1306,(R Z6809 u30 30),Z1306,Z1306⟩,⟨(R u107 Z2236 107),Z7581,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3546⟩,⟨⟨(R u107 Z551 107),Z6076,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,(R (R Z7004 u30 30) u116 116),Z1506,Z1506⟩,⟨(R u49 Z2490 49),(R (R Z7770 u30 30) u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4707 u63 63) u112 112) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z924 84),(R Z6362 u92 92),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1925 109),(R Z7301 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2816 120)⟩,⟨⟨Z286,(R (R (R Z5147 u63 63) u78 78) u127 127),Z286,Z286⟩,⟨Z1142,(R (R Z6610 u31 31) u116 116),Z1142,Z1142⟩,⟨(R u120 Z2081 120),(R Z7392 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z3325⟩,⟨⟨Z402,(R (R (R Z5746 u63 63) u112 112) u127 127),Z402,Z402⟩,⟨Z1342,(R Z6854 u30 30),Z1342,Z1342⟩,⟨(R u107 Z2277 107),(R Z7625 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3614⟩,⟨⟨Z604,(R Z6136 u30 30),Z604,Z604⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z7071,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R u113 Z2516 113),Z3873⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4861 u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1038 84) u116 116),Z6424,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1973,(R Z7320 u16 16),Z1973,Z1973⟩,(R u113 Z2924 113)⟩,⟨⟨Z330,(R (R Z5257 u63 63) u127 127),Z330,Z330⟩,⟨Z1201,Z6690,Z1201,Z1201⟩,⟨Z2155,(R Z7429 u116 116),Z2155,Z2155⟩,Z3399⟩,⟨⟨Z466,(R (R Z5827 u63 63) u127 127),Z466,Z466⟩,⟨(R Z1386 u31 31),(R Z6917 u16 16),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2319 109),(R Z7656 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3675⟩,⟨⟨(R u109 Z659 109),(R Z6194 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R Z7139 u30 30),Z1754,Z1754⟩,(R u113 Z2553 113),(R Z4139 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4150 u78 78) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),Z6226,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1770,Z7152,Z1770,Z1770⟩,(R u113 Z2558 113)⟩,⟨⟨Z176,(R (R Z4888 u63 63) u127 127),Z176,Z176⟩,⟨(R u23 Z1044 23),Z6434,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1981,(R Z7325 u16 16),Z1981,Z1981⟩,Z2946⟩,⟨⟨Z344,Z5279,Z344,Z344⟩,⟨(R (R Z1227 u20 20) u56 56),Z6719,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2178,(R Z7436 u31 31),Z2178,Z2178⟩,Z3418⟩,⟨⟨Z478,(R Z5918 u30 30),Z478,Z478⟩,⟨(R Z1407 u92 92),(R (R Z6922 u16 16) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7688 u30 30) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4468 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,(R Z6272 u16 16),Z773,Z773⟩,⟨(R u107 Z1818 107),Z7191,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u65 Z221 65),Z4983,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1099,(R Z6502 u31 31),Z1099,Z1099⟩,⟨Z2006,(R (R Z7344 u16 16) u30 30),Z2006,Z2006⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z369,(R (R Z5487 u63 63) u127 127),Z369,Z369⟩,⟨Z1284,(R (R Z6771 u16 16) u31 31),Z1284,Z1284⟩,⟨(R u43 Z2223 43),(R Z7480 u116 116),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3467⟩,⟨⟨(R Z511 u78 78),(R Z6038 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1491 u30 30),(R Z6973 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z7733 u30 30) u31 31) u92 92),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4600,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6314 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1878,(R Z7259 u30 30),Z1878,Z1878⟩,(R Z2757 u56 56)⟩,⟨⟨Z265,(R Z5066 u78 78),Z265,Z265⟩,⟨Z1130,(R Z6576 u30 30),Z1130,Z1130⟩,⟨Z2053,(R (R (R Z7365 u16 16) u30 30) u116 116),Z2053,Z2053⟩,(R u62 Z3163 62)⟩,⟨⟨Z390,(R (R Z5679 u63 63) u127 127),Z390,Z390⟩,⟨Z1315,(R Z6830 u30 30),Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z7591 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3557⟩,⟨⟨Z565,Z6102,Z565,Z565⟩,⟨Z1514,(R Z7053 u16 16),Z1514,Z1514⟩,⟨(R u49 Z2499 49),(R Z7778 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4755 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z954 23),Z6386,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1949,(R Z7307 u16 16),Z1949,Z1949⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z296,(R Z5157 u78 78),Z296,Z296⟩,⟨Z1147,(R Z6620 u31 31),Z1147,Z1147⟩,⟨(R u120 Z2091 120),(R Z7414 u30 30),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3351⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5760 u63 63) u96 96) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,Z6871,Z1353,Z1353⟩,⟨(R u45 Z2305 45),Z7641,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3619⟩,⟨⟨(R Z614 u92 92),(R Z6150 u116 116),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z7077 u116 116),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,Z2522,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R Z6240 u16 16),Z724,Z724⟩,⟨Z1775,(R Z7173 u16 16),Z1775,Z1775⟩,(R u113 Z2612 113)⟩,⟨⟨(R u84 Z181 84),(R Z4909 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,Z6442,Z1076,Z1076⟩,⟨Z1985,(R Z7330 u16 16),Z1985,Z1985⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z350 u87 87),(R Z5298 u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z6736,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2200,(R (R Z7444 u30 30) u92 92),Z2200,Z2200⟩,Z3434⟩,⟨⟨Z488,Z5978,Z488,Z488⟩,⟨(R Z1411 u92 92),(R Z6926 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7701 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4480,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,(R Z6280 u16 16),Z808,Z808⟩,⟨(R u107 Z1830 107),Z7200,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z5001 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,Z6522,Z1107,Z1107⟩,⟨Z2029,(R Z7349 u16 16),Z2029,Z2029⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z377 u16 16),Z5590,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,(R Z6776 u16 16),Z1293,Z1293⟩,⟨(R u107 Z2228 107),Z7508,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3493⟩,⟨⟨(R u43 Z530 43),Z6050,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1497,Z6990,Z1497,Z1497⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7739 u30 30) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4648 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u20 20),Z6322,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1887 u116 116),(R Z7294 u16 16),(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u120 Z2772 120)⟩,⟨⟨Z271,(R (R (R Z5101 u63 63) u78 78) u127 127),Z271,Z271⟩,⟨Z1135,(R Z6586 u30 30),Z1135,Z1135⟩,⟨Z2060,(R (R Z7375 u16 16) u31 31),Z2060,Z2060⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨Z394,(R (R Z5697 u63 63) u127 127),Z394,Z394⟩,⟨Z1322,(R Z6842 u92 92),Z1322,Z1322⟩,⟨(R u43 Z2247 43),(R (R Z7597 u30 30) u31 31),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3572⟩,⟨⟨(R Z588 u16 16),Z6114,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1518,(R (R Z7059 u16 16) u30 30),Z1518,Z1518⟩,⟨(R u113 Z2507 113),(R Z7784 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3847⟩⟩,⟨⟨⟨Z139,(R Z4774 u96 96),Z139,Z139⟩,⟨(R Z988 u87 87),Z6406,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1956,(R (R Z7311 u16 16) u30 30),Z1956,Z1956⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z300,(R (R (R Z5177 u63 63) u78 78) u127 127),Z300,Z300⟩,⟨(R u23 Z1154 23),Z6642,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7420,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3373⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5778 u63 63) u96 96) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1357 u92 92),Z6887,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z7647 u92 92) u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3635⟩,⟨⟨Z618,Z6160,Z618,Z618⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7108 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2526 49),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4236 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z6252 u16 16),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1781,(R Z7177 u16 16),Z1781,Z1781⟩,(R Z2626 u116 116)⟩,⟨⟨(R u84 Z186 84),(R Z4914 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1089 u87 87),(R Z6464 u31 31),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1989,(R (R Z7335 u16 16) u31 31),Z1989,Z1989⟩,(R u124 Z2976 124)⟩,⟨⟨Z354,Z5435,Z354,Z354⟩,⟨Z1267,Z6758,Z1267,Z1267⟩,⟨Z2204,(R Z7454 u30 30),Z2204,Z2204⟩,Z3454⟩,⟨⟨Z500,(R Z5994 u30 30),Z500,Z500⟩,⟨Z1419,Z6933,Z1419,Z1419⟩,⟨(R u45 Z2333 45),(R Z7713 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4552 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z6294,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1850,(R Z7229 u30 30),Z1850,Z1850⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5020 u63 63) u96 96) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,(R (R Z6550 u92 92) u116 116),Z1122,Z1122⟩,⟨Z2043,(R (R Z7355 u16 16) u92 92),Z2043,Z2043⟩,Z3105⟩,⟨⟨Z381,(R (R Z5624 u63 63) u127 127),Z381,Z381⟩,⟨Z1302,(R Z6797 u30 30),Z1302,Z1302⟩,⟨(R u107 Z2233 107),Z7561,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3517⟩,⟨⟨(R u107 Z545 107),(R Z6068 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1501,(R (R Z7001 u30 30) u31 31),Z1501,Z1501⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7756 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4692 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z921 84),Z6340,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u45 Z1892 45),(R (R Z7298 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2785 u126 126)⟩,⟨⟨Z277,(R (R (R Z5126 u63 63) u78 78) u127 127),Z277,Z277⟩,⟨Z1139,(R Z6602 u31 31),Z1139,Z1139⟩,⟨Z2076,(R Z7386 u16 16),Z2076,Z2076⟩,Z3321⟩,⟨⟨Z399,(R (R Z5724 u63 63) u127 127),Z399,Z399⟩,⟨Z1339,(R (R Z6851 u30 30) u116 116),Z1339,Z1339⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7601 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3589⟩,⟨⟨Z593,Z6124,Z593,Z593⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z7064 u16 16),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2513 113),(R Z7846 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4837 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1027 84),(R Z6418 u31 31),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1965,(R Z7316 u16 16),Z1965,Z1965⟩,(R u49 Z2902 49)⟩,⟨⟨(R u23 Z310 23),Z5241,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1161 23),Z6664,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7425 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3392⟩,⟨⟨Z455,(R (R Z5806 u63 63) u127 127),Z455,Z455⟩,⟨Z1362,(R Z6896 u116 116),Z1362,Z1362⟩,⟨(R u109 Z2316 109),(R Z7653 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3649⟩,⟨⟨(R u45 Z628 45),Z6178,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7126,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2530 49),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4366 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z756,(R (R Z6260 u16 16) u30 30),Z756,Z756⟩,⟨(R u43 Z1801 43),(R Z7182 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z4936 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1094 u87 87),Z6480,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1993,(R Z7339 u16 16),Z1993,Z1993⟩,(R Z2997 u126 126)⟩,⟨⟨Z360,(R (R Z5463 u63 63) u127 127),Z360,Z360⟩,⟨Z1278,(R Z6767 u16 16),Z1278,Z1278⟩,⟨(R u43 Z2212 43),(R Z7458 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3460⟩,⟨⟨(R Z507 u78 78),Z6006,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1466,Z6943,Z1466,Z1466⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7721,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4585 u63 63) u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z6304,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,Z7246,Z1864,Z1864⟩,Z2731⟩,⟨⟨Z258,(R Z5042 u112 112),Z258,Z258⟩,⟨Z1126,(R (R Z6570 u30 30) u31 31),Z1126,Z1126⟩,⟨Z2048,(R (R Z7360 u16 16) u92 92),Z2048,Z2048⟩,(R u45 Z3125 45)⟩,⟨⟨Z385,(R (R Z5642 u63 63) u127 127),Z385,Z385⟩,⟨Z1307,Z6812,Z1307,Z1307⟩,⟨(R u107 Z2237 107),(R Z7583 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3547⟩,⟨⟨(R u107 Z554 107),Z6080,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1507,(R Z7005 u30 30),Z1507,Z1507⟩,⟨(R u49 Z2491 49),(R (R (R Z7771 u30 30) u31 31) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4708 u63 63) u112 112) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z6366 u30 30),Z927,Z927⟩,⟨(R u109 Z1930 109),(R (R Z7302 u16 16) u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2819 120)⟩,⟨⟨Z289,(R (R Z5149 u78 78) u96 96),Z289,Z289⟩,⟨Z1143,(R (R Z6612 u31 31) u116 116),Z1143,Z1143⟩,⟨Z2082,(R Z7393 u16 16),Z2082,Z2082⟩,Z3326⟩,⟨⟨Z403,(R Z5753 u96 96),Z403,Z403⟩,⟨Z1343,(R Z6857 u31 31),Z1343,Z1343⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7633 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3615⟩,⟨⟨Z606,(R Z6138 u31 31),Z606,Z606⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z7073 u30 30),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,(R u113 Z2517 113),Z3874⟩⟩,⟨⟨⟨Z172,(R (R Z4863 u96 96) u112 112),Z172,Z172⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z6426,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨Z1975,(R Z7321 u16 16),Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨Z331,(R (R Z5267 u63 63) u127 127),Z331,Z331⟩,⟨(R u23 Z1203 23),Z6692,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2174,Z7431,Z2174,Z2174⟩,Z3401⟩,⟨⟨Z471,(R (R (R Z5831 u63 63) u112 112) u127 127),Z471,Z471⟩,⟨Z1397,(R Z6918 u16 16),Z1397,Z1397⟩,⟨(R u109 Z2320 109),(R Z7657 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3677⟩,⟨⟨(R u109 Z660 109),(R Z6198 u30 30),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,(R (R Z7140 u30 30) u116 116),Z1755,Z1755⟩,(R u113 Z2554 113),(R Z4141 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26643 ok26643)
