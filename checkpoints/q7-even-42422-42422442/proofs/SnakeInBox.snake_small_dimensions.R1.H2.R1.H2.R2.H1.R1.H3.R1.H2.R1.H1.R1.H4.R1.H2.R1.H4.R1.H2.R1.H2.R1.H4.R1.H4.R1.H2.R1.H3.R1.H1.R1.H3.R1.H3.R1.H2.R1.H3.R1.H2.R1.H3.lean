import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s30954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884832141406) (lf 8707655927592038826022) (lf 57349)) (node (lf 7969822186296669536392) (lf 13423370312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655833) (lf 9371846809433940754486) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 1098994319367241776) (lf 2023647) (lf 2023647))) (node (node (lf 40134926082057) (lf 3326247) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682631049378) (lf 819738698689347608) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17248559289) (lf 116009886015530) (lf 17248559289) (lf 17248559289)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319))) (node (node (lf 9961376916589078724614) (lf 3391835) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7315234853) (lf 9371765731446508404766) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 122606285078542) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 8707628891700623392780) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 1008895936929988632) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 15033172008) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 801734202898137130) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1204363) (lf 3285391) (lf 9002803834970951778346) (lf 1204363)) (node (lf 221205) (lf 711647908646338576) (lf 221205) (lf 221205)) (node (lf 105565532881048) (lf 7822320309438543102010) (lf 105565532881048) (lf 105565532881048)) (node (lf 729113) (lf 1004410481391730744) (lf 729113) (lf 729113))) (node (node (lf 900799099506311300) (lf 3326259) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 1004399483054063624) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 8560081958509419560968) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7600770206283894702214) (lf 3178857) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1062944631225090188) (lf 139648580960286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 116009215361044) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 1153035863212032012) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 1144003926154002462) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639461) (lf 7822320301741961707564) (lf 3825639461) (lf 3825639461)) (node (lf 123709085556937) (lf 1004399485067329574) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1098979474886524984) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 3375377) (lf 8560226095687728234544) (lf 9463472261)) (node (lf 123705863954577) (lf 7379472327789397770256) (lf 123705863954577) (lf 123705863954577)) (node (lf 483381) (lf 7822320312737077985344) (lf 483381) (lf 483381)) (node (lf 1007643) (lf 1071979320820219984) (lf 1007643) (lf 1007643))) (node (node (lf 11476787339) (lf 3522881) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128457) (lf 9371810764144247308312) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 1004380791624548364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 7674485122781442850828) (lf 1876131) (lf 1876131))) (node (node (lf 88520417992845) (lf 3228021) (lf 88520417992845) (lf 88520417992845)) (node (lf 1958059) (lf 954863182198259752) (lf 1958059) (lf 1958059)) (node (lf 100344827939107644646129676) (lf 1044951121959649300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 1098966279941685268) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 13087703092) (lf 12282175639) (lf 12282175639)) (node (lf 134702591025317) (lf 7084387492795500675124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 950356289807319082) (lf 1744981) (lf 1744981)) (node (lf 7986913337) (lf 6567806592340562624548) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 1153051260938453072) (lf 2617368583)) (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 1532087) (lf 8265069196502723313736) (lf 1532087) (lf 1532087)) (node (lf 9224371956932425629850) (lf 7674476113383164837896) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552868493) (lf 3457357) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 954849988058611742) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 1004403881369075724) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 6493992581253686394892) (lf 7315693637) (lf 7315693637))) (node (node (lf 114910844690577) (lf 3408255) (lf 114910844690577) (lf 114910844690577)) (node (lf 11215908654132547092496) (lf 1008911876090232872) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8117504253868195217548) (lf 116010423418930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 1153029266679037972) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520954929301) (lf 1008908577555374138) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 9371954894725486215220) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 1099000916034355242) (lf 974937) (lf 974937)) (node (lf 2056379) (lf 8560118002699601379364) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 90119) (lf 9445881521099734106334) (lf 8560172046994641551398) (lf 90119)) (node (lf 253979) (lf 1008922877850550356) (lf 253979) (lf 253979)) (node (lf 3825639449) (lf 113261912113206) (lf 3825639449) (lf 3825639449)) (node (lf 2023575) (lf 950360688390766642) (lf 2023575) (lf 2023575))) (node (node (lf 79791760605869319544422404) (lf 3260715) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 1008889885857480728) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 950337595827666952) (lf 106115288670369) (lf 106115288670369)) (node (lf 1827023) (lf 7674584199774221926408) (lf 1827023) (lf 1827023))) (node (node (lf 87420906365063) (lf 3408225) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 950356287928270862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986864231) (lf 6789194529629104635916) (lf 7986864231) (lf 7986864231))) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 7379508371979579588652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523123217) (lf 1004399484933111844) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255348851) (lf 1044928582776586282) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1153035865225297962) (lf 7158066364012550996100)) (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 8254873651) (lf 8265060181606887161914) (lf 8254873651) (lf 8254873651)) (node (lf 15101272265) (lf 1044957721445335096) (lf 15101272265) (lf 15101272265))) (node (node (lf 1138699) (lf 3506487) (lf 1138699) (lf 1138699)) (node (lf 57727649128487) (lf 7379517368183718068248) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 1004403881100640264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879669903) (lf 864790088797028392) (lf 11879669903) (lf 11879669903)) (node (lf 1679437) (lf 950350790772703252) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 792721504877281294) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 954862087250813060) (lf 102259078152232) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325255864357) (lf 9371864818334892130348) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008921229322191048) (lf 1004403883113906214) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547829) (lf 140750643003460) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 1153049059767681072) (lf 10000375941)) (node (lf 123708011454617) (lf 7527082309176361648144) (lf 123708011454617) (lf 123708011454617)) (node (lf 434221) (lf 7822338327135587500096) (lf 434221) (lf 434221)) (node (lf 1810635) (lf 1099005867393450088) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 10994736881380184383522) (lf 113259898847256) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6912811079) (lf 122606285062156) (lf 6912811079) (lf 6912811079)) (node (lf 1892515) (lf 6493920523659648335884) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015049) (lf 3375481) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040386703) (lf 864793387331960872) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871749) (lf 1071972719723921428) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 6789140490831622602772) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282224791) (lf 918841538581725238) (lf 12282224791) (lf 12282224791)) (node (lf 1098979476296319140) (lf 7379562419573154644020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64327135043605) (lf 1004403883382341674) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338862825560) (lf 8707628904894762926116) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 109960827043856) (lf 1351717) (lf 1351717)) (node (lf 2089147) (lf 123158724870216) (lf 2089147) (lf 2089147)) (node (lf 794717) (lf 7674485120582419595272) (lf 794717) (lf 794717))) (node (node (lf 7527046280383705464964) (lf 3457359) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251173) (lf 6862963501421172195358) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 1004417075508805644) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252850316) (lf 79167521841168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106114751766673) (lf 1008916274136809512) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 122608701145156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 765702107344224292) (lf 15906480301) (lf 15906480301))) (node (node (lf 101715094462601) (lf 12482797626) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639127) (lf 7822257256844736544822) (lf 12416639127) (lf 12416639127)) (node (lf 581655) (lf 1004400585250062384) (lf 581655) (lf 581655)) (node (lf 17248985325) (lf 7674728330355460833316) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1106053) (lf 17248821441) (lf 8707908129171172032550) (lf 1106053)) (node (lf 2080595987) (lf 17047249022) (lf 2080595987) (lf 2080595987)) (node (lf 106115288719541) (lf 9371954895824997842998) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973385289) (lf 950373882530496562) (lf 5973385289) (lf 5973385289))) (node (node (lf 110510650499207) (lf 3211569) (lf 110510650499207) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 6862963498122637312024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027619828400288) (lf 116009215262728) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944728738600517712) (lf 6494001586253917896712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124972175) (lf 3514795) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390243469) (lf 8265060166213724373022) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443753096) (lf 1004403881503293454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 8707655913298387664908) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 878301993499017246) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273685835922) (lf 7600878308063751618604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750395921) (lf 1044957720103157796) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 828759099197292592) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 1153051258388316202) (lf 2483101701)) (node (lf 1288081172555022350) (lf 900799095143464976) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12550824107) (lf 9371873833230728282170) (lf 12550824107) (lf 12550824107)) (node (lf 761931) (lf 1098994319904112696) (lf 761931) (lf 761931))) (node (node (lf 2885804043) (lf 3195197) (lf 2885804043) (lf 2885804043)) (node (lf 31339370061861) (lf 7084387477402337886232) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 1004417075240370184) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183))) (node (node (lf 26939175837705) (lf 3342701) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040468647) (lf 1008905279020367912) (lf 16040468647) (lf 16040468647)) (node (lf 44535388872717) (lf 950356288330924052) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 1153018271159943182) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1677910023) (lf 1597480) (lf 1677910023) (lf 1677910023)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322158224) (lf 1004417077253636134) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974903) (lf 140753058922600) (lf 974903) (lf 974903)))) (node (node (node (lf 13221666949) (lf 3473689) (lf 1153022671622438962) (lf 13221666949)) (node (lf 1008911880453079192) (lf 8264961079325340647440) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953542815) (lf 7822347334334842257472) (lf 12953542815) (lf 12953542815)) (node (lf 2056415) (lf 1099008066416705644) (lf 2056415) (lf 2056415))) (node (node (lf 5167521805) (lf 3375433) (lf 5167521805) (lf 5167521805)) (node (lf 12550774955) (lf 139648178307096) (lf 12550774955) (lf 12550774955)) (node (lf 15503794375) (lf 1004393985764278284) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 792721504743063564) (lf 1597603) (lf 1597603))) (node (node (lf 97316510998665) (lf 3473785) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 954865381221548072) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 116009483894820) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 6494019607249497178132) (lf 16846250155) (lf 16846250155))) (node (node (lf 31337759301641) (lf 12214255651) (lf 31337759301641) (lf 31337759301641)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 1004417077522071594) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693417238545760312) (lf 7231916400593078714404) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 123154966773776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114259615) (lf 116561923440716) (lf 17114259615) (lf 17114259615)) (node (lf 15101305045) (lf 738678308946083848) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3473749) (lf 1171471) (lf 1171471)) (node (lf 7315234859) (lf 6715425577628246376478) (lf 7315234859) (lf 7315234859)) (node (lf 99135164195684672269221896) (lf 1062972117002059788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 8560036924712169029644) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422724115) (lf 837748700024881168) (lf 3422724115) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 13690830888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 127558315409512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438291535) (lf 936838893184614436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715094446217) (lf 954870336271843392) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 7379562420672666271798) (lf 1515577) (lf 1515577)) (node (lf 1827033) (lf 1004410480854859824) (lf 1827033) (lf 1827033)) (node (lf 1153058959936815324) (lf 8707800041680603316260) (lf 1153058959936815324) (lf 1153058959936815324))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 7231916403891613597738) (lf 1597573)) (node (lf 12550660251) (lf 6641512492847125954576) (lf 12550660251) (lf 12550660251)) (node (lf 105565532897460) (lf 7822284280641524072506) (lf 105565532897460) (lf 105565532897460)) (node (lf 794713) (lf 1071972721737187378) (lf 794713) (lf 794713))) (node (node (lf 110511187370117) (lf 3195187) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 94568200896536) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1004393985495842824) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 7674611221371986198536) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13892706443) (lf 3228003) (lf 13892706443) (lf 13892706443)) (node (lf 792728653582860428) (lf 116558836432926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 1044957718626762766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235077) (lf 10603487262) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 8264979109117012951084) (lf 3557187605) (lf 3557187605)) (node (lf 114912858316945) (lf 140752454975524) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 828760198708920370) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630618117) (lf 3391755) (lf 1153022671488221232) (lf 4630618117)) (node (lf 88521357598865) (lf 1008885487810969616) (lf 88521357598865) (lf 88521357598865)) (node (lf 138001260109995) (lf 123157785346106) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007699) (lf 1044951125180874820) (lf 1007699) (lf 1007699))) (node (node (lf 9597722763) (lf 3375425) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999397) (lf 102264782405656) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377182341) (lf 1071972718918615048) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1153035862943596552) (lf 1892581) (lf 1892581))) (node (node (lf 10035389073414974177288) (lf 3342703) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1400999) (lf 864791188308672552) (lf 1400999) (lf 1400999)) (node (lf 100344827939109294114947140) (lf 1004403881905946644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 828750302298963988) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 3691241495) (lf 3691241495)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 1745107) (lf 1071972720931880998) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 6789149506826970382372) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1153049060304551992) (lf 1006706695)) (node (lf 303139) (lf 7527109330774125920272) (lf 303139) (lf 303139)) (node (lf 17114341559) (lf 123158187999296) (lf 17114341559) (lf 17114341559)) (node (lf 1728667) (lf 5239505895649074839560) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787531) (lf 3342667) (lf 112709673787531) (lf 112709673787531)) (node (lf 129205167038635) (lf 864777994169024542) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503777927) (lf 1004399483322499084) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1062937482385784844) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559501) (lf 3219847) (lf 114910844559501) (lf 114910844559501)) (node (lf 11215908654132547092496) (lf 900825483422728232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121509793800333) (lf 116009886548010) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639370194860933164) (lf 9002812830075578630164) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10330573028832560988180) (lf 1144021519950659638) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11437512781245968695318) (lf 113261777895476) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9003002018649834406036) (lf 1062972119015325738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 1153018272636338212) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 123159530176596) (lf 4362543153) (lf 4362543153)) (node (lf 1810645) (lf 936836692550746120) (lf 1810645) (lf 1810645))) (node (node (lf 43431850270727) (lf 3473751) (lf 43431850270727) (lf 43431850270727)) (node (lf 3288702989) (lf 9371756724247253647390) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 1099000914021089292) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 12013707411) (lf 12013707411)) (node (lf 102816619602099) (lf 1144027563506122792) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 130856850292846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 140748495519780) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119309428007049) (lf 12886237248) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 105565330604086) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 1062965522348212272) (lf 1728711) (lf 1728711)) (node (lf 137455329968348) (lf 1153051257985663012) (lf 137455329968348) (lf 137455329968348)))))) (node (node (node (node (node (lf 90117) (lf 1720444884832075870) (lf 8560118003799113007142) (lf 90117)) (node (lf 7969822190145161576584) (lf 13691805772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362543157) (lf 8265060179407863906358) (lf 4362543157) (lf 4362543157)) (node (lf 1826967) (lf 1099000916437008432) (lf 1826967) (lf 1826967))) (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026915284114751620) (lf 837753097467265048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953460897) (lf 116010288668720) (lf 12953460897) (lf 12953460897)) (node (lf 1040479) (lf 6493992579054663139336) (lf 1040479) (lf 1040479))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7315234829) (lf 7084387480700872769566) (lf 7315234829) (lf 7315234829)) (node (lf 128107668971721) (lf 1004393985898496014) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 9002776796880513089548) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704425491) (lf 1008913529116033048) (lf 5704425491) (lf 5704425491)) (node (lf 133602810945683) (lf 1144037459110920232) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412365) (lf 950352990869733412) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 828755800662409258) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1597579) (lf 3293443) (lf 1153018273038991402) (lf 1597579)) (node (lf 172045) (lf 6641539514444890226704) (lf 172045) (lf 172045)) (node (lf 1531963) (lf 8265042167208377647162) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 950373882933149752) (lf 15101272277) (lf 15101272277))) (node (node (lf 900803497552822404) (lf 3359031) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734143692805) (lf 950357387037261832) (lf 46734143692805) (lf 46734143692805)) (node (lf 9445746397716005126304) (lf 8707655911099364409352) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 11543085096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197963) (lf 122606285127700) (lf 13893197963) (lf 13893197963)) (node (lf 7047274537) (lf 1153049057351761932) (lf 7047274537) (lf 7047274537))) (node (node (lf 954862087250813074) (lf 1144021518340046878) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639445) (lf 109962706092076) (lf 3825639445) (lf 3825639445)) (node (lf 114912724066449) (lf 950357389050527782) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 140749837697080) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 8707800048277673082928) (lf 10000343173)) (node (lf 123708011454623) (lf 94567664025616) (lf 123708011454623) (lf 123708011454623)) (node (lf 483373) (lf 109964048269376) (lf 483373) (lf 483373)) (node (lf 104576584825608356753915930) (lf 140752455336016) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999369) (lf 7822320290746845429784) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 950340894631034892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1152999579327774732) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015053) (lf 3277173) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040419471) (lf 1008906378532012072) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 1044957719029415956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 140748226986004) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671546515) (lf 1144013272338382900) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025301) (lf 8264979113515059462196) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 1004399485335765034) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815033) (lf 6789167521225479897124) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 1153052360450097232) (lf 4764852231)) (node (lf 1368227) (lf 105562780467216) (lf 1368227) (lf 1368227)) (node (lf 12550856863) (lf 113263120072776) (lf 12550856863) (lf 12550856863)) (node (lf 1810525) (lf 1152998479547695112) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3539277) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703019) (lf 1008893184392364062) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874311) (lf 950367282910494732) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 6567779557548658819084) (lf 7315693605) (lf 7315693605))) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953460909) (lf 12885426216) (lf 12953460909) (lf 12953460909)) (node (lf 8707800064226900869260) (lf 122607493185586) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 1153035863748902932) (lf 15906726061) (lf 15906726061))) (node (node (lf 84122774184073) (lf 1008913531397734458) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 139650057355316) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 140751649718314) (lf 729111) (lf 729111)) (node (lf 17249034485) (lf 8707691955289546227748) (lf 17249034485) (lf 17249034485))))) (node (node (node (node (lf 155655) (lf 17249067233) (lf 1153029267886997542) (lf 155655)) (node (lf 221203) (lf 14228676692) (lf 221203) (lf 221203)) (node (lf 4362543145) (lf 8265096208204882935862) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002143725928598) (lf 1004403883919212594) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209030) (lf 3309867) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10846928731713944436742) (lf 10200875032) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197695665) (lf 1004380791356112904) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 8560027915313891016712) (lf 2089183) (lf 2089183))) (node (node (lf 9731956871) (lf 3440993) (lf 9731956871) (lf 9731956871)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 1004399483456716814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 7231916387398939181068) (lf 7449927751) (lf 7449927751))) (node (node (lf 5704425477) (lf 13087473688) (lf 5704425477) (lf 5704425477)) (node (lf 8929061901273753084066) (lf 98967589650476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412305) (lf 950357388916310052) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1062942981286101034) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8707908131370195288106) (lf 1089541)) (node (lf 10551960965571011592206) (lf 819734300642836496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3959775259) (lf 112162668904506) (lf 3959775259) (lf 3959775259)) (node (lf 15101272217) (lf 1062965522885083192) (lf 15101272217) (lf 15101272217))) (node (node (lf 1006739467) (lf 3522871) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 936823494854443016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 8560117987306438590472) (lf 942181) (lf 942181))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468651) (lf 900818886352863272) (lf 16040468651) (lf 16040468651)) (node (lf 59928551710789) (lf 1004393986301149204) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108541542600) (lf 8560036925811680657422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 109964249595944) (lf 1237015) (lf 1237015)) (node (lf 3557072917) (lf 113261241024556) (lf 3557072917) (lf 3557072917)) (node (lf 8265082710607389065360) (lf 950367284655325222) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16443416757) (lf 1044949473497514064) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 9003074054247129382960) (lf 11074117765)) (node (lf 123708011454609) (lf 8264952072126085890064) (lf 123708011454609) (lf 123708011454609)) (node (lf 1423172670513905708) (lf 8265060184905422045248) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 2056413) (lf 140753059340392) (lf 2056413) (lf 2056413))) (node (node (lf 3020005387) (lf 3260741) (lf 3020005387) (lf 3020005387)) (node (lf 10994736873683535806474) (lf 116558433779736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6912860231) (lf 950349690724188172) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 1958031) (lf 900822184887795752) (lf 1958031) (lf 1958031)) (node (lf 112713566560397) (lf 1098994317488193556) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159239) (lf 1008906378532012067) (lf 12282159239) (lf 12282159239)) (node (lf 1098979476296319124) (lf 7527136372163099492404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338862825528) (lf 1153014974101405732) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 112159850332176) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114292383) (lf 139651399532616) (lf 17114292383) (lf 17114292383)) (node (lf 6241820749) (lf 1152999579059339272) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401546) (lf 3375445) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 24741897609229) (lf 7379472335485979164702) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 1044951121422778380) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638256168252850312) (lf 79169333821456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105564995944592) (lf 13422362664) (lf 105564995944592) (lf 105564995944592)) (node (lf 61028331806791) (lf 116012436684880) (lf 61028331806791) (lf 61028331806791)) (node (lf 1067481769849749676) (lf 792723705108496420) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 88520954912905) (lf 13087752250) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107859607) (lf 8264979114614571089974) (lf 101717107859607) (lf 101717107859607)) (node (lf 974871) (lf 950360688256548912) (lf 974871) (lf 974871)) (node (lf 17248985309) (lf 8560172045895129923620) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1138821) (lf 141304291655872) (lf 8781695105466144456742) (lf 1138821)) (node (lf 3959676955) (lf 5829855753602429288464) (lf 3959676955) (lf 3959676955)) (node (lf 101717107974297) (lf 139650191573046) (lf 101717107974297) (lf 101717107974297)) (node (lf 729173) (lf 1044951123972915250) (lf 729173) (lf 729173))) (node (node (lf 110511187370119) (lf 3244337) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144912192639614982) (lf 7379472332187444281368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 122606285029384) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 6789149491433807593480) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13892722831) (lf 3539297) (lf 13892722831) (lf 13892722831)) (node (lf 130304007577765) (lf 112160789856286) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 1004410478573158414) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 9002803818478277361676) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108257235091) (lf 864780749256523806) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 1062965521542905892) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1044931881311469616) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 7674674293757002055728) (lf 4630585349)) (node (lf 10805829787) (lf 918813493921382416) (lf 10805829787) (lf 10805829787)) (node (lf 12550824091) (lf 8265096210403906191418) (lf 12550824091) (lf 12550824091)) (node (lf 1007709) (lf 1099000916973879352) (lf 1007709) (lf 1007709))) (node (node (lf 2885902347) (lf 3244349) (lf 2885902347) (lf 2885902347)) (node (lf 26940786647049) (lf 7379535382582227583000) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 1044957718224109576) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187))) (node (node (lf 44531361882121) (lf 3162479) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450127) (lf 12080021544) (lf 1450127) (lf 1450127)) (node (lf 59929625501773) (lf 1004399483859370004) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638249672) (lf 738678309751390228) (lf 15638249672) (lf 15638249672))) (node (node (lf 3691192343) (lf 139651063988264) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1044951123167608870) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 1099008062188847212) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 8560226100085774745656) (lf 13221798021)) (node (lf 1008911880453079184) (lf 100065222246416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114341563) (lf 8265069192104676802624) (lf 17114341563) (lf 17114341563)) (node (lf 1826971) (lf 140753462091886) (lf 1826971) (lf 1826971))) (node (node (lf 5167751181) (lf 3408201) (lf 5167751181) (lf 5167751181)) (node (lf 11611234443) (lf 810734797835272222) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 950352989259120652) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 882793497290637324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697043081) (lf 3506553) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941055115281) (lf 1008908577555300392) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510062301325) (lf 122606553661476) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 8707628896098669903892) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759285257) (lf 12215148598) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 8265042163909842763828) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 1044951123436044330) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7674638258362913259556) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3260709) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 9371954874934276915216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2089119) (lf 123158993305676) (lf 2089119) (lf 2089119)) (node (lf 15101305037) (lf 765699906710355976) (lf 15101305037) (lf 15101305037))) (node (node (lf 17043571204107) (lf 3539285) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403964941) (lf 6862999530218191224862) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527523827993837576) (lf 1071972719187050508) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 1153012773467504652) (lf 16443613413) (lf 16443613413))) (node (node (lf 3422740499) (lf 878307490117713936) (lf 3422740499) (lf 3422740499)) (node (lf 92487031319406406334308386) (lf 1144026463994478632) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 129756533358700) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 1044925284241702948) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 119309428007061) (lf 1008911880586788928) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 7527136373262611120182) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777863) (lf 950373882396278832) (lf 1777863) (lf 1777863)) (node (lf 140754267570412) (lf 1153035864822644772) (lf 140754267570412) (lf 140754267570412))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 7674638261661448142890) (lf 1138823)) (node (lf 12550627475) (lf 6715299469142098378768) (lf 12550627475) (lf 12550627475)) (node (lf 864792845495992472) (lf 8265006138411358617658) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 1071979318806954034) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187435657) (lf 3227955) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 6715425574329711493144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 6789194527430081380360) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10671480967) (lf 3260771) (lf 10671480967) (lf 10671480967)) (node (lf 1062946280693907620) (lf 9371900839435329765406) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893214411) (lf 1062972117136277518) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 1153029266142167052) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136316053) (lf 10940039198) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171315) (lf 102266124582956) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573321) (lf 950352991003951142) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679253) (lf 1098976176351641650) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3293453) (lf 7674728336952530599984) (lf 2483200005)) (node (lf 106113677910169) (lf 9664004112) (lf 106113677910169) (lf 106113677910169)) (node (lf 1126002723126591642) (lf 9371954898024021098554) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 679963) (lf 1062972120760156228) (lf 679963) (lf 679963))) (node (node (lf 10403029131) (lf 3408193) (lf 10403029131) (lf 10403029131)) (node (lf 57727112224777) (lf 9371783742546483036184) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 1071979315988381704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1153049057083326472) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750796) (lf 3482023) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11476983951) (lf 900819985864507432) (lf 11476983951) (lf 11476983951)) (node (lf 100344237589254090412032012) (lf 950367283447365652) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255283307) (lf 936836693356052500) (lf 8255283307) (lf 8255283307))) (node (node (lf 10268893331) (lf 12080021539) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573477) (lf 8264961099116549947444) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728707) (lf 1071979318001647654) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 7674593222366639472676) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 1153035866970128452) (lf 2617319431)) (node (lf 319523) (lf 8264979093723850162192) (lf 319523) (lf 319523)) (node (lf 1581215) (lf 139650862661696) (lf 1581215) (lf 1581215)) (node (lf 2056395) (lf 720652915320127496) (lf 2056395) (lf 2056395))) (node (node (lf 112711552835723) (lf 3375437) (lf 112711552835723) (lf 112711552835723)) (node (lf 15772115115) (lf 900806791724859422) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 950357387305697292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 1098966279404814348) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773257) (lf 3416479) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369129474381414440) (lf 918839882200645672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 130305886822541) (lf 122606956314666) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 1153019371074240532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84628054252196339615170568) (lf 878307492936286266) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93696104703966975552176150) (lf 8265096207105371308084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 1071972721200316458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 6789203550022498926628) (lf 2089211) (lf 2089211)))) (node (node (node (lf 22541666230281) (lf 3211559) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 6862900447727854010392) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926222979120) (lf 9371954912317672259668) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810637) (lf 1044923083607834632) (lf 1810637) (lf 1810637))) (node (node (lf 43432789811215) (lf 3490135) (lf 43432789811215) (lf 43432789811215)) (node (lf 7315267629) (lf 6863008537417445982238) (lf 7315267629) (lf 7315267629)) (node (lf 128107132035269) (lf 140752454778892) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 7231889365801174908940) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013723795) (lf 89620398538776) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 1008922871206674472) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 134155385176180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 828753601639153702) (lf 17114718443) (lf 17114718443))) (node (node (lf 6789122479188201341064) (lf 12885450816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543159) (lf 9371810780636921724982) (lf 4362543159) (lf 4362543159)) (node (lf 2023635) (lf 1062972119417978928) (lf 2023635) (lf 2023635)) (node (lf 140753864851676) (lf 6494019617145101828134) (lf 140753864851676) (lf 140753864851676)))))) (node (node (node (node (node (lf 155653) (lf 1720444884563640414) (lf 8707691956389057855526) (lf 155653)) (node (lf 7969822190145161560200) (lf 13826023502) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638497305) (lf 112162400469046) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 140751649767472) (lf 2023623) (lf 2023623))) (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1026919682161262724) (lf 864774695634141208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17248559281) (lf 950336496316022792) (lf 17248559281) (lf 17248559281)) (node (lf 778271) (lf 6789140484234552836104) (lf 778271) (lf 778271))) (node (node (lf 87420906365067) (lf 3318163) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 102265185058846) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1153014972490792972) (lf 7047274567) (lf 7047274567))) (node (node (lf 3556974613) (lf 10200834072) (lf 3556974613) (lf 3556974613)) (node (lf 102816619585683) (lf 17046683688) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523155985) (lf 1004396186398179364) (lf 44535523155985) (lf 44535523155985)) (node (lf 1144045712696983758) (lf 882798996190953514) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 1335443) (lf 3318163) (lf 8707691958588081111082) (lf 1335443)) (node (lf 761869) (lf 6862900443329807499280) (lf 761869) (lf 761869)) (node (lf 3959840811) (lf 109963645616186) (lf 3959840811) (lf 3959840811)) (node (lf 14564368585) (lf 1004417078461595704) (lf 14564368585) (lf 14564368585))) (node (node (lf 900803498022609030) (lf 3408183) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339370061863) (lf 6863008534118911098904) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412128261) (lf 1004400582565707784) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397715736690848) (lf 1153018270757289992) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879669927) (lf 819754091852234792) (lf 11879669927) (lf 11879669927)) (node (lf 15772246155) (lf 950349691261059092) (lf 15772246155) (lf 15772246155)) (node (lf 7047258153) (lf 9003074034455920082956) (lf 7047258153) (lf 7047258153))) (node (node (lf 7822230218758660702340) (lf 107214597963816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7852204085) (lf 9371846803936382615596) (lf 7852204085) (lf 7852204085)) (node (lf 123709085556881) (lf 1004400584578973734) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 1044942876427747396) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 1153035865627951152) (lf 11074084997)) (node (lf 106113677861009) (lf 9371720687753653223440) (lf 106113677861009) (lf 106113677861009)) (node (lf 532533) (lf 9371846814931498893376) (lf 532533) (lf 532533)) (node (lf 1827037) (lf 1062977070374420584) (lf 1827037) (lf 1827037))) (node (node (lf 13624500363) (lf 3178821) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1004384090159480844) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 720657313635139596) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059469) (lf 3309941) (lf 114908697059469) (lf 114908697059469)) (node (lf 1368207) (lf 12214255656) (lf 1368207) (lf 1368207)) (node (lf 130306155323595) (lf 1062965520469164052) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 6493992585651732906004) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 1144021519816441908) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 102266661453876) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 950357389318963242) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852597305) (lf 7674611236765148987428) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 1153055658985029712) (lf 2617434119)) (node (lf 1400995) (lf 9371810759746200797200) (lf 1400995) (lf 1400995)) (node (lf 17114292407) (lf 8265096218100487585864) (lf 17114292407) (lf 17114292407)) (node (lf 6510321749) (lf 720654014831771656) (lf 6510321749) (lf 6510321749))) (node (node (lf 774698310208405636) (lf 3359055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 10603528222) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 1004410478438940684) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 6789140486433576091660) (lf 7852564549) (lf 7852564549))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686289) (lf 1144019866924613672) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132620) (lf 122607895838776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1153049057888632852) (lf 15906676941) (lf 15906676941))) (node (node (lf 88520954929289) (lf 12482723875) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669491) (lf 7084387493895012302902) (lf 135802102669491) (lf 135802102669491)) (node (lf 778263) (lf 140752455024682) (lf 778263) (lf 778263)) (node (lf 17249034477) (lf 9002839860469435924516) (lf 17249034477) (lf 17249034477))))) (node (node (node (node (lf 155659) (lf 17249067201) (lf 8560226090190170095654) (lf 155659)) (node (lf 221195) (lf 15033983072) (lf 221195) (lf 221195)) (node (lf 4362543129) (lf 116560447045686) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 950367285460631602) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869320014209028) (lf 3326251) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10847144912192706764834) (lf 1143997876691861528) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 141300197695649) (lf 950340894362599432) (lf 141300197695649) (lf 141300197695649)) (node (lf 1826975) (lf 8707601867903835865096) (lf 1826975) (lf 1826975))) (node (node (lf 113809185431687) (lf 3473761) (lf 113809185431687) (lf 113809185431687)) (node (lf 130303739125925) (lf 9371846796239801221150) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 950357387439915022) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 7674638245168773726220) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687637) (lf 86864103235614) (lf 5704687637) (lf 5704687637)) (node (lf 8929043885775664726162) (lf 6863008545114027376684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 1004403882979688484) (lf 53331750395977) (lf 53331750395977)) (node (lf 8255332403) (lf 1098971778305130538) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1153049059365027882) (lf 872488965)) (node (lf 1288081172555055126) (lf 837748699420753936) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8254873643) (lf 9371864826031473524794) (lf 8254873643) (lf 8254873643)) (node (lf 14564270233) (lf 1071972722139840568) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885787659) (lf 3391803) (lf 2885787659) (lf 2885787659)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 950373879711924232) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 1153022668803866632) (lf 827459) (lf 827459))) (node (node (lf 44531361898505) (lf 3260781) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450151) (lf 918833285130780712) (lf 1450151) (lf 1450151)) (node (lf 42336231399437) (lf 950352989795991572) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638249700) (lf 1153012773601722382) (lf 15638249700) (lf 15638249700))) (node (node (lf 1677910035) (lf 123158389325864) (lf 1677910035) (lf 1677910035)) (node (lf 7852171301) (lf 8265096202707324796972) (lf 7852171301) (lf 7852171301)) (node (lf 941365585509941392) (lf 1004410480183771174) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1103514964915290292) (lf 1062963872007028816) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 1153051258790969392) (lf 13221601413)) (node (lf 864779649745617040) (lf 98965710602256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953542839) (lf 112163071557696) (lf 12953542839) (lf 12953542839)) (node (lf 1810587) (lf 140753059438696) (lf 1810587) (lf 1810587))) (node (node (lf 1140957189) (lf 3293509) (lf 1140957189) (lf 1140957189)) (node (lf 90068884532266470469812234) (lf 123155503644696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302181895) (lf 1004392886252634124) (lf 5302181895) (lf 5302181895)) (node (lf 1925315) (lf 738678309214519308) (lf 1925315) (lf 1925315))) (node (node (lf 97317584773263) (lf 3424633) (lf 97317584773263) (lf 97317584773263)) (node (lf 1071953479747289230) (lf 918836583665713192) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130305886871693) (lf 140751649538068) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1153011674492731412) (lf 16040943819) (lf 16040943819))) (node (node (lf 6715326495144419672198) (lf 1008906378532118582) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 7822284277342989189172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 1004410480452206634) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693418338862694456) (lf 6567833613938326896676) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 113259361976336) (lf 55528894308389) (lf 55528894308389)) (node (lf 1499295) (lf 113263388508236) (lf 1499295) (lf 1499295)) (node (lf 761941) (lf 7674512142180183867400) (lf 761941) (lf 761941))) (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403964965) (lf 94568603549726) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1044957718492545036) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1153011673955860492) (lf 16443580645) (lf 16443580645))) (node (node (lf 7674638256168252833928) (lf 878301992559493136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 954875276826345512) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 122609506451536) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 801730904363253796) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 900827140743299136) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388647) (lf 102266795671606) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038938879508502) (lf 1004403883784994864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248919773) (lf 8707745998485074772004) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1153049059096592422) (lf 1204357)) (node (lf 10671579283) (lf 684626310882066448) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719513) (lf 7527136375461634375738) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385241) (lf 1044957721042681906) (lf 5973385241) (lf 5973385241))) (node (node (lf 84122371432581) (lf 3309873) (lf 84122371432581) (lf 84122371432581)) (node (lf 12282290311) (lf 7822194189957278826520) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 1004392885984198664) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 7674593206973476683784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480971) (lf 3162467) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577741) (lf 9371864810638310735902) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1004417075643023374) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1153018271025725452) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 878307491057238046) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639475) (lf 7379535393577343860780) (lf 3825639475) (lf 3825639475)) (node (lf 114912858317001) (lf 1062972118612672548) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 1062946279820984368) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 8560118009296671146032) (lf 1409392645)) (node (lf 10805829775) (lf 927820693310341136) (lf 10805829775) (lf 10805829775)) (node (lf 12550758555) (lf 116560715481146) (lf 12550758555) (lf 12550758555)) (node (lf 761883) (lf 140751649833016) (lf 761883) (lf 761883))) (node (node (lf 5033517067) (lf 3277117) (lf 5033517067) (lf 5033517067)) (node (lf 57727649128485) (lf 7822257240352062128152) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 1062965519663857672) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 8781587002582412951560) (lf 942147) (lf 942147))) (node (node (lf 44533509398541) (lf 3244399) (lf 44533509398541) (lf 44533509398541)) (node (lf 1958065) (lf 1144013269854748712) (lf 1958065) (lf 1958065)) (node (lf 59928820162573) (lf 950357387842568212) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638233288) (lf 765699907515662356) (lf 15638233288) (lf 15638233288))) (node (node (lf 2080563219) (lf 878301994975412276) (lf 2080563219) (lf 2080563219)) (node (lf 101716973740181) (lf 139649520484396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1044957720237375526) (lf 1728595) (lf 1728595)) (node (lf 17114783987) (lf 140753327358060) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7231862348606289805445) (lf 3522841) (lf 1153035866164822072) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 9371765723749927010320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581239) (lf 113262583201856) (lf 1581239) (lf 1581239)) (node (lf 1728715) (lf 140753864646772) (lf 1728715) (lf 1728715))) (node (node (lf 81000834017446539126980612) (lf 3424585) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 819741997224230942) (lf 15772000427) (lf 15772000427)) (node (lf 15503843527) (lf 1004396184787566604) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 936836692819181580) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773261) (lf 3539321) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416605713) (lf 12482723880) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323533) (lf 116009618112550) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1153014973027663892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330428896601853558792) (lf 12214362166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508531) (lf 109963242962996) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406084) (lf 1044957720505810986) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833459) (lf 8560081973902582349860) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 13356032135) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 139647641436176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019870952112286) (lf 8265096221399022469198) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1843421) (lf 792721504474628104) (lf 1843421) (lf 1843421))) (node (node (lf 43431850270731) (lf 3359063) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288703013) (lf 8264952079822667284510) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485877768) (lf 1071979316256817164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 6494019602851450667020) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 10134659219) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 1008919572671741992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 129757338665068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648378493627318350) (lf 1062939682751217700) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 101715631349897) (lf 1008913531800387648) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825655861) (lf 7600923349557583544374) (lf 3825655861) (lf 3825655861)) (node (lf 2023641) (lf 1004417077924724784) (lf 2023641) (lf 2023641)) (node (lf 140754267570396) (lf 8707908128071660404772) (lf 140754267570396) (lf 140754267570396))))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 8560081977201117233194) (lf 1204359)) (node (lf 12550627467) (lf 7822104113566684741648) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857240) (lf 105565599039546) (lf 101717040857240) (lf 101717040857240)) (node (lf 729161) (lf 140752455090226) (lf 729161) (lf 729161))) (node (node (lf 684626317392527492) (lf 3277107) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663461) (lf 6862999526919656341528) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 1004396184519131144) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 7231916385199915925512) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13892706439) (lf 3309923) (lf 13892706439) (lf 13892706439)) (node (lf 8707655931444491223180) (lf 123155906297886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 1071979316391034894) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8707800028486463782924) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 10603749406) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858284177) (lf 1004396186532397094) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852564565) (lf 140749435043890) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 123705863954585) (lf 1143993478645350416) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362559541) (lf 139650460008506) (lf 4362559541) (lf 4362559541)) (node (lf 1007691) (lf 1099000917779185732) (lf 1007691) (lf 1007691))) (node (node (lf 11476770955) (lf 3440961) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061833) (lf 7527136356769936703512) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 1099000913752653832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 720654015100207116) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605734408) (lf 3178869) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040419495) (lf 918834384642424872) (lf 16040419495) (lf 16040419495)) (node (lf 100344827885064449117683724) (lf 1004410478975811604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 1044923084413141012) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 12080930868) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990867) (lf 1099000915765919782) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 8560036937906308562980) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 1153051260133146692) (lf 4764803079)) (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 2089153) (lf 7822338331533634011208) (lf 2089153) (lf 2089153)) (node (lf 1663131) (lf 6051162634893771505672) (lf 1663131) (lf 1663131))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 918821190502776862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 1004400582834143244) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 140748226920460) (lf 7047258149) (lf 7047258149))) (node (node (lf 114909770817673) (lf 3359103) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369121227708629008) (lf 927847081589604392) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130306960629901) (lf 116010289201200) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429720636300764741676) (lf 9002839851673342902292) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560988168) (lf 1008908577555300387) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11437512781245968597014) (lf 116560312827956) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002017000365523092) (lf 1071979318270083114) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 9002812838871671652388) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133852274697) (lf 3227943) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953526449) (lf 139652204838996) (lf 12953526449) (lf 12953526449)) (node (lf 1826911) (lf 140748226887688) (lf 1826911) (lf 1826911))) (node (node (lf 43432789794827) (lf 3539287) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926672416781) (lf 8264961087021922041886) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 950340894765252622) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 7674611223571009454092) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013756563) (lf 878301993096364056) (lf 12013756563) (lf 12013756563)) (node (lf 133602945179827) (lf 14227767336) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 17181179987) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044926383753330726) (lf 16040943823) (lf 16040943823))) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772715033) (lf 8265042165009354391606) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 1071972721602969648) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 548869) (lf 17249067247) (lf 1153022670817132582) (lf 548869)) (node (lf 1269787) (lf 1008922875703066708) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 9371864823832450269238) (lf 3825639465) (lf 3825639465)) (node (lf 1630359) (lf 140752455073840) (lf 1630359) (lf 1630359))) (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 954846689523728408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559265) (lf 1004379691844468744) (lf 17248559265) (lf 17248559265)) (node (lf 1843423) (lf 7231862342004387381256) (lf 1843423) (lf 1843423))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 97318390292621) (lf 9371783745845017919518) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 1004396184921784334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 6567833600744187363340) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704458261) (lf 10939990040) (lf 5704458261) (lf 5704458261)) (node (lf 133603213598867) (lf 6715425585324827770924) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750412361) (lf 950356289404665892) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 936842191719497770) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1597587) (lf 3326211) (lf 1153029268155433002) (lf 1597587)) (node (lf 1279072873453092876) (lf 86871082516496) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 3959840795) (lf 9371846811632964010042) (lf 3959840795) (lf 3959840795)) (node (lf 14564368537) (lf 1044951124375568440) (lf 14564368537) (lf 14564368537))) (node (node (lf 900803498022609028) (lf 3424567) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 950360685572194312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 7674647250169005228040) (lf 843877) (lf 843877))) (node (node (lf 26939175854093) (lf 3178861) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450155) (lf 837768490630152232) (lf 1450155) (lf 1450155)) (node (lf 8634004080183119200394) (lf 1004392886789505044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047028777) (lf 1153051256375050252) (lf 7047028777) (lf 7047028777))) (node (node (lf 954862087049461892) (lf 102258474024995) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085524113) (lf 950360687585460262) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 1062957274937262148) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 8707908134668730171440) (lf 13221568645)) (node (lf 123705863905425) (lf 6862999522521609830416) (lf 123705863905425) (lf 123705863905425)) (node (lf 532525) (lf 7600977398250670227520) (lf 532525) (lf 532525)) (node (lf 1810643) (lf 1071984269629177960) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994520700901422022666) (lf 112160387203096) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302198343) (lf 116009215295500) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 6272559594774731063308) (lf 1892547) (lf 1892547))) (node (node (lf 88520417992841) (lf 3252619) (lf 88520417992841) (lf 88520417992841)) (node (lf 1958055) (lf 1144014369366392872) (lf 1958055) (lf 1958055)) (node (lf 114912724082829) (lf 1062972117538930708) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 6567779561946705330196) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 878307492667850806) (lf 10671546503) (lf 10671546503)) (node (lf 828761849185206420) (lf 9371783757939645825076) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327672045589) (lf 950360687853895722) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852466233) (lf 8560054952304818077732) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 1532063) (lf 116561655005256) (lf 1532063) (lf 1532063)) (node (lf 6510321741) (lf 6493893499862860808200) (lf 6510321741) (lf 6510321741))) (node (node (lf 918813498284261508) (lf 3440975) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416811) (lf 1144001175226744862) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874309) (lf 950373879980359692) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 7674584201973245181964) (lf 7852564517) (lf 7852564517))) (node (node (lf 7674638247921714299016) (lf 3539327) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953460881) (lf 954873077803057192) (lf 12953460881) (lf 12953460881)) (node (lf 8707854107422429315212) (lf 116011631378500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 747687708834709540) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715631349911) (lf 12483584058) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416639143) (lf 7527109351664846848054) (lf 12416639143) (lf 12416639143)) (node (lf 974919) (lf 950357389721616432) (lf 974919) (lf 974919)) (node (lf 16846332141) (lf 1153022670682914852) (lf 16846332141) (lf 16846332141))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 1153035864956862502) (lf 77978150488493595035746308)) (node (lf 483355) (lf 1144037463741677664) (lf 483355) (lf 483355)) (node (lf 3825541145) (lf 123157516910646) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 1004410480989077554) (lf 6510288981) (lf 6510288981))) (node (node (lf 84122371432583) (lf 3178801) (lf 84122371432583) (lf 84122371432583)) (node (lf 10847144904496058220550) (lf 6715389545532692463640) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197630113) (lf 1004384089891045384) (lf 141300197630113) (lf 141300197630113)) (node (lf 1843297) (lf 1153011673687425032) (lf 1843297) (lf 1843297))) (node (node (lf 10671497359) (lf 3490145) (lf 10671497359) (lf 10671497359)) (node (lf 130303739125901) (lf 7600977379558972555294) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 950360685974847502) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 8560081960708442816524) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980840614172431630340) (lf 107212987236382) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061900174174208146) (lf 7527091331768779194412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 1004417077119418404) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 140748898172970) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 9003074050948594499626) (lf 1409359877)) (node (lf 1288081172555055118) (lf 864770297587630096) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 11585104749883086422042) (lf 113262180548666) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761939) (lf 1071979319209607224) (lf 761939) (lf 761939))) (node (node (lf 1812062219) (lf 3178813) (lf 1812062219) (lf 1812062219)) (node (lf 57727112241161) (lf 9371765728147973521432) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 936823495659749384) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 7674728314962298044424) (lf 876647) (lf 876647))) (node (node (lf 44533509398543) (lf 3309933) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879637135) (lf 954862082686615592) (lf 11879637135) (lf 11879637135)) (node (lf 59928820162629) (lf 1004396185324437524) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 7674638246268285353998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 2080579607) (lf 1335336) (lf 2080579607) (lf 2080579607)) (node (lf 7852171285) (lf 116559775957036) (lf 7852171285) (lf 7852171285)) (node (lf 1008921229322190992) (lf 950373881725190182) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040503) (lf 1099005863165591656) (lf 1040503) (lf 1040503)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 9002839868166017318962) (lf 11074183301)) (node (lf 1008894837821472912) (lf 6863008529720864587792) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1581243) (lf 9371864829330008408128) (lf 1581243) (lf 1581243)) (node (lf 1827019) (lf 1071986468652433516) (lf 1827019) (lf 1827019))) (node (node (lf 3020038157) (lf 3342661) (lf 3020038157) (lf 3020038157)) (node (lf 10994736881380117200906) (lf 9371954879332323426328) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893181639) (lf 950350790235832332) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 765699906978791436) (lf 1990851) (lf 1990851))) (node (node (lf 88520417976457) (lf 3449251) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 927843783054671912) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 140752454844436) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 1153012774004375572) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 1008913531129298998) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 105565196386356) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400632852) (lf 950373881993625642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338057388088) (lf 6789194542823244169252) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 55528088969221) (lf 116557896908816) (lf 55528088969221) (lf 55528088969221)) (node (lf 2089143) (lf 8265096220299510841420) (lf 2089143) (lf 2089143)) (node (lf 761933) (lf 1153002877594271752) (lf 761933) (lf 761933))) (node (node (lf 918828891648401540) (lf 3424597) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3020251149) (lf 9371720695450234617886) (lf 3020251149) (lf 3020251149)) (node (lf 99135754527527676485877828) (lf 1062965519932293132) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 6494001588452941152268) (lf 15638241477) (lf 15638241477))) (node (node (lf 1204243) (lf 837748699420712976) (lf 1204243) (lf 1204243)) (node (lf 32439284441139) (lf 1008918473160097832) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 127557510103144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 828752502127525924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119307817394325) (lf 918841539252813888) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 9371783759039157452854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777875) (lf 950367285326413872) (lf 1777875) (lf 1777875)) (node (lf 16443613405) (lf 8560226089090658467876) (lf 16443613405) (lf 16443613405))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 6789194546121779052586) (lf 1335429)) (node (lf 10671579275) (lf 6346364587667236257808) (lf 10671579275) (lf 10671579275)) (node (lf 106115288703129) (lf 7600923351756606799930) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288969) (lf 1062965522482430002) (lf 6510288969) (lf 6510288969))) (node (node (lf 110510650499205) (lf 3162419) (lf 110510650499205) (lf 110510650499205)) (node (lf 15503646887) (lf 8264916047727113371672) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 950350789967396872) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 8560036922513145774088) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113810124955787) (lf 3195235) (lf 113810124955787) (lf 113810124955787)) (node (lf 130303739076749) (lf 113260301500446) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 1044951121556996110) (lf 7181279307) (lf 7181279307)) (node (lf 16040911047) (lf 8707691942095406694412) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 1008913529518686238) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187621) (lf 7822257251347178405932) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573325) (lf 1099000915631702052) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056519836713138) (lf 140749300826160) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 8707691961886615994416) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 954842291477217296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845856939) (lf 9371900854828492554298) (lf 16845856939) (lf 16845856939)) (node (lf 680011) (lf 140752455139384) (lf 680011) (lf 680011))) (node (node (lf 80396297311661228071944203) (lf 3350935) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833158153) (lf 8264979098121896673304) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 1062972116733624328) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9002947931467330224136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398537) (lf 3285391) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040468623) (lf 837769590141796392) (lf 16040468623) (lf 16040468623)) (node (lf 59928551661581) (lf 950360686377500692) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 801728704534691860) (lf 1925227) (lf 1925227))) (node (node (lf 2080563207) (lf 837768497676632116) (lf 2080563207) (lf 2080563207)) (node (lf 134702591025331) (lf 6863008549512073887796) (lf 134702591025331) (lf 134702591025331)) (node (lf 696403) (lf 1062972118746890278) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 6494001601647080685604) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3375389) (lf 8707908139066776682552) (lf 1105927)) (node (lf 1008911880453030032) (lf 7084387473004291375120) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953510047) (lf 116561118134336) (lf 12953510047) (lf 12953510047)) (node (lf 2056403) (lf 140753864745076) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743115) (lf 3457353) (lf 95117487743115) (lf 95117487743115)) (node (lf 102815948431499) (lf 837756396002148382) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 950356287794053132) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 1044923083876270092) (lf 7315726437) (lf 7315726437))) (node (node (lf 114909770817677) (lf 3187075) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416572945) (lf 1144016568389681192) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629957) (lf 122606687879206) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 8707655917696434176020) (lf 1941613) (lf 1941613))) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512781245968695334) (lf 112162266251316) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8117540287063797563540) (lf 1062965521945559082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833451) (lf 8707655926492527198244) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 711652306692849688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 123159127523406) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 828750301493657608) (lf 14832804045) (lf 14832804045))) (node (node (lf 17043571204103) (lf 3424599) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 1098994316951322636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 6567806579146423091212) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403094675) (lf 13087408144) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 13825065000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 130856044986478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300103758) (lf 1098968479770247204) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 119309428072601) (lf 12885426211) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953558569) (lf 7822284278442500816950) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 1044957720908464176) (lf 1777815) (lf 1777815)) (node (lf 140754267504860) (lf 1153049058962374692) (lf 140754267504860) (lf 140754267504860))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 8707655929791062081578) (lf 1597575)) (node (lf 837756402512576650) (lf 83572547584016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565532897432) (lf 9371810782835944980538) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973286937) (lf 950367285863284792) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379382255801213173892) (lf 3309875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 7084360455804573614104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 950356287525617672) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 7674638242969750470664) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13892837519) (lf 3342691) (lf 13892837519) (lf 13892837519)) (node (lf 1062946280693907596) (lf 9371954882630858309662) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 140752454795278) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 9002947933666353479692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810731505810817156) (lf 13087522846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 7527172396562072010796) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 950356289538883622) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852433461) (lf 1044936279357980728) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 8707746005082144538672) (lf 4630814725)) (node (lf 106113677910161) (lf 6715389541134645952528) (lf 106113677910161) (lf 106113677910161)) (node (lf 532539) (lf 7527172407557188288576) (lf 532539) (lf 532539)) (node (lf 614427) (lf 140752455237700) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3506497) (lf 13624254603) (lf 13624254603)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 140752454746120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 6493893502061884063756) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3195253) (lf 79724190736521) (lf 79724190736521)) (node (lf 1400975) (lf 927841584031383592) (lf 1400975) (lf 1400975)) (node (lf 100344827939109294114947084) (lf 950373880517230612) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255299691) (lf 1062937482922655764) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893319) (lf 12080144436) (lf 10268893319) (lf 10268893319)) (node (lf 101716973625493) (lf 9371765743541136310324) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728659) (lf 140752454991910) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365750) (lf 6494019616045590200356) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 1153049061915164752) (lf 1543626759)) (node (lf 417827) (lf 9371783738148436525072) (lf 417827) (lf 417827)) (node (lf 17114341535) (lf 112163608428616) (lf 17114341535) (lf 17114341535)) (node (lf 2056347) (lf 6493884492663606050824) (lf 2056347) (lf 2056347))) (node (node (lf 112709673787525) (lf 3440973) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 927828389891735582) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 950360685840629772) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 6272631652368769122316) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559497) (lf 3383707) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369129474381414416) (lf 954868679756480552) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8707854109071898132676) (lf 122607358967856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639370194458083372) (lf 1153022669609173012) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10330573028832560971784) (lf 1008908582051905594) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639155) (lf 123157382692916) (lf 12416639155) (lf 12416639155)) (node (lf 729159) (lf 1098994318964588586) (lf 729159) (lf 729159)) (node (lf 2056427) (lf 1153019372147982372) (lf 2056427) (lf 2056427)))) (node (node (node (lf 40134926016521) (lf 3309863) (lf 40134926016521) (lf 40134926016521)) (node (lf 810742502000967812) (lf 810731499300388888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953526433) (lf 139653010145376) (lf 12953526433) (lf 12953526433)) (node (lf 794719) (lf 6125057697579801018376) (lf 794719) (lf 794719))) (node (node (lf 43432789794823) (lf 3359067) (lf 43432789794823) (lf 43432789794823)) (node (lf 3020201997) (lf 100066161770526) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906181) (lf 116009215311886) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 8560054939110678544396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816485367955) (lf 1144030862041055272) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 17181696160) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 792727003643379754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7969822190145161576596) (lf 1144021520621748288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655849) (lf 109963377180726) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 1071979318672736304) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529118) (lf 8560081975002093977638) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p30954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453649b8942a29744e487a8a48a29310948919141a1ce112a89cd0dd1d3e11e40258a49062e43b41858e9922720afc1528eb11d2a44ee38a872ca2731d6c75b8eb30dbe1cf486e91251d3d44d629480e6a24b1d641ad90f9a1f224a2876d11921ba3a7c378827d1d620afc5994a49a1ba3a7c13082830de23ac415f8b228eb71d6c876830b1cc20c34759911921ba3a7c892913f1d5e158c29b833f1cd2059c0938a48a24b398486e8e9f07820eec7548ea708f20cfc19c8e6902ce3a5409382a507a628ac22a8a2ea1f3256444850ed8df60984876475b8df609843ad90ed85020a0c1e290ec8eb73a6412e86fb2232437474f826121f23acc39e831f224a012c89182851106221c1e283c10776205c40f8e6d1d523a9c4478927113605c423c835f22120ddc1ad812307a20f4c35582bf1d2a1d6c75885290e2a039c00d829aa24b3a6437d90dd04c2109418f8ea700960eec14250f9862e398487c83c521e143e618b8e610df6098487c8284a23309841c991252232108c89d82df22720a1400a91411d6e44d487b830d1d4e109474c51418726098489c8285009e452289cd13b05be449488c82610dee1bec89c8eb71d3210941d2914b1d4d44ee1c990dd1d3e0984140827f0dee012c75991412275452e754842307260f7c1c583890f2205e475b9149875e39b28a3ceb5228b0d2c7344829905224c28a1c95710f1449612e8e990726098489291390dee0c34140512584c20b7c892827ea27344d489d91391d6d44661c990dd1d3e098488c82df050209fc37b804b1d66450617e8e60a2330e4c13091410dee0a140278e6d075e44628a0d1351d6e44ec89c8e991d661b7c8408927102e220c891513f84c2014c37e8284a27b14dc3ae513b9d660e4c13090e504fe3abc0258e610ac614dc5d35139872609841cd83af1d4e39b40278179050a1af4168838ea26b3acc1c982610df60a0414280150056012c029804f1cc23abc73691350e7a3a641cc8ea705a243da89bc70f0e5944d675986e10a6e124c37d875b1256207c46484ab0b820e648678ea6a267207c43e51318d6e20a448f512f8dee0bec759512d80960be4730512b8e7a0b223a3c7470e921982891c2df21ba448c74f512986b6449e43c8957111d44960258e6121ba0be474f5123a2420b24730873d062e3aca890c0ad05ca0b1a88fc87b22372564442510982e20dc244ec821113943ae130911aa1cf443c45750dda21239b487590e71d6e1bec86e911d84c20a0a88dc04b0505446675b87e91d71445e24c80530dfa12fa88ac8071025442e24c80530dfa1302873d0dd21ce3aa488a910a9093096c1464825904a212288ad0dd221239b4378826121d60a0a889c76b22231b0c396510f92ae220a886c74b0ed5226643d89591131442602790dd21ce3aa41309109078a3adc14186f122171f147585109809e437487fc26104fd15a60aa8e788ac715a43248562a1bb09841888e6121f2437475786fd21fe0a12883c62d0a1d441611a824ca1ff0c4c75983111cc20c1474c80ad05be43fc8785103920a20ea880c6790bb143fe1c9873d04ba0efc1dc83c51d523a9c75b84250f160b344418887102e207c457889b08960fec1b950dd862239841828e99015a0c4c759873d04ba0b7c370853721ba43f47538425059a220c40b89270eb943f61dc90f0a1f7251c46450dd8622398401c83131d6614dc3708493060a3a6487c80ad0e7a097416f8261050a1af437d8eb70eba249c4958817103e220c46482cd0956108c21285c91d4e437473650f9809e43c287bc791071d439e87790e6a1eb013c879ce6121e3088c73650ef809e43b673690eb809643a61118e60a1cf4394757826104fe0a0c1c983bf07660f0436a8e6d1d4e3adc0b885c904be1e2c3d0893d102e225c1bb8425064e3a62872c26100a61bf414150e3928e21c2870c6e3007609e286fc753018a0b7286ec179071d436e40f89190d6d436633886230d3d435e12e8061051d435642090d392be2182868c5ed10ca253c47b50cf8f220eec3d650cd9d120eac73650c7a19a431c535858114d943365348c5f0b0a318a865c40b07f6103454050c987fe103c55350c78b1e162463650c580b61c1c14750c38f5e1f3c860c47b129a253c45e47358e6a2c2a85fc951217b24ec46b50bb8d0e18a42d3869e8e6b1c9c57247338e6a1ae439950b98d0e16e4311860aa16f0aa414e8e8aa16b1a1c2cb851b0aed42ce344909489ff02f418380e489f313fc27c860a8a2337c46f7860a8a1714442f9850aa16312642e986f9098542be3168200a15b18b410150ab921242a64ad88eca14f19b42e68227214b23bc851c94f10b5428633482270d26427e42c895b1211427628a853aa137148c2be45e58bd6179440050998d12133c28d85950aed425e343859b212b133c2bd5093899e4246343859b0aed423e34385a10ce61a72846c7e10ff1422e7488e9b055a3a82844c1dd210f21844af884aa10b1a1410987d9045e420e400820590d224444b241fb840a17dc0fd50818e7a1d6283fc7030e821dd283ec7610eca1b4a83dc43f088e2e6283cc685041241ba83bc7630ece1b4a83ac36f07b141ce31084010f9941c633f860f0cca1a52837c1b9045941b633385910a751a4630d8690817f02ec05f8660a0d705e41c6506984b209d2833c04901cd) (ReplayFast.packedGroup 6 0x241426e84f9119a3abc0bdc4930b9212a203ace9f04fe3a24032829d1d2a0f8413382b51d621c5414d80711cd201cc03a801f003a09646568cb1084605ec1c68393076a0edc7368eb700761b9c40b82f51d3209e416d886d0da6255c375888310423aca40bc25905c202c41638887128e21c413c417b8d7a1e4c1c0860b083a18b439840659d3e01940bd833900c91cde375913a87cb02c48a7417b9d3205ec436895711060f94058882c87cb09fc74482f504b20b2c3a083471d69019674f806512ae21b40bdc27f1d12096417a83e31d6e0edc0bd8eb30dc609cc13a90cd005600fc0bc91491d5d05ee133879102f60edc13f8e8904b232b465886f3085a09c413a90cd0dd21b748358eaf1d620f9424c80510ba613e4260442d8de609fc744802b007e00ec01b8eaf1cda398424c85d3102d0f8e12c86e7075a09ca032ce951d3e0fc41b6826704fe3a2412c887911060f8c39b8393076a0edc7368eb700760bd41388871128e24ac8aa915b1d324544216842b00ca448a2e3ceb5051b1c343a0912c80cb09fc7448259007609c4439893712861b9c6578cab22ba0b2c35786b30e860a3414787a100ca1ec42e383d90c8622944ad8900a2bb09fc74486e704b20024056828f1cc21ac438387a11d6217243758eaf009a20aa891c27f1d121b9c74f82f504b23acc39e912322ad456e13f8e8904b23a7c17a803b04e221c44a3892b0dce456c3a7874b22ad456e874827f1d12096474f82f5007609c4438894712561b9c05e82dd061e0d048abceb31d6a1ce43ac515584fe3a2412c8e9f05ea3a54211915487c7220c43c827f1d1209641e883e305161abc386800900c23ad4734915b0596455a8adc27f1d120b848abc3431d311cde74a8e9f04ce09fc744873707120bd413f8e89084609648aad15522a3220c43c82c9058e1abc004828e9043108c13f8e8904b244ac8aa473791063a5474f826704fe3a2412c8021002a009c0bc8e6d00761cdc8ab838b0d7a1b2c3c387911d6e1b9c1d8827710e221cc4a389371256250c8ac915b05ba09fc74483b10dce454475988210eb9456e13f8e8904b2220c74c912d05961c340589146a2b309fc74482df05c20b7474c515784fe3a2417a842304fe3a2412c82c922a91cde13f8e89110621e474a8e9f04b21abc147800900c239a439b8423229e45562188e98a29f096417082c68e6f05e4736802104ce453c759873722aa3a643a0834b1d69455616e9151861e43a28a7c73d0e723a641a18eb487c709fc744825907a20f8474a829d051905ee1db83e302f60e328a5c6eb0e5945262e981a6a28b01d414d513980a242c2897c39304c609fc74490cd072e0eb47538eb707c21e44835421d843a086c014512d84ba21e4441828f00120b2a891c2cb0162451288cc67b0fe944064af8948a1df221c89990d6a1bb1d0475a4815902a003a840c12706b12cbe211844a9493096c1e98372927b018449e828e928b21e44ab888f06b1206640c800e92831e4475b493f84b60a3c030833f1cd124f63868944912f251c4954855927e2564491482b8b821724757881f8932205e2ad84c28f8f124c37285c90955155e31285d88a93155c2a4866084ff437474f826104fe0b7c3e3912d05051f1e13f90dd225e3a7a13fd0ef04fd1d7e4ab88968eb7077435ac82b10a909fe3ad8eb722023acc36f8a491cda1f1c754911904c232b413f86b30d6a1e2c75383b3227e0a1475786f10b9200f475887591256207c46484a90e4e2cbc33c85dc84ff1d6c75b91011d661b7c5248e6d0f8e3aa488c82610ebe3a9c1d9913f04fe3abc2e4803d229e1e8429b89411cc2207c185892b21023a623afd1010eb63adc75986df149239b488c825f02e21d7c40b889706ee109474c893d0de21bf47588eaf092643d44a2c3411d6924f688c8a491cda05c412f875f102e225c1bb84251d320984141830b21d1209641289448ebf1d6c75b91011d661b7c5248e6d2232249c49e87a10b82172475784990dfa130c294875ea203292473687c71d521d6c75b911904c21bdc1418285061a0ecc74c8ea704ba10943c5817106ee448c87ec89b128e221a410c7a10a52208287ac7390e0643b63ac86b7124e255c48a4a498f8e3aa413083bf227e0a143788eb10a161f1c75483bf22321fee5ea872716651fce3f9864b0ff520b61a28e68904317042e484c31d5d1f1e3e386f7227239841308821105a43f4142492d8932130a416d13921e920863e386f707e21d6c1308ea710422924140804f0795208612f87c721ba3a7c23c9119061a452474c481b80ea182a3e3d151227e014c24c90dd1d3e11e43ad8eb71d66452c87686df2272398488c87c70a52130c88b85c10c4a20841dc8ea70f161e8449f881b112203441af4821995a44023e3d151227e44e473087c721fa3a9a3e3d151227e014c24f849921ba3a7c23c875b1d6e3acc8a590ed0dbe44e473083f1223232bc655836d0f160f2c0c0875f125624b440f8821128222d43d0844b0b821f1c2148427044a130c2e688eb105a23fc321851322a719ec2b2475f8eb63adc75986df0ebd454675784932272398401c8eb30a6e1d6c75b86df21ba3a7c23c914b21da454425384dd0ac61f1473c8eb11d721cc4243871516b60a9474a51518eb63adc75986df1192207c495875ea29f124c25587a11196)) (q (ReplayFast.packedGroup 6 0x226c40e80ef00ca3a9c13f8e8904b21aac136816f1cda05c4137c42506ed05be13f8e890dce3adc3718eb30dd23abc077826f0d5a1aa412c80510ba642c4294855b1cc202b4165888b120a20ec06a828d1d3e0cb41998e951cd20a7c0308ea9001e0f0c0b781a6851b03bc13f8e89053a049c4168e9481df0194753827f1d1209641468e95065a0ce41a383451d3e3a6475a8e6905c21a9c443894710e203ba146c28d1d320194753827f1d120e5c174828d1d3209fc74484ff0a4a21b473489570696171a003c0070d6d0a3613f8e89064e0d0474f8eb50e1a24fc43c895710da0bd40328ea704fe3a24077c39709fd019613f8e8904b2019475480ef1d3e0ac44a088b510da255c43c88831d2a0a3474c833f127a39a2146c8831d2a22141d48941116a21b44ab80651d5209fc74480ef1d3e0ac41468525228d220e4a088b510da255c441827f1d12096419c8347068a1cc474c494181de3a7c13f82f51d1124de3a580bd061e0b7245ac0651d5209fc74480ef1d3e0ac41d084fe910b108c0328ea904fe3a240778e9f056209642188e9905c20e8427f886d12ae220c65780651d5209fc74480ef1d3e0ac41d08e9905c213fc436895704b20d1c8a88e948d9f030c33040ef84ce22143678885064e3a641d480ef04fe3a2419683331d2a14947344787866a437413f8e8904b20ccc3c3488581de0194754827f1d12108c2188e9907420ba487484fe81df0194754827f1d120a7c1968e9481d703ac00980ee8d9f09fc3678e888f0f0f8473443a980ca3aa413f8e89074e0ea47368eb70957099c25547319d6a39a4353c74107c113fe13f8e8904b213fa292c06104b2149414786a70d5e09cc21983e08a4b096443c887b12ae2564436888504e61aa41f044ff84e60f8c13886e31d6e10b475944c3926e22d2255c179077a43da1f0c0b105950e0e33885d880cb0f7c03243078e721d72032c27f1d120f84759830104fe3a240328e61006e13fc4a08eb70dce099c12c873104f221cc49b89430446149473685c1076a41ac3c387a080cb0f84759827f1d1213fc4a08eb70dce0e0c211806504b2130c1838e990e6212ac1f08eb300ca130c1838e990e7a13fc398827f1d120e0c2118259000600ec1668e6d11060ed44ab88af089611dc20c44c387c213fc4a0826704fe3a24656802b007e00ec7578e6d09320ed483586bd0f2a1fe433d8679098539e633080bf1cf132b627f8731195939e62a580ec995b09fc74484ff12823adc37383830846019412c827910e2251c459844b08ee39e42b4c15506d512ae39e856904f110ce887886c87c30e0c255843307c1250613383b70f220e32255c7e107050f866568cb107c214a42a488211d5e39844a0827f1d1200fc374849309fe0964398852504f2170443a84ab119b2414466494184fe0bfc7444525844639b473c83b503da068a1f0c383084601941f082df06120c5474c8e610a4a4332398c26704fe3a241c983ad12820e32292c27f1d1200dc12c8887128e21c42928eb121e20e4c1db8730a1e313fc133807507190f861f0874b09fe0194133827f1d120964192832b06523a5475a8e690e1a01843b586bd0daa1bd4375838d1d5e3ac41c9803f054609dc1478caba28621b21f0c27f1d123a6417483e100563a641c1842300ca32ac874c86d12ae220c866c27f1d12096419a8cafa1ba0b22655c5251d62205e37591128e633adc37382788ad321b44ab88830591149613f8e890dba096439843e1902e019423e85691cc213fc1338e7906d6053406385250ed61af41f0838c8ad301942b480ee902f13fc032826719561dac3658816995713fc03282670d7a205e1c683b5102e39b2398c27904ea44bc39844ff804200540be84ff05be0e0c13f8e89195a32c417f82e90602398474c8eb30872211e07688218a9a157433044ff82f239b400a802100ca13fc7598817844639e47308155062a039227fc17904fe433473680150042019474482590dc6438443889471256088c73c8e6102aa13fc0738e990a521e4a398c2a31d290e0e032881700ca09fc744838304ce0f7c1c587911d6e0e240bc8e6d07621cc412c86e7007609e44398937108e05f40b7841b0446073c7308821031d2296594843f164d20ae024819e902f122c75c473184fe3a2413386cf00c90e0e032826704fe3a241c186cf85fe0ba41808e611d323acc05e874b0d9d0e0e1db8eb7076a39b4032826707061cc440b83df0721205e13f8e8904b21b9c1c9803b04f221c44a3892b0042005473c815509fe03940738e99062a205a410c027002a008413f8e8904b21b9c01d827910e2251c4958cad196217042e48eaf10563a6441086f51d6639e439e8155226a1d72415c3070d9e437c35d87510986156433048218b923abc2e08027002a09fc74486e7098620ac40bc5291d661e4e39e875c8e630ed487946cf860e0b721c1c06507260ed473683b71d6e0df413f8e8904b21b9c01d827910e624dc4a180751d72122c20f83830f2a1e1c36786bd04ce32b465887a10b82172475790e9009a1304261862d0ab2143c05f84d389a600a21f0c3b521e101d636286bd0e590196133827f1d1209646568cb11d3e019414e82b51d2a3ac41f087150536006c00e807300ea0e241c88393076a0edc35e86cb0f2639b475b915900761b9c13c88750e62) (ReplayFast.packedGroup 6 0x19cc2cb855ea3671a140d7822ca1bb098486e4b9d830239a246ac7df0fba1b4a430cb9d10c210fc5cd48c3929e235242fc8c310bd3abe3268eae97572eac0ee51b1837a08e404d81fca35f0a9c1ee51ad8f9e25244aec95f0d06257440051238d0e448a44dc947113546ae3ec88b4a35319a48d3c7d9041e1e1e3c385e30bc2420a736c68d099e167473651a587fe468e3d887cea3431c9c03f84a109ed444e3139112a327032429f50958d1a42528c4c0df0051425608f90948b9b16dc2e651878d1a19d4315823d0d4121868c48b9d10c2461c2348bb4a30f2c8c4508a98a2d3061433690978f3e20ea837c66d148b061c41d4861a32629144058861176913fe34284fe975717ac3e74861a32646245ce86750d0a2c8c837918710c2178c2f0916912be22e48d04861964608248c3868508161ebc86191a10e4e22e45218ba312be21844ae822f100a03c407d876d212e2eaa837cb23048e4674399906f0c3a2e8a837c2090f5e1114205868517462e2c39387cf1f3e2524209895f20de2e4a522d1930c561a1c33a86a1048e2e748c48209148a178c3428b23045a21844af88b9230e4686205847a948b464c31586870cea1a8412391a106d62c8c5ce91872346423c23480eb148a3c528d1cb230816461c3998ba314861c9c03f903503ea3a828d0cb9d23262c8c8c3836b2342423c07591871e2a290c0688ba6a3432c8c20590c3233f1c9c5d151718cde45c28cec247217541be430906ea33709841e45199894213ba141c3c905060f2a8c9d193176122863d7840b0d0a06bc31088a122d1208e007890510453ad633482090d0a3ad2889c7ab2225465e37586d2a32b06bc0ec51578b7219e48ab5193a31211848c8c685226a241c4af886120f22e4a5d4c07b03b9291652280d11751463e342906e9d1f0b0c7474283809e0a0a8c6c1fb03fa070420c518b8c0e07f28c4c46715d92116461884491cb257c472518786ae290a8c2c07b00fe2a4a0efc04101c907560ef85e303a9460e2db8613031a1e7c33685ce995f16e4657439d8b720e728c0c7270c3a01fc263858909e924c633f8930896312c42ea517f8f521fe22abc5b90cf21eac2ab517d8d8e00a28a3c615228d444e2dc86792225422e7ff82c32115247e33d87f69143257c45c8949109611ec3e782c103b905ce35b8173123e22dc4504931926244d28bdc1b307b60abc0ee51798cf61fe2841c6832105459e3109166a2ef075c851c66f01a2213c8518226a2eb457c3e651738cf21fe28b8c0d1044d45be28d8660a2db064c014516b832e00a28b4c86112ba08b43208800a2cf07640b787cca1d343a43e45083a10608b28b2c1c10c4e07fa2ecc5b90f5617628b1c51b0b6513fe11684ff08f5458604d90aca2bf42a44a5515d812a023c014515b8f3e1f32456c95b1159440688083d89147257c45148838b6e1994838879f1105440688088a291eb257c47a85ec8f6b1ed43dc86d2926324c423d51598c8222d28abc6270bb145561cb8f6e9183230c46048e9927623a28a8c0d10a7d453e03e81dca2931eac33c87f4a28f061c0ec512f8d0e44ba8a2c41703f541d63d883f520e944d630c86690d290f5e33f87b10fb2200448c869482e70f5c1ee817306ed44be4089122a25b202c891c6750d41444e0cd85d8a1e702fc01450f18fba1fd2874c5e709e9438603e81d6a1bb1bc414050d9842a00a2866c669110942c6326865f0ff10e0e2dc83829d6b22140d78913045a21ae461886a9d6719cc2d2869e9d5f197c3fa4ea990ca0f64453c94f114d3a9e334861b110a076474fc90b1d33253c427421792be085a74ac6751d131f843fa48bf917222fc4af891110c2243c11686350d2924f649e88609cdb04442bb4e698b721762657c4ad0ba932b62cc851b0ac1250e2dc85d492832444487438982f20e223c0c6ad1099029e84381d8814b029400880a68ef71dec3c086d2927f01f427843f387e60f623c3c6830f0d24f64af8906842f1a0c10b47878d2a241c4af821790c225743c34105842e041411b483b8c2a16dc41d48ab918622aa498c90f122222fa48cc90711df257c4ae48ed824a089a45ac6830f662002442c61b0d29220e85585ce90fb2424838487989ee21c6476895b11a521a64a788ee90b319b42db860f0b9e42ac838483b8b9e0764416c8ed12b621323c3c22d0bd62002398c70f10111c760e081fe8e37244443446ad92b621622e3c90f1222254a27fc86112be22e2216c68721b10ea626384f084eb00fc13a439d8cee12b42eb42e1881a18840ee428d8e3a1c6c305427f84c61c748a2426f809203b2136c2d50da505be4a9891110a503be05e80e480cb1bb4396400784fe3a240328e9905d2001a032c0ef04fe3a2419383391d3e0a7474a400781de09fc7448259000e251c44387871d3e0a7474a8347068a1cc2003c0ef00ca3a9c13f8e8904b221c443e891902de09b41968333066a3a547348eb5053e01843a0870d1d520a4c23e83d1000e3adc13784191d660e4c2168278800f09641ce878b000e09e2137c27f1d120964137426d82de226c43880ef04fe3a2412c8e9f05620a747548e95068e0d1475a8e690d4e223445b893104da455a137c41907260f0c8708e6c84db0194753827f1d1209641368eb7073a1e2c13c800504dd09b613f8e8904b210b4897827882df))) (q (q (ReplayFast.packedGroup 6 0x209e4138952a4c31ecc41c8962a46b48d4115525f89ae047485a525d90d6255292dd09f0d2949664a989410d29495e0df80a0a4ab02e4072525387ea1f32928c8f90f99493e03c8202a49b0704101524b899e15d2924c63d0a7d491e02684bca48b0134921c6f9098144862639120a3c71994307858d0942478a8f3d1e70b9d046e26086f50ac9045608a811b0051490639391a4a47f48543fc50e980fe1c9c874523d927a1a4a91dc5f30c0e080291cc51b0af948de37e892ca46b17a42b852338b064482918c49f0a1948be109918ea45b133c2d7522b8a12127c2e652298e8a1daa913c49f0f32250a912d20b1099488e35682269d3f3a7c884520b81a2482a910c1b30802451a43cc4a10cd621e42e6521f81f6421290ed1750b9d486e02684bea4333a644735217898e03ec90b88e6a2f745ec2e75217918613d28ffc61f0f32177424f84f723fe13c290ac65b0acd22564118894a42723a4433521191aa1982907c40903b248362f587cca41719bc35688dd044e18fc29d5209a3061e7c8ba507d86fa1ede83e87f886fb1edc1be8796a40f19044005205a1a623bc901d159231d17b62f690bd09e9257e311895ea3bb010c04f49578042067a0e2c1c523b9239e43288e712ad05be491816f20e5480626290b4a3ff17a43e281dca3fb1f648fdc7af10012e763cc8b9ca34710048d151f98fb6204a8fbc51f0ac1248e0d9840103b923ee47d8922a3eb011c25e51f3a142027a4adc1cb12b5433665784ad219947c60d78230a3df42ac2e551ed8cd21a548f5c209120e434c11551e992321a528f3d0a912121a528f2c8e111e1474e332879f23a5478e2e690a912121a4a429c66b0942214c2e651e1838600a28efc0c7005147761bd817ea3b71be425f51d9a2be172a8ebc51b0ae9475631f8570a3a71a4c85585cea3a3177488b83cea18b19bc0c391470942431247ec82311f9472e3e088d8a3871bbc25f51a18c4a39a28bdc82d03ad44d686989070d3144ae3ed8808a24314542b751098cd2472a864c051097d431641685cc9033206441850b7899e141a853ce9f0ba9428602180470bad01be037860a9d4f133c284495f8ce21a724adc1c5005125661fe917a92af1a048e1490f8c4e243a4a7c67f1d4d22fe33f88be929b16dc85349478cfe428249dc611234124e630c83d684eb1ba413a49338cfe44d21f0c25b07c124a620590c8924b0a9c85b491d84be442248dc2af2189245e12e912092230974895422f8d0a08ba145c25b05151a6633f869886eb097c1ba437384be0dca1bbc25f06ed0dc612f8370851f096c147429384b60a4a165c25d05950b1e12e82c6859b097416642c984ba0b22167c25d059d129e24984a68953124c254427384b209ca13cc25904f115c634085708b9f16dc2e745cb8b6e172a34bc67f0d2d2006341880084571a1411542318d0a08c2401c68310051ffe34187fe8adf1a042b7427784b209da138c25904e1209e4888826903b251c40e4833928e20ca47dc95911f520664ac8818918f256446348b192b222c2437c95910dd24564ac892891c324ec47048439276210a41cc94f107123e64a7894c91ef256c47b40b792b602da46ec95b11b922de4af88f88a3322dc28c4905916e24e2481c8b71249233e45b88ce907f241441f4835920a20d247fc95711fd20564ab88149203255c49946b792361ada47fc9150d6d23f648e86b691f7245c35b46439206190a47cc8ff0c8523de48086428bdb23e42f648d991fa17b241cc8f70bd9209e47d85ec8a33236428c40b7907202da007c827001d207640e800ea39f1ebc8e6c7d90426420a148c25b052108b6342822ca397186c349c67f0d254726010838e995f189433b8cae900b1a0c40250738f6241ca258c67909611cc634587309d671a1c75951b18c5a46c21c4c267071144b6345912c8f8f00f43e346a784ba1a9a867c6fb219d43de13390f6a1371a2484d428784c20a1a142c261050912ee24c84ba8983126426047978b7a1e5a0bfc5bf02fd0a0613082808537098c14d46a38d0e1a8a350c6870d411a7e343869e8d3b1a1c34e45dd8b7217722ebc5b90bad176e2dc85da8a4f127429344bd893212f225fc499097d15de34485768d4b1a1c35244db8936136a16ec26505b915e634485788aeb1a242ba457b8d1215ea2bec6890af920263458808871f099c1c7439184ce0e421c6c26707190e2e133838aa0d7099c83542378d1a08da44bc629112d24de1328936a1bf099486f508f8c52423a8e3c1bb03f946862c791a0a38b134430551c3845618fc2b851c1899e167428746918c3619fc0ee8e9f0d211d6e3ad8912a3730a5c38f50cd8fd2158a3dcc5a30a1112c62dc87a709611cc63dc8730a12f062484b44f38e4e13ca487c1ff0406064c8ae41058d1a041246bc49f0a1123262e48e00912f1a1c33985a10d3d221644b88c890e31bc4397485390e213ba427c67f110a243c4858911129e254c4278baa8bab19fc86644f38b720204310840f237217ac2f381dd10a2214c49d891111ae254c27987d1093e1e642ea4bab8c42103c0408727175546fe28585090dda1c4c39651bd8136142234ac67f0d2946ee1ff87b10f9946e62dc8621081e1c9c8db87cf0bd225444a9893b1222235c42984f303aa127c0c085d6a36f188420780810e4e07740b787cea36b) (ReplayFast.packedGroup 6 0x223c448910f122a0b242128d63077635ec36f8758a6871944322934187821fe299fc03704e14cee99d8e291bda0ad46c6533d8c561a8299dd33b1bee0ae46c4533b85620afc6c853398e064ce299ac0ad26694ce636e92d9266f00dc83453358e820d745d3cba705954cce0308707119f0d74893828e906f233c41b5331815a0b2a202c185080a253a759c62b048e3aca89ac0fb0b1644d4117532f898e161c2b852e9808204fc9744ef79dee317c2c38c6c9def160c2c68c6283c701ac0f18ef6a42319ec90852738a021bbc02384c0a1eb161493950a58b9e42948b846d78dae43d2996c0470dde140425f532b8e961bdc186876aa6530c2c02580eca64b275c4c5840126494c9e9938fe11f7a0aac7455327a64e0a7c15b8e96a64f3aac1509002a64b282c4eb8a4513154be637a86f90fe53a4674882b505520b0473f4e91a5f20aec1518e90a6474c8c99252f9a5f23a0a992cfd905fe3c52991c2f505f23bb2990c6fb07821eb298fd31f05c60bd47e3531f9faa0ba480e531da63a3c3c17a8ee8a63b0bfc17c8fd4a33f19ec3b287f69f83467c5914ef78086028a771cee305d20bfc77b4ee39f820bbc771531ba6363f2c17f8f04a6370bbc1748eec9dcf0bbc1748ee69dfb3bf417f8fc4a6330f3c0bc8390a62f4c5c17782ff1f914c5e78082e91dd54c5637b87f2a62706841e65311828605642bb530f802600840d0530d802200740d0530b8aaa16ba984c1eb01394c1e37b911ca60b211448953038b2e1a72980c249225d4bfe37d8280a5fb3b3c1748ecca5f7012c87f523da47a08aa94cd2990f9d4be61578fb6a5ef0a7459152f58dee0a02979c049034d4bc633886230d414a5e3fe9296a5df014401452ed8c321a52975c6670d254ba605c80e691f723ec3945287809e014c2eb51cd83721ec430c91cd173b4a1c34a43db91f23a645ce425f84b6097c1ed463790ce23a4432868501f6131c41c86370ae1488e43180d10cde488a973c62103b12e763109073173a0762972d0770fed4b8e168831a840b081483c45238a4600a2970c62507394b7e024804d0bad4b76083810b00514a9e02592a69d3f3a7c8a346918b261a4296dc61b0d294b66394890310ed49fe93f918ea5af242c88445c7a0e6171c2ea410d89ae04342bb476f8fae1dbc3ff52d599560a3a95cd2d507324ae296acf3707563db28f3c66523cd4b4e93684a6a0eb06e483a821311521c6c11548aba30622ac83a52d18c1e19a443190d30d5a42a448382270b9a14c434952cf8cf64b363b487f68ae715cc2d752cb8366253a95dc04101cd48263099208a4a3494443251e1a0ea4aec91741c7838e4782960c67325814b260c386150412029a963c59f0d45209e41387cea58b18a42d386a48bdb1a0426385ec948b19b40d98a44a58708248d952c18b4a1a8a95fc62100fa248a8bad1750b9541d60dc9074a57b1b2c3b552bb8e3622a295cc3971e65029e0dc80a7231d4ade95b82f505d20bfc77a52b7a56e3b841778fbea56f0b8c17c8edea56b3c4c1779020a567013c37d8286a56306bc05391b2a55f0144496469180fa1a42956c7130e22182a955c6650b9d4aa637d87aca3cb19ac29f91e50b9d4a263769288a5230ba417a9022a51f4a3c94852a58f3e4a92945d28b0d254a3e1cd928ea54f1bdc95348ab915623ca953c317050d4a96332921ca54706cc0ec5291a5223e6a950c6130f3e19ac90e529f8c2619ac3cf87b124394a7625085cca5371f3494cc5c70d254a5e3d787b1155d4a563d787b118214a4e05882c6a5230e5c7bb528f875a3db2946cd99072e38728e6c6350c66420a794c2d106313af6168843a9ccb22ac4b34baf8c521a825d3d11b1121290e75e8e6502623ca202ecbaf15322184521805c97471ebc0d791cc948718540c38243049619b45218aed041206bc47587990cea20447448b9b24de218c43286ad1d32089c0eb80d100fa2e9c8478ba280bb017454c528b92ba241a855d0ab230506a6207807b03a9068e0d480150345461647791fc952b164406889469243061c4a7405d90c22ec48c28b9308ae2a544908bb1230a2e4c83889092152460c0c3866d0b9e1734372890b1d321ab448387af0b6e093c5768123035e0174207894ea30b061c8bdc1b30802253a490c921152a21840c3866d17622ed422c87db172606cc20092211076213474c87990d5a42a448585cd0d261fd433d8ba70b2214c45218227047e08245764921890e2182476c8ff09be248439448eb835e082430a81870cda45ec2e788eb11e6434c42f88ed04552cbe843907895df0614204894e95d3461459148b1894e233c00744e18096039202ec67f10c211640eb88f50066138402e8087106222c446384a7165e19fc577928d15d2083c3ec928aa51b469c2254aef9d6a2bba945c2270a5a22da944c6eb0fe5427e84f85d49753103c5d45287a40a241a942c3d91146212a941c49d0cc14a063328692a4ff24f48384205840a201293ed0710426241c869918ea4f722a4453871b2407258c90152798f5e1f3293bc6f324eb1d14369527381f604e2938c0fb045549be10991b2975b004414d4a95a4de2a5430d8baca4df18543078a96a4db233c43b526b8efe1de436952698dea12fa933c2090459136e26d860aa4cb06e48e6515fa2be1f22931c0d109423b4a927c3f1249d)) (q (ReplayFast.packedGroup 6 0x381a662c06105152dbe424828b0e1a01846ff83431a15144612c85ff0c02180c2f8827504e20f8c288803b1c06156c89c8d329053096416f827504e209cc018803b0dba1b9c3718b6f196e0c546728c87198a20a467c4cb7996e351c7288e3b1053174c939475985be335418a8dd90dc61ce4139887710521d625bac061051d2dbe722831519d92cfe38786890d161d143c24b3d8826080a519c70d051d28ae3a0891492d303d44b48d53090e36624b4c0f50d161a1c4098d98919f1a1c34682511aa51b7e20982508a670184383828e81eb0b7c07a830b1c9e0c34678868d15ca0cfc19c83411982334467a80610e1a0a3c39c8881119e241407d8774873b1c3446740ff841219a411340f581ea03fc66a86df05be1a1c346839d08ee14cc127812306d2051c66c8cc1016224541ac86af0e82224c67a913321ae0d1c66845338dbe03d407f8645073a1a243278687048a14cc67489690b5e16c427e856692d31a2434387690b5d14ce2998a3a8bb31a243438b750b0a2dba299c6890d0e2e042c58b76873b1a24343868d04a2094c0fa809b02ba056c6708ce919b211e45b08b5d0b0e2d6207fc0f5073a336466a86df05be0e4c32986510d161a3418f853319f225a467084790bb20ee421d8cdd01fe10943c58ad716ae112c459889b239a0dca2ecc6030be208042ec496981ea33e466a827d04f6194c32886450be20ecc1df843b19ba3314734842516a217243b4892d19c9176667d86870d1a121c1284533990e335432986510c0617c41e083bb078a0804670843b19ba33140e9842515050e7636f83130ca21a1c301868d0c8a17c43fc87f707820f1424783618402094207fccd50ca61944343843b073a337207ac6530ca21a1c18b831101ea03fc1b08533087637a41cec42516a50d8618b831101fe03d436f83610a661a243298651087637a4212839d169e28b40ab80e11bea160c5a645338ca219144b44361862e0c4407f8dfb01ea1b7c16f86890d0e180c34685f11a16050405c812100ae01a40388da10bb228cc1b08b3d14560f44145887b223614cc4884b3d8d1647ac5ab43618ca6194434386030d1a17c421d844f06c128ce344868d15be162c09d88411086239448686970d3218c459e4a2b8ca21a2c34686451466108c23a896b890e1fda2ecc3111a1602e43468689028204840348a2b0bb22cfc8e6896a967f1a1c301868d0be22de45168533884a37a422a836187720ecc100825481ff1b7c34480ff06c214cc51585d9167e25ac3d7908516f228b40ab80e102822d3468a8583169d2de6329865122692cfe2ec91cd14552cf62ef85708bb31a243458b79147a055c07081410bb22dca515c6890d1a2b7c510815701c205042ec8adc92d71a245158b3f02ae03840a08b3d0bb3160c68a453386c203fc18b86df04fa09ec34586870d1a19142f88b8315c628e40ab80e102822dbc68d8d150a5e14cc1048d13125a1ebc4b58b43231e218c3568227030217624b5c68d0d0e2b8c3458b830ca61944842913516a50d8607f836112d647ac940c7af210947ae10986890d161a1c5c18b790b1647ac48390d3045d47ae34586871706341e30c8698931b183c940496b8d12194c328868b0d0e19142f8896b17062de45ab858b08760de41dc83bb168e39a40dc898d16fd25ae18b86530ca21a1c3228d0712d62d4a683c31714671a243298651146617ac3d9823121a6241c6838b4f167e44d61bc843a9a0f17842c58698946728cc3448b4f0b16194432287f90f562d4430c8665226a19049454a338ca61944322896a931b183c8f5928086c30c5c32986510d1a19141b08ad712d710ec4b4c3bb0ff10d86346868702461b7c129868d0d0e2b8c3448adf0b16263207fc0f50dbe03fc0a78361025e25a4227839d12d62636346868715c61a2c57386690d2e241c47791ab08aa2b524b5c6890d161a1c07d8b7923522dd24b4c6df112b1a1c3468252873b1a243468ad701f62d3a1b0c3170d0e1a341b0825281ff1b7c07a80ff08ee02c418b82df06c204ac65b873d0596443c447835a86c311dc05882df122a0d64357873d0e82224c89990d7174d03fe18b86510d0e1a3432282512682194430186450be203fa07ac3170dbe1a24343868d268a0d8407a839d04a64d0c0ab80e11b92374423c8b6116ba160c5ad439d8ca2180c32285f1082e03fe9a3820081eb0d8413d86890d0e1a340a781eb04a628cc06d80f52696341a07ac6890d1a03fc07a8a2101fa28d207ac6890d1a03cc07a8ade81ff11dc16f86890d0e03fc050805700da36741ce812f0b6237421cec47705be1a2c3438a3d14720d643348893089e44cc5168939051503fe69786890d1a17c41ce898d144225ac51a8969146e03fc0c1818b112a0d624c6c6890d1a04bc6e884fd1b9a124c01e898d16ed28ce0a792e91a0e4d246e8812f14654d2634386890b5d263607d80f9131a2b841ad818311290d869a483611a5d4d2e034812094671a243438a39146a160c519436185be1a1c3468251049e11dc091814f02ae03840a08c9d1ba2341c02c802f06c2224c419808709ba13a488b8dcca6930c5c3288645268f0f143fc53459c9e370c1888cd49c9f0c141858cd89b6f336419a8cf4974f393c1a38db6922b2e9c1ac46df85be332418583170622356c6ba8d5f2686359423c873d06b6) (ReplayFast.packedGroup 6 0x180430183ef065a0ce418c47459c6e11e470340f58c02180c6b187451aca11e46af80f50f0b194c328868b0d1a3af423a474587260b7c00285111aa64cfc43a883510da1d7c01b86890d0e1d141e18d7b0f1610fc1bb837300160f4420f81cf03e2324c0418089024604cc26e85b11ad91d161118d228a23194c32887450a220ecc75e45118e8a09ec13080050192194c328889316f210ec1dc837f0a220f8c6bf46179abe11e46b245118ca6193c34386030d1a17c412882530f0a073c1008123028e026c06380290a2226944d6898f135619a430b8b9c91270b443a247858d0e180c34685f104a2094c04782008eef09446bf47599bfe11e471747458d521c2e5a4868716c21a2c5b2868d23522b62355c14722ba0b4c06346a9887e2d5233ec6010d16180c3468475068a0fba2d5c6870d1a0d9412945118d16180c2f88a3d151a26cc8ae820087cb016c51943598d161a3423a833907a22dbc6d0415788ea03d619683ee816702c4165400581ea25a4288800501660e4c16f803104e221b48a1910f10de22441ac81568523016c14843e38d161a1c409435986ba04ac19f868b0d0e0d6c23b88131a3d055e1a7825905be0c6c18c815707c60d6459f83e506ba04ac68c891b1a050f9616f835d024604dc34686890172048402b87450d161a1c3c28701051e36c42aa857286b31a2434586870d1a36ec02d828b051e0f4435782c9084611d423b8359024604dc35543e3868a1a2c34683e31a3a04ac1f283590846109423b8e1b07da11d20abcddd167e375448d83471b3902ce0028511069e25a407a839301660c6c18c82df02ae377465d867d05be02d468e85251b760104345868d0d52391c36e827310da21bc887889107ca108c2128e1b07da16aa355d30b1c811aa603680a10a0a39040978a3a816b1a2434680b482af1a243468b3f02ae375465986a9016a3462354cb3f0a4a0f8c6da415782ae32741a58c8b0a4a0d1c64c41578d121a343548157016b02e405a41578dba09cc437889102ae0d6a354c6890d0e15540a985ae82af1b74139886f1122055c1ae43e38e8a1a2434587190f09055e0918156816700144b482df072602cc1878cf5167e33b436e827310da450c1f1833d19a10f8e383828f00c20d0c66040b3800a14444b482df07260f8c437889105be323c059467d829e35e2059c2df06b611dc16f83930d161a3416883e308f221b43549143067e11d41a08d1d07a23312002c39312d214443ac889305be001418780b3191e0d6c168867d08ee11e4354467d8cfa32ac1f146a98d161a1c346833908ea36a46ab841304a919f6345868d0e1a21241e885ab8b5611d21f1c25904ea09c413983e300761b743718ba682af11dc343868d08f219f40978d0102ae344233ec6870d1a35b4712815783ea0952059c39311260b7c059835d025604dc19f8d1481670e4c16f803104e221d4466830f112602cc26e8157191e4d220abc2df0a5203842a880310d0e1a340ab82530b5711dc1ad41579aea35a437184a681671a2434385ab01c216c2002c39312d214443ac8893069e03d416f831b000a21b443a9143221e240446688350d521aac374803f0166055c33e84e90e1615542d5470b9ba21d0435382cb1a2a002451983451b6119f6344868d094e14a42d5835d024604ac09b8d150172048402b8071146636c22ecc741059516ae34486870b51055e03c86890bfe1a1c2f884dd0a1215542d7812302ae051404380591a0102ce16f86ab007e1ba43ab88930b56137465e80b28b570b7c2ec84a705be1a24343835d024616ac33e85890b2631da2d5c6890d0e15542d5467d8d121a3433e45d98d121a1c346852906ba048c2d585d90cfb374465887410d4e0b2c68a80a92695176634486870b2216142c78c60816b04fc9a540b38d56137425484a70b6e19ac2948ce90e821a9c16482cb016a02cc33e835d0bb214fc46d88e5116e1f643bb87730e1615c2674cc9d1baa14146e8835d0bb316442ec46ab8d561d046e646a9800a0e4c026855b0dea12fc26e8cbd0d5100161c98271000a09ca354c6f5009a156c25f86a90e8221b488782cb0152039c647c12306b91aa66ea8c8f0d5132f636e870325b209ca65bc7030e51323e27d8dd10dab04dc1ae46ab9b9a1a9c1658d13001228cc1a28dac8d5332742808dd4800b1b9c36e86e90d561aa436a83930056000c0028031007632dc16588871136323c69e8e3d077a383c2128376991f156c25f8c8f227239249968cbc991f323c2808d429127096416f8893111e438c887827504e209cc001803100761b5435486dd0dce1b8c5d3830f059632de6e68d2f1bc2156c2e992ae974f32dc72247598a220d3c4b480f505be0c8c1c9868b0d0e1d64139886f112233ec1ad882988ee204a3acc6e719f21fa467d45118a220c9c1c989690a2220a4436910f05be1d646788ba70a4a0cd41998d1c974f2e9c6744cf1866a37725d3c2df01620b2c39e8db7062a2e9a3acc82910da443c8a182df0eb21d0435382cb001228cc674c333065a340a288c96901ea0b7c1c98cd919d20c6c6e1851110da450c8878cf11bfe0d1c1a58da10a4a342a678c7410d4e0b2c6858009068a28cc6d04ce999b225a416f8393061e37ec371827310da450c19f83390682342c6d08dff19cb01845194cdd80da00a266acd5f090e)))) (q (q (q (ReplayFast.packedGroup 6 0x20a5bcc6c30ed52b8e6bf89ab88ee0f8a4c9c2e526692406002836a91271b9c5bc48898ada29b22d5cd531aae0a7c6b24005800a16ac6bf4005800a0d8c1f145ab800a0d8c2d547858f0a32cc1598d908f0b0ad45bf410789021fd2002c0050f0a041a353c719053519f66a9829d056a355c6588d70844b366414e82b51b7e32c47264005820e0014112933b197a1c541ac806d08aa0a6a215c55f01cd0d661ac842b1b120adc650442b857a0ac464a43599bda36341598ca8844b041c112842b1c6d0a5628280a0844b19f41ac8317000a09f415f82950d4e44ec14a82250cf91a9e67682231a850a56002867d054a0af415f8359061a0a541dc83ff020e113c23b82df07261a2c343868d11121a9c2128bef15f62fac33482090f0e112c3ea88b311360dca353cca51c2a1a9c6d24889993a36746ea86a7868a335233ec359062e0c3400282df072637b46e18cd9015a19f41dc83c51bd2380c3c58425058e221c44d83ff06e519f61ac831719b2088c6994359800a0b7c1c981c507760f141ac8ded1bf637a4699867d04464d1233ec1710e7a1094164888711360ffc1b84359838a0eec3018653078a05fc13e827b04c20d6433e8889063e126400286a701b61eac49646a785321a9c01448898cfa12641ac81c50776180c32983c502fe09f413d826105aa0b4c14c86ab8f4a1b4a33ec359038a0eec3018653078a05fc14a827d04f60984002867d063e0b4c14c829b0d4f01b439689008cfb0014130827d052a07141e283bb0c06194c0bf83590d4e17c413d86890bfe1a1c33e806d029e0a6c05087150532141c06d85ae8cfb001413e867d06b11a9e30185f103fe0ce418f8ce50cfb44ec4804359838a0f14112c00504fa3184112835919e20c2c05a913706990896111822486b30d6415282a719510d666d482bd19310a5622a8106838b194432287f8820f001466281c506f6041c99d8cbd052e0ce48a5831a820f33141bd83d1020e0a5419c834707da0d641e28cc086b30b7c1c98d231ac6356c6bc8171084a1d0467a82c8852b041c0e28ae30009071666083c1020e0a5466280050d161a340e2841f07ce355c14e8d52852b041c6af41c5882611d2083c107198a1a2c34684750826224a083c893020e0f8c3a24107998a0dec2ff86030d1a17c41ac8993132a071410088950322041c14a810b00ed071634689951326194c0f581c50d550dee345868d08e90d661c982df000a3314353868b0d1a19f423a83590c021a2c34386030be20fbc131829506f608040c8810713b627fc8d489f486f7180c30083ef052a098c329868b0d0e19142f881eb038a041c4ed89ff13ea469c24c86650bae27c21acc0050c0617c413383ed06f632ec1ac83bb077226ac1008c6124e6222471082a51b5919f61c982df000a3314353868b0c061a342f884750cfa099c1f6837b197a0d641dd83b91c06080469992731be222262e489f10d5519f6346868b08ea180430183ef0cfa0ce41a38d0b1b8622246ff46a78d161a345d38ded1bee11d415682c307a23684650834506720d1c1f681eb1a16370c6ff8de90d4e34ca5d3c68b0d1a24040f5847507a233c41a28339068e0fb45d38cf9057e38546ea8d430d4e346267ccd391a22372470586a782e21a9c2128cf5a1fa0dc2678ccf11b520aa47144cf1854a0afc6da4cc58ca61944168843b198a0eec66046ab8d562252668c3fd25912b8e5718d5e998b331466842998d8e0a640144ce99b12328415d8df699cb0104036809d0536035c8be4cd5967e33541a68ce18e2a0a6a66ac06d00d20d32668c2d1000a4cec18d873719793316329865105a210ec1db8cc18ca21a2c34386450c9f204c3fa41078ca6193c34386030d1a17c412882530d5608040cb802905a6041c06b80c68d57194c327814f0d5532f665d8ded1b120a7c6d04cbb997636041588da899770a9414e8d8c99631c54647c06d0535322e39e82ca98c334e41528d2a974f391c15f8e2e84ab053c12a4b7f858232525bcc03704f12dbe6ab8d530542324a444c6a71112130c225842507da37a25a0c483090a35fa571cd57054a35924d5ce33054a36f2480c9ab120232ca4d5c2c1057a38a24b4c9691b4232841508d8892d325a414e82a7192925a664c82b31b01245e2b6907e92030afc1608ca891271a1c34682508eb3010c050470b997e0adc6cc442b890e35921cec39d0856360415a8db488570aa414e8d90873b36246fb82a31b41089667082a519a103d609280590105001600280f5073a03241b182df089e3354449839308ee1154480842b063e1a2c343868d044a088c3858b8315ce2d1c75a922f0ed22a345b9911325a21d62385c6870d1a1c2c571893915a91c2e288870a9203450448b48939bca121c6ad478588fe12046bf439d81ea0d8c23b800505be0cfc19c83410f0a121c6af8d011aae35e4093806107391e167038e531a3e36fc672912721011d665a88b410a222dfa385cb3723522d0a288c7b324c90d6632285f107720eec73440f58a220b7c1c980f506ca22546a98333064e0cb46808d5b0a4a355a07acb6301ea144400280c905be0e4c345868d06320b4423a833906820cfc1ef87590e1611e46c4835919564cfa385cd8d1a2236a499f86df9956339207ac0f50ca6194475e870a81eb1e1434380f50d1a1b7c28880050192) (ReplayFast.packedGroup 6 0x1f2e0e08b3c8bc31f2c2f087d09a6747643e841198232426a697c1bf012607f2695c61d0cd612843cf91749a4718a42cd869e9a3b044c3c1857a9a3742fc2774d198d0623bc47a863923f534562cf869f0be617dc2bb865d046d344e335929c9a170aa49994d038cd22e725d4c621175105be310816e9a0318648e948798c2221e2429c61110a50c263a583088533098c14c4cf985ca4cc267ac6ed226d33c60219308924718848d145198c42248a24bc4970a3111f637c847c99db1c3c8a54ce98ce64c0a672c0bd265109d602290fe84b3096413a45698c4615a266cc62b260133361e292b289631894258498d8fc24522291c57b0af2135c291456f8b0e131c2b747778b22150c3bb898c9993086434687e10cf61982660c219046d32a611c81bd040604148ae4ba790224bc25aec6c70d7e1cb25a0c499093a46d2571c6230ce2250a56cc49d0936167c0898576935b126424d86c70d7e18a42d3872d0a0d1d162d18744924b197c3fb46539d22194c4928fbd05663a5a4d5c499093618b4286491b9dce3bf2400c801121b17ac116490186d2124244ac26906024c5a21ac4350cc1207e3f087f68f0b1f84330477791c224323a2c499093619f604d862d0a11194e7488ea11faa0a847ff430986121daa2d5c40d25cd15a633885d688fb174c26042258c5644b20e2c04519c900160028225164607140ab8ca106c20d641bdc37b05c60bd46c2437b9b120ba46e14359889e24da112c157038a089465e896908220d64246867c86b300140e28745044b0dec0e2822502ae0d64246847c86f70714112837a88fb354c3bb8d5e86f7366465f82b31c0d08960ab837b0822071433e848d044a381a1bdc157038a4cec22a8cb086c30d8417a83011bf50d866c482fb1b290956377872c82af0714002886106c232842d5837b0ca609540ab85691236053c4b48785135a1c5417182f505f60e0414d8d851b2a007c16d919682af055c2d58b390d0e2d843468ad90d1647345b24255838a00140ab886106c236241748dc3067209544b48b6284ab0714002815710c20d846508d8905d2370c1a08dff067e342c344868d04aa2b645ae80fb0ada28bc0a9847c84ab0714002886106c232846c482e91b860ce465e82551235180602686f5103d16ae0e2800510c20d8465086011b120ba41808dc30b5637ea300c1c5000a21841b08ca10c020b8c17d8d850b563652300c00505ea21822d5c461126d15a61b0800510c2071444a891a88fb26ac6c742558d0e1a340fa825486c311f41b0452587c61fd21b0c00510c2071467a911d0096013c02283611abe0be4664447d878233020e2c3930d161a1c346832d06660cd423e852506ce071430083b3077e0f0423a83d1102632a20e2c0050a4a0d9c430847d064e2e9c0e24525968224020e2cd5b05de071223ec333064e0cb41c98569090614942b4847d09060cb42d54569864e001443083e30ad107166ad82f105d2354c6648cd51ae9055e571815719da0712329c6530ca2324e1338265087526ce3aa86d29237357c17a8d528e17096c48d415782ae1c2c23b86870d1a33140ab870b08ee00144d98b6f82a20daa4d9c9b30e1600145b78ccc8c03194c32883b30c012dbe6ab8c9316de0abc65d8d7093670cb40ab498f80da02723bbc2b31925055e3bb89b3131e055c23b89ad076e0de420f8cd903ea19f633e8d5e99b31e1438a86510c8a452c3fc47858f0a33a24d6c6530ca226b24d9c1570ca619441d989ad867210ea4c7c005164611dc3458687131d26ae17a8df48eef1c2c23b80050d161a1c3bb8041009625a44d2cb23131f204c467ce0705ea36623bbc7771356055c38584770ca619442ff868b0d0e180c34686450fea35fc1e183b702fe10ec13280bd08c20cfc20f81f500ee00a44d989ad131e47344d2477788ee1a2c3438813000a1d166df8e07053a0a9c1548d99197e3254726461784ca0b74366802882af1a34345847708ea055c209868710261dda292cd011aae356c6a982e90a49055e0ab81c593561d120abc47702ae0c9c30b81c48ad337941748d98838b07140028b230e1611dc328864507c61fd41de856908ee180c2f881ff119e0ba46ad4cb387c61fda0e2c70b000a012c88e83bb0dee071230bc4770e160014328864519f2185c0ab832d196633c4025911d07763362659c47719f2185c0ab870b000a32ec6594cf988ee1c2c0028ced19f232ec1ac814f112933e699d804b223a33d637b86fb038933b623b8ced0e1533c66788cf51b220a7c6da4cf5855a0ae46c04cf19b5238a41518d8c99db055444a4ce5a23a336637b87f899ab012c9834ccd800a111c5914cc582aa094a65dc6f121d532ce345868d1aa6359423a829f07da355a654cd4f1c3a395c6df8d1f1ca605c43c580610e1a0dd444c8292994b37941758cfa886710cc99f4ca19942336417a8ccc99430bfc17c8d888e1726ac3858ae308ee1a1c346825119f607b464ec2231a9d1c2e4d5870b0e893266655828a8e172b8c4d58477174e1c2c0028cfb1b320bfc5914ba78ca6194444a815b06c20ee45d3470b88ee00143a2889502b60d843858261078a0ee414186f11c6e32fc1618e4c8e171c2c71b4c958de231821b0c6870c061a342f8836098c3011488e4ba782ae1806193843a82af180434586030d1a055a5bfc875106a)) (q (ReplayFast.packedGroup 6 0x451c0c0917317b52a5e2228be093034bac985898108162a224c0d2eb26064c2c104898113061f842348acf0f5e118455581b9231e494c93d8e4f088e21ac1a783dd06da2a5c4b3828905a2201421d876d04360d34085821d1abe09ec18c530b95524bac9818423035e18842069307261611846088d7f0412212c95891470302155c605530b84122a1a984c2a707c94c1e2349303a5d64c0621f8c38a5f3111455152eba5d63ad4499890721a641e42308aaca5d73ad48e2520f88061864903839b1151471621f8ab8950f463c432840d150e47128d0c5a3241d45ce33c91a09b431eac8b94ab38cf23682554cc691d6a2acc499890721a641e42308aa8a5d3111c4304ab3887e2aca973c43f18494b661f887cea57b23e46d852b3a45a310a94ec10d0439095612a850897931bd4379894297732f24594924117714a6e02481a0a517110c430528588022ce2916c7331f6242263938b62904f1c9c5c0466b984a161c61744c9880e48b21ecc1af211208aa045c66b0c2616dc0dc87b10d0a1c9c08e92411d22209c4a4894b0992228c47790a907b247ec94e87d7011549960348028a48318749204faf81a212844a6437f84360dfa7d2c25d0f5e1a14116908310ca21ac3eb87d511f220e44b382c90f9a1f3c24a8805111a1b6438191308237046c2b04ed78e663ebc79e82230b923b5c7d292478aa2491a929c1b909fd16962d2842ca4a3192484948558f422154394524981b2059286ad0d5045d22661bb8899051d47160d791c4a46f107c7d1471d88261c7216bc2d7087548c6118847b01e20d3c0b544b3a10e219202ac4b321424b7c9438054a2431604890522d8e4e1782913c5f90cc12dc662f872716e1487620692b0a41f03840b6520d8b2e1a7a901c62b0d3d22a63d881b907b222a44a0871b2405481e85f894912a6434c4a09203a31e18d434a51ef8c324a6a8f5c5e3241947663d883fb03720f743e7847b1a1608c28e9c4c52461474636b8d8ca38f41e43d883fb24a147163d8908697f7102c1ab847a97a32f441fa8bfaa3872f3c2038b62811705c40454b5997e20ffc5ac51b597f20ffc5b14f3197f20fd45e74d0f9c4637ac0978d0e9d4b3c5475281251e61468e3d7895d0bc643028cbc7bd2389464e63d911317c1462e20583fb168537a61858de891af15fc46b517da142080225dc6f5097545d685e84eea2cf07045dd4b3d899e167459e46ab8f521aaa8adc6290b361a7289bc31b06321d5c8c948e3a22e238c25f50c1a1821f3289ac7530a4d44462c2909c8707188c1c151018c52133c2cd850889a7126c26944e589ca20e2471c6f50635211642288e282df1e6403e816e927f163c49f50fd8c464b7c71d47d191f2230c3e8922709dd22f645e847a9c93103431087af1c9104662678118a1ab435409d50d79cc2398c34d8e5aa17f1ec41fd87cca17314540465087881a23e474c88a7124641cc2d582e107b20f743c58171210d425e41a8086a10f0ddc44c870a9c1f1ea43d2877a950f1ec40d78a87075e0e6c94292e6950f1ec40d79073150e383a842c7a70ece1fe283fc04b1bc141463938f9ea0730eac7f25033851a0a6a395d2ad0e5540ae36086c90e593f46309921c950f0e648804a1d950e01fc50e4fcb91de20127c8c053246d3bf62508fa49dcf029473e46439072190a75ed2f909753a463d787d92359395e35d91109ca3013c1424e4fa4f60f62724c7cd1292434c47792072365391e98c83c89c8b05e41c74e41a55a452a71ed22f168d38ee311838323b615a271bc4fd214212fa719c6bd257938be3a582dc9c53098413283188a8720343fb453d8a7a18c42a14e25901a34ca710c39920a136863d58da09c3b13ec8e14e1b8dee0a1270ac7af035e46da707c1af22cd382e07d85709c0701a404e4dff8f621ebc5a34dfb8c2618845654dbd8f6236f26fbc6fb1beb0c448754df1835e49c2632c6130c3a31926f6c58325d50a1e37b82869bd302f40744de18df60a126eec8652405376620087b111f2229c83983d90f320db41e54dd5a0460bd47e54dd190ca3a645d44dcd89ae15f2699c7db0fed0476393866b094234ca08cc1190af604740144dad8c32199c3cf8dac9b9309ec1914d639ac640aa6e1c58318a936f63d78c129b772ef430c8695121623e474c920e9b6f1434916850a9b6b1bd49574db18f62494a6d6c58d094247bc3494da98af215f426785b29b4b103c2048b329b4339a431291d09b3b1c9c27b43c784c20f1a534c58d14d1365661e922f1825364685081fc9b1f25742f190c29af735ec7c84d81835e1ebc6c08d7fa1a623bc6bf40a783660764053884b0c8223bc45a4d8d8c6649226c4c66b212d36163de84d52171360620686211292212c3e683af0b5525763d7847b09fe22e4320895c9aff47ec32091b29af740cc34d90389af306bc937908705c135d686988ef045e19048fd4d2b9a5635c61fa8bf89ad33f5c174901e9acb1ec43d78bfa9ac740943e2902e9abf035c06e80289ab7189c0c991c69a67184c699437f86fe05fa6abc5ef0bfa07f26a9cf130b923b220bfc1bb02fd351e7e88301207d350e0df80769a7b099c13183ee9a7317cc8c54d1181362d744d54b3d8a1e1424377892c913b184c8ad46b79a22343c305408d8b6e19ac47b408b8f3a1e6c1bb889d0d6d000604580010119) (ReplayFast.packedGroup 6 0x242c46188f909ba202488981e30e762fdc5f991e3094216340c08b390e4e13dc5fe8d9d80f2179c96c81fa8e7719a4392861d0d2a242c46188092226078c39d8079189a163430e8c5716c612846ce473b9012104c0f18c4d101207ec0c0911303c6478c62b472583c6310462c8809013618b43e5911303c631345fc8c5716c6082433486190d2a241c86981b904561a142db87b111ea018c26289f713f6242c47c8909215223748d291bb0e421c14392879b0a1e14348e0857f093e31542e6851501fa062c0c188b70a721cec47e4f29837606440fe49218d2a241c8698bf9245e3072404cf2903c6248440492c1101619ec85d8c43035e316c3d791b716c538560c385ce9afb06bc6be4c1b8886306a6bec40922d12af600b8025033d20260f18abf1c2a19d485d81e310122af40f18e150cea42ec6be8c43035e18845b18c57081e43126becd7d1c2a078c311867509e62d8a6bece150cea42ec620c1e3188530fe20083db1bb92fc63d5908c901318840d78675217608240f186850fb6202c89692f10d4635f42fa859f101246cc3b6886310ca219c43590a91d3223a45f88c3f1892311c3368187228e131c8e585ce97e318845f8912118a2061c6894bf1988248842378bf09f2f204c4c64f2983c62afa70ac1e312422afa6c0c8130fed35fe05f80ec9af71374409922c9af31e6493c492183c6248462c8669109e2d8a633c52d011924860d781e318ce2d8c62c8c57081e2482633c1af03c62d8c62c8c43081e253c20281810aae2f3a613ce690bba189488b4c218b0e3152496c92d22fe300637a892c97fb2fc48cc8bf6957b313c61f8b5b1c2a2af25f0cbe1150a101c54f4be18812103c5944b8392524a145424b6b9f1e0bc47da4a87809e069a46cc07909e904fe09f83188d5311145f14639888a10fc5e1447d80a211f2272c4d900ed078e1048a8709ca078c30e868517062dac3548dff168a2e145c081b920f219d4315869f210621ac2cf863911b2131c5bb46a988c21aa25b5cb83150e2dac2724b838d521184499890721a641e45438b4496d708945c046a9950e1aa254bc5d723b639a2543c4e503c6187426e872708162a1c54b87331f623e7c40986751d6618ac34f857f0b3e10fc2228b6b177a30146de8c0922261f3c2638c0d12a212848ba4b6b882611845e246338f5e2da43e7863324b12da63d791ac950f078c54384690c3a1c9c54b8acf887e2fb254bd07924ba4692543c46509ca078c26e873308161c9c7cf8413130310fc2228bc4904f1e7c08e44e589ca2a2c27281e309ba1ccc393840b1f3e107c23091c489cb078c41384e504120b845c244e5881a06bc0f1861d0102077442590d325850b8620681af0c3a1a143d78d7f2106252442591b30c721f3c17084e510c9209e0f1861d09ba209c405873325e208247d8872716fa2a2c0c3921c904f260441384612195209e4c081e309ba1ccc54b8827150d2a5e4c08933120e434c83c8a9708c22d1254bc1e309ba26043998727150f3e7c230841e9303078c980843f16aa19a44278ab89263100c205840d14fd13fe0408d7883c724c433a89812176078c5b5840b0cea42ec9738b6b0cea42ec112846118d61ebc6338c2717fd078e4988675217626048898be11302444c2dc89311d6619d485d862b0d3e15fc97387330d0e13fc04a808f02be38ec0f881e31f3e35ec54382a91ef6118481944ff9302444c4988675217618ac97382090e662a1c23084191f3e080c73b81ab058213fa543c445165524c64c08acf16d224c45fe809b17062a1c1048c01152e1ebc2308419184239dc0dc925324f646ba5c1c09b0c5a1f2c8c592952226108c10488131afa39f4223886106ca0b447cb8f8f181e06e483c8865114e0f741538b8316f6184c7d24c278c26309a1bfc19106fd309e0dc8ddd24f6257447c83dd05524692610c445177530062228b3097d311145ef493196d22604499890721a62fa410486190c5a026c498822f045a0d3c07881ab02d6058c0fe857f019206044a34bfd88d22b3a5f4c933120e434c61340558c5a066402a4bd390c22e361b28f2896d32b3c4c08b8d16d211845fe4b69841206e43d883fb20f2494c222886517a623e4453911307ba31943e782a916d12f862018be8971b2f845c64be988162caa5f0c461159d2e36499890721a641e45ff4acf93024b9c567843f0c5a026c5c6820917d606e43d883fb20f2494c2228865178623e4453911307ba30cc30987cf05522d4a5c6c7cb088a2f0a567d2e7087e11144c08acf0c3218b404d8c01222630845f085a31266241c484891321a642a44608be90cca2e341f8916103f6181c0c0922a971b2f842d18b8d037248c25c6c931069e46842238b8c97c32f845f3493d927a41e2610cc211301309e1f891610356499a610c6190cce1a5448390d3159e41e45f64be9a0f22fa2600cbb717c341e459dc93d12652b3e222809b0c5a1f2c5e24a8787e20fec201916722c126064c08a870cea42ec5624a87930219d485d8acf084611a41048a8716752f6e3d583829677118460088a116752b3e2068621130219d485d8acf041210fc9588c270302061c7248c210f320e0a567c981081a202c2379236955308240c292b093034bac4c08aa9088a2a82554c98125d62aa40d78621081a4c1c54b8e491afe36043cc884b232a))) (q (q (ReplayFast.packedGroup 6 0x13ac0008837094d4036163911f10913f960228fcf8de20a127e5c5bf0b72069a6c8c627033236427d2c791071539461e28e509ebb1b6c38588c7894e231c43d4eb183ea02726b6cd6d1d4f0cfc18c4d6d809e386c19f831e89eb3ac475341d18c3e17a40e884f48ea31d4416e4d6b9ad63f741d0904e9ad70e541cb8fe49a0f35ac6b686609233341c48c91fc9e93188420687cc9e5f203c9784f2987823782775c2b5266d3b8605580d49d833f3c7f082a91f713ac617a830105fe3c42753cea705f60c0c7704ea79fae0be47754de9851a136a6e6c7db0cea202c3fa43dd8f660f722cac595216d1fc633c87db0fe1370e23b808a9a2b044468a82410c9219342bb8607046d36b60d990869b3b215462c4d899eba0eb47a44d7b830e4ac2697c1af15dd34ae33489388bbf19a434a42318462241c2ef4d1584823452689c60f25550e1610d8384904f183c4134c658c323192627c6111a2531263168d2e87b710041ed48018cda429234cc61d21d118de2c486368c6b185486246318a3a1d52109c21311de434c3ec880087fb06e41fe45df81f6162c61086990c6a18c42ef822f2426382a620c58b046130862c586970462241a486c00709ae47ca401d0d311de200c402864112192d9e18f8e1b063128de51b807d16cd307e76081311e5d2ff62fc857697a71e0c31743f787ee11ea5e8c51b1b992ee66108c4283bb01ec0ee43fd8f66420a0eec3fd03b908c647290d301f608c411785e923a903f607e877111f924b6026892c917f012c6f44211a41e0842454d07d0f4a1b4c3d4907c914f16ec94148999f96241a42acc430b26298a342c5bd0f590e161c2817e878f099c1e3462f82261664271c51b0af10d463b487f88423186490383fb11521e2c0dc88bf08f61ec434282110d2a41c434c86350c5e463c43288f9114e20e43e783dd09c61b6438282a910a908461fd847b0f6206e4483890b21a6228c47c922f231e08c48ec83dd0f9e084403083510e0e226244ec1af0b55220e30c8bbd11063032413c6650b9520262df85bd07211f2e28d92270af91eee2c58c088e8b1a248b744b7896e175a38ec0a50e66194a2e7c51b0b2a492a264c51501f648d2112c4091b11078e7588fef05424032045c80901163acc0f18c59099208940f186690c3a1a5448588f917f249045b144ef8f324232264c2251012022c75981e308de35ea07fc66924b603fa25fd15f0b9d089627784c9011631042d18809044a12fa277c80901163acc0f18c591012310404d862d038207f40c0916107e2132404585a3044a078c30c82090cd21a5448389091216434c35688f901fe03240b280f1045617ac44e44c98116202475981e318b208244048c41013618b43e5808b0b46078c30c86690d2a241c48490d30d5a13240c080ff01920594078822b03722fe2264c09b0c5a3ca42d187451a5e07f469c81ab0a1e1424115902b095e03c49248028897f18b404d8419231a458430381bb0a1212bc0d342258116078c11285a31885089640486270116310404d8caf095a46fa045c1e3189a13bc264880903c61c7425f82251aca022c6958c56811712fc40481e30e3a089427784c918ae316c5fc89fb13ee022c5b1471d89de132440481e3097e19d4315869f0afe167c38e839318ae2d8c8e188268e3b315c5e78b6318aa1c7439dc727098e060442944ef83c61cec33a84ee8e4b17f40df90f289931c943dd81e31012132488981e309ba10643998b63080e4142490c2890eda0d3225fc4bf17a51eee404872503c6132488987bb177224825e6c36525c52ee630e8b6323861c9c7488461183924862308441183d1f4626a860a8f7720240f184bf044a3162392c1e30cf21cec277d0bb188513268898bce897f12fc347873b0e4a20240f184c909de3124855907089df078c404868f0e4a1cec25f84c91b5a315a264c61917962f342c6866723c612843498181121623e44618b290e4e13bc6ce84f6897f1a3c39d87250c3220240f186790f7619a434a890b11f2189c26e8619177213243cc89431cd244fc02884bf0d7a41ac94744c9899236c459c47bb83c62024347873b1af619e431381c10b721a2c3dd860b098a422462686190b1a199c349890b1186189c3e8924f09e91cee0f18c591242078c30c8c4117a22ff439d4bd197a22024316809b0c321c940f181c122c207f41f8818117fa313c5e58c490f5e4a925fecbd10c321c940f186670d2a2f3c48490a92306315a39dc73b189d2f463928bfd1026202433c80550962026c30c81e308320a147d18e7d1ef22f4415b8d0316712ff60f18c4d1012026c0e0916107e212c4392867900aa0a1430c81e30cce204c34a8e7d1ef2242c47c8bcf075a1f342f087af05762d92490c92117a7078c62c492183c62024490809b1885248649081e3189922765e7889d18ad251e2db85cd23a623d2490c7250cce186440481e317fa10640fd81811d4e310c31691610376082449081a7009201440278dc317a6251a753c8090e4a2ff420c81fb0302199c30c81e30332310c258828512421a5448486ad01fe03245e949218c32078c4904bfd88ca2ff25e9c0d317a5370e2bf8ea71b852ff639281e317ef2f3c5f9c4411839022e1ff808a8e77340c5f9472583c63164392861d0cd21a5448588f90e7649040f18b628e7719a4392861d0d2a) (ReplayFast.packedGroup 6 0x111c5c986690f0e241c401876d1aea03c446e91a917da0dfc3ea87d70c7a274c4ea89d713a2148c60485830ee20d941689045226e40a423c929320aa3ca444390650f3a436a414d1d523b2453c41451d98c56476c529824723b1476e8ed8675047a2bfc8ea914f182610fc2238bed172647a4401876d23c547a68ea88b917f62d128f1c7e113a6275c6ba80f101f60b4460485790af6197429084d508761aac1c090772119476e31591d98cea1a7a8ead1ad181e33645fc51af97da453c8d78c12a3a7116c57f51cb893e060490551c38b221eec84c8c04a38311445f651ad97f2453c60991ad17da46be22d91a915fd46b62278bf8a34306048b8504f926624248548669209d2c460de8239020a2c448ae504fa09e033c0688b93180a11141118bbd1956444c3cc8d131819466621f917f88d62fb2827d04f0d2d45d606480cf01a22e4c60287690cf6158c3fc849f0f32209a8b7c4c910ad45a62238b92a2cf1c9c5a2515f888a2ef28a7c45d17f210fc2348bec8e9b1d3429348bd9d3222f2257c65d0c9a168c25780df0ac1451610c8bed087e116c5fc4fbb8cf61da491f4e518df639420f1d1451f760abc0f1514584d20aec0f143d9841203ec1ec48058f5e201289cc677095a157a896d2b7063221823cfc79f08123f42367d0df0e961b3c16e51218f5619e4408895f15c61fcc3fa86f50a9e1f7c3b550ef83020e0a874c20924a51d660368758a18b18dc11550b7808207f2855cb6306a6298a852ced1024a39d2843c26304ca0d32392c1bb0e49420e0688ec2a07300541c84d899b120ebc81c4fdb875a3f6a83ec39b1ad541ae0bc906b089a0e3a655c67b0ed24232352c23d0d490a460188291195641a283ac1bd047a33027efc67324193f76533843a8a8719d43ed8dcd2256150c3d492289eb30d8c2484f4d8c3247a48fe4f47837e024c85641d9836610040ec4f418f6a44aa773d0a1152d38ee33890a11c752b0e06d80e30051299e22782dc87c343bc1f049b38b7616f432a8657136528de51b8f39074a3d0251bc3a3075e3e8250eca1d146e020403d8a66943b28745614edf8dde1302059c73d01651a9631586a487d70b7c3b540738bee0fac0394ea78e7a0b32039c27f053601cc30546df8dbe09da727c01b00260282720ce4107560eb41cb8f589c8339041cc83af1fb939067a3839b1e9537fe98b830305e23b7a281c5030e6535b6081883f1115356e14f82769a2b2204446828f00120b2a680c3f9254532a62d386290d3931be123933c9893187c8a74c038c5a134c01480930a112db6091807d1dcd2cf60de820319522c460a58ae1842a08da264c8e521a6082426449478b3e3452455c1bf0472042411b4883813618b433b84ad25c2168c02a85090326134c06c91f6904b07fc92b81fa8fdf1ecc72746cb85da1e4a0c7c1710b921e2c0c788250f41198e3318f4d07323f7a331c3ab072e3d6a302c4d10a190ef61de906a820f113c33181070c0a105c240ccd917bd041e331848108b609149628663082a1814083809b06d246843658c03162230a44558c6e8d9709143658663020e356c68888830302181420a87ee9107026c3168c4903fa06ec6af47ef87e24b142208beb253e30ca3cbcb3108822d4a365c663082e116c04d824506d205b42d38163082a18140788b1d20ea303a332c177043d198e6ad824501360da485681fb037606fc6888d5f02c64b740cb8d6c8c0b1864122809b06d2041c3168d5b1a2218140df81bb1abe19a40b6857f02c603c40e081bd035619fc34989071212242c85488f90cc642ac8c18ae515fe2bdc8d287b120fa1c840c089468cc7429458c4605813618b412281fd0c0a013c1b480dd02c60da4753460588b6117430286b9048a458420a8417013618b40fe8107034e007414d86690cc60da48d0818107e21864332820901fe1a54064890702c6434c078822b0372220a332c6cb0ca644fc285857f0cc91b2e6ff8ae115ba4a8456946659632340457b4663848a458430286eb0dda12043f94605848a458420a841707e2026c31681fd020e0da48d092af050a1814268850d0a121c8438a857f0d964ab434589690cc619943338b6c8d9716fc0d346639bfe42da302c24522c2105420b809b0c5a07f408381a7003a0a6c0bc81770b7e0084142836923424abc59e81811a22356c3f780c90d960c6c46a90770e5a3904285850d0afe051430285ff046e198a365c24522c2105c04d8369234218b40fe8107255e069c01085bf02ee05e43f78415003a0a6c1428b3d0192091404d8369234218b40fe8107255e06048b08d111ab61cb4329850b0a1a15fc0a286050bfe08dc46a826d0cc710541f886cb0f2e149c3cc86610cc618648f787b101fe2b523f7c285048a026c1b491a10c5a041c59e8d111ab60c8c5b3872d0e96143429386d30c0a17fc3ee87970fde1982083c1071ab7098413186c90d82026c1b4872d0ca626ba083cd11048a026c6ad83692342421c06e80d71abe134c62484b10cf2420c89c809b048a357c0df916101ba035c26992dd1a860a6446a8106a16f186494c50ab84121864334923ca0eb2f7c83a8c38a14b18648f65087813609141b481631ab619e402a92dc9c8325a47208652a107026c31685090a1a051439687151a8541f6122809b2289414612090baa09f4c1409d48378db6)) (q (ReplayFast.packedGroup 6 0x85c04f8bbd0882470204fc1d101fa2ab460786690c36442448490a91c2a303404f8c050cee242c4618a530d2e32bc2918bff030201f42ee849f22ce13da34bc1d101fa2ab460786690c36442448490a91c2a1eac606452383a203f45568c0f0cd2186c884890921523854606809f180a242c74c8a53195e2ffc03e83a903a9085e04f8c0503a203f45568c0f0cd2186c8848909215238546068bf9088a2ef45fc8677087e111c5f68b930ed22fc204fc0fd155a303c884890b1d32294c04f81af17522d1204fc1d101fa2ab460786690c36442448490a91c2a303410b809f0f5636ea04fc09f03a203f45568c0f0cd2186c8848909215238546068181030a155c5de43a9881e2d1204fcaff0a5203f45568a5317fe16cc03e809f0752010400343a981fa2ab45298bff00fa14a42d980d1014a398204fca5301a214a42d980fd155a303c884809f03a219a430d89092152385460680e71daa095c29191c0813f294c07e8aad17fe01f400d8013013e001a10bca5301a214a460781d101fa2ab410b8bff0b6601f478f8eb70082027c00d80e6842f074407e8aad0cd2186c8848909215238546068a530c4a19e473491cb1285074607e8aad14a61e6434b8aff035e082410b81d100fa2ffc1d48c0f0cd24424483890921a61ab41158125041a089c606818122e50ea652980fd155a074403e8bff00f2085c34b8aff0f320ea46028897125a423a1d4c20901fa2ab406883a9181a061c30a894d041a127c42b9101099230221d4c0d10cde082407e8aad035e2b8c1c1849f0302482c8b8886310ba0ea411588e1181203c429d85132125074610b869715fe082407e8aad035e1e6452988b1181a0744602866f01a224d45718383093e0604905917110c6234c426885d075208ac0eb88e1181203c430f853b0ee22ffc2899090926b085c34b84d795fe082407e8aad181e442448390d323650746529869715fe085c4588c0d01fa2ab40d78799195e2ffc30f84d703ae06041c181d1181e230c96b44d794a61a5c57f8217116230343cc8caf041203f455681af10963a64869890b24e208ac8848c0901e2303c85a85970706135c8ee80069163082407e8aad035e19b40c3861503ae212c4268e9921a61ab4854890b24e208348b885cd221230240648c05093e303c28d86730b2e158210bc69715fe082407e8aad035e1e6452988b1042e30340c3861503ae212c42690d30d5a08ac094820c842f294c3cc86970afe03f410b8c0f0c4619c434f869d125b204412648b1841203f455681af00fa04cc0968bff0456218c356820d181a085c6578c0f180a46841c1420d8cda061c113420b8cda1ab485482270b9a082c10686e51161246640886a28d2f116c34b42178b26164410b41d18f3203f45568caf0cee0742413c43f17f11dd6121912e8ee303f455684c5099e2ffc30f893e87532174470885b118603f45568771180a32bc5ff861f00fa16241d447718cde0344888469782122fe229cc07b168907465ff807d23fe06040ea81d70f8a0742291c0fd155a19a430d869312121ab42208bbd041e242c74c88f922e206042ab8bff17562d1210bcc05195e2ffa0ffc6790cc1042621f882881fb47548af91d5159e475408480fd20aa294a07ed1d508ce2bfc07e8c0f048e370a084c37f01fa303c315852313a6275c0ff8247042e2bfc0de9075020a2c44084916b03f9085e1238c2083ff03f4607852323aa453c60989d513a2294c2338aff0412444c60681ff01ee03cc07d8c090b2e166c6028bff01a21844250894d0316060c40e8887181a30145ff84a10fc219d4211844717264a4c16882170d363af481342179d9e24b47c241ff841215fc117886710d623a442189670276034460285a10b2e2ffc60484c70207382c31e91fa81fb040c07e8bec820710fc8ea40fda29e304c291857f23aa19a434b890701fa03c46ba8aff021e413c52940fd820603f45f64103a29e304c291857f123103f68898c0d0c1e07fc529914f1826475433485230afe1a5c48588f9121242a446e890721a61a3c23b89d513a21f843b88aff041235d410b822d1006017c31e87d70faa17ac0da81030316204c29c87c9104e1c0c36d90db01fa24d43ba45398f3217243fa87f30cf61d5c29c8c048207183c334885901fe173401c80ab0dca03f440e883d020530866e191d48ee306f411c8cc083ff475456781ff0be7119c57f41ff8246453c60991d50cd2148c2bf8697121242a4356890721a61a3c23b8229041231041168253100630240d585e30eda444c6068771184206040ff85f30c5a458c2be4c21841219a442c80ff22e217343cc80c9019e301424f8fbb17251dc68ea86690a4615fc34b891311820fc482a847a8a47475423b914f1826274c4eb91d9181e19a43b88a53208a2bfc1298209235230843c38bed18121f4c1bf9113181a41c4483890921a635d440190a9045a03c43b69175035641942bd85231daa17cc0cb90b6a0cb470c2c98bfea09f413c82ac357168941168ec8c0f0cd2453c8228c128ee347646078669229e304c3b88aff208b3d34414c46717d91dc68ea91d9181e453c609866908ee08243c387d30ee2204c33d87f70ed245a23b8d14f182647548ec8c0f23522fb4602844717261dc413d80dd17191dc6414820923aa4764607914f1826444c60690711212) (ReplayFast.packedGroup 6 0x8b229cc5231ed20b7c29c804f199a43fc7c683bf0f8a3e0a29cc5391ce6148c7b482df21ca3e1427580330ade1d5c79a822d0ae343947c286e1009637dc87f8f8d072617240bd88cb229a1e843e2878b1f060ecc7c045398a7215be17d8f7e8a73148c7b482df008a1d5c11681511c9e0392291c75707b513de1e88390845b08b476782f11db1132e7b482f11ee912962e48fa8894717247d343f7866a44aa1edc30105d23e2a1d4c1f108410df617782ff1ed108fe3e28f88845b0c0c1778f8a842f0b7c075420b86ae0fda0e8c247011506c60d983da835b1ba4254926d04b106ae1fc92c8821306e43d990c481fb37ac6f383d31b3d032e3ee837c815f19ec3b4881e8157061c2e6409f81fa2ab404f8181030e30340c28bbd17b6303c334855717fe213c5a2409f813e02ac6078675015e2fe4408824b19524bc435192c117fe30342bf859f180a3024263916710a502be07e8aad02122bfc0d78209045a219474c85aa815702bc5fc915f015630340d580af0d1e032c7cb8bec8357032c5f680af17f203f455681d112163a6444e846b15fd032e41380afa35e17cc07e8aad035e0ea44a740ab81fa2ab485380fd155a02ac48585d4815703f455688690156302405783a9228d02be344866901fa2ab430d85cd093e027c4e989d7035e2bfc08880af17fe313c602867b0b32146c2bc8577021a15842af87170bf2037c06c876511aa436433040af813e03f455681af15fe04442f581ab0b3a42cc8a2876d046e08fc5fc80af2332304a057c8990ba902ae07e8aad01562fe410b84a5182602bc4348d130cd203f4556861b0b9a1b942db867f013e048c4ea89d1228e075c019879b0f824bb42078839120e132c26688ef010e20bc3b788fe8157129460980af01fa2ab42d580fd155a175448486ad120e23bc334861b10d217340558039041a19042f240ab81fa2ab40d881ad121221a468986690c36173424f8bff09461b9404f89d513a202ac602820b094e168c06488c50ac620543b480cb1725129607e8aad094a20345fc889d087e45fc57f44a5815e2ffc4348d130f3219a407e8aad0c36173424f81d109461b942918c050b0612940558e9f08ba10345fc40ab8b062424356890711ca03f455685e9035a06c49198571015613da291c7db2231128e07e8aad013e18fc2898515180a19ec2d185610192427c10640af8cd203f4556861b10d2173424f8d130f3216dc33f8c4f098e161c602910912121ab4057863f044e03247dd8b93088e110c5fc8bed08a6304c3d78839042f06bc8e940af81fa2ab42c3910912121ab448388e5098e19a430d88690b9a128c68986e50b6e19fc2b7932f042e02ac27b81ad1d3e1f0441c40ab815602bc10644f78b6e19a433f809f024603f455689d513a2207441e84f70a7223f43c485228a7319a433f873f0a4722dc104810089ef186c33f8709020206bc41c421780b206c40eb41d181fa1754556409f81fa2ab410b895312821754607894b21522524477809f0afe074431084f70a4630344af842d1016093460991fd1051148e3368e1489ef19d404f857f0a45085e0e880fd155a294c31084f7181a19b40c388eb1c2a2bfc47986b5042e2fe422f859489ef14e4607809f0afe074427b895e8b2b36f41d487cc89ef03f45568811101613dc5fc453981fa2ab4310809f0afe074452986690b2616443dd85d517fe301428d85cf121242a470a8c0d0c4a12b489c8ced0b2913de6de8f48842f10348f585aa813f085c5fc80fd155a13dc04f81d1087e2fb44058c131c9217ca27bca5301fa2ab429c807d17fe1a5c5de84f70302061c2ab8c0c89ef1a5c5de80fd155a188452984f7180a034410b8bf9013e074421f8bed0cea263440f8c0d0eae200431f91e48d2f085c2228bf88a73085c5fc915f042e2fe407e8aad081a188427b8c050cde027c0e8853903aa2134854843f1c2a2fb44c68c0c8a7303f45568181030e2f6c60644f7842e2fe404f81d101fa2ab4529908f17fe187c03e84f7181a188c6748c09098e10342228bbd0a7231240ea81810ad2127c27890bd12a247aa29cc0fd155a2ffc2638a5300fa187c04f8851217a13c424f87ab15c513de52980fd155a027c8478bff00fa187c10b8bf903a219b40c38e1511e61ad420681d4842f027c07e8aad14a6085c5f6820f09ee14e434b8c091022423c5ff807d0ee2090c57f81af24e218dc90b87c307b11dc640881d101fa2ab452992f1181a19b470a88f1217a46045a246978ce6165c291c81103a2294c07e8aad12be1a8c606824311d62bfa27bc21717da083c04f81d101fa2ab45298c0509ae303431184f710ae434c3ba91b315fd13de1079171088206045ed8bbc89af061c30a8800842f135c2288aff0a72085c52980fd155a07444758c0d013e13dc432886711863a6442185228a7303f43108aac8a4703f455681af03ae0604111856925c204e424f8bff01e203ec2789201181113de04f8a5301fa2ab40e888eb181a19c43118209035e49c41158c0901e2165c84c890d2169135e52980fd155a07442288aff11d6303410481af013e301406884d717fe187c03e91770ce2188c0c08e3b21fa435a26bc45115fe294c60280fd155a07444758c0d013e19c4311821709ae30242cd88110d39135e06884c9108243d210bc0fd155a14e4529409f89ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f542c78a4c91e341f44784ad98dda1eb2567cd8907460e841d28f4a92230a2c88f8910886f1d041f2911f059510d621b84348c13354c78540738c1201ca019c0331eb920de01988368c6718643194977807e25da07ac02d01e9243e171890e83b318840ec48ff88a623fa0d6c03f035902ae30a80aa955b056c75846cb8dc61b2a173c2f71dd502ce17380b282f71b940bd4a6d95b20422520c0451e51282e1888cba940b0c5c66a49d7818a44d24d8cb41021122a633d88a8935b06cc6ec44bf8c2612fa3bbc7af1a31199e33387768f971a243e547ef83721fba498c93117c1262e0e980888ebb1cf4466892f0eb925de37492d304b124ae02783bf21fd249e0048003193241a2417c9271256443c8718c8b000609e2157cfe1055e3ee225bc677096d0aae155882f21160afc15e8e96905f0aac7498ffd0582400a155c2ab105e0a9c1548eaa905f0aac74d82af20690aae15282ad05563a8234bc697105e3b0415282ad1fa91a5e4bb869705620ae47ff49779f723edc15f8fbc905f0a74151882e8b07160c5364951850243fc35d801305b9253e1ad91271091243e3a084250591062e0d38029037e243a066c66d019a062c11347858cea08c635188b10c560932084ca4114a628140848785129e114c118494f8f0a04245298a0512a211dc118c08b141a25dc4a7823092a31e145208a53159e28323c2c10914820b843c2867513fa204466c8e8925e21e6422693248f0b294c3c281b907f628446e1895d12ee0d5c4d84785948217d6230809e85c311a452041218bea44aa084ca4108d22bac5568a0b1482294c1148a05141a28443c2820702421a6c5748a010c3a0b844c5824712ee03ec08489d6824329045568a0d0f0a081c5758a110cea294c0908a0105c2262c637862b1162111c2d680af044904865068a530452281400c8023003e423c4d689511406039c09080fb21052bae50589fc95d326b44e8824c955b2ab45298a411422119449ec933127a027a556ca53148247344ebc46113ad282e5208a5308ee282c5568a4108a62842505cae914821f845298a0d0cea336412587f5125a262c4bb879911d6282a574c811141a2904229847714a62b3e5088aada39a11848d64a99a39a027a47ac7b1036623d2549c7e9079d2a464a183c50bad2a3e30c818723cd193e326865f0c9d294e4cf8467148324344f54a3f84964b123c2c687093a16ec33a8784845f08241174a17847e3e524eac1871a012746316849909362d7428348ff8d1623fa486c90d13a2275430c91a90bbe284448390d3245e116404f49d1941a243466c890d0846262c4e88a111746275622d899e93a7336449649d18cea1a1c47fc45f11fd24d633c84990032009c49a85d6931b406c17a8fc492a325dc4d68a0c929f162c4bb493f847206f48b04935924a250a496c4990032009c2b48ae3124b1eac0cf490d887e27f247fc7db0be523ee12085a4912b22546ff48f19ad63f6c1d28d6a914f06cc93091aa8bb71f843468219114d132e31385da87b70f6c26548e58412488c93348e18cae194430548d38c8a191c95648cb8c9a249245bc67912851a76339869c8f8306bc3e048b18cea1a7244ecf6104463c6a0edc61103b6313a44cc1271cb521e61e0931522390a0e8cd828284b7096c386913090bb0ffc3938b68903719ec3a2436f8f660dbc8d54801846e1974736422590c2116c42e822515da218423b881119b2092c02e88010c46206c51f8a8f170e06bc10481850c4210248ca884b109a434c356927122e22e446748b8e9037336423b805d0c46092c400867515322e2c8f088291736114c5da43f3901634ca112c85d10362bb4112808b19b2027c0dc83f31531206e40d885d10c2204411284dd08ba2ed45768879147e2db4547487990224bc4902884b10f2285c9108a6e90f30894902884b0a224afc2278a9090bb115443048518e663f047d84801849a4484400482f853e40d2065c7a501950fce3d8882e86df39940d9836f07e5176e0cd85da909f1054926483d87f643a2417d1b7164520a60d78c3e904f06e493d83dc844b089440dccd910c1203e46d853e8d4306f40878236844b089443045438f3a1e6c47d4225844a18a4897422595260894520912f1022188c5d081871e864c348ee8ae91cf90896112845b15d5089633a81af10362e944078f2f0d424b045d085f5173e08942a18b88903706bc8e7844f172918ee31b88390c7649c240ac20922de45c2400c24d08ee017230fc61f21c11fc607d8589098e06bc90c8c488f83187c03e92168f77103433f4791903637a21dec79107791e867be82b91ecd1e268aa8f988f03026c8b08f4703f606ec9774771880229123b7c781228d1c263d587f08d2f400c15a8ffc8cff082430a8d7a83bb06cc0ee45f38046009c10f88a68bcb1eac33c85570bba309c9349039079916ae040818710f1167697a92ff0fe5165612592c683b720b40ed457184124ac22b6c4fb0e5d14e60268e78859f02c42b68d6d059d063e370818e8a47189c4a1423f85e2148c3ab82df1ed214e426e85951f0a08fc7c1822d00960bec7bf857121fe0efc79a423f8eae148c7b4859d1f1a0b7c1168cbb047d15c665d8f89007a15c22cec2df0df64474025822c82f700f40bd45958a463da42b7c2df21c914e62918f690eae0b7c29c8f891976) (ReplayFast.packedGroup 6 0x21c69640f59c9e034495d8cd2808700c40218b7e810f021c01880831b8e03d46e785051722029207ac087012e09a432a85f90afe03d46e0831906360d246828577025e33b44448dda869300c4020808704ab020c6e38b911c0503d62bf809705be00c42dc92731b9600fc37483ab04f221d4466808701ea2e6c32a864700820c5405c842a81eb15fc6e586550bf2191c2bb822319a60c546eb855f0a5e129c26e8b86810f021c6ac8269012e00c40ad8318810f1b7c01840598cae191c3fc40318692021c07a8dcf19360f94682812d00b217e432a857704aa00c43738a35147221d42c39096810f025c04383651b810f9664d80871b820cbc6cd82a100620f9207ac0871b82326c01880f5065e366c15083e481eb03d40438dc104aa025c16f86550bf212ec1a484c31b9615cc26e856d0b6115ce32a85f912ee14a42d7856d866a15f2261c6550bf213ec377856d0b621c3c2be44bb810e2e2c6e0434999360a846cd8087065a370207acc9b012e09a46e984bb09da03d41a48dce8977374c64d803105761b9c43b89030dba12ec65b8dda8977021c19a8dc087cb1b9c436914307c90d2625d8320810f326c018809705be0acc373886f1122021c36a8dce810f326c1a7808709ba21cc3998dd2810f326c01882b30dce21d441a834f012e09a42618d050692334c18e8131010e016c6cd8b6d0e6e374a1a4cc9b056600c43738875106a130c6828255028a0d2438585731ba6326c01882b30dce21b48a180831b8e376c9848d9b00e20f9c670470b812e0b7c51d4349856600c43738875106a130c6828877120621b48a186dd196e376c1a4870b1b352db604b82df19a60d2499c8dda90e7025c13480f509760c7212ac25510e6326a51dc5290aa225dc6e548739b8221cc6e7813700620acc373886f1122025c16f835c90e721cc6f144bb8b7213742758dcb0a9e12ea12ac2771bc621cc12a46e7812e0b7c3734255993600c404b82df04aa28ec373d06904e21b9c36e83931bbe2b646e94a3b9b9e21b48a183e51a0a04b451d43e5866e0cbc6ed83e51b352d763878b9490e71a6c6ac427786ca025a12acc9b0bf217bc15d82a11ba6366c399871504a903d62dc8872812f025c59182ff19a62dbc64d8031174a2db43738b8f01ea09dc4368875228620d45ae805b0e16374c399836b09ba048c0434b6f812e2e945c78b2305fe2dbc6694097974a2e3c04b8dd30576326c1b5815119a60bfc4304097974a2e3c32c86550b7616fc399902b06d60cb46cd82a1193602440a48151012e477a5d5caad1ab100ce2758032974b2e3c0418ba51b8d2db66ef8b6d0fd2378a5d2c4891ab12db65b68ba495b316f42dc8ad89753061c5ee4ba5971e020c6e38de3091621825cfcd2d1737088c6694b9183ea35625c7cb8f1b8103d61c983b101ea34b25c7c2f5171e374c15a8b22971f0bd45c792f71b352e3e17a80831b8e2c8c1598c9b07ce32c2041c0831b820bd41588b8f10de22445c84b958b7a16ec37592749723370423c835a971f020c6e082b105ea0e841388273171e1b8c6eb4b8f8b7200fc01b8dcb0c02334a5c5c1611ab1020e0418b5d865a366a518c0410bf217bc051809d02a6141a439c4dd09d613b46e592471b9d130e02c812b010d11f61a48dda874f1a6c2d9428b9722374a07ac0491f95020e1d0829f0b722e2c43a883501ea1ba437186e70dba372c6eb8ddf1ba618049398cd3193600dc02d8b5d010e020c26e81d308fa34b207ac4c306660a7c5c58875106a03d46e5803f074e334c14583d31b8a099c2618b891936016c5c780b90b7a0f442df839107e209a42fe85ef1b8211e417a8a3116460c6c2aa80e7009234b4100844f03a62a1236fc14f1ab1130e5c5828b07a637142de83d10b7e0e44211887309861b7c6e0847905ea112a36fc29f171603d46e5803f1a0a1b7c19a8dda85172e2c4369143053e0a2a518cc9b1b9617e42f78dcf0a1213a409b8a30971f048c0a2808709d2373a145c84905161c340308ddb069634121d3cb8f074d2e4e1118d2c971f16e42df82231a5a010c4c5c1a1097b07ac6ac43a7971603d46e5803f10ea20d4881829f1936016c5ae80871ab2326c2748dcf16ba032401f82690b720bfc08d8161066629bc68284a11dc1046e18c8b2281eb21dc4818875106a0a7c2dc85bf1316334c01b80f502360e9c64d411b8b7249cc6e98707097a046c26e8728823719542dc8647023512f632b85b90c8e13f425e92430a9e1fe21d3c05b16ba0e9c0418d2d039e06825aec12516b903d614f804700a2326c696805b03a60e9c07a8b5d826234141998dc08237046c25e498b90ee240c43a8835053e16e40268b8f1ba649cc76f8c9b09ba00c402d80891316073c5ae8d2c97231f146ef4b8f8b720134383872909ba1f149218dde97172e2c14f85b90dd21b8c6e58dd70c02334c17f933e9717356c01580310076326c6968b7f96fe35625c4c0410b7616fc05c9264970f16b48638dce96ff16e42df81eb03412db618082e91bad2d762dc85bf25352d1669881d3193d0e9e1508031074e074c5bf8d5a96832d045a282fb05c63c025a2c2f916832d0418182f11de92d0678882ef203d2c4620583fb15a92bfe2c98c5e8a6b2bfc78d905b0a6a417257fcaff20c214c47934aff8a5e14dc7904aeb9886163c5314ae997ae)) (q (ReplayFast.packedGroup 6 0x323415e908080170b940568393084a088c0058d3708f200ac6a491410bb100ae21286590192195c162836d0876088c0058d3708f20f1c1e582e5015a0d3c690802b0e021c3c38c8d411a520afc1e9900c80571e642dc81a500560c7c5cb805d10b209245cc402b8b7a16ec430912d04fa49d418f400b8056088c00583471a5100ae21286590192195c162836d0876088c0308cfd024e195406382e5015a002c69482c71a42443c447888d120a222c41f9103110e20cc2fc8d490afa1d041af84771a9a0f9c015805700da04041678c8d045234fc01684750d361ff41288149039e350404284dd0e6500ae1f38d4d024e098c17280ad0b7616fc0148ce10056350406a85291326245c1608d3f191a057434d85ae80c3088c00583451a51002e11182e5084a02b4163888722660a24162834f001635249848c8d00c234840fa834d046a051a005c00b00c311fc690400b8726109417280ad058e221c44d913300160f4403081230262049c6468cfd1a4207d4882400b86e20dcc00586b10525018621282c7111620fc32b8659058a0db421d834b19fa0184080822908ea201c6a64147828e09320d2c5bd0b7649da0a4c7410bb21c0c44689050ee503d688782c6812f00dc158827081070afc1ad404784463232021c03105ca02b41c98cb9191a1d042ec83b908f224544438ca3024e226c212878b191229241a28c9680770d14063403181ea010c01d8dc10062360c13086570c8e011c6eb82fb0106371c23c886104fa1fe41dd80970292374c15f8b62829333d438a89b2827f195c3239340808f011c0188a051b0503d66ac80311b06011c32b8647140a25aa041c047008600c46c186570c8e0f0450287f8808f00c46c18047008a16e42df898b173d011e6698c9b00763704098804708ee0be402180311b0603d418f813f1b8e2e7c1e28ddf010600ec6e082bd0062360c13e803b1b8233b489d8ddb1b362514984413f99a600c46c18043077e2e4a07ac03b1b8200c46c18b2305820a9c15e8dd31b36371c378871508222eb488e40478076370466982f9008600c46c1804704f62182023c5b90b7e011c0d08b9e812f371c6e2803b1b8217ec2fe8d9b07de0a941e98b38808f334c5c9803b1b82334c17c8861063e12f40188d83008600ec6e082f9077e371c23c88610cae19641dc843b1b8a32042dc85fd0bde326c1018131057a2d245178b5f0852109c1238b610ed236d45ad8dcb0a5a023443e40438062360c2dc85bf150e16fc2de86570cb2010c21d838d07a20f7c22683ed1b362e7c01d8dc11b8e11e415280311b064a9c6eb82fb008e3f946e98707129d011e0188d83009600ec6e08dc708f216e42df8c9b008e069469681d307462a7a023c5b90b7e17f42f781a70401010e2de85bf071e37140188d830b72010c1ca839b008e371a021c09719a603d464d80311b06012c01d8dc11f9e374c160804281eb00c46c192a700963f9407a8dc70062360c6f0828a81eb00c46c186570c8e29043fc40978062360c5c980878b7216fc5434047a642377a021cdd300f200c46c185f90bde44fc6e5850d09d62caa01dc0311b0600ec18986570c8e1fe40188d8300760c446698e51172500ee0188d83007633346968df7173500ee6ef803b0062360c0278ddf125644746e386f1010500ee0188d831a5a00ec6e98cbb173500ee69680311b06010c6e390e51b96172401d8c9b005e17e42fe85ef0e4213ac2868047039e07f4244808719a6012c50290ff1bae0e4c1d9818f1b89021e2dc8ba10caa191c06480d318ba15840b0836a808f17e42f7803b0e42143464d8dcb09d619542dc8647143a35640aa816119a6373c2b0853118b9010e01d8d2d0bfa17bc1f882010076326c0e980311b0616e48728dcb0b922b2a01dc0431b8e00c46c180471ca2377c01d8c9501071f146e9403b8062360c0238e510075011e0188d831a5a011c1888b9a808f010c6e380311b06318464a86fb0515010e0188d83008a195c3238f29038a00c46c180451e5200ee32b864706261fe2018c031008634b2018cd59008e341401d80871ba600c41968d9b05461c1c03092d50dcd00c60418dc7006207d40238d050076021c6e9809704d2370418c82b50082053c373886d228614cc4c78d9a808f021c01880970106371c1348069008e35640fa80f514620c6207ac0831b8e00c40fa8dcb04d2025c09f8069010e374c16f85bd0b7617e42fd8aad014a28c400b84dd19a60cdc197871f1b360a8c4bb853720ee375a023c0831b8e00c407a8ddf00d200ec2dc8047248613745d580871ba61b746e082b50dce21dc18e89031b3632dc23e413f829204fa07ac03101ea09540a38d5884ab03d404b82df0076021c6e986dd076209e443a88cd0062095413b8dcb02f6139c6e7815d1ab109de01880970cb219542dd85bf008e0c746cd826300da357c8ef425584ee03d604b82df0076021c6e986dd076209e4436914301ea372c1f282551b350c760438dd30e0e0a8c018804710ee240c4369143012e09a42dc8b751a0a0c7426084dd06910c7636086f517120c7212ac0871ba61c1c151825516ea341212ac031008e09521f2c031008e020c6e3806d172202721a4c6dd05461c1c39440f5812e0b7c01d80871ba61b741d8827910ea233401885c90f8e05ec26e85290b7203d453740878086) (ReplayFast.packedGroup 6 0x286c83c8a128cd719ac61c4789887e2c123b9c5150eab315c3aa878916311d563c8851518ae1dcc0e88a6f0eaa027c41e835716f91e4628a879116321e2462b479198ae31e4499890721a608248c78755013d1e3e1c090768ee71dcc3778789887e119c61a47738dde2b2c3b98b18806f00dc5d74773887e30d43b984b3013d1dce2328c7d11422df2259c2090f6206cc22284b3231d1d5621f846118691bbe28a8c568ddb111c11245218a421d5228ac44f0a290ffe1ff8b688dab065c15845158a2a117c63e86ef19b231e43768c348a2b1bbc28a8c35163233648d48c788a2b1bbc66c845d18f630dc36a8b1a8993034433785150992203a377c44f0ddd1dbe433884302711bbe22d8c3515961bbc22e8c7c8e733c9c1788f048e5b36a42d7470b9d320772324c6490cb61fd20d4c85b1d3206a2377cba316311bb622b86e78cd224e404f46df91b207ea36ad1a918f91b0604d872e8d6319ec3b48e2489df13bc93c46af81c637222bec57d021119ce06c9188814f1004053465f965e1462259c43f0965193633a891885470a8c74945dda22e2a422ecc791051a1efa2ddc24b174d15b6339874482374adc08d410d821a146c2b6458d8c4e07c4773458796622cac2c68b2c8a5b2634174852c8aeb1e3c3df4395872a0e8c7ad4573853615b6008801b01d914ce3f0843a87cf14cc1f390228a670b8c17c8f048a5b26341718fd289ef110c5a944c389860ba417a8f7e89873dac1718f688983375494882e31fb112f624d849d0aea042225dc4bb097a0b8c17d8fc8897b3f5c1788fbe89770bd41808d6888fb11f478482fb1e2d11f618182f9206d11d605e8937086f1d443fb4433817a0b720b4c0c102d110ae05e8a66885319e43ee87a30fe9109e10481af0ede0832202c68121710fb695a82f905c63c0a1f3c2ef1e2907fe2dc81fe87cb06340c28ab4878f189c1d643b7847e3e2a1a8c35116690ec640892c0875b19e414543a18cf217721c8c93317d50e3e0c38a9c82fb00540be884686bb008400a80e486b706bc2024351a3522b4a1a5d1c905b90d261a781370256307a19ec3c125fd0a7e14f87a11ef50a7e19e8f9f053e3dca19ec2a3055a3dba090c12122450cbe207867e863b25ec93542f78896439c75342cf84ee258a142c2f7050a0b3c25582e4850b0a1417bc31d072a0bdc1d083a51eda39447cd431d9f321e241cc839b1e7239447d042f79f320e8c79b42eb8cbe19349664117822e426a172c2e51ede0eac79c42e587420e8c79942cf859e0eb41d28f6e859f3e841d08f76858f19ec1a84285850a28dc87b801504a90a160278e450d7a0a12052c41701490ac6122809503f50a560c390a3228d0a4e24f8fba840308040fd81bd04a50a2e94390fe84ef3a644d6818103b109c63b2856684d32b8c864838284ab0eec6f040398dc200e42534249885a12344af4235846a432c5424235a1964a120fec31321c9071635c8b78834b02b415082eb086d05760c692d0829319d469141478de21cb209fc67b0ac102166d28aa28107004c4ab40618dde1bb44a1405da2ba07f201bcca9049900d620982008017002c0188037006a01743f483cf079a16f42df843107be0e4201ac035006e0be41a780c906462c8a02ec2231a99011e27e91f4806f0be40058031006a2c8c18686470cae4d0404186470cae002c018803516460c343fc87990fee11e45b185b910222e045be822310b100d601a800b006217e42fd803700c20a9c09f808500ba0c3438f8c95008d0216030829d010904fe030829d010a0184152813f0105018601b806082031ce489e40d58caa16e43238f91221613ec2b2405d84ca16f42dd874b0dee1b4a01bc00b067200c201ac00b006200dc1118d25006a0a740804035806e00d41118d2505ee035467e839304e221bc448805c82030cf469440d580160d0c0184097855214ca02ec12706b900de005803104ca1d3c02e8343067a018417c8223006d020e1118d3680bb16f42dd870f0de21b4a01bccfd1a82049c685402b8d2e2c8a005c0370016099c015822300ba0eec6a5805916ba1f146a0405d806e0fc401582e5072634941e7809710da353488787e91a8a02cc1a58cfc806f002c01b82231a4a0ecc69b403784d200ac17282c5069e03241c98319006e221c871933f053a0d1c030403780160b9405685bd0b7e0b1c211839104464a2c2088d36806b00dc01a8d2480871f1472a400b8016010a015c00b0056010e1118d348057017401582231a9100ae015804300c3088c694404385ca018423c80ad0bb2443c4478083110e44cc06a827b07760b141529309145628cc091813500ae088c6a58d4100860a5469f40d585ca088c6a68861090e3482030c061010b088c692406180560e4c005808500c20fc402e408585ca02b470c8da31b16176414e843280c30b9401b806110da025c138829d1b4d018617280ad0b7a16fc8a1910f0bb238b46dc82b119f20b1c357842309ee2122015c02b08f20176111800b05ca02b41c98d351a9234dc2ec83b3076e221c6928d4b21c6224a015c00b05ca02b40158715044634d46a48d410bb2443c447808306b634dc15a83b31a4900ae111800b05ca02b42de85bf1a6a35242ec910f111e00ac016c3ed072100ae227800b1a6a0de416282e5069e032489683b3053634dc1a2806d19fa))) (q (q (ReplayFast.packedGroup 6 0x1dcc336899b133e1f8433a85a10dda184c16387690f3249e44a590a90b96127c2af85630a3e038c601428f806e1dcc0e5805d144e096c309828f15c9096e0e5805d08162b92117c1cb00ba1e240e5805d006e1dcc2228999133a29f4230822e80bb096c1bc8eb314da251c33a905108ce00dc3b9823d0c561a7c24a805d184a318c62f820f0fb221f48fe449587e2102c4d788f480bb096c1bc8eb314da251c33a905108ce00dc3b98613047a18ac34f857f0d42081c10a805d0fb247f45b4896116e21c9c2028b7680bb279c6178c2b16aa1cec02e437988ce228412d849508ce00dc3b9823d087e0de461289e513d2225c2368c2b16aa027c1ab86ed05be065224ac3fb07f311b404f437988ce00dc3b98613087e2d54147c3570e4e430a12dc4670b4e10fc01b8773088a27944f4846d045f040c04f41cb845e072c21f8473160908be16b81cb88d2119c59041c9841225748d18d8f08f606d40db879b0f3a22e445d88ef100635d435691fb0e0603cc06687d711f9019e10288270e1a377447c87af0c261f343e788770f3a0aa424a806704b62204147419581a219b430987af2182430c23d879b117222ec47786ad11ba22d440286410c7a1b5c42991708207061c206866d020610fc30987af07f248840d98dad10961ad43bb878312c6228c4aa88b5100a0f743e787d70e060aa426f8542820720ec2f58fd0806f00dc889844502061f720b3c80b0f09040e2fa81670ce200dc8ce81032226188c1fd81c90412111483c81b9137626fc5268bd710c6219422388e50cde034446e88f908d206043548e690ad208141fe8799093e18f43ea89ac82cf059c01b911308ee07240e8883282cf17d4091810308ce00dc88987b107f611a435486ed05be1f1c10484451bba081490283fd137626fc5ea8bd715d223e446d87d50c3a03448e887ce82071f8401b810325c232bc2d0908f032627443f484ad227219746494103832a00dc25b87e1222616e40b381c9088a27044de8bd50ada2f64263858901f608bc433886b11d2259c08141c988ce00dc88987c6832b00dc75991131065059e01b8167013e119488986a882cf1bb40b383fb08ce00dc88986710ed21f1c2228ddd17aa23e430e84ee82cf1f8401b91130d52202c5094037839610341bc843f1326072458285f50e12072c20683791326072427f8b130cde00dc21f8b0513362f6c0ca819d030219c431187ab128624b44c386ed01924b740b34709839610341bc8993039213fc589866f006e2f6c338843f160a188c0c08a2701a2261c2fa44ff839610341bc8993039210fc45e8b048393072c21f86710c46119c0e490510e11072627f81cb06f210fc2338c2b0cde279c20686710c4600dc3d58943093e2f6c0c0892d0b721a1c52e80d112f64b9c2588987013e0724065919711aa25ac37649878362216c4b19159044d25ee03e858f244a075227fc1cb087e00dc3d586230ce232bc27f8709a5ce13cc5aa437983961884206803717b6060423b83790e1215c45904379806e25ec1a6c46705ad072e0e5840b1515072e23b803717b606042d38a7d033a1eac3848ad1087e2ae445e86710c46250c8469269158e286c4c38195125a16e434386ed069a027c065837903950d364c38205104e43a43b68289069e4b741a64a1b94fa093450f8149102a2b2245ec0370f5632ac37647098e1222f22d3c43f08ce2ae227fc2190b4d00de23b867109fe20bc01b880b088a2a8c57b8be3081a264a27fc44525f210345ea882f15ee264c5f18469178a13fc5994a13a59e1bb2417c46713010bb6176882e902b161440a487990f243fa148c2a1052109c633d827080e717f403946d5882e1b52090c80b024100e629b80388763092c1d840ab8cda02aa173c6dd05cd12de31384b693ab170476b478189321e02392c6030e4923d611c8b3c823312f408c479f8c4223d20c4c1890f3d1f062c487c09133290c852812b113126b62a086d70bc1264e31082091c921e6487792b0931b049c7354035838200d24c5c1b91d5241e24bdc7ab1b991c26405895f0f561c242a78ae28b4f1f842dc86870f5636842a48ae282cf0d9471482d111c6169c5c683b90a66059c048821c83c7078c00344ad8ce216e4343908f095a01542d090cd017e300a1c2c193070925de0c08bda917b1eac5718bdb033a19d44058709006e49a20e5c7e1039622f23e8c6890f7a1f4202ec1bd0472041402e457d893612742be496ba0ee36822b6d25f043a15b21a6c2d1069912de0cc84b692af110457b494f97be110461c46a184721a824a2c577021124665f7891788822efa48ac10925b924163cc864e8217042c96e8d5f04f62e3246cc511187108163d98204917b465c83b48a1887e2972449cd03176d223e0cb888e912306fc0478202911f09ec1e7488d8cf632b20ebc1d702660832445d25122b522262cb91d687f321cc1fc88bc90fb10144b042d7887e30f20e5c1cb12b6087416b48778f661a0c83c81b921a121ce30a89d490db1dec26d46118c223eba429c5c90a81211e33d87db233e1fdc3fa87611c1e3d02421c4c70b02214a41fc47725d120b6329811a8f0719b48a3882d0155136e89587630f6913262c284c8837700740dd84da8ef71e0c084877a90671114526480f887e111452347dd887e2f123e3c44515ed1e862208af48f23) (ReplayFast.packedGroup 6 0x31da1afc03713e5070e0e18ae085fb126c24e8944824f1d9c26d41018dc20bf4093810121f20d7a0f4c06d03d210540fc90328023004400d80e4895b02f418584e0894b1f6c967406f806e298a035c06b00dd1256894809688f70b7c072417f82fe45721abc04506ae14142d880a100d22f42223c7f70c964852222c65b22a510fe01b8b62882700dc62c41478e2a051a206c01914da039a051c01b0026028a203c045131d0d764ad83ee80b71ba401f82a100b613a44638a3280d301a41ae43578a0a0d5a1a6c34d07f7164457f43b58b0629aa1c0c7070e52240c68a43798dee0c4c630435d829602821abc70f10e10d365348a6a85af1bd490d42d585be0daa168c511013d0a3e237809e845f3b1476985c91db50856571854f0859082e0458b0283ef0d7494d41f585be42343fc87510975072613a90ff009e07ea087c2df021d06562cc851b253a1d120b9cc430942313208ec037019e034c530410f89ea4adc5e4910c821712b40c992e0820746ac0d8896280cf0b54190405d880e482201bc05d006e3ad421f806708c2040c5824037806e019c2309300820711b4033c43f00cd032e3cc87ab151e1dca033c09f00ba1ec40d980cb045e027c02e87b10366019c065c93315de36b448540678f620174206803708ee019c61d844502062f0c6d6877312c622d43e988132291019e02e84b3081a00dc23b8467163e11140818af51f2e1dca02ec43f00ce11bc02e4067819624f403340cb823a043c582405d80ce047402e840b0cd2065408e805d081610fc5ab405d88ee4ba403381730c3210fc499890721a641e408e810b1226230448588f900ba00dc23b8813187a200c6ba92790c6611ec3b680f10f320d3c84387f316aa27ac04f87670ec60aa420980cb0da60a5c8034173823a043c3c4411d907e017408591130ee6118403389331226230448588f9120e434c30c810f006e07443f0911305a2118423b8b1108f60d3c2348813023a094c0b987670ec6027c3d890bf03921f3c3cc81f503ee1c8439a864f135614cc649838107661b4c5c686010c09072623b8813015e1f8488987b1217e1f3c3cc87210e6a223c327862d1a22026c6008533192618143c7417385a22f343f988cb219e14ca08ec47710263e8c08e90bf24f22c0208ec7990c9e1fcc29983b3076a0c647a186010949042e21f8445178a11840338933120e434c0e8810f0f8d019e01b843f00ce102c8c5846116a5019e21f80371872118410a84770416047402e817306fe111c4309113013e0d94168803700ce08144138a09140e042a08ec05d02e6444c105821508c2047401b8a51139627345a181c91815047601b8067023a20f2085c10b1241085610a843f045f00dc2348c38842b082c2238445087e017401b84771876464c5d987e10c2611841688c11252a462c83c898b10ca0db447c82d70875082e0878037163905ce01b8be8821f0174117810f051e0e4c10584671266244c460890b11f2241c47788a30cd23d3430c87fd006e11dc2368173166e085452741738f5e1ff423b83fb116a42fc3e7847b100a1f5c3ea87990db21c0c32786a1145a0aa40b942d7920a42fa147c6190cd23d34233820b1266242c47c87fd006e11dc222880f164e0856350840b1af2193a105c82f2226111c23383f908ee218449989131182242c47c890911ba241c47786691e9a18643d783fb116a42fc3e7880517f618f43e987d70faa1e6438189a713522d4416386d70a862d342c99150832b3d345aa417392e225bc0b98a4e821f08bc02e846d021d0476537835716f5043e22387af0ffa06f401b8477032a08e408284670d42043c10a843f0c7241ec3278beb13c6277c88983650f320fec8ae8c3316a6058c33680e11fa230a40c0811d2362308a0cac03708ce10fc31c907b14b62fac8898c3316a6184c1fd803713c227743d783570416065486088b918521e6447782c70fa647ea12fc799058d096e40988ca845f11cc1a6418f807a063a0d5d269064501760d5822f00ba19a47a68ab8845f00dc23b846704a21184117808b14f908be0d589331226230448390d30c32119c02e879117f629dc6818a80839739dc7bd82a11edd01768e2805d035624cc48390d3039611940e8d079013d072e02e81ab1266241c869907908c22aba0d5c037159901768e2846714f900de01b847700ba072c0e887730f76471401b805d0ee608bc01b847700ba072c0e8877304b62b440d585f484b700dc02e87730c2611946e6809f0f32471a0e5c25b114201740e58037087e096c3b989e513d22d5420581c986ae072212dc05d039600dc3b9822f8bea019e2db820907f608143f783fd107a1cfc3c6806683971bb402e8229045e202c0e586750d0e1f6c2f9825b1b9a1fdc3d487a5087e279c436425b83962602117c2d70397072c205822f08ca2e12117c1cb07f6027a0e5c1cb08d229d20e5c46100ba00dc3b9809f0c261ec483c883d10ca0d5c47c87cd0f3237345c241038f5e21cc0d9884b0f06228c249825f020501760e5805d0f1208bc31581cb00ba19d401b87730c26096c8ce8eb3048e2c2c589869f094215fc2cf8b17098e118404f8b0b15ca1cd468d924084b7072c02e80370ee6289c12d828f16261bb44ce899905be118404f819506ae2b92147c1cb00ba08bc1478b0b04b6111457b837f006e)) (q (ReplayFast.packedGroup 6 0x104404f819b03aa02941ec84bf0c4201ec22783f10cbe06cc0ee884b109a228c35684f3041e0f74144839108b6204420b836316261da484786af0fe63ca438e4391a2e20a541c844f388b62c1225fc411013e105c25f851108b629f225fc417089e2ae21ecc19b082e029450f83d91746116c51343d987e2113c0cd84170822075450f8621149e0f6422d8a24814b066c208809f089e066c0ea881108ba12fc2798c3d00f619d428c8243175e029473e451980f6146442590d3245e2c82279c19b08ba105c56844bf88ba29d21ecc57119a20e460c08bdb0a2907560cd8411089e0fc41c883d9097e075453880cb2352289a25fca5d187201ec06586690c962c121ecc41715722b3406591a914f90e46227819b08ba105c1f88ad114ea01ec63f80cb0cd2192c59041d58c42158c04f419b872210740cd845708ba113c0ea83d9088212fc551869315ed12fe5118ba314310f6622e8be308ba0e440cd844f0882075620e881108ae0fc40ea8bc50f5e107440884570cea0fc490485150c4629745828ab900f6188427983d9184a456c61741d5960e2f1c52f8abb0412061403d86211afa07541ec8515109a30c431186ad19d245c4616419b889e066c082894e83370e4422e844f0d5212fc0cd87a10d4211043498aa0833719a48d3819a8d5330e41adcab9160a0d6c5e2439188ba113c66c841508b60e4234fc44117bd0e461c8869f0d521b9c3d046a98fb2083c8d483fd08822eea350c44114951a7e59089170bc347845f14391987a2c1454c8c3882330e443d785e10f9e18645f5811917850e464a48953240a25041c8469994b6297c52791cd1449158e2b191aa8d2749bc0d78dd08ccf116420e45638e16258a0d5c5630cce39c41608f7280a301440d54681942a19fc51046678ac60ad41598e7a8c97186c0d7875b25b5179e3938c248797179c55d4293842648145db427d889e0a4a136c323063e09f413642938c9619a428a860f0d2a241c1e5845d187a481414943cb8796192e0828b050a2a183c082866908ba11543258b2087af2bcc57883d715f104661cd87ee8133026408c41d7830e218c43286ad1d32075a2f3c66923522e7455245cd8cf61eda2bcc2451201145e0cd91a9097f11045f143cb8a2a41c448390d3245e0a4e22a809e84bf1104511419b820a255a088c0372155041623380cb8196116c01b8c1c8197116c01b80cb08822f3a065c619041e116c0658037020a298c49989090d5a42a4221886122261dcc088846d013e34ac62d87db16c600dc4308933121623e448488dd13f627dc30c91a523761b6439187990f3617241638c4d01a241b4333851721d904463348037152a216411385cd189a1e640648292820b032c088845b037a1a3c01b8239020a46c449f83cb032e06441e1810913f200a44558eaf08e6204a088c1110302032c0cd87730cd2186401b845b097e215434989092152344c3cc868f0e66180c2bc88130fb6097a2bcc7f320be4a2c3b485b2897f032c01b868f0cd2116c088818103361dcc30187330af211cc40986a11aca3abc3cc84be8af3032c11c845b0d1e11c44098fb08223116c088869f0196444c3ed877304bf19a430c803710aa1a4c48588c311f2298c6218b63088624ec34c886104be3132088c69f0c32116c06581bd0cd200dc11c84710d021ccc30191130ee60444349890b1f5623e446189d50f32179a088c57f1772044411b88070cba15e22f3c7c90bc2179c1f886df16b11a7e065845b0d1e204c34086690c3200dc42a86931216230c47c8813006e1ccc3018f6520be088c2d98f230aaa1fcc3cc87c90f5e2994622869916c91a0601b82392565180e8448c428bcb162c62a45d584ce466a1e5c11110010db626084752645032e2ea845b019600dc1e5893106da061422092cb08ce2f922eac0cb08b612e601b8bce8797116c065803708c62fda1b6c45b019600dc54f844108ce2ac20ecc7690fe5032e233845b006e11b40658ab117ca186c2ea87b10802171c483890b25961e6445188f91d32060449181d906da25645a441d9883e0f2a065c0cb0fb617942ea890b1d3211b425c845b0d021dcc3d582c707f207640c0841f1565179622d86388197116c30185d508da12e4347881301961fcc3b4890b1d321a043b984290bca06040ec809e8d0317544858e990c9d180e22d846d0cd200dc5538939158106ae88b81aa8973119c01b845b10c2110c60e449588862972206c2a909290e7e011840c831f0e7c0c740479c6e011a086c10d00210bb637182ec878f1e9c25c42f3a2260f1a039c60300e50b5e2ad82d68317062c0cf417d804205f20ddc5bf03750a16179875c823f0e4c1424115823e042408a465ba56e38bc27a44b989720e82327d221013d192e1eb809e8ab300dc4fa45398ab214e231dc58b188d18e601b8abe8c673d5c81f85c9209512ce259809e8c0b32140058c9e8a7b211429e45f3931a398a204c621030a10242b84589898e16243408621035e03ec3f887c111ce1f0c31d45eb9a7a33741ae45b188ce30722d3c6230361166601b8a568b071a0c453458184122c0a2b6c33b0ca5076e04081da8ac739d47c982bb1ed5150e31e8d8d11ae150228fc12f026a3962099c1331d7d13fe092883689df0ed453844db8b0a164462944b3961230748f08bce89373bdc6348c730b02) (ReplayFast.packedGroup 6 0x4bb47a6890b010209dc75a8afa849f04145908933120e434c6ca41d981061f6c406914904f9035e041911304f9020e30c844f0106035c082866907ae07645f140d781ae09f433c808308be20343ed87f50f3224cc483890b21a623e414482091d6a463c54d40d784fa19e430c844f010605bc083810505a60ac40cc819301ae2bdc0ecd1a91125035e0b7807b0af220341228083138a270c06b92dd0525020e22781d9020a0e4c041844106b62b5a041c083089e07648d48d2f157107660b7807b089e091408f40dd8fd2148a041c27d01ba0d342278105063a01ec214867907261a2c22c87db0d62389447f824f0ece076455e80830cca08ec09381ff0efe1d321a6c44f01ba203418ec441020a2aec6978b06856f34bc56840dd84fa19e41c9816f06d201ec1228579101a041c16980dd0562014429187e9056d0ac6313816f00f60ac454b40dd8c4e037454b819301ad0b4e0b783690cf203843b482b783520c8a06bc181020a032406b82b70c3203fa15bc9a11346062a106c6770a4502ae85486ad041a319c055429382de0da414981628227044c48a42939c522d9c169833f068215f48ae425f863a0d34538424f9f4a43c41c542498cae194495688d48477235497241a98c4e44fc9438de10a4505be22a816e83474a1c96f832282df027c03d824f056e090c0d1844f08ba08ec53e862102de092427987d906de158c0d48ad284932894124825e82df0adc20081b30486204403d8a29160e083c2208af904ee216c1c88b150ed2423c3f9816f1619093e15b81a308b6093a11dc09f03461174227823b0cea0a4c20081b924ce19fc43285a70a290a4e5688511157108ee114824f056d068e66c823b0526068c15b4293813e08ec227845d19b20d8a11dc2b704761174227866905260d445808f4d15f50d46149844f08ba0adc11d838885270e3c227827d222610a41c5866900f6117410483511266241c869918f24ce178c48c878705261f4c0ec92cf030246a454a8be686a3113c22e8cd906a10e3e24382b687130e3c59042b788b60e541c482b716390e561c4845d08aa113c22d8b21013e0e3e6958b04871311541c482b790220ada1c4c45d089e027c0dc926721a6241c499836391b231fa1a8c2290d320d441048511231e2cec539435194a246a452a431d87f631a4167c58f18e50ade03d8f5882633a942f9812b02623b0a144ca7920e62bc2124c7d9035107764788389159d07661ca8e211ebd07561e78179079106a616791fa834708ec58e419b830e06a410641859fee416415b8eba819746ec92e918e814b15b40b14081956e29ec30c83ca80f7020403d80a50b76145412583f10196061c33a8811076242ec2ca81198cfe116c56e8adb0e6a210c56f40cb99b22a2a040c07b014a16ec28a81190196104420b85b7049616ec1f886130cea20441d8912f0c9a117485d8ebd0afe140c090867f0102061439385aa830b19d412590bb08b62c2a040c24b0cea42ec1d883f116e2317c0408e91180d020604083b1049619d485d8b710c9a15fc40885950f6206cc2f6845b161d04865638ac50e4e3bf2065c0cb19b2029208cc07b014a16ec28a8119082e113c1f88ab90cfe113c279411980f602942dd85150496113c66c81a30cea44bc32690bb0a0604642f38f3c82330f941c740cb88aa1072052c45b014a11740658b1d089e30e463f8ba31599032e05284170d3e02942278c38814b117422d80a5089e0464499890721a623bc5aa81dd019610440908ae723562b52090c669234e38f208cc415082e073c334861902320c7433491a703aa478459a411983362d5c5ce8ad6814b01ec22e80a508b6113c08c84110a2e0d6a08cc119013e19a449c8b211d6a2b4208cc66925da241c86981d11609029622d844f07e2105c20a8107014a027c4ab91cd0bc1029630c85e7014a30f46818b04814b2fbc08c8afa80f70484052807b089e06142088b3708ba2d1c66c8a811746116c56a4185814a01ec0c281d904920a24311877506a2110459a42898a2a029412481d9030a083c4088cd900f60fc420e845705120d465d1831d88822b4a144c3d9035e2b9a124ccd90ccd07660c2812100f60a220c2c0a5024201ec22783f1145a2cdc0cd8b2708ae061456b86211afa08248ca85151096213412490d30d5a37c48b88b4f0b2e2d32090c0a500f60fc466c867506c60d4409081d90c462f6c3ba8181063a040c57386210ae10c76546851114ed07660908363041e02944088cd900f60fc428a831d08b619fc0d98681148a0a543cc81d915b90f6651e906f052a1e640ec8b72863b336422d8a8d0fb20ff453b412186a20294408867519b201ec1f887db0d6211fc6e6812111fe45243268baf0f321ea43d285150b5a291418e436380f6113c5aa4351814a33641e8841c8513110453f841516490296052807b0512032c208809e8197073c227841d08b21e5c065836308820d421b1cb271a5e2b5a144c0a5039e01ec22783f107a210741448b810366032c13e86690c361a4496586950302241c2ab90d3169648bc56d42899472032c75a8a20814b01ec052841715150296227807b014a0a24544841516850a260cd80cb03aa116420a81dd951a46a453b41d588822c920cdcb37082a2a0a052c07b089e02942208b32814b2d4c0658ad7239a11745ab407b8336)))) (q (q (q (ReplayFast.packedGroup 6 0x21843fd891b1dc640b4212866a80071fdc4708003088901460aa8151231900ae88986790352070400087bd0d8a189c2dc802b00a21fdc32887e1051a0d9403340518cf200ac88981a90f7a1b140288769052e1184033c733038239141f783a903da019c3fd88a5202a3fdc1508eba80cf1124428405180020d940e2402b80020d9401581c508de3acc409402b8002444c33c81a90d7201541c58687044a091c2d2842d04d205643f180671129000e0af81611a7100063de86c50d8601540e08627222616e400082f300060a5c1f78051232e4ab4305802b09b20284218834a81431b2436386270cf216e495b84bb05ae148c2eb87e7032643ca028c7bd03820a5c1f78cbd164632841b0837b086224da001c297082a000417986270cf2000c02880a1016a25a41ce81f10a02175a05ac00105e61054001868b0d0e2692050c2f30cf202845918ca1119e0b5c06e40a18e660e72001c41500020bcc050800309ea2182001c0a100aa000420a85b90c4e07048cb92ad0f7a182c26c800305e619e405a87e10fc611d425d8fc116463fdc824829d202902d60508055000210542dc862703821ef430584d905e61b2436386c30cf202fc014838505ba12ec43040a180aa000420a85b90c4e07048cb92ad0f7a182c26c80030d921b1c33c87e701420b5c05f916d0bad028602a8001082a16e431381c1232e4ab43de860b09b2000c3f387e905e619e405080670b1a20b2050c2f30d921b1c31386790b7202842eb8549043a1b3c95b8860814307c432993231645000e17986b90cf2455c291819303da07c486486531646000c10a855b02364c8c149808188d2204a001c6c90d8e13d433980ee8003000403d8679000601463288cb2800701542dc86270382465c3de860b09b20a34956800100f61b2436391130cf2000c191831b017a00a41c28193152e03840508653001300dc59484411691000e889867903510006889867903521da403d80550382189c33c85b900020c3c0018523026a238a001c0010ed21ef436486c700aa070431381cf0cf216e43f487e7000602fc8cb860b152e13640c98d5f20cd000e18782df0e020f446cc8e071bca0144729874101021c546df829d10920f8443d887f1a3e21bc88d8835016a09641658cbf1c7e000c00488e309ba0222040c5ff0f7a46e2028ce071b321c0459f87191c9a0e746df86dd10920a44493887b197e403443780b504e6347c21e840c800319e402a8769063201443f380670d0e1fa403d82df0c4e16e40e087d1039e170404085af0b52048c04d84dd1b3233ec7038cbf056600040d688311c7e21bc70e82e71c9901463b4807b0382189c33c85b922ae148c0288135a32e194429240818c4e16e40e087d100aa19e43f487e71162019c2ff8e071c8633ec24d8135193a189c2e991bd00dd019e31385b903821f444eb87bd0d921b1c8cb860b0cc22a5c26c80c322d901560e08627222619e42dc8199096e0154943915706fa02040f180670fa206940d187e91162126c0b741a580ce07042dc862706d21ef430587170fa2078c00b80190cf24b7c9438199078e455c3d1837d047212dc02a90a104be431c003832706421fa48148ff3201e418c0d28f2084bf0d941be416f9fe605bc1d58f6280cf189c00b80190cf24b7c9438199078e455c3d1806706f9078e1be819922ae1e8c1e386790382364402a84b70032005c31381e3047641dc12f81a283c716e431381c10cf2364402a84b70fa216a412385ac810316e431381c1002e006433c92df250e06641e391570f460da41be823900aa1cac8508d91096e020432981e302c2097c11d87d10b59097e0b083a684730a34033c6d320ee019a040c1c1096e19e402a8d91010208f411c825e810302042bf85b90c4e07040098017003212dc33c92df250e06641e391570f460df41b1836900aa005412f90c712be36143f187e90da6198419082d9043d02062dc86270382004c00b8019096e19e496f928703320f1c8ab87a306fa0d8c1b48081082a364402a8015048e0e2433c85b90936204c3e8823a871319e42dc87db0cc2119410f436386c61b4c83b875306410df633c81c10c4e020420a8d91250e4b7c25b837d07120e2e23788128713189c33c8225048e0dac087437d8cf20704040841510c2444c0cc86790382020420a83c700aa16e431383690e564a1c96f90a1096e00dc2248b291796034c7318eed05763c8a1b4c6790382020420a819922ae19e402a84b70d121a1c1b787e906d10dbe328868b0d0e19e46c043698b52126c72143638d861f44293435b86b60c0417f8ed886b73b341818f7486a30b8c76385c91df50d3617c82ef1ea2172480c431d88920a22149c6790b721f9449b829285a7437c05e8937043e1d441b081fe8563285c17183b685273284367428988862f1213bc27705ea0c047ca42779ed60bec7ba424f860641320ecced105ea3b32040c627010103be27a80ef097505be39987fb0b0e417a083c37d25f9035e19583290af9020e3ac83ee810306648be407b88aa01ec22780830102117422d8c7f01ae0d8c58e40d795fa2aac5d18bea80f705bc03d80d7222615e44068107089e020c0408c6518fe30e404f8b8118d21f6442e40d7889e020c040894e810705bc03d824b10222402040c45503b2035c041844f00f6093c33481050d1e) (ReplayFast.packedGroup 6 0x151c33087d301ba09f42218c3b0bce0ffa06ec07b00c209f42218bea80eb091403d806100ea034c27a80bd14ce1aec36180bd04ca0ce434b872f0d8245843c081fb034609ba03ac24509221fa4227845500ea07740114075848a115422784910fda1fa43f2807b00c21b5400281d507921754723811310121b1471980750d9e1a5c95b8c8f01b905fe00c81f102fd05a60b48a668347181c2fb87b883332ee462c41939bde2324698415f82be3bb41818ff882bf0c040af416f9ef20ba47c7415f85fe3c9a09ec3031da904d609a84ef0b0a162c639413598ee0ed42c88c6c82370bac030407d80fa000a075c26504c238a495b806081a70c6c25d806080fb01f4042c07b0892018203ec44f016a26da023c4b9008e2bdc03d806108a20a22023c4b900f601840738bdf01d2082408d8aa301a6293406780850ce2188c145804717aa456c8478bd917ae03ac26483011dd9011e04280e717be04d40c083830ad21be424f80e912be15fc311867100f60a2c030820902362a8c0698a4d019e01f40af8bd919d22f5c0758047021e39741a783010a7a04f20afc0fb0ede37c209ac0e717be0214311820902362a8c0698a4d01d204d48b88bd7211e33a45ea858917b104d60d780e717be215c42d90d31d3208ac938861f01e22f644458bd4810b01ec030820902362a8c0698a4d019e2f74042842681a703a403d806101ce2f7c2dd824b147e2f745d492c117aa18545eb84a101a6253208dc0e709010426655806081d300dc5e780e710222f7a073c4b9020a2bdc073845d17c5039e07391a91789039e25c8455013e00dc5e7845308a22f8c8e68af681cb4bd487f804b014103762aa816a81af026c13a87fb0e664c7a011c0d701ba1d2c132807b00c20d9c011827d25ea19e43138bc90ed6220c39987fb06b24c7206ec0d7004601ec030836704fa4bd42dc86790c4e13041bd92b70fca1fa496f8d7f0ab6083206bc07b00c20d9c011827d01ae189c1d684ba81af117422d83670046115403d806104fa19e431383ad09ea035c40f836c81af00641b086270cf216e413280bd25be07d407687a30fc61e9c441872501ae176406e82db0da603948ae92dd09ca00a2072c6270b72064c10d85390bad037605e862705ba0b4c36185750375035e00c8265032a18bc3be82dc814f12ac72287950ff1008e0118bde804f0bfc7e3402399b212e200cc0190cf203a447f84990046186422a80a70c4e444c29185d70f32060452985df004e242c4ec92bd1389029e011810501d2115400c8499014e06041d0879901ae26442e3897881af035c00c8499014e06041d087ab01d2008c22a86191a0625f469789b481af006424c80a703020e843d58023020a03a433c88ff13460adc5f140a7803203a433c88ff014e009c50840a7804604140748455132245ec4bc402781d2008c22a861900f60184084849901fe340c06480cf01a625b444689c88047006433c80e911fe008c24c8a0f004e265c48689e301ae444c3d5893513060e84306844d0302029c4e740d781d2008c03d80d700c102d603d844300c1009e00c867901d2008c03d80610bb60372011c9d30031007e3e2904a803300dc00c801f05c2008c2ac899513fe46a48e689db08c2271a011c01904fa283200cc027021200642cb8a6d0236008c4ba40278ee600dc08480190b2e0e7c2cd8499140627f450080d10942204478d4023902202d200cca6d003e0bf425e8343066e008c00c80371329006601b8a6d097a007c17e8343066e008c00c802713e2039c30981a10269008e00c802300f6018440880e507cd04d617e80f10236093409a91f10412061c0d781d71e75039e66c89fc803f007c0828a0c803f039c03d806102120064366802700461afc00f86751022090c22886a30c2e165c3b58b6a81cf04142ac816f0212251c08d86750bb600dc4f889db01ce057c09a416f8212006424e80270da20454849415f830e083c01b89ed0c2227bc4d887692515039e01b8109128e046c24c8019004618ac11e8fdf0292039c4f7926313d903a601b89fc816b042433a852900321b3401186bf00f616543b580e9016905661b28060826b00dc4bf411b806e25ca077c3011fb102d688e80b481bb110c4f140d7889226e205ac06100ce035c27a40a196820c7c030405580aa408c178904c8107155434e406786422254030c061044a2ec2030c10515da218422a919080ab0b8c17d903080a300dc625403f8cf21e9c03084b50dfd00ae33c9084800700dc4fc400188c211542dc86270382000c8cb86510cf20f8c3fa802b0b72189c0e08003232e0f8c26e80010d921b1488986790b82014472285d31c7e06a46cc928d007e1ba425488cd10ea09e416f81c511060daa028c5b90c4e07048cb92e11a9e071418a822319f500ae2dc86270382000c1b791968007444c0018461006e2fda001c00300021ef436280550382189c8898415090600ac4278083104900ae241906b1049000e00083670cf2189c02a802b152e3acc1c591130c4e0004015805100aa19e454b81a90f7a07042dc80030e661da414b80670c161c7c6cc8e4d065632947e0406780aa19e4313802b0bae07043de8001152e444c02880030ed216e4759854f22ae1f9c39981a90d921b1c3e885ff09b2152410e86cf0142056c0339164814348ec033c3df0cc6)) (q (ReplayFast.packedGroup 6 0x4a5c341820907fa06e46ee8dfb0fae1f5406588f910d220e42e587c90e0a1b6c4764095812a01ec030849500f60184221807b00c2033c023809519b220448908ab90ee6061c05a8b0504863b740fb8f42816b01ec03080cf0412066c5aa4069882602d463f8069163a113c22a82d11871039e24184c0816b11742094085806e02d409e8b09163a09f4042911301cd021601b80b5027a0214584413d820a01a6209807b00c2114403440b5806e02d409e88110b6104f601b8811161102d601b80e9016a2c22074c80b027a1104074413d827a204462d413d847a083c3ec844300c201ec889877308da027c8d5896112c623e409e8c43248210fa09ec149112e31542028c4c814700c417182e91b0d00ce33a87f8802b01ec00a8ccd00661fa4051813d00f6018417c830304463d5a09ec01500661fa403d86fb21d6028c03d8061090e04d676882fb1db1028e24280338066028c03d80150df643ac6668061026a0bbc1118f54826b120c76e4033814601ec00a86fb223a004c8758c61199a07248728325026a19d409e881f0e960ca43b580c50a52058c01982231cdd00ce01982231ec900ce01990071e9e3cb480581d3058613fa019c0331139058e7318f1b1de600cc7914135889e028c00a86fb06560c9403d911d002643ac63090e51c5e437c16e83290ea20d9c72b87f70cf636a439681350a6a416c75c900f0066417a09ece2f086d028e227807b002a1bec88e801321d601840518e2f07cd0316399908f102d028e22781c900f6005437d911d002643ac63092ff0f56018405082dd0ea20ce472b87f7055619d413e84f6802b03140e4807b01461bdc88e801300c243940278a05074214540b18e2f002a10c414140c580f6439405186f7223a013c1d08a0500c21454193848303ad028e3f984850fe601ec03080a321d61aec35c86bd027a10cc062413d8fe6098403d80610fc206ac67280c5890e0ac2051c7f3090e076c05087f3102201ec872806103aa013c88e86bb14ce030406280a304e20d0409e41db890a1fca09ecda90e5a04d409e8fac83ab01ec03083a10a2a08bc1818fb309463cfa00ac07b00c2167497a92fb002a2544116848f0141005603d90ff002a004c14086bd0d764bd485881d508aa0e320e3c1c705f20bec78c8f250b923b2a0eac7e100f63f720e4c44f00f624ac872833d074201840ea801300960724717851502c612240ebc22f05de3e1479a85c91f19058e0b183ec83930e8403d80610fe6122c24681c883ab01ec49590e5067a0e84030911d10f21aec37b848b091a0ac421981c98a2a08bc17c81c78c660c0c3044163869a0d44304401f803e0bc481090170f8a4072051c0210046058c0d084b1014507163a780a48033006412441bb803208ea0d7c01904d906b600c8ac2835700642e641a9803217aa0cac0190329069600c835c82170064085418b8032211a093c019024d061600c867282ff00640c5416d80321aaa0b5c019038d05a600c8c028243006445441198032383a089c0191abd040600c895a81cb006490840dd80321ed206bc01920ed029600c86d280530064014409586ce02541f885bb0a2a008c12583b1102244bc31487331d7a0294090867f01ae116c58940d787e2145433f818700f601842248443008e104404f81b303b630942288b0a814b16ec125912f0c520ec4326859f012a0fc428a80231516061c08c4095849620442484069888630e2011c06919b2008c03d8061089e13da011c27d22260214011408f85c6358a00fd047003e40da034c36700d101d62f785fd040501ce0c2807305720aec75640739d1e3f9a034c24500f601d4399809b00d2035c40b85a302d901a603d807300d2105c03a90dd00c213d472b816880eb01cc034841700f601d4227895080eb01a420b807b00c2025403a80a50136023c06e82f50602411a06ecff505f63f52052c245035502560398069082e091403d8061263a029404d808f88921fea03ac01900e601a420b807d082a091403d8937017a01d4047809522ba08742df817f08720e1c06e839d02f9037604d82d703f207c420a841700f601840808c8f0c8a1ae42eb87ad004609ac6cb83af1a4d01d603d8653067605ac2aa81c50ae501ce0348415082e01ec03080e506f64adc06980d700ea09fc08080dd022638cc0e2802300e60a6c135845d003a361c3df838d0c163f340f983991e89044e034841700f6039403092b701a60dec03a8101048a15541a2816a8203006420b807d082a01ec04781e9191e16fc33981c481bb4c7c16082b505c63a0203ac07b00c201a420b80e5256e034c03a80d7a296205c39984d10ab6155433e407580d2105c03d80e500c2194c22480d680d3091403d806100ea43940e486d5223a1aec37b86f101ba0aac04d8069020205a40d2811303520bc480e41a980f601841789017055a3fea089d0370226411a0d2c1a5054a0aa417d9056834b0bec80882bf200905a603d842a820301ec0b480a080d30aac03d806108ee054c03480a108fa0d040d282bf054a3bc48048f2b2022040480941a5834a0ab480083031ddd069682383031e1d068e178901882270ab480040dd80ea01ec12281c90daa447437b833901421ae41a290e50df6132c030844f08aa116c22e829b191e006c00e8f47112205ac076821f0bde17c4306862b0aa6) (ReplayFast.packedGroup 6 0x39201fc765007d01c61318070836309940d84033a56e00ca115c2a9070105fe03e817e82fb16fc0be403589ea00d2113c031044b0b8c1788df8840b081474e421d80ee00a20eac0bf03a9085610a8fc30602409210ac2e905e23f8a0e2c1c51b0e0bec6c941c585ea0c046fc4129925208d2092c125000e04a40e28e66826708548214125824a04ca10dc21b05f60c04741421b9d460bd4746421586023f4a109c2f51fd5081617a8e8683ff0bd47f441d983fe0be40ec41ff83b20bfc7b541f99e3a0bec786400da21e1d7c1b88373001a1acc1664071817201c401441f7990a321c33041c58692147a0d8c70f038906062248443030104de0f58256825b31c453785910b0a31d2094c12f0252397a092c12d024904ce60f81370265061e0d881871b3906c6034859114c5061e03481870b9e31320c3c5e514c5060601b8bc0829300dc22541258692307c0928f0c821f02242b340cd819a306a085c6e10f25040e37b80aa81cb1b0c28e80e4816b02d4568803708ba2afa05ac7fd012b003c04a8455013e01ec13e81050892011c05a8679222624cc53e890b11f206c449186250e6902d6007807b0892011c04a827d2226003c04a8455013e473400780950cd209f422a809f15a24b6c33c890b11f206c43128c6b24822e12007c03701a22f3c5f98037016a118404f800f020a4734584400f88c2027c3f0803701a22f3c05a800300d203a400786750c460fd40818abf030e08246ee92050fde23e442b8399073636c48b8861d189a042c62141039052119c58440d1806e02d406881050c322c248d48d030bea3072068c03702ae02d403480e9001e16e4311867102922c2408787ab116e2afc24f810304321f84231908d03fe152404f87570a2631340d880d10cde237c2a041038c4619c460e810307f105260348037001e03a405a82290ce2188c0918bdb22261eac0c08abf049a2e8c60e908d042a2f246268269102a052462a40c585be03120fac2df067907ce16f843280c30b7c97d402b805601820f8c2df0cb506b60d6806080f701ec03041e985be0db20efc2df03bd004616f801083c70b7c87541dd894a0182093c12700c1076e9678060821b0b7c08641d785be11d20eac2df09c105f616f817c83930b7c36741bb85be38ba0dcc2df125506de16f8c60815f02bc03041b585be43720d9c2df0ea106be16f82868227044c03041ab85be205a0cec2df1929066e16f8cba831b0b7c92a418985be09d20c1c2df050505ce16f90de81af035c030413b862e018209cc31300c103ce13d806081e30c2c03040ed86220182071c0e300c1036e1868060819f0c1403040cd85be41ea065c0db00c102de16f828081570b7c88e409985be03b202ec2df05b900d6191806080670c64030400f812a1d543368069006614a407480b50d0600d431c805d0f5e06241e88099001e11b458440998fc2118c58488eb03361e64067808d858e0182044c76900c1017631c809f036616dc3278b8310961ad43c1879f12aa127c26289230e42137c62186290b42141a01ac09500661d5403480e9016a017401a809f011230748d589650e3641e40c340898f66073c33689fb13ee16dc0c3861304124814102907910ee06e41fe884110ae1db443184c50c7a03344448c5501f618dc2b584cd011a01840678227027604e40c1835305c6022405b8818811b32ac3cc80cb087d017604a8755016a011c3d7805d087d00d61e88529016a0e4c0c38461001f08243d7866d13f627dc2db8683183a1f648e7921f04264a048fe81b7036a215c0798961019a22b447b8823001e227c24b86b30e860dd42174033812a1d5403480e9016a1a0c0918037189a19b4068818d0f5e184c055862b030e08240198c1d0fb2473c90f851104264a048fe85e918aa027c468885701e22584113808d0302144c01a909300f2310c575817309e100ce3aa8461189a02ac1bf87e1030e082430987af01a219b42db80030246027c902820510ee0ff44a488db0eda131431e8033189a2bac0b9853a806718ac309866d01321d5c0198799236a1f3204cc63d01a214fc26485430afe026462a4187821e2c22055c7af01a219b433a8639030e02ac60e819b1612118c04f864f170606cc425884d1fa218d414a88ef11ba1e64621863f0c821ffc846876d0eae067429f419b8412066c21f40ab8d06083c3ec80ab12c247f20c6c0e9012a00dc6268755016a011c2208c1d008e06343d79183254223cc798885f08c62c241049170833b15fc2c2909518a9058e0dd806081d30254074806e821f02148c340e9812a01a40748037048e18e41208b0902c610fc2078621065e043c2b841638c7218840238be11551043e4bb877281d301a433a80952176022c0b180371612316c621810f128e187462a84c7033a03a2070c0e100c106760458b09128e31540648675217623ec21687ab189a15fc571866f093e0b5c84e908d11b6461460e410f811619d485d8b0918b6310c4a3861d18aa131c08780e98ee616dc233846d183a027c2c18abf01d2461a087c9f90cea42ec31188fb0f562f6c2ee8ae304d2067493486b90d7a019c193810f035e01820b1c0950116011c01b8b09088216c205ac03718b5025603d806100d2112466c8811012a011c03d912108a23a5422687730f32027c2db866d0ee226244c28ad114fa))) (q (q (ReplayFast.packedGroup 6 0xeec3cc8393002209842da825d007237dc5c48deb1a62320c6f78de71bf234240b8803d0926109437080b11d4e221c44d90fb103a24741bb84a9094e018c02f83d50f1a17142e1852b0442190a01cc6570cb20b1421d807b07261374050803919b6330c6778425006e088460a802f0076056c2cc403b8b7201ec01b8c190b7e135c5588093005202a417b40398072088c69d403982961b8429b82850071002e021802d07820eec1c984dd04c2196432b85bf069e015c03b80310876002c5c4803b044a021c05c8505008600c41a7822500f60f041dd801101e610947068e171a1a3844704852f025e11e453040f3808600c41a7822500f6195c32c83bb08760f040088c1d08f2387c7118d0f1c5614bc52c40b9869e00ec112807b0172350469b8d35084a03ca05cc261171202e404b8e0d1c26385c6d186db0e7a08aa04bc07b0bf217ec2fe85ef084a025c68b80f30d6d025e212807b2526221c44d9133123a03dc07980971b4d03de71383d31b6502e603d8261171201142df85f900da00a407b8e391c4e384c68b8493007a11e421280b914ad03de07b8e0d1c2e382436d873d08f20afc89240f780f617e42fd85fd0bde10942cc80f31c3e1adc249803d017103ce23c82bf169102e60b880a900f6097494988871136207448e80f701f20f4401b8b03182e1a9c08b403b85c604ea005c6570cb2010c01683bb00ee10ec0188057008a002c1a783c1002219542df85fb0bfa336c66f80a1084a11e411a8b49021e06a401d83ee80ef015c021800b005a0f0437d81ab19be330c03b8cef036e036a03bcce3007a13742de85f90bde0bec37080770a0e339c0d8852f19e6129c442830680ef0bec03d850519d601c615f843e80af010c005802d0782004432c86570caa17f432390af00ae06ac66f8cc303ee0af423c81d3265633bc17d807b1509015e32b8659008600b41dd843b00620f042fe90af00161954323805719b6337c66181f7084a0af40e98a8280af010c01882e301e601ec32b8659005a0eec21d83c10bfa42bc13085bf0bf604ec03b80b900e200a40d28057021604a4089cda71c120a9c2128b5482170b8c6518cb5194e325c21282a507a6244203bc043005a17bc2fc850d0a120f042fe90af077600c4171813b00ee044c171807b0215044e01882e300f6195c32c843b19fe32446b0812b084a166203bc2610b7e17e42fe8113028a051c03b402d82f600b400885f90bde282c076850d02a2085a0bdc02d035605ec5028226835f09842df85f90bde1424283819d010d06ae0088ce482f7195c323813b0ff1021e0488112805b010c00884dd04c216f42df85f90bde021c28681ab0c0a06bc0dd8cc319c6335c02c817b16ba4cac4628cf30062450c88787412612243c02d82c9199e336c211802c8377002c1118d30835f33dc0058e00835717bc2fc80870a1a004402c81ab0271064e184813905de00c2087c00b19be0afc1528ceb1962333a043c04300b20de4043810f0b721dca087c1930016043a0a5ccef04463512087ccc30b92338a063c6590caa16fc048814b018e00a2021c5bd0b724aa402180451c360162043cd4b044633da021c04300f617bc2fc850d0de216f42dc87ad010e043c6ab8421035d043e021807b021d010e2f785f90085043e2f785f90a1a1bc42de85b90f5a021c08781af808e06bc6a583a31c6106be1d283af1a6d043e2f785f90a12143432b864715b21fd434d838b0831042e32b86470167095c34d87f6805f331c1118d20802300bc0088061002200bc32a85f90c8e17bc2b381af008a010e0da850c802300bc12485a10b46195432380110ace010c00a82d480871bdc02d8031002a02ac0888013037611a44098e04802300bc0cd82490aaa00bc2d185f90bde143400884ad044d00466fb82d504d6010c20b80111461010e71a80431c95016e17782e319ad00be32a8647021e098432b85bf0bfa191c025813b035a00bc049805b215e3ca43fc405b8276195c2dc85bf0c8e4d1c979402f81e200c409d807b049216842d1852909ba16e42df82572536016c6b98d671a423244370802f094e2334497810a80b7095c6b3852904c216e42df804506ae06846b78d210db600f425388c5221e016c12c813b095a03b45c48d73006235740598cfe84b3088c663405b80b608fa124c6550bf2191c2f7855f0ac21424283819d027508fe66382f905aa357202dc05b095a08fc01886f705c637d46ae405b9aa2092412c803105ea016c6ae424984da08fe256823f1ae5016e10b85550b72180429486590cae195432380bd06560c940ef8c911a0e359c6a88d7700b6355211cc23905de092213ac2e91995099666b82f5199508d6132826b046a4cac03d8273864e4c8a132c07b046a09ac00a931a846b281403d821706ce0994135849106b208d2138c45d012909961328a0500f611fc1ac84c284df00c41718df284bf1fb43a3825f07d509b66b983011aa109ae406809484d33e1c1748f70843b17f42fc85bf043909961b3821700f5097e3f2882084b30ba46a8424f842e11ec2ae87e5017d092e37b8245809e02aa013c02705de0912124cfc305fe3be2122c2e91dd1090e3a486490de60faa120c73906060bbc6b1423b8e4e3a8211ccef905d23b92013c0271dfd08d603d848701cd08be05e81de845b093c78a40e58d76) (ReplayFast.packedGroup 6 0x1ec5844001802a000404480d300ce01ec00c8009001e01ec40987db011a011c17292b907be3e9200cc0150002006404a87db08e2011c0468fa525710066114808900ce038403d80951016017a00ac0af00f6003c0404009998a03d404a40018112019c0718019003a1a3401e807d034e20ac7e5800902120864072853300020ef2004c03d008e00f403e808900ce032c0718019034e20ac00e868d1f9601ec07080d308da106433d80a711e201243d18063007604dc313803f002a002201dc47304b600ea031c0e31f9620ac33d8047047a480c2a38cc9023e11b403d8418807b003c00e822900320224069806701c6027407b803d010a077201ec07b007a04141af403d8cf6022403d88130fee1f7c08d80e301ee032c07081ad02da136408a8299007604dc6a1401d811201ec00780730112019c00c801d035a01ec070800f04a6038c07b81bf007a069c7e58627007e1e8c052868b0fb61dec031863100d6080a052c07b0112019c070800f007a19ec29480fd102602bc053403d8112019c071801901ee00740d6807b01c2003c12983c31e8e0224033807b01c2003c12980d30e660cb414f803c813b022403d80738fe647e4046401d80f6000a00ac08900ce038c06580d300e600543f1826306620a6431880a480330064007c07b011203d4007401982ee05e4299808900ce038c07080d300f600643ed808d08e6094c00e817500f6018c237803d065a005439990ad0252072a00ec07b04a60074031809d023e0644023405f810a095a00cc08900ce038403d852901a605d40bc801d102603f4082805f01f233c4067825703de006403940fd9026094c7c78f791f6a3e74365839705d903e619981c281ef24940d040f58cea0fca079c7e3017f02fc0ef40f184a60762076c0bd01760dec051882081bb3fcc174902880cb094c26140198fe60194944902b11a600643fb40db85aa034a06bc25304ed03567fc82f52099033e0f68256818f1de4290406b81ba01aa00ac015264e031c1518e84818f0aec15740b9833e08340d3408b99920932029c67500a501de03b822c804705840f081e503ce181c2fb8159004614242b7808a80471ccc0ac802303ce05840f28607220e05340aa81c1048e031c01b8603033202e2063c5770a3634742bd832b1026090c12040b9a36a414a059c2fb05e23d42058c0b30161023e7a982e31ead007e00f82fb011d02c6058904a81670bec171902e81630bc481040ad8096093a04bc09705f20bbc7bf40a981523e5417c8ed881530c0c09a40979d9e0b8c768409388d20252045cacf079e011a00ad32705720052024c04902d617449568064810f083c2c0407785f20bec793407181161cd2036c6f30fd203741fb4063878611bc20c40018f4e1e8c00080a480bf00dc5b0401784ce005c012931280b701a404f82110109016609982fb05ea3fc202bc7e90069014e3fb80518fc206ca027c41f025208e2021c4db00a100ee0de8333046d00e6129835a805f095c1ad402d880635c200ac2ad058639fa008c26505f20bfc6c3400d961202d433f8754801700340178011001613ec2dc927300723e4437e82610cb2195c2de85fb0bfa01ec00a8089005a00c43d690cf078a10ec8578cf513661c541f78129194e044c6f5402f801a00e400580530b723e4413086590cae19542df85f90bf617f42f7802f0a1e004403d8089005a454c5c480f1035a032c018806d012641fc7288255072610ec0d481291a6e382404b8dea805f00342dc800b1f2216842d184fd0aa2153c01c86570bfa247c01d83c5215e010c03d8257005d010e00585b91f2215442d085a304d6095c11f403b8b72002c37e8684807316e42de9320805b16e47c886550c8e07f40768564802b03c406d80d4802315bc005400d801615bc2dc8f910cae0232005c0150086002c1dc83c5077e0e4c32b86470ff2036c09d8031001a382466f8425015a052407a88ae801b0054021800b078a195c32387f901b600c412e82610b7a035c380802d07720efc1c980111c0237bc6f3878b09261b942128149116622bc86d800d0e8203f41a38dfc8023195c32c804300160ee400a83c50c8e1fe406d843b006204ec03d8011007600f415f82bd054a325c6678da31b5636cc2828479007100f603d843e8077195c021800b002a0f1432387f901b604ec13085bd01ae01ec02785f90bde1c542868507018e101c0f580711add00e66d784250a623052016c043002a002c1e286570c8e04e43fc40158086002c1dc83c5077e17e42f78015007214341bc802c80731bc40c1402d8086002c1e28058802b0054005824b005a33bc17d8cd6805b0be41818df8802b00442fc85ef002a00b411388bf035e054c0cd850c805b00442fc85ef141614342838153042d0056125800b805a1bec01d81e30076002c008801519ae016c1818031265637e200ac03b005a00e42f785f90a121bec008801505aa05846638303032635ca01dc04300f600b41e085fd007242bc00583bb0cb2195c01d81ab1bee00c421d8deb1bce2d142128037156100ee323804300f600b41e085fd007242bc2f785f90a12002c32b803d027200bc0b080b28073002c01c83791a62015c09d803a80af00b437d81b6807300b437d81b7001600e401880cf035600f6698803b8446335a01cc4dd008600b400580450782)) (q (ReplayFast.packedGroup 6 0x57a007c6750cf6021c10b8039001e00ba002c67b000a021c033401ba6560f9a002c0050cf60292002c029010e01ac00280591e29001603586750cf219ec3f687eb006a0014018801b1f22073c2d9807905f63c2c026850500a60622026c2fb1e1618b40e78db7036a1bc402680ab032e01ea03cc6790cf61fb401a8f910fd6006c33a8f111e32026c04280690c1e172407f405986a600b2029cf0f0f8a3c24026c3b3077e3c1c0c78ec88053021c02b4003806a034c001821b017a028c0ef400381a600d405e80511b4200a4026803d00f20284274805908d2000c029869b04ed01e6046924522f1013601480d3006a02f40e2806500f2013404c867b0a9610d203cc0790052020401a80a5810e085a040c035038a02942a385a10b46332404040a581a600d405e805122f2247c0508469014a18a4027402980f200a2001c04f000500a60148e5701a60ce402240a580b2086c27491bf0079028e0a782768143351c17d8d4705ea3fb204ed03b09d64102046c04d222e023204dc3550ddd00c601880a8812f328433040918676023e44c806a811b034c05e80988117068c81f406b80d6021e0438069012a04f40248089841224cc48390d3231e0a3a043c09508de0254405867518de02d42398dcd013e100401b800d816a012400684090f56011a024c0370091020613880d680fb09c4078407b84e2080203ac27101150036138800c805f09c4017403984e200e2039c271046101c613880d080df09c4088406d84e212ca035c27100dd019e138811c80cb09c40ab406384e20f8a02fc27104a5016e13889f880af09c416a404f84e2204a024c27116110116329802c80871bdc0db404181a602f4028403f84e2307201ec03704e2310a018c27104ad00b6138843e805701040228034805300d40f980d2804f09c402185910c75009613880488047008c1f387e90141008e01186fb016e03ac012818b0129009613880230ade19ec3f48567102611a40b9402380ae4c8a010c27104a6025a00ec2710fb60e4c03e8c4d088211240828c1d1612119410481d121a6241c0ae8c57085219e401587f702c61864093877f1bda315200dcf2505f63c4a00cc09f080202d200bc56f037207d40e340158166023a002c005060607e2002d04305f23c72001c0d505f603ba000c003000a09ac0b78000800b000c135800301ce0002001c01d0eca0054000803d00621fa43f28019003615542ad80df01b200140018caf0a16026c04880170051000e0008015003a1d9401887e90fca006c0028021007a15540118269000606140868048800b00142df803f04bd008e06c8555000a05540a080a30a5a097c01f82331026048c128821f08ca008c88a84e28047016c0cc401b803600640008027006600c401e80231d66204c5e9847300e20584024891a804700c4000804f0716008601e801d00621fa4091868f1b9a03a200dc0330032007401887e50fd200f43b080150002168c657801b1d66225c3148017009e056c28784d10241006e0008021009e11b400d4021806200f400085a3003a1fa46578019004a1f9400a80050136142c2a48207102611bc04f877300d249fc042401b84a2041a00cc01d229600b4018803d003a005400086c90e66017c00c8001002a007401e8031005a1b24399805f004a1fa465785a30e221c4c3f2800500ce018c032865d0466006c010813f09f2008c0e6930f07d22a4a033c5a306660592032c001002a007401e8031005a1ccc02f80250b461f943f4800500c6197409f84f90046013c257810080c700942a485090c5a18a4027846d04a1017e2d187370eca001406f80d902a2050c02f821d04bd00b600e80310fca00f400a8005000200cc051802d01da2084399805f8fd2037c81587e5007e06142ad8caf00be134c94d80910a122a4c314881308de107a01fc00502ee00fa02fc00502d2064401fc17d079900c600084c1000600f400e8761002a000433d803f0fc21fd40b6931b0aaa15342ad803102a20554960805f0e62025202fc0dd0a16012601b8198807f00f4000803f2582055498d403f819a4c6c0aa8037020a110c105403d800200f4024803f003a1f9400a800105aa0014051882100ca08cc2614049807600fe00082d5098100f616a80328077202c04a401d81a6019c00e815501b60002018c0df262217e40ca402d80661554069402580620bbc13a4015802a025200ec3db0001005600a801d00022034241816e803b005440684c1000100563ed8001002a00cc06980a308de007426087e9008e037c2ad868b1042009405c8419159d00960be81771c810076012801501a600cc2aa800102ce019200ac46f0832011c000868b0fb6007401d8015007a11bc016403d847208540a880df01b207ec03a817f02ee208201dc01d08de0004498841b1f060ba47b7401d803a0096000846b0301007600e8253000205542378047083200b411c401d80fa03d46e6876100d900660ad8106802b0b54000400f84520212000c00103ba0252000c001001311cc04a400180f6022400a800100ce032c0698009001e1f6c40380c7011a0ccc33d92390f96135410f802502d9003e409859706660cd427140098112005400080d300ce00dc04a807b010e0cd41a780e10192022440587db030e3684004806f21aa03ec2378c51182e2fd493e8c528013) (q (ReplayFast.packedGroup 5 0x2543ed80370092000400380690006076c237801d013e011c88984690dde49f401f4007806e016c33a880b1b9a11a42378006800b0254005846f0009001e003806c8017012405a8eb500d1001e08c8001024e34ca002c037012a00640068dcc800701a404a80890109000600080290006001c01a802b0156000c0148007000a00d437d87f90fb601c400180050071001e00380bd0002021c0ef4007800600a411380070002021c002806300161f6c05f400b800600a406980070002021c027800b148215bc03781b901620e0c04580150b921dca005c00700c60004001802901a606741138007010e0014079801e800f00a400180050fee1f8400381d700a9001e001802900ed000e00080290006001c0219322800f001c049874b00ba030c00981730052000c00287e50206004404b4007800600a401986f7036e0002001c001010e08bc01880a48003000401d8007001600a4002800300821fda001c00b005200140f48001000e021c00282170aaa153404186a300e61a942f780748003001c0058029000a0004260809303ad00060008469009d0006003800b010e00a400189370002085a001c0030639001e0058029000a00d40088ca10066001c991804f0fca11a40e440078052002c01a80330e96003c1f586eb0dea001c00b869b0035003e014800b006a00cc6508011000a003c0e487e503d1003e014800b006a003c2a28011010e332403e80170d36076200bc00b005d003e014800b006601ac09280c1012607c2005c0950016008c0438029101611cc010805f067e023a005c087042e012c01180870052009c0308065002e1f942aa847b031a02b405d800f001609bc01d8024802f018403280270046021c0148005044e005c3f181d4802f001400b4027810e12b2011c087008a12b4022806b00520014011932b0fee00b40284023808a008c847803d008a008c0358029000a15bc22380c5004d008e0358029000a008c09887f501820142022c02907ce28140148054805b03040984027805a0d4c03f823a800f142c01e8007004e01142748ea105ea3a2a022c2132079001e285803d000e081427681ff0139001e27384eb000d005e00b87f88073423418e4031940a0002013cfef05ea410200dc0910089005e3ed8094801f206c28d8bfc800b021c00d86790cf6003c7c880050afe19d40358217007200f402b807700621fac3168017033a1bc428484cf025a09140e3401780d600e401e82170afe3e4402b80310c5a141c267802d004e04b400b840b08f9006e33d800f0fda021c10b8057003500e62c982ce801f19ec00787ed010e085c017c2732635003e33d800f014a) (ReplayFast.packedGroup 0 0x9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30954 : (runProg 6 (evenMask 217) (s30954,get4 s30954 0) p30954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h56 h60 h64 h78 h84 h87 h95 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3234 u31 31) u64 64),Z7508,(R u1 Z3 1)⟩,⟨Z615,(R (R Z4608 u56 56) u120 120),Z615,Z615⟩,⟨(R u60 Z1423 60),Z5679,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2236 107),Z6486,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z161,Z3506,Z161,Z161⟩,⟨(R Z931 u84 84),(R Z4940 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u95 Z1658 95),Z5903,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3735,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u30 Z1113 30),Z5257,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1879,(R Z6108 u16 16),Z1879,Z1879⟩,⟨Z2575,Z6967,Z2575,Z2575⟩⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,⟨Z1287,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1287,Z1287⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R Z7321 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,Z7576,(R u65 Z28 65)⟩,⟨(R u30 (R u14 Z677 14) 30),(R Z4768 u84 84),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5719,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6544,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R Z190 u84 84),Z3561,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨Z1742,Z5984,Z1742,Z1742⟩,⟨Z2484,Z6824,Z2484,Z2484⟩⟩,⟨⟨Z348,Z3793,Z348,Z348⟩,⟨(R Z1146 u94 94),(R (R Z5309 u56 56) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1930 109),(R Z6170 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R Z7026 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z507 u78 78),Z4250,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1318 30),Z5475,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2086,Z6356,Z2086,Z2086⟩,⟨(R Z2971 u62 62),(R Z7360 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3392,Z7673,(R u65 Z62 65)⟩,⟨Z812,Z4804,Z812,Z812⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5755,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u45 Z2311 45),Z6664,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1008,Z5020,Z1008,Z1008⟩,⟨Z1781,Z6032,Z1781,Z1781⟩,⟨(R u113 Z2510 113),Z6895,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z381,Z3845,Z381,Z381⟩,⟨(R u95 (R u87 Z1189 87) 95),(R Z5357 u84 84),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1968,Z6214,Z1968,Z1968⟩,⟨(R u49 Z2694 49),(R Z7186 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4456 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1348,Z5598,Z1348,Z1348⟩,⟨Z2155,Z6402,Z2155,Z2155⟩,⟨(R u60 Z3056 60),Z7412,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R Z7839 u64 64),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4860,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 (R u87 Z1609 87) 95),Z5797,(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2328 109),Z6725,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z289,Z3675,Z289,Z289⟩,⟨Z1096,(R Z5202 u84 84),Z1096,Z1096⟩,⟨Z1841,Z6064,Z1841,Z1841⟩,⟨(R u49 Z2528 49),Z6934,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z399,Z3882,Z399,Z399⟩,⟨(R Z1227 u56 56),(R Z5377 u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1991,(R Z6250 u16 16),Z1991,Z1991⟩,⟨(R u126 Z2768 126),(R Z7277 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z592,Z4535,Z592,Z592⟩,⟨Z1388,Z5646,Z1388,Z1388⟩,⟨(R u43 Z2213 43),Z6444,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7448,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3258,Z7547,(R u1 Z8 1)⟩,⟨(R u45 (R u14 Z622 14) 45),Z4676,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u60 Z1429 60),(R (R Z5689 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2240 107),Z6494,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z165,Z3522,Z165,Z165⟩,⟨Z936,(R Z4947 u84 84),Z936,Z936⟩,⟨Z1668,Z5958,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6787,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z331,Z3759,Z331,Z331⟩,⟨Z1125,(R (R Z5273 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1885,Z6122,Z1885,Z1885⟩,⟨(R u49 Z2586 49),Z6972,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z475,(R (R Z4107 u56 56) u120 120),Z475,Z475⟩,⟨Z1301,Z5434,Z1301,Z1301⟩,⟨Z2056,Z6304,Z2056,Z2056⟩,⟨(R u49 Z2898 49),(R Z7327 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R Z7622 u64 64),(R u65 Z34 65)⟩,⟨Z724,Z4783,Z724,Z724⟩,⟨(R u30 Z1473 30),Z5727,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2273 107),Z6552,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z194,Z3578,Z194,Z194⟩,⟨Z996,Z4993,Z996,Z996⟩,⟨Z1755,Z5992,Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨(R u87 Z1177 87),(R Z5342 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨(R Z2651 u56 56),(R Z7056 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4271 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1322,Z5487,Z1322,Z1322⟩,⟨(R Z2096 u120 120),Z6364,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 Z2990 126),(R (R Z7382 u16 16) u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,(R Z7681 u64 64),(R u65 Z66 65)⟩,⟨Z822,Z4830,Z822,Z822⟩,⟨(R u30 (R u14 Z1536 14) 30),Z5762,(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u109 Z2315 109),Z6684,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3635,Z247,Z247⟩,⟨(R Z1064 u23 23),(R (R Z5038 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1792 43),(R Z6040 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2514 113),Z6905,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z385,Z3858,Z385,Z385⟩,⟨(R u87 Z1193 87),(R Z5363 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1975,Z6222,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7192,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z557 107),Z4484,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1355 u94 94),Z5608,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2175,Z6412,Z2175,Z2175⟩,⟨(R (R u60 Z3073 60) u64 64),Z7419,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R (R Z4872 u56 56) u120 120),Z883,Z883⟩,⟨(R u95 (R u87 Z1613 87) 95),(R (R Z5807 u56 56) u120 120),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6742,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z296,Z3684,Z296,Z296⟩,⟨(R u30 Z1100 30),Z5211,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1850,Z6080,Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z403,(R Z3985 u84 84),Z403,Z403⟩,⟨Z1241,(R Z5385 u84 84),Z1241,Z1241⟩,⟨Z1995,(R Z6268 u16 16),Z1995,Z1995⟩,⟨(R u126 Z2780 126),(R Z7294 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z599,(R (R Z4539 u56 56) u120 120),Z599,Z599⟩,⟨(R u95 Z1392 95),Z5657,(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨(R u43 Z2223 43),Z6452,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3195 126),Z7468,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3306 126),Z7557,(R u65 Z19 65)⟩,⟨(R u45 Z631 45),(R (R Z4720 u56 56) u120 120),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1440,Z5701,Z1440,Z1440⟩,⟨(R u43 Z2244 43),Z6510,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z174,Z3546,Z174,Z174⟩,⟨Z960,Z4955,Z960,Z960⟩,⟨(R Z1677 u94 94),(R Z5966 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R Z2456 u64 64),Z6794,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z335,Z3763,Z335,Z335⟩,⟨Z1133,Z5287,Z1133,Z1133⟩,⟨Z1889,Z6132,Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z6978,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z4208,Z488,Z488⟩,⟨Z1306,Z5447,Z1306,Z1306⟩,⟨Z2064,Z6332,Z2064,Z2064⟩,⟨(R u113 Z2928 113),(R Z7333 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7629 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4790 u84 84),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1503 95),Z5737,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2299 45),Z6562,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3599,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1000,Z5002,Z1000,Z1000⟩,⟨Z1771,Z6008,Z1771,Z1771⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z365,Z3817,Z365,Z365⟩,⟨(R u87 Z1181 87),(R Z5347 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1956,Z6186,Z1956,Z1956⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7117 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1327,(R (R Z5499 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2100 u120 120),Z6380,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7391 u16 16) u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3436,(R Z7696 u64 64),(R u65 Z70 65)⟩,⟨(R Z826 u78 78),Z4844,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u95 Z1601 95),Z5768,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2320 109),Z6696,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3652,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1070 87),(R (R Z5053 u56 56) u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1818 107),Z6048,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z6920 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z391,Z3862,Z391,Z391⟩,⟨Z1212,(R Z5367 u84 84),Z1212,Z1212⟩,⟨Z1982,(R Z6234 u16 16),Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z7215,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z573,(R (R Z4497 u56 56) u120 120),Z573,Z573⟩,⟨Z1360,Z5616,Z1360,Z1360⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R (R u60 Z3078 60) u64 64),Z7427,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z904,(R (R Z4894 u56 56) u120 120),Z904,Z904⟩,⟨(R u95 Z1617 95),(R (R Z5824 u56 56) u120 120),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 Z2356 109),(R Z6764 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3712,Z300,Z300⟩,⟨(R u30 Z1104 30),Z5235,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1859,Z6088,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z6954,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4007,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1275,(R (R (R Z5393 u56 56) u84 84) u120 120),Z1275,Z1275⟩,⟨Z2018,(R Z6276 u16 16),Z2018,Z2018⟩,⟨Z2804,(R Z7301 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z605,Z4568,Z605,Z605⟩,⟨Z1413,Z5663,Z1413,Z1413⟩,⟨(R u107 Z2227 107),Z6468,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3205 126),Z7475,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z7571,(R u65 Z23 65)⟩,⟨(R u109 Z660 109),Z4738,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5711,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6522,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z182,Z3555,Z182,Z182⟩,⟨(R u87 Z981 87),(R (R Z4962 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5976,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6812,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z342 87),Z3769,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1142 u94 94),(R (R Z5299 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1913,Z6152,Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z7018,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z500,(R (R Z4237 u56 56) u120 120),Z500,Z500⟩,⟨(R u30 Z1313 30),Z5459,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2079,(R Z6348 u64 64),Z2079,Z2079⟩,⟨Z2946,(R Z7343 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3363,(R Z7651 u64 64),(R u1 Z42 1)⟩,⟨Z808,(R Z4794 u84 84),Z808,Z808⟩,⟨Z1510,(R (R Z5743 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u45 Z2307 45),Z6634,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1004,(R (R Z5008 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1777,Z6018,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R Z6873 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3825,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u95 (R u87 Z1185 87) 95),(R Z5353 u84 84),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1964,Z6196,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z7178 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4452,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1341,Z5588,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6390,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),Z7401,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,(R Z7762 u64 64),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4851,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1605 95),(R (R Z5779 u56 56) u120 120),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2324 109),Z6713,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z277,Z3670,Z277,Z277⟩,⟨Z1077,(R Z5198 u84 84),Z1077,Z1077⟩,⟨(R u107 Z1830 107),Z6056,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),(R Z6928 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z395,Z3868,Z395,Z395⟩,⟨(R Z1222 u23 23),(R Z5373 u84 84),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1987,(R Z6242 u16 16),Z1987,Z1987⟩,⟨(R (R Z2756 u56 56) u62 62),Z7246,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4512,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1383 u31 31),(R (R Z5634 u56 56) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨(R u45 Z3121 45),(R Z7433 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨(R u30 Z1636 30),(R (R Z5853 u56 56) u120 120),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6773 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z307,Z3721,Z307,Z307⟩,⟨(R u30 Z1109 30),Z5246,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1866,Z6096,Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z6961,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1281,(R Z5402 u84 84),Z1281,Z1281⟩,⟨Z2046,(R Z6284 u16 16),Z2046,Z2046⟩,⟨Z2827,(R (R Z7306 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨Z611,(R (R Z4574 u56 56) u120 120),Z611,Z611⟩,⟨Z1419,(R (R Z5668 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z6478,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7485 u64 64),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3235 u31 31) u64 64),Z7526,(R u1 Z4 1)⟩,⟨Z616,(R (R Z4636 u56 56) u120 120),Z616,Z616⟩,⟨(R u60 Z1426 60),Z5682,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2237 107),Z6488,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z162,Z3517,Z162,Z162⟩,⟨(R Z932 u84 84),(R Z4941 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u95 Z1659 95),Z5907,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6781,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3737,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1115 30),Z5258,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1880,Z6116,Z1880,Z1880⟩,⟨(R u49 Z2576 49),Z6969,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4104,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1290,(R Z5411 u84 84),Z1290,Z1290⟩,⟨Z2051,Z6298,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R Z7322 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,(R Z7577 u64 64),(R u65 Z30 65)⟩,⟨(R u30 (R u14 Z688 14) 30),Z4771,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1466,Z5720,Z1466,Z1466⟩,⟨(R u107 Z2269 107),Z6546,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3572,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z993,(R (R Z4987 u56 56) u120 120),Z993,Z993⟩,⟨Z1746,Z5986,Z1746,Z1746⟩,⟨Z2485,Z6825,Z2485,Z2485⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨(R Z1147 u94 94),(R (R (R Z5323 u56 56) u84 84) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1931 109),(R Z6172 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2637 60),(R Z7030 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4252,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1319 30),(R (R Z5477 u56 56) u120 120),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2088,Z6358,Z2088,Z2088⟩,⟨(R u126 Z2978 126),(R (R Z7361 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7674,(R u65 Z63 65)⟩,⟨Z813,(R (R Z4809 u56 56) u120 120),Z813,Z813⟩,⟨(R u30 (R u14 Z1527 14) 30),(R (R Z5757 u56 56) u120 120),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u45 Z2312 45),(R Z6672 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1009,Z5023,Z1009,Z1009⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R Z6900 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z382,Z3847,Z382,Z382⟩,⟨(R u87 Z1190 87),(R Z5358 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,Z6216,Z1969,Z1969⟩,⟨(R u49 Z2700 49),(R (R Z7187 u16 16) u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z551 107),Z4466,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,⟨(R u60 Z3061 60),Z7413,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7841 u64 64),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4864 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1610 95),(R (R Z5798 u56 56) u120 120),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨Z2329,(R Z6730 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z292,Z3679,Z292,Z292⟩,⟨(R u30 Z1097 30),(R Z5203 u84 84),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1843,Z6074,Z1843,Z1843⟩,⟨(R u49 Z2529 49),Z6935,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,⟨(R u87 Z1229 87),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1992,(R Z6252 u16 16),Z1992,Z1992⟩,⟨(R u126 Z2769 126),(R Z7282 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z593,Z4536,Z593,Z593⟩,⟨Z1389,(R (R Z5649 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u43 Z2214 43),(R Z6446 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3185 126),Z7449,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u126 Z3293 126),(R Z7551 u64 64),(R u1 Z9 1)⟩,⟨(R u45 (R u14 Z625 14) 45),(R (R Z4680 u56 56) u120 120),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u60 Z1431 60),Z5693,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2241 107),Z6496,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z166,Z3524,Z166,Z166⟩,⟨(R Z957 u23 23),(R (R (R Z4948 u56 56) u84 84) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1669,Z5960,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6788,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3760,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1127,(R (R Z5281 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1886,Z6124,Z1886,Z1886⟩,⟨(R u49 Z2587 49),Z6975,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4108 u56 56) u120 120),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1302,(R (R Z5439 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2058,Z6306,Z2058,Z2058⟩,⟨(R u49 Z2902 49),(R Z7328 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7623,Z35⟩,⟨(R Z746 u16 16),(R Z4787 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1474 30),(R (R Z5728 u56 56) u120 120),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2275 107),Z6554,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z997,Z4997,Z997,Z997⟩,⟨Z1756,Z6005,Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨(R u87 Z1178 87),(R Z5343 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1949,Z6180,Z1949,Z1949⟩,⟨(R (R Z2675 u120 120) u124 124),Z7090,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,(R Z4280 u84 84),Z512,Z512⟩,⟨(R u30 Z1324 30),(R (R Z5490 u56 56) u120 120),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2097,Z6374,Z2097,Z2097⟩,⟨(R u126 Z2991 126),(R Z7383 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z7683,(R u65 Z67 65)⟩,⟨Z823,Z4833,Z823,Z823⟩,⟨(R (R u30 Z1541 30) u62 62),Z5763,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2316 109),(R Z6686 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3637,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1065 u23 23),(R (R Z5043 u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z1801 43),Z6042,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),Z6913,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z5364 u84 84),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4493,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1356 u94 94),Z5609,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7422 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,(R (R Z4879 u56 56) u120 120),Z894,Z894⟩,⟨(R u95 Z1614 95),(R (R Z5813 u56 56) u120 120),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2334 45),(R Z6747 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3707,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1101,Z5213,Z1101,Z1101⟩,⟨Z1853,Z6082,Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z404,(R Z3987 u84 84),Z404,Z404⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5386 u56 56) u84 84) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2002,(R Z6270 u16 16),Z2002,Z2002⟩,⟨(R Z2783 u120 120),(R Z7295 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z602,(R (R Z4540 u56 56) u120 120),Z602,Z602⟩,⟨Z1394,Z5658,Z1394,Z1394⟩,⟨(R u43 Z2224 43),Z6454,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3196 126),Z7469,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3315 u120 120) u124 124),Z7558,(R u65 Z20 65)⟩,⟨(R u45 Z634 45),Z4734,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1442,(R (R Z5704 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6514,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z176,Z3547,Z176,Z176⟩,⟨(R Z962 u23 23),Z4957,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5968 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z6796,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u87 Z336 87),Z3764,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1134,(R (R Z5288 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1890,Z6144,Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z6980,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z489,Z4214,Z489,Z489⟩,⟨Z1307,(R (R Z5450 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2067,Z6334,Z2067,Z2067⟩,⟨(R u113 Z2934 113),(R Z7338 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z7646,(R u1 Z39 1)⟩,⟨(R u95 Z753 95),(R Z4791 u84 84),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1504 95),Z5738,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u45 Z2300 45),Z6564,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3601,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1001,Z5003,Z1001,Z1001⟩,⟨Z1772,Z6012,Z1772,Z1772⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z366,Z3818,Z366,Z366⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1957,Z6188,Z1957,Z1957⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7173 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4312 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨(R Z2101 u120 120),Z6382,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7393 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7754,(R u65 Z71 65)⟩,⟨(R Z827 u78 78),(R (R Z4845 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u95 Z1602 95),Z5769,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2321 109),(R Z6708 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3653,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u87 Z1071 87),(R Z5195 u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u107 Z1819 107),Z6050,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6925 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z392,Z3863,Z392,Z392⟩,⟨Z1213,(R Z5368 u84 84),Z1213,Z1213⟩,⟨Z1984,(R Z6236 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z7223,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z579,(R (R Z4498 u56 56) u120 120),Z579,Z579⟩,⟨Z1362,Z5620,Z1362,Z1362⟩,⟨Z2201,Z6430,Z2201,Z2201⟩,⟨Z3105,Z7428,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3493,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z905,Z4897,Z905,Z905⟩,⟨(R u95 (R u87 Z1618 87) 95),(R (R Z5828 u56 56) u120 120),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2357 109),(R Z6766 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z302,Z3715,Z302,Z302⟩,⟨Z1105,Z5236,Z1105,Z1105⟩,⟨Z1861,Z6090,Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R Z6958 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1276,(R Z5396 u84 84),Z1276,Z1276⟩,⟨Z2032,(R Z6278 u16 16),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7302 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z607,Z4570,Z607,Z607⟩,⟨Z1416,Z5664,Z1416,Z1416⟩,⟨(R u107 Z2228 107),Z6470,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R Z3206 u94 94) 126),(R Z7478 u64 64),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,Z7572,(R u65 Z24 65)⟩,⟨(R u109 Z663 109),Z4739,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1462 u124 124),Z5712,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2249 43),Z6524,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z185,Z3557,Z185,Z185⟩,⟨(R Z986 u84 84),Z4979,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,Z6819,Z2481,Z2481⟩⟩,⟨⟨(R u87 Z343 87),Z3771,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1143 u94 94),Z5302,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1918 109),Z6156,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z7021 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z501,(R (R Z4238 u56 56) u120 120),Z501,Z501⟩,⟨(R u30 Z1314 30),(R (R Z5460 u56 56) u120 120),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2080,Z6350,Z2080,Z2080⟩,⟨(R u60 Z2949 60),(R Z7351 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3378,Z7667,(R u1 Z43 1)⟩,⟨Z809,(R (R (R Z4795 u56 56) u84 84) u120 120),Z809,Z809⟩,⟨(R Z1517 u94 94),Z5746,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2308 45),Z6640,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1005,Z5011,Z1005,Z1005⟩,⟨Z1778,Z6020,Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R Z6877 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3830,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1186 87),(R Z5354 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,⟨(R u49 Z2686 49),(R Z7182 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4453 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1342,Z5593,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6392,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),Z7405,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R Z7822 u64 64),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4854,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R (R Z5785 u56 56) u120 120),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 Z2325 109),(R Z6715 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z283,Z3671,Z283,Z283⟩,⟨(R u87 Z1083 87),(R Z5199 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,Z6058,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z6930 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z396,Z3875,Z396,Z396⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5374 u84 84),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1988,(R Z6244 u16 16),Z1988,Z1988⟩,⟨(R Z2757 u56 56),(R Z7247 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z589,Z4516,Z589,Z589⟩,⟨Z1384,Z5638,Z1384,Z1384⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7434,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨Z158,Z3500,Z158,Z158⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5856,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6774 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z309,Z3722,Z309,Z309⟩,⟨(R u30 Z1110 30),Z5247,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1875,(R Z6100 u64 64),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z6964,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1283,(R Z5403 u84 84),Z1283,Z1283⟩,⟨Z2047,(R Z6288 u16 16),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R Z7310 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z612,(R (R Z4575 u56 56) u120 120),Z612,Z612⟩,⟨(R u60 Z1420 60),Z5671,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2233 107),Z6480,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7489,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3236 u31 31) u64 64),Z7527,(R u1 Z5 1)⟩,⟨Z617,(R (R Z4660 u56 56) u120 120),Z617,Z617⟩,⟨Z1427,(R (R Z5683 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2238 107),(R Z6490 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z163,Z3519,Z163,Z163⟩,⟨(R Z933 u84 84),(R Z4942 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u95 Z1660 95),Z5954,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6783,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z328,Z3756,Z328,Z328⟩,⟨Z1122,(R (R Z5264 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨(R u49 Z2578 49),(R Z6970 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4105 u56 56) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1292,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1292,Z1292⟩,⟨Z2053,Z6300,Z2053,Z2053⟩,⟨(R Z2834 u120 120),(R Z7325 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7593,(R u65 Z31 65)⟩,⟨(R u30 (R u14 Z691 14) 30),Z4773,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R u30 Z1471 30),(R (R Z5721 u56 56) u120 120),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2270 107),Z6548,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3574,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z994,Z4991,Z994,Z994⟩,⟨Z1749,Z5988,Z1749,Z1749⟩,⟨Z2486,(R Z6828 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨(R u87 Z1175 87),(R Z5340 u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 Z1936 109),Z6174,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2643 60),Z7032,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z509,(R Z4268 u84 84),Z509,Z509⟩,⟨(R u30 Z1320 30),Z5480,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2090,Z6360,Z2090,Z2090⟩,⟨(R u126 Z2979 126),(R Z7378 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R Z7677 u64 64),(R u65 Z64 65)⟩,⟨Z820,Z4812,Z820,Z820⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5760,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2313 109),Z6676,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1042,(R (R Z5025 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1784,Z6036,Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R Z6901 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z383,Z3848,Z383,Z383⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1972,Z6218,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z7190,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z554 107),Z4468,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1353,(R (R Z5604 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2173,Z6406,Z2173,Z2173⟩,⟨(R u60 Z3067 60),Z7417,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7842 u64 64),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4867,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1611 95),Z5802,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2330 45),(R Z6732 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1098,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1098,Z1098⟩,⟨Z1847,Z6076,Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6936,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨(R u87 Z1230 87),(R Z5381 u84 84),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1993,(R Z6256 u16 16),Z1993,Z1993⟩,⟨(R u126 Z2777 126),(R Z7286 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z596,(R (R Z4537 u56 56) u120 120),Z596,Z596⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨(R u43 Z2221 43),(R Z6448 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z3186 126),Z7451,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3294 126),Z7552,(R u1 Z12 1)⟩,⟨(R u45 (R u14 Z627 14) 45),(R (R Z4696 u56 56) u120 120),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u60 Z1432 60),(R (R Z5694 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2242,Z6506,Z2242,Z2242⟩⟩,⟨⟨Z167,Z3525,Z167,Z167⟩,⟨(R Z958 u23 23),(R Z4951 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1670,Z5962,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6789,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z333,Z3761,Z333,Z333⟩,⟨Z1128,Z5284,Z1128,Z1128⟩,⟨Z1887,Z6126,Z1887,Z1887⟩,⟨(R u49 Z2588 49),Z6976,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4189 u84 84),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨Z2060,Z6312,Z2060,Z2060⟩,⟨(R u49 Z2911 49),(R Z7330 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7626 u64 64),(R u1 Z36 1)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4788 u84 84),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u30 Z1475 30),Z5731,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2277 107),Z6558,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z998,(R (R Z4998 u56 56) u120 120),Z998,Z998⟩,⟨Z1768,Z6006,Z1768,Z1768⟩,⟨(R u49 Z2493 49),(R Z6847 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z360,Z3814,Z360,Z360⟩,⟨(R u95 (R u87 Z1179 87) 95),(R Z5344 u84 84),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1950,Z6182,Z1950,Z1950⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7094 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4296 u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1325 30),Z5494,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2098 u120 120),Z6376,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2996 u124 124),(R Z7384 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R Z7684 u64 64),(R u65 Z68 65)⟩,⟨(R Z824 u78 78),(R (R Z4834 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u95 Z1599 95),(R (R Z5764 u56 56) u120 120),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2317 109),(R Z6688 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3639,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1067,(R (R Z5047 u56 56) u120 120),Z1067,Z1067⟩,⟨(R u43 Z1802 43),Z6044,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2516 113),(R Z6917 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z387,Z3860,Z387,Z387⟩,⟨(R u87 Z1197 87),(R Z5365 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1979,(R Z6230 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2719 113),(R Z7201 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z559,Z4495,Z559,Z559⟩,⟨(R Z1358 u94 94),Z5611,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,⟨(R (R u60 Z3075 60) u64 64),Z7423,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,(R (R Z4885 u56 56) u120 120),Z898,Z898⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (R Z5819 u56 56) u120 120),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6758,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3708,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1102,(R (R Z5218 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z6945 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z405,Z4004,Z405,Z405⟩,⟨Z1254,(R Z5391 u84 84),Z1254,Z1254⟩,⟨Z2006,(R Z6272 u16 16),Z2006,Z2006⟩,⟨Z2787,(R Z7296 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z603,Z4556,Z603,Z603⟩,⟨(R u95 Z1397 95),(R (R Z5659 u56 56) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2225 43),Z6456,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3198 126),Z7470,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R Z7560 u64 64),(R u65 Z21 65)⟩,⟨(R u109 Z657 109),(R Z4735 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1445,Z5709,Z1445,Z1445⟩,⟨(R u43 Z2246 43),Z6516,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z178,Z3550,Z178,Z178⟩,⟨(R u87 Z979 87),Z4960,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5972,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6800,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u87 Z340 87),Z3765,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1137,Z5291,Z1137,Z1137⟩,⟨(R u45 Z1892 45),Z6148,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z6981 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z4216,Z495,Z495⟩,⟨(R u30 Z1308 30),Z5455,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2076,Z6336,Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7339 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7647,(R u1 Z40 1)⟩,⟨(R u95 Z758 95),(R Z4792 u84 84),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u95 Z1506 95),(R (R Z5739 u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2301 45),(R Z6566 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3602,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1002,Z5006,Z1002,Z1002⟩,⟨Z1774,Z6014,Z1774,Z1774⟩,⟨(R u49 Z2502 49),Z6871,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z369,Z3821,Z369,Z369⟩,⟨(R u95 (R u87 Z1183 87) 95),(R Z5351 u84 84),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1959,Z6190,Z1959,Z1959⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7175 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u43 Z525 43),Z4424,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1336,(R (R Z5505 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2102,Z6384,Z2102,Z2102⟩,⟨(R u107 Z3037 107),(R (R Z7394 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨Z87,Z3439,(R Z7758 u64 64),Z87⟩,⟨Z828,Z4848,Z828,Z828⟩,⟨(R u95 (R u87 Z1603 87) 95),(R (R Z5770 u56 56) u120 120),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 Z2322 109),(R Z6710 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z270,Z3654,Z270,Z270⟩,⟨(R u87 Z1072 87),(R Z5196 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u107 Z1827 107),Z6052,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R Z6926 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z393,Z3864,Z393,Z393⟩,⟨Z1215,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1215,Z1215⟩,⟨Z1985,(R Z6238 u16 16),Z1985,Z1985⟩,⟨Z2731,(R Z7226 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4499 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1364,(R (R Z5621 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2202,Z6432,Z2202,Z2202⟩,⟨(R u45 Z3117 45),Z7429,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z906,(R (R Z4900 u56 56) u120 120),Z906,Z906⟩,⟨(R u95 Z1621 95),Z5838,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6767 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z304,Z3716,Z304,Z304⟩,⟨(R u30 Z1106 30),Z5242,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1862,Z6092,Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z6959,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1278,(R Z5398 u84 84),Z1278,Z1278⟩,⟨Z2043,(R Z6280 u16 16),Z2043,Z2043⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7303 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z608,Z4572,Z608,Z608⟩,⟨(R u60 Z1417 60),Z5665,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2229 107),Z6472,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R Z3207 u94 94) 126),Z7479,(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,Z7573,(R u65 Z25 65)⟩,⟨(R u109 Z664 109),Z4745,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5713 u56 56) u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6532 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R Z188 u84 84),Z3559,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z990,Z4980,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5980,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,Z6822,Z2482,Z2482⟩⟩,⟨⟨(R u87 Z345 87),Z3773,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1144,(R (R Z5303 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u109 Z1924 109),Z6160,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z7023,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,(R (R Z4239 u56 56) u120 120),Z505,Z505⟩,⟨Z1316,(R (R Z5469 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2082,Z6352,Z2082,Z2082⟩,⟨(R u60 Z2960 60),(R (R Z7352 u16 16) u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7668,(R u1 Z44 1)⟩,⟨Z810,(R Z4798 u84 84),Z810,Z810⟩,⟨(R u30 Z1520 30),(R (R Z5749 u56 56) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2309 45),Z6648,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1006,Z5013,Z1006,Z1006⟩,⟨Z1779,Z6024,Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R Z6885 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3842,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1187 87),(R Z5355 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1966,Z6208,Z1966,Z1966⟩,⟨(R u49 Z2688 49),(R Z7183 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4454 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1343,(R (R Z5594 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6396,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7406,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R Z7829 u64 64),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4855 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 (R u87 Z1607 87) 95),Z5790,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2326 109),Z6716,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨Z1093,(R Z5200 u84 84),Z1093,Z1093⟩,⟨Z1837,Z6060,Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R (R Z6931 u16 16) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z397,Z3880,Z397,Z397⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5375 u84 84),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1989,(R Z6246 u16 16),Z1989,Z1989⟩,⟨(R Z2759 u62 62),Z7255,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4533,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1385 u31 31),(R (R Z5639 u56 56) u120 120),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2206,Z6440,Z2206,Z2206⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7442,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3501,Z159,Z159⟩,⟨Z927,(R (R Z4933 u56 56) u120 120),Z927,Z927⟩,⟨(R u95 Z1656 95),(R (R Z5859 u56 56) u120 120),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨Z2382,(R (R Z6778 u16 16) u64 64),Z2382,Z2382⟩⟩,⟨⟨Z315,Z3724,Z315,Z315⟩,⟨Z1111,Z5253,Z1111,Z1111⟩,⟨Z1876,Z6102,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z6965,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1284,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1284,Z1284⟩,⟨Z2048,(R (R Z6289 u16 16) u64 64),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R Z7315 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z613,(R (R Z4576 u56 56) u120 120),Z613,Z613⟩,⟨Z1421,Z5675,Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z6482,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3211,Z7502,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u95 Z3246 95),(R Z7530 u64 64),(R u1 Z7 1)⟩,⟨Z618,Z4674,Z618,Z618⟩,⟨(R u60 Z1428 60),Z5686,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2239 107),(R Z6492 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z164,Z3521,Z164,Z164⟩,⟨Z934,(R Z4946 u84 84),Z934,Z934⟩,⟨(R u95 Z1661 95),Z5956,(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6786,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3758,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1124,Z5267,Z1124,Z1124⟩,⟨Z1884,Z6120,Z1884,Z1884⟩,⟨(R u49 Z2579 49),Z6971,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4106 u56 56) u120 120),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1299,Z5431,Z1299,Z1299⟩,⟨Z2054,Z6302,Z2054,Z2054⟩,⟨Z2893,(R Z7326 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R Z7617 u64 64),(R u65 Z32 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R (R Z4780 u56 56) u120 120),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u30 Z1472 30),Z5724,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2272 107),Z6550,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3575,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z995,Z4992,Z995,Z995⟩,⟨Z1754,Z5990,Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6833,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z356,Z3810,Z356,Z356⟩,⟨(R u95 (R u87 Z1176 87) 95),(R Z5341 u84 84),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1939,Z6176,Z1939,Z1939⟩,⟨(R u60 Z2648 60),(R Z7033 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4269 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1321,(R (R Z5484 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2093,Z6362,Z2093,Z2093⟩,⟨(R u126 Z2989 126),(R Z7379 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,Z7678,(R u65 Z65 65)⟩,⟨Z821,Z4827,Z821,Z821⟩,⟨(R u30 (R u14 Z1533 14) 30),Z5761,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3633,Z244,Z244⟩,⟨(R Z1063 u23 23),(R (R Z5032 u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z1789 43),(R Z6038 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z6904,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R u95 (R u87 Z1192 87) 95),(R Z5362 u84 84),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1973,Z6220,Z1973,Z1973⟩,⟨(R u113 Z2712 113),Z7191,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4476,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1354 u94 94),Z5607,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2174,Z6410,Z2174,Z2174⟩,⟨(R u60 Z3068 60),Z7418,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R Z5803 u56 56) u120 120),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u45 Z2331 45),Z6736,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3683,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1099,(R Z5207 u84 84),Z1099,Z1099⟩,⟨Z1849,Z6078,Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6940,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z402,Z3886,Z402,Z402⟩,⟨(R u87 Z1235 87),(R Z5384 u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1994,(R Z6266 u16 16),Z1994,Z1994⟩,⟨(R u126 Z2778 126),(R Z7293 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z597,(R (R Z4538 u56 56) u120 120),Z597,Z597⟩,⟨(R u95 Z1391 95),Z5655,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2222 43),Z6450,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3189 126),(R Z7452 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,(R Z7556 u64 64),(R u1 Z18 1)⟩,⟨(R u45 (R u14 Z628 14) 45),Z4708,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u60 Z1433 60),(R (R Z5698 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2243 43),Z6508,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z172,Z3545,Z172,Z172⟩,⟨(R Z959 u23 23),Z4954,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1671,Z5964,Z1671,Z1671⟩,⟨Z2435,(R Z6792 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u87 Z334 87),Z3762,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1131,Z5285,Z1131,Z1131⟩,⟨Z1888,Z6130,Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z6977,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z483,(R Z4192 u84 84),Z483,Z483⟩,⟨Z1305,Z5446,Z1305,Z1305⟩,⟨Z2062,Z6328,Z2062,Z2062⟩,⟨(R u113 Z2921 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7628,(R u1 Z37 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4789 u84 84),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1492 u31 31),(R (R Z5734 u56 56) u120 120),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2298 45),Z6560,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u1 Z205 1),Z3598,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z999,Z5001,Z999,Z999⟩,⟨Z1770,Z6007,Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z6863,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z363,Z3816,Z363,Z363⟩,⟨(R u87 Z1180 87),(R Z5346 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1955,Z6184,Z1955,Z1955⟩,⟨(R (R Z2677 u84 84) u120 120),Z7112,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1326 30),(R (R Z5495 u56 56) u120 120),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R Z2099 u120 120),Z6378,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7390 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,Z7695,(R u65 Z69 65)⟩,⟨(R Z825 u78 78),Z4838,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u95 (R u87 Z1600 87) 95),Z5767,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2319 109),Z6692,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3641,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1068 u23 23),Z5050,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1815 107),Z6046,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),(R Z6919 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z390,Z3861,Z390,Z390⟩,⟨Z1201,(R Z5366 u84 84),Z1201,Z1201⟩,⟨Z1981,(R Z6232 u64 64),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7214 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z4496,Z565,Z565⟩,⟨(R Z1359 u94 94),(R (R Z5613 u56 56) u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨(R (R u60 Z3077 60) u64 64),Z7424,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z899,(R (R Z4890 u56 56) u120 120),Z899,Z899⟩,⟨(R u95 (R u87 Z1616 87) 95),Z5823,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6763 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3710,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1103 30),Z5221,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1858,Z6086,Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z6947,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,⟨Z1255,(R Z5392 u84 84),Z1255,Z1255⟩,⟨Z2017,(R Z6274 u16 16),Z2017,Z2017⟩,⟨Z2801,(R Z7297 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z604,Z4560,Z604,Z604⟩,⟨Z1410,Z5662,Z1410,Z1410⟩,⟨(R u107 Z2226 107),Z6466,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3201 126),Z7474,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,Z7568,(R u65 Z22 65)⟩,⟨(R u109 Z659 109),Z4736,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1451,Z5710,Z1451,Z1451⟩,⟨(R u43 Z2247 43),Z6518,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z180,Z3553,Z180,Z180⟩,⟨(R u87 Z980 87),Z4961,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5974,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6801,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z341,Z3767,Z341,Z341⟩,⟨Z1140,(R (R Z5294 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u45 Z1898 45),Z6150,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2613 113),Z6997,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z4236,Z499,Z499⟩,⟨(R u30 Z1312 30),Z5458,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2077,Z6344,Z2077,Z2077⟩,⟨Z2942,(R (R Z7342 u16 16) u64 64),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7648,(R u1 Z41 1)⟩,⟨Z772,(R Z4793 u84 84),Z772,Z772⟩,⟨(R u95 Z1507 95),Z5742,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2306 45),(R Z6568 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z218,Z3613,Z218,Z218⟩,⟨Z1003,Z5007,Z1003,Z1003⟩,⟨Z1775,Z6016,Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6872,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,Z3823,Z372,Z372⟩,⟨(R u87 Z1184 87),(R Z5352 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1962,Z6194,Z1962,Z1962⟩,⟨Z2681,(R Z7177 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z530 43),Z4426,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1337,Z5587,Z1337,Z1337⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6388,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7399,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7759,Z88⟩,⟨(R Z829 u78 78),Z4849,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u95 Z1604 95),(R (R Z5775 u56 56) u120 120),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2323 109),(R Z6712 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z276,Z3656,Z276,Z276⟩,⟨Z1076,(R Z5197 u84 84),Z1076,Z1076⟩,⟨(R u107 Z1828 107),Z6054,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z6927 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z394,Z3866,Z394,Z394⟩,⟨Z1218,(R Z5372 u84 84),Z1218,Z1218⟩,⟨Z1986,(R Z6240 u16 16),Z1986,Z1986⟩,⟨Z2734,Z7234,Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4500 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1382 u31 31),(R (R Z5628 u56 56) u120 120),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2203,Z6434,Z2203,Z2203⟩,⟨(R u45 Z3119 45),Z7430,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z139,Z139⟩,⟨Z907,(R Z4921 u84 84),Z907,Z907⟩,⟨Z1625,(R (R Z5843 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z6769 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z305,Z3719,Z305,Z305⟩,⟨Z1107,(R (R Z5243 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1863,Z6094,Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z6960,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4036 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1279,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1279,Z1279⟩,⟨Z2044,(R Z6282 u16 16),Z2044,Z2044⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7305 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z610,(R (R Z4573 u56 56) u120 120),Z610,Z610⟩,⟨Z1418,Z5666,Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z6476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7482 u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,Z7574,(R u65 Z27 65)⟩,⟨(R Z665 u78 78),(R (R Z4747 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5716,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2251 43),Z6542,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z189,Z3560,Z189,Z189⟩,⟨Z991,Z4981,Z991,Z991⟩,⟨Z1731,Z5982,Z1731,Z1731⟩,⟨Z2483,Z6823,Z2483,Z2483⟩⟩,⟨⟨(R u87 Z346 87),Z3774,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1145 u94 94),Z5306,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1925 109),(R Z6168 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z7025,Z2626,Z2626⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4240 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,Z5473,Z1317,Z1317⟩,⟨Z2084,Z6354,Z2084,Z2084⟩,⟨(R u60 Z2962 60),(R Z7357 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7669,(R u1 Z45 1)⟩,⟨Z811,Z4801,Z811,Z811⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5753,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u45 Z2310 45),(R Z6652 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3618,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1007,(R (R Z5017 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1780,(R Z6028 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z6889,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3843,Z380,Z380⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z5356 u84 84),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1967,Z6210,Z1967,Z1967⟩,⟨(R u49 Z2692 49),(R Z7184 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4455 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1347,Z5597,Z1347,Z1347⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u124 124),Z7411,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,(R Z7836 u64 64),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4858,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1608 95),(R (R Z5792 u56 56) u120 120),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2327 109),Z6719,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z286,Z3674,Z286,Z286⟩,⟨Z1095,(R Z5201 u84 84),Z1095,Z1095⟩,⟨Z1840,Z6062,Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6933,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z398,Z3881,Z398,Z398⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5376 u84 84),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1990,(R Z6248 u16 16),Z1990,Z1990⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7256 u64 64),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4534,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u95 Z1387 95),(R (R Z5643 u56 56) u120 120),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u43 Z2212 43),Z6442,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7443 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3505,Z160,Z160⟩,⟨(R Z930 u84 84),(R Z4939 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u95 Z1657 95),(R (R Z5865 u56 56) u120 120),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z318,Z3733,Z318,Z318⟩,⟨(R u30 Z1112 30),(R (R Z5254 u56 56) u120 120),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1877,(R Z6106 u16 16),Z1877,Z1877⟩,⟨Z2574,Z6966,Z2574,Z2574⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨Z1286,(R Z5407 u84 84),Z1286,Z1286⟩,⟨Z2049,(R (R Z6292 u16 16) u64 64),Z2049,Z2049⟩,⟨Z2830,(R Z7320 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z614,Z4588,Z614,Z614⟩,⟨(R u60 Z1422 60),(R (R Z5676 u56 56) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2235 107),Z6484,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3232 u64 64),Z7507,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30954 ok30954)
