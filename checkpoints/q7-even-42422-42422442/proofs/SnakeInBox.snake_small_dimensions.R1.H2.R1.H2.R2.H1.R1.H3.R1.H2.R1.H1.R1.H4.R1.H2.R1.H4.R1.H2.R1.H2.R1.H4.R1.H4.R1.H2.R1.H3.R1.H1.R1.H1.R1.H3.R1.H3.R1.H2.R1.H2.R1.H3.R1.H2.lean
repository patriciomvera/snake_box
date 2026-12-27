import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s32840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 139650862661696) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270277) (lf 9002776796880513089548) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 129754989428796) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 909327) (lf 7822320312737077985344) (lf 909327) (lf 909327)) (node (lf 16174915785) (lf 90169885884436) (lf 16174915785) (lf 16174915785)) (lf 132507057627309)) (node (node (lf 79724190736521) (lf 900827138461597726) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1004403882979688484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1044932980823097394) (lf 1777753) (lf 1777753)) (lf 1117027414004498644)) (node (node (lf 8191075032088930599054) (lf 7822176171160722800656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117047) (lf 6936714436824497684488) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 8707691956389057855526) (lf 2089183) (lf 2089183)) (lf 1139548161054703836))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 116562057658446) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 8707745985290935238668) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 134156257230956) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 107214598701072) (lf 11476787339) (lf 11476787339)) (node (lf 3020234769) (lf 9298240000213807661152) (lf 3020234769) (lf 3020234769)) (node (lf 1745107) (lf 7010591491709087449108) (lf 1745107) (lf 1745107)) (lf 8523735119)) (node (node (lf 12013756563) (lf 131954483052656) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 950362887816708152) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885001) (lf 13154648132) (lf 16711885001) (lf 16711885001)) (lf 2039929)) (node (node (lf 319523) (lf 113260301500446) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 8707691939896383438856) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990885) (lf 8560136020396645777450) (lf 1990885) (lf 1990885)) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 4094009357) (lf 138554572243056) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 10738581518) (lf 14832738445) (lf 14832738445)) (lf 16846266603)) (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825623077) (lf 1004393985764278284) (lf 3825623077) (lf 3825623077)) (node (lf 134705007206549) (lf 129752305074196) (lf 134705007206549) (lf 134705007206549)) (lf 7584194665)) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 12819259563) (lf 16376291444) (lf 12819259563) (lf 12819259563)) (node (lf 2056413) (lf 8560054952304818077732) (lf 2056413) (lf 2056413)) (lf 1121531563521933496)) (node (node (lf 1026913085091496068) (lf 136350717116456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111478853765) (lf 6789068428839538032652) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 103366038880306) (lf 7047258181) (lf 7047258181)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884109) (lf 864791195288076328) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 765699907515662356) (lf 16040714383) (lf 16040714383)) (lf 68726792233005)) (node (node (lf 87420906365067) (lf 16107462768) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852236837) (lf 1062965520469164052) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038938879508502) (lf 882796797167697958) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8389566579)) (node (node (lf 10671579275) (lf 92368640737296) (lf 10671579275) (lf 10671579275)) (node (lf 8389107757) (lf 6272559592575707807752) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 8707709969688055742500) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 3825541159) (lf 13691699276) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 6789140486433576091660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 8781505964177399201848) (lf 16443547813) (lf 16443547813)) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 123158724870216) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 9002812825677532119052) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 127556100358206) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449436175) (lf 9150593972437638709312) (lf 7449436175) (lf 7449436175)) (node (lf 16174915729) (lf 6789167512429386874900) (lf 16174915729) (lf 16174915729)) (lf 9298240007368016167116)) (node (node (lf 9731956873) (lf 1134996726899245086) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 1062965521542905892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729173) (lf 1044936279357980728) (lf 729173) (lf 729173)) (lf 8523817079)) (node (node (lf 8191210140077751713934) (lf 9298077826646756917264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 6272640657369000624136) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 104464745218086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 4094009387) (lf 138552290541646) (lf 4094009387) (lf 4094009387)) (node (lf 12249124504285601153036) (lf 129751768203276) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 136904835670185)) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 1004384089891045384) (lf 7583670289) (lf 7583670289)) (node (lf 1744981) (lf 8707709960891962720276) (lf 1744981) (lf 1744981)) (lf 132507192058063)) (node (node (lf 696341) (lf 138551552819324) (lf 696341) (lf 696341)) (node (lf 136352328261814) (lf 1062965523153518652) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007709) (lf 15570567272) (lf 1007709) (lf 1007709)) (lf 13872496543863466033208)) (node (node (lf 1368227) (lf 136350046027806) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 104462731952136) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 103365502009386) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 139654889193596) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 8781478919489890746382) (lf 130305886822541) (lf 130305886822541)) (lf 16040943819)) (node (node (lf 774698310208405636) (lf 13691805772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094058517) (lf 950363984375562252) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406036) (lf 765702107344224292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175194345)) (node (node (lf 3825393673) (lf 1144026468625399884) (lf 3825393673) (lf 3825393673)) (node (lf 12013887643) (lf 6051162634893771505672) (lf 12013887643) (lf 12013887643)) (node (lf 1826971) (lf 6789203550022498926628) (lf 1826971) (lf 1826971)) (lf 1121530463204868280)) (node (node (lf 127005875314855) (lf 105564659515436) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377182341) (lf 8707529812508821061644) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 8781695112063214223410) (lf 7315693605) (lf 7315693605)) (lf 3490073))) (node (node (node (lf 2751537159) (lf 3252619) (lf 2751537159) (lf 2751537159)) (node (lf 1062952877763674252) (lf 7822320299542938452008) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8781650092016033906830) (lf 855771900063236116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 110016824881924623227781164)) (node (node (lf 711647915559436422) (lf 16644333688) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 116009483894820) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 1098969579281874982) (lf 2023641) (lf 2023641)) (lf 8389566565)) (node (node (lf 1302559) (lf 109960827043856) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 738678308946083848) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 104464611000356) (lf 15101305037) (lf 15101305037)) (lf 14020088513050675347516)) (node (node (lf 3825541157) (lf 16107618416) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 9002749775282748817420) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 8781695115361749106744) (lf 7047274535) (lf 7047274535)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 139651399532616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 9002839847275296391180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 134153170223166) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 925741) (lf 9298167931624653324364) (lf 925741) (lf 925741)) (node (lf 16175079569) (lf 8707628896098669903892) (lf 16175079569) (lf 16175079569)) (lf 9298226494919463764140)) (node (node (lf 10805715085) (lf 107214598897704) (lf 10805715085) (lf 10805715085)) (node (lf 8120705081) (lf 14966636582) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 855787294031331388) (lf 8120901705) (lf 8120901705)) (lf 17114800375)) (node (node (lf 123708011454609) (lf 9298113855443775946768) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592317) (lf 91268592222216) (lf 4362592317) (lf 4362592317)) (node (lf 15101272225) (lf 6789203553321033809962) (lf 15101272225) (lf 15101272225)) (lf 14093884496544902398014))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 136353669906516) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 8707529813608332689422) (lf 13758980237) (lf 13758980237)) (lf 9150634525732254580904)) (node (node (lf 9887797105876965343236) (lf 10940039198) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583834129) (lf 950362884595482632) (lf 7583834129) (lf 7583834129)) (node (lf 102762974726248130400632852) (lf 104463537258516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1080995317913796814)) (node (node (lf 116558232961156) (lf 954870336271843392) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341483) (lf 14966816828) (lf 12819341483) (lf 12819341483)) (node (lf 679963) (lf 16375873652) (lf 679963) (lf 679963)) (lf 136905775554793)) (node (node (lf 3020234789) (lf 12215189544) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8707908131370195288106) (lf 1925315) (lf 1925315)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 7527046288075924013086) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 104463134605326) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 9224444023324234301610)) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852154901) (lf 1099000914021089292) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 855774099891798052) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 1261056277933637652) (lf 1144030866671910996) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1126004373065187482) (lf 8559919828922833928200) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056395) (lf 6936804524210208047140) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 1035927981128999074) (lf 116559775957036) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 747685508469276684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 129754318340146) (lf 15906709733) (lf 15906709733)) (lf 3440927))) (node (node (node (lf 4899086345) (lf 3449251) (lf 4899086345) (lf 4899086345)) (node (lf 516139) (lf 8855446056262632734764) (lf 516139) (lf 516139)) (node (lf 13893214353) (lf 1098966279941685268) (lf 13893214353) (lf 13893214353)) (lf 139104127639757)) (node (node (lf 927828394321764486) (lf 16912769148) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091735) (lf 116010826072120) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 846770199171924010) (lf 1728663) (lf 1728663)) (lf 139104664576213)) (node (node (lf 10551960982613777399822) (lf 123154966773776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 828750301493657608) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 129753378816036) (lf 16980353229) (lf 16980353229)) (lf 14020088509751603462204)) (node (node (lf 57728185999397) (lf 109964048269376) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534344) (lf 8560036924712169029644) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 131955086458956) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772278987) (lf 8707709956493916209164) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915945) (lf 129757942218856) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 9664225296) (lf 9597722763) (lf 9597722763)) (node (lf 532497) (lf 9150593983432754987092) (lf 532497) (lf 532497)) (node (lf 1080987069697327248) (lf 8707664924895688933396) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 69826572574799)) (node (node (lf 10134659219) (lf 109964250497096) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 1062965522482430002) (lf 8120705081) (lf 8120705081)) (node (lf 14564368585) (lf 1098981673909780540) (lf 14564368585) (lf 14564368585)) (lf 16577880247)) (node (node (lf 1008911880453079184) (lf 12215107614) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421881) (lf 8781415865796572561416) (lf 106115691421881) (lf 106115691421881)) (node (lf 876647) (lf 8707691958588081111082) (lf 876647) (lf 876647)) (lf 1148555360443678942))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 136354475212896) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738501) (lf 801728704132038670) (lf 14832738501) (lf 14832738501)) (lf 8255283307)) (node (node (lf 9887797121270329483268) (lf 13087637548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16308953267) (lf 122606285062156) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 8781695095570539806740) (lf 119311307415701) (lf 119311307415701)) (lf 1974385)) (node (node (lf 188435) (lf 1144021520621748288) (lf 188435) (lf 188435)) (node (lf 12685041819) (lf 15571083368) (lf 12685041819) (lf 12685041819)) (node (lf 104576584825608356753915930) (lf 6567806592340562624548) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238713)) (node (node (lf 125905424130181) (lf 113260972589096) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 720657313635139596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 134151828045866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 7822284265248361283614) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 130851414065166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727060930637)) (node (node (lf 43432789811215) (lf 15033720928) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825508373) (lf 122606285127700) (lf 3825508373) (lf 3825508373)) (node (lf 778263) (lf 11007164452) (lf 778263) (lf 778263)) (lf 16577880243)) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 720654014831771656) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9002839860469435924516) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 1062937482385784844) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 9002857885863061717048) (lf 16443613413) (lf 16443613413)) (lf 3178789))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 319503) (lf 1135017069474971720) (lf 319503) (lf 319503)) (node (lf 16175079631) (lf 6789140490831622602772) (lf 16175079631) (lf 16175079631)) (lf 132507057823949)) (node (node (lf 1140973581) (lf 17047249022) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841255) (lf 129757338665068) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 1098971778305130538) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 105014166282391) (lf 139647641436176) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575607) (lf 10738532360) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 93469628776486) (lf 1040479) (lf 1040479)) (lf 139104664527069)) (node (node (lf 7046766601) (lf 123158187999296) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 6936741460621285212172) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 8707746011679214305340) (lf 16040911015) (lf 16040911015)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 101716168335497) (lf 112163608428616) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638012101) (lf 93467883945996) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 130854501072956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 756683911430455428) (lf 3441021) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228210727) (lf 7822347334334842257472) (lf 4228210727) (lf 4228210727)) (node (lf 13758963857) (lf 8707610881700160389140) (lf 13758963857) (lf 13758963857)) (lf 139104127590573)) (node (node (lf 88520417992845) (lf 918841536971112478) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361651925158) (lf 950362886474530852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1098976176351641650) (lf 6510288981) (lf 6510288981)) (lf 1135041812513980628)) (node (node (lf 8191210140627843104918) (lf 1144014370574942224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 8560027915313891016712) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 101166210285606) (lf 1826975) (lf 1826975)) (lf 1139548161054703804))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 123159127523406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285601153092) (lf 107761535320076) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108474212521) (lf 134156391448686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 7583670313) (lf 9372026976508780085344) (lf 7583670313) (lf 7583670313)) (node (lf 1728707) (lf 8707691946493453205524) (lf 1728707) (lf 1728707)) (lf 140203907735787)) (node (node (lf 7748434236364146507923) (lf 136351656992888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 1044957721445335096) (lf 136902151184553) (lf 136902151184553)) (node (lf 1117015867454554312) (lf 1062977066146562152) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528306077753)) (node (node (lf 352291) (lf 116558836432926) (lf 352291) (lf 352291)) (node (lf 106115624304800) (lf 101164197019656) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876163) (lf 8707709972986590625834) (lf 1876163) (lf 1876163)) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 7315365933) (lf 139654083887216) (lf 7315365933) (lf 7315365933)) (node (lf 15906480269) (lf 91268994875406) (lf 15906480269) (lf 15906480269)) (lf 15906726091)) (node (node (lf 112709673787525) (lf 13423370312) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825623061) (lf 1004396184787566604) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 130851816718356) (lf 134704470204565) (lf 134704470204565)) (lf 1657386792662171752)) (node (node (lf 12282224791) (lf 1080976073842098252) (lf 12282224791) (lf 12282224791)) (node (lf 12819259547) (lf 16376389748) (lf 12819259547) (lf 12819259547)) (node (lf 1810587) (lf 8707628904894762926116) (lf 1810587) (lf 1810587)) (lf 1121531563521802424)) (node (node (lf 1026915284114751620) (lf 138549740404776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 6936642381429482881036) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 8707718984583891894322) (lf 7047258149) (lf 7047258149)) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 900819992307105832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813078204559) (lf 801728704534691860) (lf 113813078204559) (lf 113813078204559)) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236821) (lf 1062972117538930708) (lf 7852236821) (lf 7852236821)) (node (lf 1777875) (lf 1044926383753330726) (lf 1777875) (lf 1777875)) (lf 68727597867093)) (node (node (lf 1302683) (lf 94567664025616) (lf 1302683) (lf 1302683)) (node (lf 1423205656265465900) (lf 8559955857719852957704) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8389369941) (lf 9002857874867945439268) (lf 8389369941) (lf 8389369941)) (lf 68727329366077)) (node (node (lf 2751782921) (lf 13825917006) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 6936714439023520940044) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 104465953177656) (lf 15369543845) (lf 15369543845)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 131954818023496) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 97865930522636) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 9003074061943710777406) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 368681) (lf 9298276011418640646208) (lf 368681) (lf 368681)) (node (lf 16175079625) (lf 6936741465019331723284) (lf 16175079625) (lf 16175079625)) (lf 9298240007368016167084)) (node (node (lf 10805715087) (lf 1135014319085289502) (lf 10805715087) (lf 10805715087)) (node (lf 9076653868811560468630) (lf 1062972118612672548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1062950677867495480) (lf 6510288969) (lf 6510288969)) (lf 8523800691)) (node (node (lf 106113677910161) (lf 9298086833846011674640) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200551833759) (lf 6789149491433807593480) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 9003074048749571244070) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 3020251149) (lf 139651802185806) (lf 3020251149) (lf 3020251149)) (node (lf 12249124504285601103884) (lf 130851279847436) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 9150666052579048063176)) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 4362412049) (lf 1004392885984198664) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 9002857866071852417044) (lf 64327135043605) (lf 64327135043605)) (lf 140203907735759)) (node (node (lf 10000416900) (lf 139651064447102) (lf 10000416900) (lf 10000416900)) (node (lf 136351858475176) (lf 12617146428) (lf 136351858475176) (lf 136351858475176)) (node (lf 761883) (lf 1071986464424575084) (lf 761883) (lf 761883)) (lf 113643491687329514818043960)) (node (node (lf 1400995) (lf 138549069316126) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 107761266884616) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 104465013653546) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 819747501761691678) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629901) (lf 101164599672846) (lf 130306960629901) (lf 130306960629901)) (lf 16040943787)) (node (node (lf 918813498284261508) (lf 13825761358) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852236851) (lf 1004407179904008204) (lf 7852236851) (lf 7852236851)) (node (lf 9002984002601856041108) (lf 801730904363253796) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175177961)) (node (node (lf 3825377289) (lf 1117009268907638868) (lf 3825377289) (lf 3825377289)) (node (lf 16845791403) (lf 6124949611188743929864) (lf 16845791403) (lf 16845791403)) (node (lf 1728715) (lf 8707664933691781955620) (lf 1728715) (lf 1728715)) (lf 2056315)) (node (node (lf 127004935774343) (lf 109962706092076) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 9002677717688710758412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 127555295051826) (lf 7852564549) (lf 7852564549)) (lf 3522841))) (node (node (node (lf 4899020807) (lf 3375481) (lf 4899020807) (lf 4899020807)) (node (lf 8707709974640019669132) (lf 9371954888128416448552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214409) (lf 882793497827508244) (lf 13893214409) (lf 13893214409)) (lf 139104396091627)) (node (node (lf 7600770206283894702214) (lf 16643981379) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957911) (lf 122606553661476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 11141382182) (lf 1777815) (lf 1777815)) (lf 8389566549)) (node (node (lf 34636696870935) (lf 112159850332176) (lf 34636696870935) (lf 34636696870935)) (node (lf 139101174472877) (lf 747685508200841224) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980386013) (lf 107763145932836) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675216444)) (node (node (lf 2751766537) (lf 16644489336) (lf 2751766537) (lf 2751766537)) (node (lf 57729259970569) (lf 90169349013516) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 127555697705016) (lf 7449927719) (lf 7449927719)) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 113263388508236) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 101164465455116) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 129755526299716) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 532521) (lf 9298113889528636407886) (lf 532521) (lf 532521)) (node (lf 1080987069697327304) (lf 9002776801278559600660) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 9298240007367613317292)) (node (node (lf 10805715081) (lf 900827139132686376) (lf 10805715081) (lf 10805715081)) (node (lf 466985) (lf 1062972119015325738) (lf 466985) (lf 466985)) (node (lf 729161) (lf 882808891795603516) (lf 729161) (lf 729161)) (lf 16712130791)) (node (node (lf 105563922088080) (lf 9298275985030361579536) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362592313) (lf 6567806576947399835656) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764448) (lf 8707664936990316838954) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884496544365527102))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 138552693194836) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 738678309348737038) (lf 130305886871749) (lf 130305886871749)) (lf 9150666052579047833768)) (node (node (lf 81000834017446539126980612) (lf 13087522846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835160998084624) (lf 1044957718224109576) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 102762974708232082422267924) (lf 8707745989688981749780) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1144046262788374734)) (node (node (lf 116558232961156) (lf 1080971125838446656) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819341467) (lf 1071979319612260414) (lf 12819341467) (lf 12819341467)) (node (lf 1007691) (lf 6789149506826970382372) (lf 1007691) (lf 1007691)) (lf 136905775554745)) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 134149546344456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 127554758180906) (lf 1925283) (lf 1925283)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 7600833264370896437278) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423038629232654) (lf 107761669537806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1941613)) (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094107685) (lf 14161117196) (lf 4094107685) (lf 4094107685)) (node (lf 974937) (lf 1044925284241702948) (lf 974937) (lf 974937)) (lf 16577896691)) (node (node (lf 10330573028832359645192) (lf 1135030264486920288) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1126004373065121946) (lf 8707493781512778776584) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1663131) (lf 7010591500505180471332) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 1035920284480454790) (lf 123156845821996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172895966150788) (lf 765699906978791436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 130853829984306) (lf 16443580645) (lf 16443580645)) (lf 3473695))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 352271) (lf 1008911881861857344) (lf 352271) (lf 352271)) (node (lf 15101190345) (lf 10738630676) (lf 15101190345) (lf 15101190345)) (lf 139104127639725)) (node (node (lf 927828394254614662) (lf 16912449603) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505339063) (lf 122607895838776) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 882798996190953514) (lf 1827015) (lf 1827015)) (lf 139104933028069)) (node (node (lf 10551960982613777367054) (lf 131951059927056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 846764700003172360) (lf 8523358271) (lf 8523358271)) (node (lf 1135030266232471756) (lf 130852890460196) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139105067245805)) (node (node (lf 57727112224777) (lf 112163071557696) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123517960) (lf 91268860657676) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257831) (lf 130854232637496) (lf 15638257831) (lf 15638257831)) (lf 3440961)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9002857861673805905932) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 130857453863016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403029131) (lf 13087408144) (lf 10403029131) (lf 10403029131)) (node (lf 925761) (lf 9298167936022699835476) (lf 925761) (lf 925761)) (node (lf 1080987069697294480) (lf 9002812830075578630164) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 8523751535)) (node (node (lf 10403094675) (lf 112163273752652) (lf 10403094675) (lf 10403094675)) (node (lf 8120639529) (lf 1062972119552196658) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 12617777212) (lf 16711885013) (lf 16711885013)) (lf 17114783975)) (node (node (lf 1008911880453079184) (lf 105563719991326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 93467615510536) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 9002839863767970807850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148555360443547838))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 4094009381) (lf 138553498501216) (lf 4094009381) (lf 4094009381)) (node (lf 15906480325) (lf 828750301896310798) (lf 15906480325) (lf 15906480325)) (lf 7315742763)) (node (node (lf 95117487743115) (lf 1491107) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 950349690724188172) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 127553281785876) (lf 134704738771093) (lf 134704738771093)) (lf 62129856946281)) (node (node (lf 253975) (lf 918844288233209928) (lf 253975) (lf 253975)) (node (lf 16845873331) (lf 15839518828) (lf 16845873331) (lf 16845873331)) (node (lf 1827037) (lf 6789167521225479897124) (lf 1827037) (lf 1827037)) (lf 136905641107641)) (node (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115943859833552900) (lf 6051198665889813790732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 8707691962986127622194) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 9298086841542593069086) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 134149948997646) (lf 16040714443) (lf 16040714443)) (lf 68727060930605)) (node (node (lf 5301739535) (lf 15033172035) (lf 5301739535) (lf 5301739535)) (node (lf 7852204069) (lf 950362885400789012) (lf 7852204069) (lf 7852204069)) (node (lf 974919) (lf 765703206855852070) (lf 974919) (lf 974919)) (lf 16846315699)) (node (node (lf 2080595987) (lf 1135043458626453624) (lf 2080595987) (lf 2080595987)) (node (lf 4362575917) (lf 8781289765007005958152) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 101166076067876) (lf 6510321749) (lf 6510321749)) (lf 2089211)) (node (node (lf 2751782949) (lf 139649520484396) (lf 2751782949) (lf 2751782949)) (node (lf 13490512007) (lf 10738565132) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 103366441533496) (lf 15906676933) (lf 15906676933)) (lf 3195173))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 909351) (lf 1135019268498227276) (lf 909351) (lf 909351)) (node (lf 15101190289) (lf 6936714443421567451156) (lf 15101190289) (lf 15101190289)) (lf 132507057823917)) (node (node (lf 1140973577) (lf 100066498166814) (lf 1140973577) (lf 1140973577)) (node (lf 100617327796375) (lf 1728672) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 11409817642) (lf 1630359) (lf 1630359)) (lf 9298276040563618513108)) (node (node (lf 105014166282383) (lf 819742003263946768) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 6125057697579801018376) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 8707664934791293583398) (lf 778271) (lf 778271)) (lf 139104664527037)) (node (node (lf 57728185999369) (lf 131954281152576) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012103) (lf 7231889365801174908940) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 107764756545596) (lf 16577781927) (lf 16577781927)) (lf 3178821))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 113263120072776) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490495625) (lf 6789203536828359393292) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642281) (lf 134153036005436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2886000655) (lf 9150539929242110165056) (lf 2886000655) (lf 2886000655)) (node (lf 16175079629) (lf 91269397528596) (lf 16175079629) (lf 16175079629)) (lf 130307497500845)) (node (node (lf 9731956877) (lf 954870333990141982) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 1004406082002976804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 11946688562) (lf 5973385289) (lf 5973385289)) (lf 1135043461982748884)) (node (node (lf 8191210140627843104910) (lf 7822320286348798918672) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 8707601867903835865096) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 8560136018197622521894) (lf 1843297) (lf 1843297)) (lf 1139548161054572732))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 131955220676686) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 127552744914956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 136905372803273)) (node (node (lf 11476885643) (lf 900827137522073616) (lf 11476885643) (lf 11476885643)) (node (lf 4362444817) (lf 9298276029010826690656) (lf 4362444817) (lf 4362444817)) (node (lf 1990867) (lf 9002839851673342902292) (lf 1990867) (lf 1990867)) (lf 132507192090831)) (node (node (lf 1220629) (lf 136352529563768) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 1062972119954849848) (lf 105565532897448) (lf 105565532897448)) (node (lf 778333) (lf 1071984265401319528) (lf 778333) (lf 778333)) (lf 13872496543863466164312)) (node (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 106115624272032) (lf 103363220307976) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876131) (lf 8781496949281563050026) (lf 1876131) (lf 1876131)) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 7315234829) (lf 138555109113976) (lf 7315234829) (lf 7315234829)) (node (lf 130306960629957) (lf 6936741461720796839950) (lf 130306960629957) (lf 130306960629957)) (lf 15906726059)) (node (node (lf 112711552868493) (lf 13690830883) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852204083) (lf 950362884863918092) (lf 7852204083) (lf 7852204083)) (node (lf 9003002018649834406084) (lf 134150351650836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107241)) (node (node (lf 12282159239) (lf 1117004870861127756) (lf 12282159239) (lf 12282159239)) (node (lf 12819194011) (lf 5460866824533992112136) (lf 12819194011) (lf 12819194011)) (node (lf 1827019) (lf 9002776810074652622884) (lf 1827019) (lf 1827019)) (lf 9187586568371679461560)) (node (node (lf 10847144904496058220550) (lf 139649252048936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289221) (lf 7231790286609372577804) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 104465550524466) (lf 7852630117) (lf 7852630117)) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 1144014372185554984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405532717199) (lf 828750302298963988) (lf 131405532717199) (lf 131405532717199)) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 16107724912) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852040213) (lf 14161182740) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 1062940782262845478) (lf 1827033) (lf 1827033)) (lf 8389599349)) (node (node (lf 1269907) (lf 12214992912) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 8707529810309797806088) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 103365099356196) (lf 8389369933) (lf 8389369933)) (lf 68726792364093)) (node (node (lf 7046766631) (lf 14228570196) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 7231862344203410636812) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 107764488110136) (lf 1892455) (lf 1892455)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 136352864600136) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638143177) (lf 6936804511016068513804) (lf 15638143177) (lf 15638143177)) (node (lf 108807456308923179341512744) (lf 129755123646526) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294115631236) (lf 3441023) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 532525) (lf 9298276015816687157320) (lf 532525) (lf 532525)) (node (lf 15101141137) (lf 7231889370199221420052) (lf 15101141137) (lf 15101141137)) (lf 8855504637150434525356)) (node (node (lf 88520417976457) (lf 1144021518340046878) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 14161313828) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 1071957877122252856) (lf 8120967257) (lf 8120967257)) (lf 8523800679)) (node (node (lf 123705863954577) (lf 9371873810140984098832) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019871287656606) (lf 7010510420318724866056) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818520) (lf 129753513033766) (lf 193520556818520) (lf 193520556818520)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 7315234859) (lf 123159530176596) (lf 7315234859) (lf 7315234859)) (node (lf 13758980293) (lf 134149814779916) (lf 13758980293) (lf 13758980293)) (lf 9150666052579048063144)) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834153) (lf 1004400582565707784) (lf 7583834153) (lf 7583834153)) (node (lf 102762974726248130400632900) (lf 103364025614356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372026984762366017742)) (node (node (lf 116558232961156) (lf 900827140743299136) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261800) (lf 14161510460) (lf 136352328261800) (lf 136352328261800)) (node (lf 680011) (lf 15839002732) (lf 680011) (lf 680011)) (lf 13872496543862660726840)) (node (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 8707746001783609655338) (lf 1892515) (lf 1892515)) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723149) (lf 8264898036627138740254) (lf 59927477723149) (lf 59927477723149)) (node (lf 8707854107422429315212) (lf 8560136005003482988558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846250155)) (node (node (lf 7527046280383705464964) (lf 13826023502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3422855189) (lf 1062972117002059788) (lf 3422855189) (lf 3422855189)) (node (lf 9003002017000365523092) (lf 828752502127525924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990184)) (node (node (lf 1261038683465875464) (lf 1135023667417153620) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 855787295240175770) (lf 6272523563778688778248) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056403) (lf 9002812838871671652388) (lf 2056403) (lf 2056403)) (lf 8523849851)) (node (node (lf 127005875298439) (lf 112161729380396) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 81373255860236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 8781713126461723738162) (lf 7852564517) (lf 7852564517)) (lf 3359007))) (node (node (node (lf 4899020805) (lf 3408249) (lf 4899020805) (lf 4899020805)) (node (lf 1062952877763625100) (lf 8265060173910305767468) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101190349) (lf 1044923084413141012) (lf 15101190349) (lf 15101190349)) (lf 132507057873101)) (node (node (lf 927820697673220230) (lf 16644595832) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802102669491) (lf 116010423418930) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 801734202898137130) (lf 1728711) (lf 1728711)) (lf 139104933028083)) (node (node (lf 10551960965571011592206) (lf 113259361976336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138551351550124) (lf 765699906710355976) (lf 138551351550124) (lf 138551351550124)) (node (lf 14832804045) (lf 127554355527716) (lf 14832804045) (lf 14832804045)) (lf 14020088513050138345532)) (node (node (lf 7046766629) (lf 16912924796) (lf 7046766629) (lf 7046766629)) (node (lf 12101532535098123534404) (lf 6789149493632830849036) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040927463) (lf 8781713129760258621496) (lf 16040927463) (lf 16040927463)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 116561923440716) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 7231970430594467725324) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 130855037943876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812062219) (lf 9663963152) (lf 1812062219) (lf 1812062219)) (node (lf 335889) (lf 8855446074954330406990) (lf 335889) (lf 335889)) (node (lf 1008919579920498832) (lf 93468420816916) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 1957999)) (node (node (lf 720655664502898824) (lf 1144021519011135528) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 991289) (lf 14161362986) (lf 991289) (lf 991289)) (node (lf 991321) (lf 1044938478381236284) (lf 991321) (lf 991321)) (lf 16712130743)) (node (node (lf 123156108132496) (lf 92369580261406) (lf 123156108132496) (lf 123156108132496)) (node (lf 4362575929) (lf 7010528434717234380808) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 9002812842170206535722) (lf 843877) (lf 843877)) (lf 14093884494345342271550))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 139652204838996) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 747685508603494414) (lf 112713566560397) (lf 112713566560397)) (lf 9150666052578913616040)) (node (node (lf 9887797121270329483274) (lf 11275624488) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466419) (lf 14966390792) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 107762072190996) (lf 121510599237829) (lf 121510599237829)) (lf 1144046262788341966)) (node (node (lf 14228299908) (lf 1116999922857476160) (lf 14228299908) (lf 14228299908)) (node (lf 16845889725) (lf 14161526846) (lf 16845889725) (lf 16845889725)) (node (lf 614427) (lf 8560036937906308562980) (lf 614427) (lf 614427)) (lf 136905775456441)) (node (node (lf 95119098552453) (lf 109962437656616) (lf 95119098552453) (lf 95119098552453)) (node (lf 55530505183301) (lf 720654015100207116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990851) (lf 9003074050948594499626) (lf 1990851) (lf 1990851)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059277) (lf 8855211861385427648542) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339945998) (lf 127552879132686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68726792478797)) (node (node (lf 1171471) (lf 14228676692) (lf 1171471) (lf 1171471)) (node (lf 4094107669) (lf 14966423564) (lf 4094107669) (lf 4094107669)) (node (lf 729111) (lf 1062939682751217700) (lf 729111) (lf 729111)) (lf 16846332147)) (node (node (lf 1261056277933637640) (lf 1144037463741677664) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1126003272882405530) (lf 9002641686692668473352) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056347) (lf 8560118002699601379364) (lf 2056347) (lf 2056347)) (lf 2072827)) (node (node (lf 8486322021408760414342) (lf 131952938975276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 846764700271607820) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 134152364916786) (lf 15638241477) (lf 15638241477)) (lf 3490079))) (node (node (node (lf 4899282953) (lf 3506553) (lf 4899282953) (lf 4899282953)) (node (lf 909355) (lf 1116998272918945856) (lf 909355) (lf 909355)) (node (lf 16174932169) (lf 6272631656766815633428) (lf 16174932169) (lf 16174932169)) (lf 130307900154029)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 116011094507580) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 1044928582776586282) (lf 2023647) (lf 2023647)) (lf 139104933028053)) (node (node (lf 86441664369572064459407374) (lf 136349106503696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 1044923083607834632) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 139105067245757)) (node (node (lf 3825541129) (lf 113262583201856) (lf 3825541129) (lf 3825541129)) (node (lf 13490512069) (lf 6567806579146423091212) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 134152767569976) (lf 16577847527) (lf 16577847527)) (lf 3506497)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 10994736873683535806474) (lf 138552156323916) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634004080183119200394) (lf 103363488743436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803301) (lf 134155988795496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 878288798419763216) (lf 11476770955) (lf 11476770955)) (node (lf 925713) (lf 9150666041026793046100) (lf 925713) (lf 925713)) (node (lf 1080987069563076752) (lf 97866467393556) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 7584211023)) (node (node (lf 12013707411) (lf 116561320263764) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 14161428530) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272265) (lf 12751994942) (lf 15101272265) (lf 15101272265)) (lf 17114783927)) (node (node (lf 123158188531856) (lf 109961766567966) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691389089) (lf 8707664918298619166728) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892581) (lf 101166478721066) (lf 1892581) (lf 1892581)) (lf 1148555359906676926))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 3020201997) (lf 139653010145376) (lf 3020201997) (lf 3020201997)) (node (lf 13758931085) (lf 1044923084010487822) (lf 13758931085) (lf 13758931085)) (lf 7449960491)) (node (node (lf 112709673787531) (lf 1597622) (lf 112709673787531) (lf 112709673787531)) (node (lf 1089971177395601554) (lf 1004392886252634124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 8781713109969049321492) (lf 134705007206597) (lf 134705007206597)) (lf 7584211053)) (node (node (lf 10671546515) (lf 1117002671837872200) (lf 10671546515) (lf 10671546515)) (node (lf 12684976283) (lf 15973638254) (lf 12684976283) (lf 12684976283)) (node (lf 1810643) (lf 6936741473815424745508) (lf 1810643) (lf 1810643)) (lf 136904835801273)) (node (node (lf 1026915284316102818) (lf 123156577386536) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 117111747322053) (lf 6272559594774731063308) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 9002839868166017318962) (lf 7315726437) (lf 7315726437)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197967) (lf 738678309751390228) (lf 13893197967) (lf 13893197967)) (lf 62129722466349)) (node (node (lf 5301854223) (lf 15033983072) (lf 5301854223) (lf 5301854223)) (node (lf 7852204053) (lf 1004410478975811604) (lf 7852204053) (lf 7852204053)) (node (lf 581655) (lf 828753601639153702) (lf 581655) (lf 581655)) (lf 9224480056519836713138)) (node (node (lf 2080595979) (lf 1144052856904466556) (lf 2080595979) (lf 2080595979)) (node (lf 8389140541) (lf 78074452492296) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 7231970443788607258660) (lf 6510321741) (lf 6510321741)) (lf 2056435)) (node (node (lf 22542605918217) (lf 12886392896) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 6272631652368769122316) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 8560145035292481929272) (lf 15906676901) (lf 15906676901)) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (node (lf 516111) (lf 1135020368009855054) (lf 516111) (lf 516111)) (node (lf 16174932113) (lf 8707601874500905631764) (lf 16174932113) (lf 16174932113)) (lf 139104396091597)) (node (node (lf 1140957193) (lf 107214598815774) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 1826976) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 828760198708920370) (lf 2023575) (lf 2023575)) (lf 1135043461982863588)) (node (node (lf 105014032031895) (lf 7084261372214724771856) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114341567) (lf 6272631650169745866760) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 97867675353126) (lf 1843423) (lf 1843423)) (lf 139104664395965)) (node (node (lf 101716168335525) (lf 136352327729216) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512009) (lf 8560054939110678544396) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 127555966140476) (lf 15503777959) (lf 15503777959)) (lf 3195205))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 116561655005256) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 8707664920497642422284) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 9003056047545201262654) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449436199) (lf 9298113881832055013440) (lf 7449436199) (lf 7449436199)) (node (lf 15101173905) (lf 6567806583544469602324) (lf 15101173905) (lf 15101173905)) (lf 139104127393965)) (node (node (lf 88520417992841) (lf 1080971123556745246) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076626847213796245654) (lf 1044957720103157796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 882806692772347960) (lf 8120901717) (lf 8120901717)) (lf 2023543)) (node (node (lf 8191210140627843072142) (lf 9298059812248247402512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 90169080578056) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 103365233573926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548160517701820))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 136353267253326) (lf 3020251173) (lf 3020251173)) (node (lf 12249124496039062568972) (lf 9003074034455920082956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 136905372803241)) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13624500363) (lf 13624500363)) (node (lf 7583834157) (lf 9298276037806919712880) (lf 7583834157) (lf 7583834157)) (node (lf 1728659) (lf 101165002326036) (lf 1728659) (lf 1728659)) (lf 140203907735783)) (node (node (lf 172051) (lf 138550680248444) (lf 172051) (lf 172051)) (node (lf 1116998273120780456) (lf 14966784056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761931) (lf 1099005863165591656) (lf 761931) (lf 761931)) (lf 13872496543863466164280)) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 106115490054304) (lf 8781505937789120135176) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925351) (lf 9002857878166480322602) (lf 1925351) (lf 1925351)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 33538124849165) (lf 139654620758136) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 93468018163726) (lf 121509793800333) (lf 121509793800333)) (lf 16846282987)) (node (node (lf 112711552835717) (lf 13690830915) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094058533) (lf 1004406080392364044) (lf 4094058533) (lf 4094058533)) (node (lf 8117540287063797563540) (lf 747687708834709540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175194349)) (node (node (lf 819742003734659206) (lf 1135019269370642508) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16845889707) (lf 720652915320127496) (lf 16845889707) (lf 16845889707)) (node (lf 2056415) (lf 93469494558756) (lf 2056415) (lf 2056415)) (lf 1121531562716496056)) (node (node (lf 100616656707719) (lf 12215222316) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840311429) (lf 8559955859918876213260) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 8707908135768241799218) (lf 7315693637) (lf 7315693637)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 9150449844055423057960) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 846764700808478740) (lf 131405532684431) (lf 131405532684431)) (lf 110016824868412175078228012)) (node (node (lf 113810124955783) (lf 16643981347) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091763) (lf 14966489108) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 1071947981517602854) (lf 1777863) (lf 1777863)) (lf 8121131093)) (node (node (lf 1269899) (lf 105562780467216) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 81372987424776) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 8560145024297365651492) (lf 15101305045) (lf 15101305045)) (lf 14020088513050675347548)) (node (node (lf 57727112241161) (lf 15033876576) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8707601870102859120652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8707908139066776682552) (lf 7449944167) (lf 7449944167)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 138551887888456) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 8707691942095406694412) (lf 15638012041) (lf 15638012041)) (node (lf 108807751488355205487591464) (lf 130854635290686) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 368657) (lf 8855446073854818779212) (lf 368657) (lf 368657)) (node (lf 16174882961) (lf 8560054943508725055508) (lf 16174882961) (lf 16174882961)) (lf 9298240007368015970476)) (node (node (lf 9731940489) (lf 100066833752104) (lf 9731940489) (lf 9731940489)) (node (lf 532537) (lf 14966620196) (lf 532537) (lf 532537)) (node (lf 794713) (lf 12349341752) (lf 794713) (lf 794713)) (lf 16712130803)) (node (node (lf 123708011454623) (lf 9150539902853831098384) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 8560036922513145774088) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 134151559610406) (lf 15101304993) (lf 15101304993)) (lf 14093884496544902529118))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 131955623329876) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480331) (lf 720657313769357326) (lf 15906480331) (lf 15906480331)) (lf 8855486620552901755048)) (node (node (lf 9887652990688889487364) (lf 1144021517400522768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583637521) (lf 1004403881100640264) (lf 7583637521) (lf 7583637521)) (node (lf 102762089264516544363790356) (lf 8707718968091217477652) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144046262788374758)) (node (node (lf 14228299922) (lf 918841539252813888) (lf 14228299922) (lf 14228299922)) (node (lf 12819341491) (lf 12617244732) (lf 12819341491) (lf 12819341491)) (node (lf 1007699) (lf 15973220462) (lf 1007699) (lf 1007699)) (lf 13872496542763149099064)) (node (node (lf 1351717) (lf 94569274638376) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 107763548586026) (lf 1990891) (lf 1990891)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059301) (lf 819749700784979998) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 103363622961166) (lf 1695823) (lf 1695823)) (lf 15772246187)) (node (node (lf 918828891648401546) (lf 14227767331) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852154917) (lf 1098994316951322636) (lf 7852154917) (lf 7852154917)) (node (lf 778329) (lf 846766900637040676) (lf 778329) (lf 778329)) (lf 1990771)) (node (node (lf 1261056275651919880) (lf 1144030864524427348) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1126004373065187498) (lf 6567671468958578475016) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728667) (lf 97867541135396) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 819747502366670982) (lf 113261241024556) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 738678309214519308) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9003074055346641010738) (lf 6778560549) (lf 6778560549)) (lf 3408159))) (node (node (node (lf 2751602697) (lf 3424633) (lf 2751602697) (lf 2751602697)) (node (lf 352295) (lf 8265096202707324796972) (lf 352295) (lf 352295)) (node (lf 16174932173) (lf 1062937482922655764) (lf 16174932173) (lf 16174932173)) (lf 132507057873069)) (node (node (lf 927828394321764490) (lf 16912449571) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015777091751) (lf 122607493185586) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 828755800662409258) (lf 2023635) (lf 2023635)) (lf 136905641320661)) (node (node (lf 10551960982613777399830) (lf 116557896908816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 801728703729385480) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 9003074047650059616292) (lf 16980353237) (lf 16980353237)) (lf 114852565098911132447113276)) (node (node (lf 31338833158153) (lf 17047142526) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460469257547055112) (lf 7231871351402665394188) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577798375) (lf 9003074058645175894072) (lf 16577798375) (lf 16577798375)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 123158993305676) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 8560136003903971360780) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 134153572876356) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033287691) (lf 10939924496) (lf 5033287691) (lf 5033287691)) (node (lf 925737) (lf 9371954909019137376334) (lf 925737) (lf 925737)) (node (lf 1080977173958426768) (lf 6789203541226405904404) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 69826572574827)) (node (node (lf 3422773267) (lf 107215270101056) (lf 3422773267) (lf 3422773267)) (node (lf 4362543145) (lf 14966669354) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 1062952876890751036) (lf 15101272277) (lf 15101272277)) (lf 17114783987)) (node (node (lf 123158188531870) (lf 94568603549726) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047702584) (lf 8707628889501600137224) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 97867943788586) (lf 876645) (lf 876645)) (lf 115457101795695841518534718))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 131956428636256) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871693) (lf 765699907113009166) (lf 130305886871693) (lf 130305886871693)) (lf 7449976939)) (node (node (lf 9887797121270128132100) (lf 13087604776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 116009215295500) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 8707908119275567382548) (lf 134704738771141) (lf 134704738771141)) (lf 1144045712696983758)) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 12685041835) (lf 14966882372) (lf 12685041835) (lf 12685041835)) (node (lf 1007643) (lf 91270471270436) (lf 1007643) (lf 1007643)) (lf 136905641238745)) (node (node (lf 125905692598437) (lf 112161460944936) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 78074720927756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 129753781469226) (lf 1990819) (lf 1990819)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884139) (lf 7600923336363444011038) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 129751902421006) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 62129722662989)) (node (node (lf 2080514063) (lf 15033172003) (lf 2080514063) (lf 2080514063)) (node (lf 7852236857) (lf 116009215361044) (lf 7852236857) (lf 7852236857)) (node (lf 680007) (lf 1098968479770247204) (lf 680007) (lf 680007)) (lf 16443662515)) (node (node (lf 1261056277933621256) (lf 1117024662070427760) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1126004372394033306) (lf 76974940848136) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 9224371956932425629850) (lf 8707691955289546227748) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755)) (node (node (lf 1035927981061849222) (lf 136350985551916) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1044923083876270092) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 8707709980683172020280) (lf 15638241445) (lf 15638241445)) (lf 3522847))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 516135) (lf 1135012671428460608) (lf 516135) (lf 516135)) (node (lf 13893181585) (lf 6567779561946705330196) (lf 13893181585) (lf 13893181585)) (lf 139104396091621)) (node (node (lf 9346855575561) (lf 17046986878) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 122608164274236) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 1062942981286101034) (lf 1826967) (lf 1826967)) (lf 136905641205973)) (node (node (lf 88521357582479) (lf 138548129792016) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 1098966279136378888) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 8707628905994274553894) (lf 778319) (lf 778319)) (lf 139105067180221)) (node (node (lf 7046897705) (lf 116561118134336) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147973) (lf 6789167508031340363788) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 104466221613116) (lf 16040911047) (lf 16040911047)) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 104463000387596) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 130857722298476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624254603) (lf 878294295977984016) (lf 13624254603) (lf 13624254603)) (node (lf 4362444841) (lf 9298239993616737894484) (lf 4362444841) (lf 4362444841)) (node (lf 696403) (lf 6936804515414115024916) (lf 696403) (lf 696403)) (lf 8523735147)) (node (node (lf 12013723795) (lf 123158390030432) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 14966734898) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1044942876427747396) (lf 16711950553) (lf 16711950553)) (lf 16577781943)) (node (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 106115557171361) (lf 8560117987306438590472) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925349) (lf 7231970447087142141994) (lf 1925349) (lf 1925349)) (lf 1148553160883421374))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 7315234853) (lf 136355548954736) (lf 7315234853) (lf 7315234853)) (node (lf 15906611405) (lf 1071944681774759950) (lf 15906611405) (lf 15906611405)) (lf 16040960235)) (node (node (lf 112711552835723) (lf 12886237248) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094107699) (lf 950350790235832332) (lf 4094107699) (lf 4094107699)) (node (lf 121510330671253) (lf 9003074038853966594068) (lf 121510330671253) (lf 121510330671253)) (lf 7584211049)) (node (node (lf 12282159251) (lf 1135017070347386952) (lf 12282159251) (lf 12282159251)) (node (lf 16845873323) (lf 15973736558) (lf 16845873323) (lf 16845873323)) (node (lf 1810635) (lf 7231889378995314442276) (lf 1810635) (lf 1810635)) (lf 1121531563521933528)) (node (node (lf 8412490009117514285188) (lf 131952670539816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377215173) (lf 6567707499954620760076) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 101167015591986) (lf 7852597349) (lf 7852597349)) (lf 3162383))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 9371954882630858309662) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 747685509006147604) (lf 16040714439) (lf 16040714439)) (lf 68726792429645)) (node (node (lf 81605370651179753903570950) (lf 16107044899) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4093943829) (lf 1044957719029415956) (lf 4093943829) (lf 4093943829)) (node (lf 974871) (lf 846768000148668454) (lf 974871) (lf 974871)) (lf 2007157)) (node (node (lf 10671579283) (lf 86871082516496) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311917) (lf 720657313366704136) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389402717) (lf 8560136017098110894116) (lf 8389402717) (lf 8389402717)) (lf 2056427)) (node (node (lf 57727112241189) (lf 13423263816) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503777927) (lf 6567779557548658819084) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 8707718987882426777656) (lf 16443547845) (lf 16443547845)) (lf 3309861))) (node (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (node (lf 909375) (lf 1008922876978135124) (lf 909375) (lf 909375)) (node (lf 15101173961) (lf 9002749779680795328532) (lf 15101173961) (lf 15101173961)) (lf 139104396091565)) (node (node (lf 1224988445433233416) (lf 878307491057238046) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642742935) (lf 1004396186398179364) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 846774597218435122) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1135043461982863572)) (node (node (lf 105014031999119) (lf 9297870661063897497616) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 6789140484234552836104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 8560118003799113007142) (lf 1827023) (lf 1827023)) (lf 139104127525053)) (node (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 8707628891700623392780) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 9003074060844199149628) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1a7c1cf2310d520be444882f09c13e0638b871b0b711fde3fc87f69eff223c40ec86510393df63a7879a9ef701c40aa4f798ad63d8a7bbc6e50e513dd61b383a29ee71e44792858a9ee3160c1c485249edf14447b6c6030e593dae2bc83771e1d3da616e814e9ecf12942ab4f658be618ba7b1c3671e953d86038814e9ebf13ac7984f5d8cd61d4c3c04f5b8bae06f2798c5831e61162628585889eb313d427e8f3186f61492264c56f09911f363f787f5111221143e688431e6205ba75bc4a11d6d3d5e04f813b108e05bc3ebc7f90fad3d561708d4e9ea720fc7a8c8710f8d3d3e32c8e209e9b1c4c38785b89dbb3b740b743fb87f613fa7a5c7550f093d263f787f5111221143e6884302de14ac2c54f478b020e0c0c185550f353d1623086b09e871d643ab85b89e830104095801901a13cfe25287570db93cf62c0875b07121e8279dc4a109910ef61de84c49e7312842624f37908a210a720ce4102a102360a083db09fd022e045800701193cd62b587849dd718747754e998bda174474c4f338af6035c0b94f3189aa162a797c601061a1d1a796c6a30d4e16e277fc35d1dfd221e2bc88869e57160c1bf814303053bd63838746910f162c41d88890f9a221c77a4efb8af23bea78ac57d1e2905860b080e103011f1618787c49df3142424f8ef89e5338d41cb8825908621143fa47c5893e142409d812902a21f0c3e2888911021f34412816f0a5612c278ec55b1e393c9e29086250e8d3c9641d8f239112221a790c7551e3f15c433e87869e3b04a477e4f1b82c6160c2928351027a050c15e4f19907638d278bc3850286149278ac51b0ace164a789c791110e2224788c7ef072d3c3e34d87929e1b0dd42bd8efb8abe3b6477d887f09a6220441e858a9ddf15f47774f0b903e1daa784c88110fd3c1e72384b09e0b20ac42288850ed53c0e1f98f01904a201e44088069dff1dac40f8e34904f21c44134efd893e140c2588e471c693bee2bc874d1db21e4443f888111153be625881511def209444087c49deb05bc26f87909de71d6c3888ef18b020df43cd4eef8a3e3b92776c5ed0f31207e40f887e9dd71c442c086130b721d6435187989dd31bb437985b88fab21143ea4ee78e2a1d0a772c56b0b253b8e27e87429dc31ca476fc843108a21d276ec3970f9a22243f74edb8b021c443cd4ed98e9a1daa76bc51b0e853b561ea83ee836700dc0d94ed38ada0ef42634ed1863214540aa4ecf813a2162766c5fd0bf613fa765c64b0d5d3ace3ad8e978e3a1e6a724c1a90bfa3a5a193c1a9064e0bdc27f85fd1d650c9e0d481d1064e1c4c7244ec980820342763c8750f9321143e44ec5813a0322761c5df09861c12760c5d10c593afe2e9862c9d0f09847434e938be63a4a069c77b0bb21a42067c0cf0012034a75ec5df0df93aee074805b09fd3ae62f686ae9d6f159c2644eb58e2a148431487449d67018c0e94eb18142088a757c3a908420eea743c04101a23a1c1b644358aae026c21a80d09d5b06b436b82bc900320e44004eab886e112c2ab4ea98ef60db2753c11d1d4b01040954ea38bde16e2750c3a909560ee274fc09101f202ba74ec51909fd3a6e1fb862e9d331b143174e9780c60752724c5fd09fd1d260248e488e831d04274874890a721a44294e9582ce05940114e9380ba075a3dbc87b0f6d3a462d786ae8f471e8c0024e8f82ca0d42746c5dd0d153a2e2f386bf0c153a26434885a9d0f1dfc3bb809a87a70eac22483d29c57069c7154e85888a10cc2ab47ab82aa1e2e3d587ca8f071e0c2a0878a9d070eac1e94e8180c613fa73fc5ed0c5d39f60d3804304b606ea42fc05d03a51e9e3d3885e8fc721e43f14e7b81261084349821c9cf3069c02585e30381213e2cd87a7109d119e1d6805f08ce17dc1f04e778d1239d632086430aad39ce2dc8023039a16e4011871f1ce305141844e6f834e178436b81c300160af2736c6d70df939ae32282228fcb1f943da4e698756012c2f183ce9ccf0eac02585e307a11f9643c87e49ccb19143464e6389d60c22730c85d0f7720e43dd4e5f8f72397643487fe9cb7069c02585e3037d396642d87dd90d21f7242cc64b04451a4e33187e510f22162347c68f0b3e1a4a5d3c8890f992e662ea862a81e3176c3c040ef81de004407849938dae1c024c7c98f0dd6264a5cace1d1c421aec7114b8d971a09d41388ba6971b2e6413f8b9497132e345c4827717292e3613782711719395e0538556901721bc43887f28c6b219440546338c6a16743194e558afa128428b84fe970707940ed8b82880f15f428f859287ef101c1fb84fe9ca7192c3584e518c921ab2727c3551c9b1d7c3ae85b89c9705840114e498756130c2ef83d28c93192432385569c8f20f4308c8811049183e30885950c1d39160b080a8903f220441e4425882610923d4c7a9103d136626f84d90f21390e3ad879c8d6b1d543c446b38d6a169c3594e418f9a22243e14e3f8f2238f63ea884511210d3e3278556869b0d3c2aa834c9c7704f40af81889c73174c3154e378ce61a0c2dc452582c6060a267c49f099e14942584e358aea140c2ad858a9c67060c0af812a94eb0c3c53a4e318aea143c2c64e2f8aba161e2ba809f8a1e161a04dc09b013e155a716c5b30b3e38ae02381c29c53047415e4e27833e06ca712c0410195) (ReplayFast.packedGroup 6 0x108c827c8131051413622b8f7f0f25412e2578611107a162a824c69d08a21b0c3d488669f4b0f547d25047827a008a822c70920871d343c8504182c6060281fc3b318d540f62ef83ce8e0b0f5422b46ff8e0a168437f4f858a121b8c2b184b11df2184426f8f84a077104c22950398a6a114a81bc5c31c4d40d609e8122a06717e40eb50318c921ac2817c74f0f3920de0028836a05b3f3c3ea889120571a6c3ca50298e3a1e6a813c5d5079d409677b814e9ce3071c738501da03a1c92811c6590d85405641c901520360ec436f84cca03340640aa50218096178c0e150199ea2406280fcedf0b19407626d83eca037180c3975019907e163280bc83b0b19405640488390c060fb426d872ca0271d3c3cc4feb9fd61e62808c41308a113e627c8746a01f01241e7500d9dee12ba805c42f0aad400634c84509e931d347b54eff8e2a1d1277ec3d501ba21ba757c5670b2539ee7a8883f0b0d38ce01d803f098d35460a28b8380b213fa444c3c31e71220602384ca90f704fc01148798cb2108c2288871902e203a437c57720010efe25083be90d3171c73d48658abe3bfa2bac5751e911f362ba87cc90af160c719484d8ab63bf23e2c57b0f89212e1718d508367173c0d9408d8b060232424c5c71d5d21160f18b8282e315ec0b8458d8aea163210ec1a304390ede1d483b687730ea41dc43bb87520eea259c49f0965114e2bb84528963127c25844ad893e12b23c8c5790f2105d62bd817482db15ec0b641738af605ca3c9c5790f251e3e2bc878e8f2f15e43cb44598aee116222bc57708ad11462bb845088ab15dc22a4833908a20ca3d7c8690f5d20d643d88348ffb21ec3fe47eb90f61faa3edc87b0fb5204e432881289c321c4270483990e221ba418c8811061204644088108a73222429c47ed8fda215a401c7ed10051ec641c87b08b3721e42cd47a390f21e8a3dfc8790f7d166e424859a906f21342cd48359096166a29cc8350a7120c641b853889c320c42704833906613820e2c1a1038916262ba858882df15ec0b750098dae047c17582bc877b14642b683bc8f2b15e43ca4eed8b023bb2749c1a91d253ac60d58eb09d6b0c8475a485f8352217a767c1ab1d9d264e2f08992a00f17e47294e438b02390a0e1c1a7038507060d381c087970eac1e543d187560f4236ec4a50db9048e2538122837b069c0de41bf834e06fa0ddc1a7037507560d481d483af06a40eb45938afa164a0e9c1a903a507460d481d0839f06a40e744cd89421332263c4a1098d132e25084ca883b0ebc20e43cd87560f321e7c3ab079d0f861d683e0844706ac11144698afe11a23d0c5810f411e662c087988f3b16043ce42bd835a0af2714c1ad1c51061e2c181868303160c0c045258b0614920c1c583030506162c181848f3716043cd479f8b021e7a7d3c3851f4d40163a78eda9f2b0e047ca4f3f8e2e3cfa71dc5831c7506262c18188a0070f6427f500182da14d42294fff8cb234b27fec6591ff7104c2114ff9802604c204fc57502aa3d4c04f4ff78a1e38d43d5c7ab108d3fd629086250e7d3fce7c187289fe300e40414fef8226022a7f6c5a90c5921fe2af874d0e1221fa776c71b1dd93fae37c86f11e593fa63a78e969f9b04a47e64fe78cd63e027f2c57f07ae13fa6a8c2dd05ca35420b0c58302c13f8e1c2814306093a2633187ff9d121ffa7f0c49f0dd612c27e3c4dd07e1205644288451029201e4158884884b0f5421283ef100e2042421c5d70c5d1f1e2ba809f108620fc422887110ea1f1c7e34fdf81c2038c0114fc78a2a0c6c03a86091f8d162e2ba858a90ff143443f4fdd86061daa43fc87f0ed53f3e2bd8fce9eb7069c7ad4fdb87fa022a7ecc7530ea216e27eac6050e121cb2404c871101120362dc8ee90e1e1cfa3fcc6771fa91f2e3e583ef0ff220327ebc3590f093f1e7e381549fab19ac2dc4ee58afa3b927e9cedf0e593c3e2bc8f0e910f221c26a84d31c7d3a5e2c1838b1d2d3f4640b8804898b030c01144af893e12ba1dfc4c5077a0efc3464fcf827605ba7e6c6e71df13f2e2be85931f9312440c94fc789be1cb27e2c63f1f01132628d84c88f4b1e9439f4fc38e221d0a3d2c6c5065e1e0a002c00510721e927abc57b1ead21660d588589f8304ec0a8482b908a20aa3e0c7f90f8139ae2ab84ff08ba028c02f80ec902f222440b4157835639aa0a6c15709aa05327dfc73f1e7e3baa7dec1511ea21fca264c4a109910ef625083bc9da712847694eb38b060e14759486390ca218a771c4eb1dc53eee38986130e7d3ee62b887809f2316047c88a4e9f6f0e147d38fb59e2e3ece085819c9f6334741c88d1a89931bd42644edd8af63b7243fc72906070c0c43f4faf9e121fc271fc5791c7d3b1e28a8ec69f5b0c543944f8d9f1a1ca2789c5791e253eae36f87849f530e042c08eb29f4f160c0a1816303113e9630183f09f4710542ab4fa18aa611327cfc5811f213e7637885b89f371ca417181509dc3143471a86e71dc13dce2ba855f0e9a3dca763c1511d8e1ca27ccc3790afa3aca181c88110d90c0618084fd06053e5e09d8ef89c7f38fc0b74f958e3a3df62c08f7c9f2715042a183509f230e1c7594f8f88c203ba78bc5831e2d3e36308886c9f170c447c4c6e70e513e1e24f83b309593e1643687289e0f127c2ad8e350dce)) (q (ReplayFast.packedGroup 6 0x3e3425651818b5e1a328bfc41d0aad413e2b083b3209d45f663382c718b945ee2b18ef8a1770f5485d4f059e0a12c23acc7590f4145e63ee87b8a2ef19fc1365173a2e6089c11e823b17f145ce8b98bdd048234f28bac227047e08ec6d15173845608a45f151718232051a7fcc5a90e013e5e0038ff89c83011c417c5e103851cae2ad8f9687cb127c1f28823105a1844417878b10da054c1f4872a90ef120404244cf827639047e744b38ea21e1a1f3c0491d050f9624f84cf09660f9c0a987c30f1620bc43b83e487cf0f9c1f5882f10d61caa85dc07121753c96294858a881b3c942c543fb881a0fea2f8c5f10bde13fa8acc55b096140962e990249eab45648b88f551b8145c616582cf1ac945666ba91591c0945be2ee825f038545b63738561218945ae59d8763168512be1d984ae900f201c76c516986063b628b3c6e51fe71d347f98790a207440c39451658a2a20e47a8872d09be05428b1c6d71c5145860048222a2bf09640ab515d961e2cc41638b1ea2b714ac2948e3ea2b30b1c6ea5157844216e28aac51d0b252ed61f58d2096b32ed407e8b58a2a715d41cb4135863e1c54793412f826a002c0975151863e44ea8a7c37b074145360a68f51107e162a8a5d0e108ad45263718728a28f17cc0eb502d8e120ddc816514185721c0a892c00901093b9e18f8ee6a0a3141482851158ad6147c89250cb80860322812c5d10f053a36230849a94df191474643f3939229bc8658191031e258c4cb89d513a204ec28483f30ad6122c4e580710eaa0d9c7b18f1f0dbe2734094856120490fce4cb813b12c627641f989d7138e3e648a089da87e727642b185090a3e12144e689c7063e1c5479387430e8e272c36f860100e20ecc1f950cb9392432c4e889d3138e3e544ed911513ae451638483151dc144564e390a3863e44f2841c09d04453f561d785569f5b1b947d64f33863a0e821f2c3e50e553c0e1bb8f3294df2724537818f132e274409d8fd51e06275c4e38f952106276a781c509031e265c09d819112c6147c4e3831f0e2a1d0c3a386df0c0204a488a89cb00e23c0c0a789cd0f8611b45d388172146273a88ac50908fe18a44e689af0ac24452892c74f0e2240143cc839d07363f0c3a387870de61bb42f691249fab272453789d1031e265c0c8896313b2271c7ea89d722863e644ed5143827645063a6870920f13f564ec85630a3e0c7c38a87430e8e1b7c30091411faa272a8a0c509027601c41f983b3139a11b485a89ce9fab276435c862908fe26bc34789cd00de19642078bae94df274c4e490cb138e3e545378fd5227944fe1b383a0a27b0d9c89dc379074144e62f68f42a26f13f40c451358f361e7c7e187470eb21d5c2f685d30b7144ce3278222a263193c0538222a25f0c4c4d750838e12420a896c043038544ae3848728a253186c31185b8a24f17643804fd593a238d441f8839061a271c18e831f135e276c7ea89d6a24b18fc2dc50cb93a2432c4ec51238eb60d42890c7c902a9447e7918f48a23b0c6c302872ea1b7036486d8454a23718a43a340ff81b203fa88cc0d902d9432e53789d3219638d288bc659139929be284850f14dd445603790249007200c3f051138bb60f3a7d5c3591f5544461f084fea21f0364831504f895a413c215510d906621d2885c4e11119437e86f816ca213174c71c91078b521bf2882c5df0795440e43a8f370b15440636a86fca1ff2bf427f50fd8132032287dc533085142c632c90b108453f9e33b8fe6a1f31c3c36e50f7808a0f3287ac0450bbe0f42879c3d52021412e2ad85030766412a878c05d03ad428e1ea90a2a1df42b43c450ed8e221d1a875c74f21d31c443cc50e785721b72872c6210b71438e2f18e82a1c3207442050df89ba114a86ec69908ae115426e90db8a6a05b286cc3d70931435e79188170e9a1a643c784db08ad435631f868c884b0ecc2124eaf8a2e3aba869c057042543461d886df1e71433e2b48406a19b0e2c0c150cb907a18447f050c98c4e1d02863c5ed0d613c0e1d985611e0612ba862cf8d0961430e02283cea1831b6c71450bf900e1d9a840d081111d42f62288f7f0f1d42ee09d80d9029e42e67a89070a16f13f40c150b587aa036485a9070a04b409425850b590120fc2859c129204a3f82858c5330ecd3f862b181291fc142be26e8154a15b154422650ab807e0212854c6290c420f3a853c7550f0142960298084a1171d34384908aa147036443750a18712426a84fc085213b004c095509b8eb61e6a84cc79b0f320dbc34a817308aa425e40e87d2a12b04a477c50938eaa155a848c50f1e0f04a4783508f8e9a1e3a846c4df0e5113e627c8410a1171a643c750898082032277bcef70299421e299878ea10b14dc3c85083862a1b9c0948ec6a103207422a507f8e9a41f6384878ea0f70d2c2ab507981ae0ddc0b98e3d0f2141de00c812a9e0316a437d43f387e63c04256507581422162839c4e120e31f4440d886e8f531ea4442506f807203340088084a0db1c243c8506b8d421e52834c64908ca1072833cfbb1fb21e12832c7091ee5418e1ea8452906b182c41a8850a0c300fc1e6505f8bb21a2a82ec4170aad21ee04c80d0828b051443d505b912241663ea8172a0af1c24770505586de414e0b181889c8f391c25647778eee155a828c3b3095e) (ReplayFast.packedGroup 6 0x491a949c40f010d4a462f9928f80ae0752555c1f915554a362fc81d083f701740e741f18c6e198a0f7c1f103f607bc58341f1956607c4555528b80ae074a944c057039d4a1e02b92858be6074a8b5d16b166129962a3853b1df1292e532837714954a0e1f18492a503490c3c94a818a162a028bcd179015d49fe3dd80ae910f1d34443527d80ae2b2e2fc81d295832b0413b8acaa4f701440e2527981ea03ba93bc57f0b021aca93ac6bf24e7179c306527181ea032a937c6750b7149b62bf858124d7192c2fc86b6a4d317e442f52678afe160c932c0a100ba03ca703c2d505b2358a6b3cd6705b6381a931c521011149860158e26a4bf172492e8e599cb2198a7a2c63f0bf21b1c7a2525d805e389a92dc4051cd116662fc83ab035621647ec8009014a029c91d85568b2b16542cc8662a4b31a843c942ff89fa1e643cd85f905fe075a92bc5a90dde38e20bfc17f02ee0e928fcc039020247e292ac63f0d11494e084849ca4a331cc66c82d91a1d493e28d856f0dea3ce2827c505209d49362e885d90e7d492e28591e4a493142c2c6501f80ba407a923c69924861e3c26984db0b1649168708450a487223c448881d1e6e1144268858aa48318843a2440b807e175420583cea46f19142ee82530d1934ae69586c11a49488e128804301a1449e472860311853e0e12992129b0314a42ae8a1f192f1c247c149119efa1c5c802836712221e0c91b8d810b461d3c3c3856f0e01244664b85710ade48dc6c0800f0b6200742d18367071e3dd448880d107e6488c11181bf22e5244664b856f246e36042b5855906ce3df438390051f2a19fc1d0830d07ca244448f4c97a46e36042d88367200a325c893523f88da1ac291ec863108148ee2b785711d0548e61f1862aa46f06ac1b381ad069948d62ed85df0f0548ce5058605136948b64df860313692dee0f681e503f22dea6c0cd81245948c69178d65047a3072917c23b04822faa916c36707420f948028f950655357e00580ca9a8335046d082271abd3506114823b1a8136062b78d80a4570f8c1db522996ea338c0ee8cd2a44f00ec0444d3da44e34f45fc823317c534f611c8d3ca44f30646b082311b4508be1178235048e350a117cbff045e2f9a69cc0091a71440e2869102a44b007400780d0924b3e4c3c349218bba06fa488c911124236f4492522386ce48861f283a0992f325c7be521f8bc206f290ed0250c5934f61258d3c9fa7010c0dd4fc587ca0caa6c0c3671efa13a43a7879d200a449c3c380f11f892fb66998d8122de2fb264bc4e90e9e15bc0788c969adf089c116822b1a9236ec8b78c0481e315bc37c80f11e71325e7e9801d192d35166a2822d1add486e5f482451add48661678cc4a42f2fac1228d70a41f0b0466c520b9b56089c116822b1ad238348b78c1e9fa715bc3a78f810df2485c3c04dbd8a1a18147e9858a9a9b353c11f8dd09937326c11682271a9534e600c81329937364c11f8d38992f13a490792151f02005c9054c77992e326c6a682dd18ed326e16d82d91935325e6de8c9705ca352290bc4e9239a3ce42ed9215803e00847c052138bba06f2908c0410265483e006800f1f0143c62fc90f0a41b45e4713520b8256008c1d584c6a41314342c552078ade19dc37c8780a40b1154901c5270b1548060928ed2a3ff15742c551fd808a47e28fdc0fb188147e604c80caa3ef027406551f5892a47ce23086cca3e306a40d38214a3df011c26651ed808e012c26351eb8b5616c435851e98b4a00342db812b0dfa3cea8f3c59f0d61407e0eb871b0bf21e827f5c7871fd61e127b6c50d203e3db28f2c55f0b15478e0d681ab0699478628a8150a3bf14cc22851dd90723dba8e8c5170ace473c36b8e2923a1476e36b91d98bb21bf28e6cf39239a3cea8ebc39f0b25475671b8786a3a7058c0ca51d18dfa177c26351cf9e763ce408e91cd809204aa8e5c5410a860d4a7c1c7291f061e3a8e4cfd92201471e00380caa38b3b340eb51c38aa60622769c5191da54706321841c99cf09e467351bf8082011426351bd8c06386a7efd1af1fbd3fae3a78fe71fd543061a990c1069946ee2e882149fbf3f7c725d1af030e06140a08e4aa37301f403c8022a2df010c8b751b7813203b2778c75b1de146d63f687e0a367062c78351b182c60612783c37b07450f968d683e50a2a3c1c8d8517d8b5e1c0267fccff22fa0b341648cce99ff318c67f82df199546c618e89e49f37162c41f88391ea23e6a8d7c15f027a060a8d6c323063a27aa8d5c6eb109946a640183b6a06b057c81a51a786f606128d2c13d1e610f961f2831d13cd468e2b891a18d0e1e1a8cfc60d00ee46763d88854a337118424c51978072032a8c8c41308a93b1e36f8ec69df319fc3c343e5861a0c74191919113d6063c8cb89990af627944f785070dce04a48c787091df20f942b089df08fe27828cbc30d063a0c8c8c8839f073a27ac0c7919713da1b944f2918f22f704a48bd51998d321e528cbc56b224d46560b282bca24f3df43a787170f0a449c3c351938db60af2823c141208d400620983d52001464618e89e5025e04a4639518f827626628c6c70913dd462e85b85931e8f13a42758f46a21b443439650b78a8615041c190b723130e0c3cd498d8af215dc4c65187825e31ca8c2c6031a51460e33f87829f1b))) (q (q (ReplayFast.packedGroup 6 0x104c1ea80dd08a54e4e6e28cb1059a35a254dc6e50dce2a6a979c845135d4076979817290db12b441486110c6a21b480e539186a6193e327841ca71f20e4846488b8dc6222a887c413221d4e362ce86b09d6f145c75b538b89b640429bfc3e909c14d8e28b91bf26b543467ec937e8f6f1c24978472f8f6e1eb21f6c83910121cbc86883eca5fb0c6428a870906ea4d8a97ad2fd10d920c629b816c89af15ec26b47cf8cb21d9a26bc41301b24bd40b684d710621f3a9c4c3b10dbe4b529c3c3b108453c160948f04a70b089c6b253838ba218aa9c0c377208948ce5d38f2324654be606e92f882eb03740ba909725f14dfe3c387850de238da9bec81d10514dee0219324a20f16748834dd99bb20b7c6ac53798b4616d437e4a9f8dca1b9c54f537783ae0f742fc8468a6eb17e410b534f8b3a4d3a9b9c5a30b5618aa968c5f10c553a4e1088e93043137762d583ad0b620ebc9684d679ace3772862c50721894dc604c936f80a603a29b6c3e5074d438e02590e2a6d71b1c3cc5369a46a0f2a9b3ceed24394d9602381c0a6c71ca44358ba71e4642147e75361808e4cb29afc71f0e3238da83cc13b20f14d760e781d100c23b329adc5171d6e40f495643db87b63a728c0c5a123014d6611d8d70a253069c0d582629ce708648949358885706b415b8e72884f109c293842aa6b3086410885f31c714c361be930d0b254d569aa85db0aae1d7c34450278806409a9abc11d06a14d562ed86430d114d4e2ee81c0a6a31914344534f8b4e1a228fdd1fb16f14d363b18e18a69713a42758304a69311ec20e53478b3e16bc37e534581b2114a9a1d33123b14d06029808291171d344455029870240a26f6c59f0b5e1bea6f3cde70d7e37b299fc213260e086299ecd2f0d7e34a299dc71d0f3d4ce66f986bf1bd5222e4459044a66f13942ab53358dae4c2a999c5d90bb61332998c5a10b5e1a22997c4130d42490c3ca532d8bba070a995c09d01991e4638483770f214ca610f8352a64f19841b08768a2cf0ddc8b353258bc207028b3c70922cd4c8e2ec86faa64336a411d8d46a63f1d3c3c3531d8afe0f5c74e516d862a45b298dcdf5073e34c298cc37d1c854c5e1b783a2a1a7434c10c5315844e3362989c66f0b71398e2748e62a1a7434c0425311845233ea987c37d0741436686c8410a61b13a484d4e478766391c2c5530b8bc21bf23acc5d924aa1d6434453098b021d6c72b8352a5f70c5497d530780ae075a982c1b119b145f62cf917c877f14641df4791a5561e42981ce7b1f814c0629b8170a5ff0d741cb8edd0fe214dc97ecf0906ba1b943b552fba2da137c7e652f98d3a464297bc007001203a297ac41301b205b4979d09708a5478609d870906ea4784976cba71e464bb2978c3751dba14dc78950fb8a5243ea8f0c3190fde47841cb4fcd8ac23f328f0c3190a2a21ac3e1872905c64782977c6e50cb21da2976c375246741b429b8fce950f1b943738a86a45b0eb425184fe8c1348cc304922ca5d702ec0608022a5d330b41678c0aa52b356c6f5929518254b9e6f28df10842304a6a2cd45047e089c6da52e58e123e327c4c5071f11234646888d50045195e45e88bb00450ed632b83b508451c9e39384d30e5d23f67bf919091f723ec47e80229213242448580229f1b14442b083b30dce3e32971c71d0e2e0af28b6c515025245b2257c561095d497e125925ea2f71bac8bd50b38a1242ca88ec5152239406e285901a90cb1bac43252c786464b1a703c2dd1c0d44d62ef913485ff018417f5223813a488a7e1c51f1f8543360a190cc9fc314247f041b3833e06ca424c03110911e8636c85af0b521ac436d87a0a55b145c956518b831e462a88ad1151ddd4b8634c91df0f254b7e38d87171e863cb43ce4e9d89423a7296ec3d508a141a62ab80a320d121e6209856510f121c64388422a5b7058c2c187550ae2155a96cc41320c54b5e37386e512993c163758f049117222c7848766a5ab145c2b38f38a09f226c46a88c9118602b482752d398ee32941608c7ea5a31abc23452cf8aaa1e1a966c69d0d4225625bdc55d220521165bd88451a6a07ac5c752cb8f224b2626f816ea58f189c10b52c586d60e9a961c1af1a7a09241174345868a155a960c2c1257f089c11f8d98a57b1d543c352bb9026210295ccc0f045a2fda95bc51b098d4ad609488d4a567051c27f52b198c60b3c62e51e186324782957d2550d1219043cc50bf8ac642fc25852ad8ace131a89ac4c307a1439630c90e48c8f17b432385b88ee3147c38891348ed31da42948770a0d71f5c449906aa55714a429b8f56a5533c8c92c52a7960a2aaa1e9c0450bb60f4a952c007001203ca52dc0d701b6296a951c1ad03560d528afc09d22bd4a8636e85b8a53f015c041529d8a92151c2c08583252e0d4294dd1b50c152ce64d78b1103b6078c0f28b0f156a2c8c59c4b13801a0342490c04312412be62eb8043037d2b36575823f15f12b0e5898ac304662b32589c23104962c4a57fcabd15fe08e45855299848a2c9294bc2ef07192c162f981d0958f2c14563823b15792c1611e824116094a560f6823d135d4a4656a822b162d2c8e2eb820d160300f40df4aaf840e4a420f7c1ef16022abc0f98b22960f1ec43ef4ab38b4e1a32555caab156607ac5834aab83da2aaa923c4130e9a) (ReplayFast.packedGroup 6 0x50ce37a8ee6a75f157c287883f1ea220f478487670eda50649d7542986ee1a6ca1953f186ea1a64a18534586ea38d43509432a2b7161c8ad858ca6032e9c9809428a12f03649f8858d0a56149c2688171212e4d12a1cc4d527ad4c0606b9300a86f14ac2c353d781b24f5c22a515b89aa134c8ad44d982e205cc29b84d8a7e3161c81c883aa40703749f8486f81b2142c2c483d51076480c40b886ea86b3ab41a85433907650c65d38f2325931e4c3ca8537259150be2f087029e4b0dd43f787f50aea3c8c79b8f2509b150b61908744a85709a49a98262a8533c8c5d3837709b23c0a5f1c24517c5509e3898746a84b20ec2c351a18eaa4682534d0e5043126064c0807114d1508e2eb8e2aa8433d4c0a7541f8bb21c0a1e1c82f0786070aa0ec75506a5506e1d783ab089950663b382d70ed910ae15c842aa82f1d343b64f699ed20552a09c3772825505625384a505794b863ca84db25c1501606e9404a8271d3492c90591122135479b91e4a0b3496444880dd20b150468708452a81f0ddc34d92ab0f262244a06cf370faa161c2958fcea163143c858540b86ee496281cc817174e03640b9817109ba40e2a04c13b02e5501e28791e4a70f194c9c34825904a1632824c50d20914eee955813b0a1a1c2491993baa80b0dc40b954038cbe20daa00c13b10fd3f562518fd49f373e6c44853ff86ba1da29fec55f1db14fee3438788903f207c3b653f98cb638027bbc3111eed3e6e79b858c90ff0c54384850d0abe1b947cd887e9f4715fc7d15165878a131a4c5c0dd131540660389018a1bb036486e4ec79da60ef40928ec6a02b1434301858d107e459480a4989876226229fac7fd10a1436e06c90da9b7b0c6c6de50dba1b6137422b52038fa62e9c40e883b2406114a9f8c7990f361a541b7920502e214ac29a858b21c2115286fc55d0b1620ec5d3881721bd3d9e2dc8e4d1ecd437e20980d921bd48163e98ba7103a20ec90253d38a664b72395c1290e553f3609d83151f99048e15b8122a65f0f7427f52ed8aba4cba89ad3d31075400634c89f48f231d3c78f46718ce2088a2bdc00d003e04aa297c74f240e4b7a1f4c52f090e0fa42bd89fb0a5e27e49768a010e12120c4f883151ed915ee244852f87d2145409d857b13e64bb45008709226a1e4424689f109c211ec4fa44e1a0021a6420983d5103642f429784e0a26b0fa49768a0113e644d43c853eb9e76133428c8e68a5db0fa49ec52dfa5be1e6a3c8c9f91c5e20ec7918790a26b0fa424889fa9f5733640ed8cea9cf704740238132872b0e5468747d19dda4e0c71c87808e5b012489a43e986224fc473d8fab27d604ec288857b0e120dd497687d110d61f0c298853707d21cb29f8c72106224fc2885c6e70f8939ee1888e7a872b0e5468d504990d6412443a4ed18bc60f421f4ced120da0fa48854e7ba7ea12447d58e7b27ef478451e4e7ba77a0dc473d80dd08fa28aa73dc13b02e62e9c41d9248899f133c7e0852b1cf54fd639093f0a7e7131c81e8f3aa79b0f54924937f9076205c8084e3f808e06ea3e8c319027614442bd870925da0dd471f886b0f863f3c297872d1da24dfc3e852fd850a33ea0eecb7919b2077467552018a1a1fbc3fa90499e463cdc9e64faba40241242b5848d0e4204ec18c875527e2284497e8fab0f6d4fc67cf83291a1d4f9636f8eb6a40348049f2848f053628da9f7c6f121cd4fb613c8ceaa40348049f253c5825228d2900c48f278a161c7178e350a56480414d8a2ea4030c6428683710536133c9008a18a78b04ec23b883b174e0dc414d93c502e54fae14d8a42a7d348d474153e79f3e277a9f2d1e127c7277c7cf8a10a7c31a649efc6b31a5d4f76340826ca7b70ddc0b853d99f3e2772886c5db0bb23ce2824d10d209227fa9ebc8210fae05b29e9c81725f141269e98487221a4f4c9ec89fb091a11ec4f9865913e241244fa53d3a7a64f5a9ecd3d309224f5e88689f8a7a744344ff910d0abe161c41d8f2313ba44343c893d2a7ab03748c853d39f3e28029e8c5a70d154f1e9e38874a79f20e439253c79e6e4ed2981c653048a4ae28a4c361278d3c162b18f049eaf157c7ab50b18abe4c0a4c8c507229121b6371886c9313159485849879322261c1d98988a79b3c9483653cb99d609e462053c9871a34729c7d38f072d0f0e1e184cca2cb04948b253c78cb61da29bec3b326fa43ca9c4d1bf0195108e21193890ecd4f1606e8a24a7870f0471991bf23da01329e0c293137d4efe1118356a77b14341ba870902764bb495593bb90764ecc71f53b58a1a4792886d3b5275a4784524449f8a22180c1ea849f22194ee61048e7ca76f3a542ab53b5a75a4e8a405c80b072d4ece295858aa76314cc922c3d524894ebe1718fc0a75b0dc48464f8582523e129a4c48726914bfe09d917aa11b0d743728311072e1fcc41c908d25fe14ac76e508d89aa42329c7d38f1db94eae22f84fe9d7b131c75e8f3aa093104c1ea860320914ea61b88170a74f15943b6853308454e965bc81eb19b14e3e3f984d5271d4e8e7cf89ec87db180c288883907da136c7b753a18cb228da9cec6ab27314df69be939ca73f0ecc9ce486d8ac20ecc301886ca5df0d74977539d8a0e1584256539b8e3e400a80ec0d9082640729ccc71d070e1e7a9cbc5db079521b6288886ca72b)) (q (ReplayFast.packedGroup 6 0x43f2a9fc2252a7b00f40dd553b810a54e600880c8aa6f08cc67d5535844a17848969533aa1e543293dc7e324f554c62558d20aa5f00fc889552d8e1e0af2a95c5af0e0554a60a58ceeaa4f1dec9a38690aa4b25d40568a1aaa471c8c67755218dca25da5e9d52117a6089c5e75521847a08ac664551faa2a54765ed822b19f5546e9fa860eaa3316bc34855179c5620bc3819469096e47b2a8ac225019d544e1f18084aa230894a8780cf2a19543e122822b19ed54365ec822d17a50fc61f88f7a9cb7396c265550b831a3c5aa84c375286111563eb88930fa6207406c869908a93dae71e8f6a89f3148427c511b8a421c54190911aaa0f173c1dc8803900606caa82c05d01d953eea7d84aea3df012c8f7550386d63be2a80d04709fd109e0568661084d4136350904c9e4b1a847928e34a97314cca5c4fbf8e223efa7f9c5070dc61c247f954ff8ade128426486f5249e1e040248e85222553f60cb83e8a9f7208c40b90f2a9f31c4484d54f78322101aa7ac1911d5d205640a876ca9e7062c1d354f182c6155a83dc34920f553be39f874321ca0c92a76c74d20f153ae01c808529d3004406554e7831e3b923e5c3d50f960532954c39725521fbaa36c74d28d953962b78556a9c7134c2c554e18d4234baa6fc5710d0e5292a6ec0db28e1536e06b93daa9b30dcc97654d789aa4792a6ac5210e8d534e2ea873ea503157494050ef8ae21a1c87751fd887a47f2a68c4610d65533e2f09364a99b06b40d48300a99727141bb89951e2e26c2a2cc5c128b153260b1875b07120d4aa63c375027640729e8cbb11c360fac70a53678ba21a22862c6e7062a43129a6c56f1ec54b5e1608dce954f06b40d5835692b74b5c4ad4a9f814603b2545ce5f016d2a1e2ce93d0931f263c373896e950b2a1c54586eb1509256e4a586eb12b52a7654f8aa70dd62a7222dc64908b610727c4c7091f113bd6300830d1de937669a68e1c993f1d3c9b3484b993e212c6ec491186fa2442a62c0231d2a4ca23abc6c90ead0c9e193935ca9871724125925ca34f063c8d350818d42036c840878ea717205c791938a8e4b1c2439254c1863e1c5418254bf9e6e161aa5ec37727753c3e3a68f0ea5031a842099280a0cb143483254bb86e6157ca25c50f0b16211c3fb944aa973136c22c54b781ba066462054b586ea4232a59d05d0b7152c603181d2a10b1c448504eeb8e221e623abceeb0eae43a2792d47110751f363f78f250f9a3c8c2699084a95f1a6ca1854ad8f0a1d043a185ef1fb152ae7008d65046636a2412c30f0a1e20941cb54a98ad6529e33f94a58eaa0da43c354a38ace38cc9ad54a18ba21d0205fc0bf018e008a999d1e30eb61c741a98e711d291e7e388879e9e774ccc2668f3b0892146486149858be6217a4c0c98100ea01bc4c2549f88060f2a316c6330ba6402436b862d0be21464380549d844a1a3266bc2cd05a2335a193c2f5064d526e049863b0439392672481d500c213faa4cd0410719339e35e8d2e986b30d46738c3e986b0a0413d8c349a7b094c591423780220024041422f9a7a08bc126823717b9525e35e81f0a92b076c6424b07805a2c1c03b4f7b8a263deaa49c3831221524602991b682bf057c0c04ef782523bdc7f0548fa91e0b641668dbea91f329c1608c9ca91b31cc1668d04a917520c86c849ca9135224a458c810592353aa45c2df058e3272a44cd65195a0b346e05487974a0fac6fd548587b21042a41c5210a3e1272a40c5d30e621bf2a3fc013003203b270fc6bf0d82387aa3dc00928f551f62ad855d142951ee050942a960f2c1c0d952a7a54e4d72a32c365074d518ea319464a8f30e240b1909b1c8613f483a81889dbf4d4c13481ba8e4b143430185891dbe1c92a3bc03d28eb175c0e05207894e128409947778efe1dda89bc2751b653e762b792071f3a1e026b0c04f004e03dc03b4be39ac22f8a7e3d069226d0fc626a8fc68293144c26e814907e14f0e28c93c2963b505458e54738a1a1632a38c8171e4611529f2c12527c951be35590eaa8db3c8c40b86a127174e2c3c7546b90b200440e954698e064adc37e546783da49726aacd5503ca34caa32cccd03ee334a63ccc7905a235626b0c23f047608f460c4be39ac2090c5f14d6197ce09046b0546383da07a46844c3d850230f2888cecd222151863a78f3488a3218443388171e6e161c2c6852709a21142a2fc56f0e9e1e02a2eccc51bea0b646ba5439823604aa843c4a1094a1c0a22bc38f07d1115622b845509b6421aa1bd0db107650dca1c479782e605c426e84df0a6a14dc22c8f7f0f2d516e81c920510764eca3ccc75b0f3151561779454a8b30fac1db545784a64cb2a2ac1fd039d514e19183a6993f327c65282e118f151462b786f51ec5513e34a937ca89b0d741ba944b861e0e5aa24c6451d6113661ba84d8a88f187c30b8f4289b33c8c5d384d8a76705cc0b884d52765436e40b8ba721b548163e99205103a134422b54398b0e16342939438a12f40e441d9096a88b005400d80e891131bdc28d8888a4db3f1419451e986ce3c828acc50322b1439e38c90e6895f14142574d818a1a360278dc01f23d11666936859890d3478c78d41a3834621a2a21c6170e7d510626d87968ca3105c328543f8dea0ef2a19c51b286550f636b8702a87720ec980c3772601) (q (ReplayFast.packedGroup 6 0x404680884db29b13c9647695872b1e0eacacb88ad249e25bcacd889d119a03749a288a31de63c944575345ab1e566c44e88cd0756565c456924f12de56749a288aeab3b563c7cf88a0ab2f005cac7801d2b3603ac44e8585119a0374a0988af2b2e3102acdd58f075e128c96d88ad0a1e479441e86111fc256544b755979de60662ac3c8ed2b1e005cacb801d2b0e55caaccd5672ae5565eac78585119a007400b80eb032a22ccac8c0d918814f6e06e93daab1f56442c2958f2aea233447c858710761a841bb9430ab1f563c45955958756003c010812b2b2715b495b55918b5616c43ad90e909121ac2ac7c8cd0b6216acac790850d6e3c5ca70892aab1f003c010801d002e042c7d38656ab1b042c7d3557f8d6255fa8d3c163234d562e15e8356ab13007400b958781da3e9aabec00f002e11fc9b988c3224e121cabe889aab0b037462c55838ade0eac00780210256131a979d17325e5560633f86cca5032544371895c92a7254c4a3928112b955fe34e8c3eaafb02140388bacaaf736a41168e00aaf34ab472092d4a5a716140cb491380e201bc48952c3902e1c12723c5031c8d31e61c1954a98ef4b4c63b82c5059e31e267ec6a1119908be961822e92130b6467e49058756003c010801d002e24149278908aaef35241138d90aaeb23742af957489af04ec26b55758ab655c2ab9c00f0042007400b8656976b2ed469455718756003c010801d002e234492788f4aadf01c476a556d8ad63f52ab5c7152ad53f563aa8fd4a45b146c38a922caa8f3e7c85095469fab160c0b18fd4a5a731dc96982c3059a3562ab5c57d0a3e48b2a3bc20d28ed559e38a9566aad30eac007802102564ab2ab3c583028648b2ab2c54d0a8e13faab1c53b0a7a17c2967c543259d24963aa8924aac30c5484a555f8ade3ce285ac13b21694c4e1b383650d1d16fe33d9312806b16fc1f58034aa1f147c39f487987aa0ecc43c54ff8bc250f2a6dc17b26dd50ce1049324968f03e45a351c7a64a1cfa7e8c099238e46da5fbcbe1044e2fda76ac3d50766104c76a8fd108a54f9679b94068bd717ac1d5924ea46747942699042a0cf189c36645eb8a36419a0d0c1a10bd6213a8a3c211228e08628efc3672365452e2c483d52295467607289cea30f3c5c4e35133911e2074879510b8eaa53fa6a8c7550dea1e12051c9c7014621ce7cf89da8fa31d3c3e847c99aa238cc041463587aa1a648ef907c87e301c43018f6f10e621d431a87c907e1383e71e94da814727640518e0f22660a6c1b9838f13aa3f244e8910b132d44ce7078293053626bc4eb955d13a9383e4ec89c91c1e0fcca87943306ee275c384923310d61f0c18a85151f824f943944e0f9d5e46748c340a381462cd6a8689c881470dcc3c6856b0afa1d541c28fa702c62cd42ab80a3226636ac149826f04ea26bc6c48e0f0392119432486b6aabb147caadc7150c4e0c843a35559831e3abaaabc71905720c1278cd5091e314b8634c92e0aaab1a647ffd38b10f904ce02081328a3b272c23f89cd0a3a3b944ec847f09161a3c7ff89d4aaa73d7c77254c7861e04a47e04f618a263d8299dc3d5298d42e61c5933a9ef703641ea813b21723dea9c6c63f271a4352888d1ed105d42d6289807121693a067409110aaa30084007812b26b5553e38a84fe869f0d3c1ab5287840e4a1aaa6c7130c261d1a5bfcb8b03b62dfa67cc56f0942493c37a84c90e823b5c1d585d5009215ec27a87130e1e50e42dc8fd919f1552e0c583a4a13f00ec84f554993960ecc4e65459805a5162aa3c0170042051c91655458a361d1aaa1c1ed1afd44e6388879f22721e6a233c4670311550639e8844aa6f3f94317528d85de4a32a9ac03b0261419e92786f50ade48d48335529830e061427e85552311548e2d48630aa23484c90f8782aa1f063c4cb550d831e3c5a7e4cfc91d5d3fae2b7874f1fd5467609489d099f339d43c04cf587ca0e747574cf38ba21b143454cef809e0fac03b919d0c1d336e19983351d55332621e9026886b011421a4c37844a55123f1c11d02550716116951119de548c67985c7186e54dc6648653044a54d40e2820904162db4a878cf52a52543466d9542838b33e42e383e3037606f40058047007a16842eb8c6116da33d401a87fb0fc60712a88d5371992194c11295112a6a33e40dd804705ba318266dc85118c2010c66d5511aa6e3324a918cf30b8e30dc1f181d90ca60894a87950d008620bc67c912d0bae33d436087230c1e21443fe803518c255045b680812a223a861de812e806b00d47505523aa6e3324676c2252041336e3fe9540838b0b4467682bd05d2336c02885e903ce0712768c56d23dd30dea9b8cc90ca60894a87950d008606ec11295371992194ca87950d008620bc67c85c5186e2db40ec8ed11c56175c2f18cf519e60fac360954110022154aa195230c1d550601683eb07725164254841f026704cc00c8ec89da30894a9b8cc90ca6543ca868043186e2db4630952919e639a47688447078554a611295371992194ca87950d008620bc67c85c52a82200442a95432a5155162eb912caa8707640fe820b19b633d42f483eb0d821832aa0c029044a54dc66486532a1e5434021882f19f2171475083eb19ea175c0e14c37aa6e33243298225007a543ca86953f03fe336c13c8c370202) (ReplayFast.packedGroup 6 0x416207fc6350e124f3a075c17101fe0eac47a892911ba03ac36f86e325aa2352075c0eb119a03fc31286571252237406e88c911860f5409d9071104e4e7caa888d481d724a446e8657119205c447a862502d223342d8801d0b46005c24588e50d12123432c80eb1136036462b46578c4a05a4466801d002e195c45680eb11360654ac848ad82e2195c46e80ff0c4a23344568483118522b647a93b51076205c5d3813b1df9195e07f84850e4255f20b8c625119a05c432b88c112222374ac388f88fab2f0c11d8bba8caf1f5424887610faa52a4051848b090a1d542b5817111820d9c7b187872ad21b7c329904e82e31f5431288cd115a122c24288c9118605c4248889a82e324040ac800f0042007400b80d9221e20843eb865702e23e7c1ba88f8915b00743128169002e03cc1c780ff119a53f41c78169296d1f5647288ad122218940b487d501fe16c41f48017003a03ac46685ab11360364abf48ad8faa16c42d586ad0c4a05a4466801d002e03cc966890290df13a480947d5915a23942d885ab0d5a24e4494886f0c4a03fc46687d50d3223e23eac7d512aa05a4495872126e646f44a047d58e120dd48cc88910faa03743cb493990de2302495c48d032524a649488ad11f124a63129587119921be2d885ab12221ab447288f9119a1a643128169003a005cac2810b01d51896437862511b9247e06d8c4e90df22cc00e80172ae63c5c4378fa6922713f4850486f831a03b231ac81b111a18d2312c8b30c4a244c0c5886e922f4de448ac12b0999244e1bd801d002e46c40768f1701fe1c84489926d06f6552a489cf3109d6241c457490d89562f32457c3ab001e00840959379099521beac488bc8c4b22cc45688f9115e241c07f88cd0c4a20ec9da88f48c4b3c8c486886f0c4a24a2486c5851217067478b9572920f15bc7ea48fb86e64192457c8ad01fe1c84466800f0b6216d4010801d0b56168c00b88af0df623e447a88fb11a1241635083730f2923ee37186b70d42388a457c8c1075e128c96d88ad11f2232407f870929b22332456cf9f11791896350907e81ff03fc45988ed0c4a147c2be88ad115e23ec49c87112a8d23ee45788ed1de623e2457c625115e163c47d489f9226227a47fc2bd1f2523ee00e88fb002e03fc075878d119a1a8446688ff1207037461f48ff8b6216ac35b48fb8c4a23ec3c688cd0b6216ac0c884910d5a5382457c8af11f722b446048af8c4a55a446a88ed0c4a53dc466889b0a12036445788c911f61a64472848b2ade230a47dc8cd082604ec31293d721b6056441189011fc223d2457c89b002e03fc00e80eb0f1a1894466800f0b6216ac242847f0d5a239446180850d3201c45ad48ad915a23b431288bd119a22bc35c88fb11f122be7cf8959091655744a08915062e3dec24888ae915b23b431280ff119a23fc48288e50922122c242838f120622b44a3933b127d241631288ed117a23343a683752ad604dc82c490383263bba47fc8cd06ea189447688bd2ad604dc47f9404920315f41d784a30ad6424a47fc7d30fae207444992e091f723b42d885ab0e221046358879881ff03fc20888ff11f60e3c9a2891e91ff22e447648fb882223b431288fb0a3e559c48b48fb803a005c07691a6882323b420888b98a3e5662208c8b901fe104245cc18d0c4b03fc46e44119e2e247a0b5c569031a101a07fc8ed01fe05ac208862510df563478b4625a10a24aa208c8ed1e4a03fc0b58411119a1574350849929b24bb41b7862501aa1f06a3894248c4b3e9c8d8818b122d12662ae84d309b64dfc2c54411882242144a44411919a12644a1848f12761894208892e8c4b492441d88171e461a841b993d324b112664668411125e1a643c683730932161c48d883b1f4e0354a3844998b0a1564294855f1faa254a208c18b1e2e246a0b5cf2511da05ac2088499119a561c8f589492732246a24cc8ed1e4a05ac24c862523d64e644f44625919a104424c958712b11266466855d082244d42c344118042003c00b801d11f616c42d58907119a240c20888ff0d624e6448692470d32241471a883b102e4042208c907119a0c7c1bc8ef3121a491c89f890a82d703fc79288ed119a05ac20884991dd61a844864499919a23b479280ff02d63bac24786250a1612648ff883b102e4e5224cd5871291104624c87c10a164f34ac384108f83123c7758625ab0e250224cc48f093105ae24788cd0d2a05ac24cc903279a24020b5c48f02d624ec28588cd0b6216ac208878d0d6d10464a487110eb6480a0b5c8cd0d2a123c9e688c281ff3c9447688cd113633f424c80ff01b605ac34a88cd08221c4484d836f28b6240c485919121c2501a208c695119a50dc481890b121a1d34208416b82d6242c775958712b905ae312816b1dd624320b5c55f1dd625243e09097125604d44a0850b10de05ac86f47c192720dc484b4625ab0e1d3448186a108231574209924327161e3c41d94e281ff126444d8585119a0eac1d684950a421894208806711661d84ab888c91c6a20ec42390db0f821a5407f80ad2b0222e224cc585093133f6476908511f223b4a368f250756493ca3e889b119a161c41d8cfd29b951b64768f2528da5624494546d919a4214ac4891b1256157c2c3946d1075561e06e86a106ee48143cb5345833a3c5a923c55d248d))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec1398c40ab77006400580d09eeb0de47ba54e589425392adcd3a5135d56de4d78ceb1f5607947ad8d28aabf39f40dd94b7807a04526cac23f1b6d364675c8d469a93352411f8dba99ef07146c881c519ed36461138cd4971f2e3c66a823d17b12c8e01e8b23105e1d02649c56f20424444aaf4c898ade1332643cc871912366c1688d90990f321c64982c31b29321e16e82c5190d523e115822d17914afe8888f389d73089c1168d709aaf089c11e8c029a7718fc3628eb8964b4afc5924c7d84e235a2592cd3b045a355a585cb85045a31f255ecb0b164a2af294cd48f296e3202592c23f16360b045924b0ba53256dc1228b0aab6f0b041258b1aab6b08fc66055b38dbe3b9aad8c01900160322ad7c09d1d9156b65f5822b1a8d56ae01d812aab53184c77455a7848a355aa2ed45d2b4b569416d82dd1901569665382e51ab5568e2f0912cab433674113822d0456356c6f8916f18253b8e1008f5a98eb3b8ca604b85992208fc63a4b5396a608fc1228b4896a72e1411e8b52a42f485c11f823d18513c062ce8f00ab3f159c28b84a10afa38cc042847f08e61014956917fa0ee50e48bf559d86fa0e8aacdc2e90699535638894d4ab332da40ef8b6a90df21bc772423780a608dc076559782c60d4aac8c4730d65357e00c8d5e9d2316a47485193869a464c1a953fb8eaa29ae2b893fa949b29341bb8a6aab1f3e7c779832aab1315b428d8f38ab0b036c82652df8eb64b7aac0c3ed1105114622886c2992f14a464b557f831a3bbaabec75b06ad3f762b1874d06321c243718fdd132155ce7918f37246555be6058d4f0462365aab5c2c1058a35d2aa9c2232262059c2ab4fc789de3f1a834d0690311554627786491e99552e19190e50e81551e96a900f1d6d42be28988091ea242bc1f751238712448aaa2c05308c20424a9a41f18d7607c2aa1c5c700620edaa9ac0a101d9389e2e181f31c4d54ae0038e829567167455955298dda1b72a87d0870e7d4a860d583412541541e0e28bd919ee08c466a4fa38ada3e8aa82c51b09fd538e31f9366a9c3080493448158bba097471544298a6a14dc40a8428a9bb47340974dc59ad20b046e251b7a1fa001c8db54db989e534e13c8d86a13b001c84e54b79ab60b0c6a754a383920c2283bc00920ed527e766830aa8b7146ca2d5481875a03ac7bf8f870d5611a2a2dd45b0dee1cfaa3dc28319d551b609491aaa6374c6c7024f058a123c12a33c12913ed329618a81290dce3292a2dc5d50ba63ce2a19c1971a355096388851f1f86174c3a35405858632b29f7c6ff1c094f762fb83e0a7af15eca4453d3a7a6004c0eb53d38256001c0eb53cfa1e2361a9d4c04728e946ee2ee91baa73f03f405c505f8ef6417a9cac5d5293d4dfe35e86370842198a9bcc1fd25194dce2de8662a6e307fc94553638fca02ca99dc80110ba21542ca860ca66f041c9a05309841651d294fc203253d4c0e2e181df0bd21832976c10f04cd4b86364919aa5af0bbc94452d3809e03ec03b51bd8ef646f2966c4a1094e54d256dc4a1094e4842558cadb02962ac295cc4e3266d491e1148c18a48708941168e2b1779486698192b9045636625f3cbe7047a09141158d4297cf2f745f3822717fd2f76116823f17b947f673494cf1e7147ae16d92d6a17f142485f4efb86ba3bea8dec5d9210d1abe2ce859f0d5d3e1e00b801d01d1381e6dc82871b1d32ae2828f8698ff136441d4c7ba87638d2231c57f09da118c2ab484b909631fc7038c7b05b632aa63fc84b1c0e0b4c16b8c7e868f15a42b59254868b0d1c1a24ea38e323a8a40fc58d0abe207a5fbcbf7047a08ac69d439399a20e4c666512382c6448a4c5c0d7131546a61e5910529a510362af850d081a41fa8d0c6e3273d46660388bae915722ac499829d114522ae14d829911550ee61f583b8a2cb026408284612a091f361ba87cca27f0264a3d50198a2640625dfc037177d44d605094daa1cf05a496950bb8a2642ea86fc3832a51425e01b9506a127145ca515071847a519a787c5711e1d391e2ae8e46834708e40d143bb8b9e0eea537c25314dd41660c79552a0a31c44a874cf38c7e33ca827c10523f9404608093709fdb1b4ca404d558eba35526eecddd01d53f5623d80ea9f5b00f4a19492184be2482327c0a70c9d22262b688889eff11f40754f2588de03aa739c85f0b4e3ac2534ca691ce513862bc84e0878715b41e14f0f86ce468277ec5151f59133e28784ce9df3059c9844e5b8ac241420d1c63b034535fe06293dc9aab1c649f74d358ad63be2699c56726c534ae023812a877700dc1dd478f8f1e3dfc3824cfd8b3a16a438986192a8a1c0a61fc75d21cd2f2e10593249783487c72d47ff8b82108442486c10ffe19a25dfc5cf235206ca5ddc5c91c4d2e7e19c8648971f08fc1228bce97170b341688d7496b715b48b2495d9aae09145f0495992b225740fb81f5171d25764ac8b8b03f235fa4acc1e103c607945cf495592aa076c0f08d5492ab25540f4954292ab34cc0fb8d3492a7191406949478b3e54aa4a1d219190124fe0d58009003a0284725493b97822f2c1628bbe92731724930492989e2155a484cd2b0d7a1afc6914903859a2422480cceb04f634ba46ac5a11fd923367b884fd1e7922b61bd80e52361195e1b98f0e8c4b03749d4417186ee) (ReplayFast.packedGroup 6 0x1b8609d83750e9a513437086e9061e1fbc3f887f31e263b745d395091e123d44269870d02b60574a0494171ed23f0431b804f005220da7fac26d04c644349a845118c9e0d12270c51109c1203e1ea874d101d3fbe17b82f51d013f161ea880f86ee037482644238d321d342b2865908264e2c407887d084536fe19f833d1b4f193c2ab4da5a3da47f499293ea953f06f42eb921f0e7d118e02f84ed0aae118c54f480390060eea6b1c43d25591b6e2c182bd282a1b6ca784d5d808651d26a5cee90f053506a3e858a94c30c3c5304d3f865e4a62678d17512a932ae287914c915b062c4564a75862a29d25c0c755248e3d8a5becb7d047608f460d4b7d9ac609045f44b5196a22c4c11f91ea96a30b04162921a86c70d8c6df8d4f05b63752589cbdf048a352a531c5a12a45006e655801a8fd71fac15f94048fd7370416a8c9c80370d9c00d472b9a620b946394363aad6356c1678df482fb19dc33e924f1e9a01247fa9112824307ec94481148037048400d8043014f4cb4417878280370484087801b014e04840be83631a822d443f58b7d03f212246a1867716261cac2478a6296a3006c090817d06c61fac1148111199d2c4e1f190c3162608a46ae83eb021e2e02589cd3f07d6043c5be47eb8036029c090817d06c6089c11d811119e11f9e003801101a117ae02885e9233d0d8e4d7836303da07ac0878bac86c735b40fc810f170d05f6395801b02fa0f94492812109123d04a4495bb057905f627383a68243006c053872b06c645cc09087e7124a17ac71487eb162641dc7aa86f90976560c0be877323922d4436681190bf231168dc821482fb0d8c053917302421cac00d87e7124a38a43f5915d1eaa12ecac19077162615bc25084890f0e19ac23e87f9083a45fc2ab8007001601f410a8ecd028e062c0be83a296a31dcc8e486cd0bee17d4ab247eb8e56006c1b180a722e61fac3f385eb06551fae1d384e7135e123c7f7834396a235b40fc8b868243029c1b1917300361cac3f3892506860484273912f2529139e089821882430e74a4482bd024250721a1c363014e45cc395801b0912139c3f389250ade19ac1d19489091e0af41a1801900161d549f9847d083a4ae23f3c38f07e60e9c1f289af0a4733640f68d2889cf029c1b1917300361cac1c787830d9a139c37a83f3074e0e8ca29928d2b6d139e6d3838f07e63f141d34363814e1cac2918e6f06c64b3c9c243638a4617840e1800f2a22069c00d866b06c60e9c1f281fd0d8e249464985b909ce13a42ff43638036148c2f081c3007a5444003872b1cde076405386b901ea1d841a6839d042e40cc085838f17fe0acc3f387eb06c6313c1398da505023112291d0210f064d8429153858eaa0d52677c02d19dd148ea88848f0f06006c64483e5074e1d040c8818b0a464e149eb800726594f5e053872b03ae17ec23e87551ec614ec29e85431d020d5408f8146a70b1e0ca88801b042e01f49965321845609046d052478a860d525ffcbff1b52090460145eb962617aa6d5cb051b1336ac6c482711af136ae13782771b5545d68ba8b51155e07a40ed8d82a2eb356c0fa81e1170e2abc69b4dd796a2356c0fa8b8696a307ac0f48ba296734c8411493848037029c3658b390222043c1d38b51003656e46a1d4ab22ea08a41218d4280372ce408883a70d9611f40758489204a0f9430a856f0f0e006c7ec4b5184162be259cc6cb0f0611f4075848f014e1cac5fc8b39074e1ce45a8820b06552d463c183a7204a2d441f29247135e17cc7d54b518f061ce4812856f0f0e0cac5898b5096731b2c0538bf9071e369c1f940a7a7ae029c0c88b38981b30341208243181d303660682451bad4f5e39580a703164f5aac3c3230e814f5e4cc891113de561c23e89e2a5e745840df40a786ce32ac39580a70f060e9c24792f3013a088c2cf85a70ea6192c3c386cd0ade491a979c783074e271c5f1951104163eb436690750229029e1d183a7195619f43358223014e123cae083e50ade4f5c3b992f2ab6f2e3cadb55c18446457c1ce8011001202840448114ab7f0c3494c52f38012029483b92b927e5491e1f287390c6132ae33f94a9294a15bc59c867f06d61e0c36f872b1e3a279259cc72b13cd2b1e2b08caa8e571cac89e49258ade1d4437887848e5724947ba8367073a0c74923867f0e560d34174811102261b2c979472b8e5615bc7ba8367073a1d54923866b0cfe0c7425089250446059c04e83512aa60ba45638b38a7af41dc00c80090ade473464485192225491e3958da78ade30061b392bc962706b49eb472b924a3dd41b3838f0e560fcc08891768e57428c7ba8b13124a062c1b38f95025e12243958da70dbe212c18e8c011f9a1b9c14589c09b4f291c3738a348e573e54395830d22791cae6d38c010e563f36a5e8a309b4f26b45238a1f1f9a28d2600c9a9135a45144d14b13a27a0c7c8f48f75031606444d28a39142e3f34516401b80362c4a5f8cbf1183608ac6d34bf1848208a46004b518c2a3f62492d2470cfe0d9c3c195bf12492d2e5a581e503c62d425a5cb4b03f22fc2492c379124956fe89e94a5063e15bc4c953758d924dd435b524786ce54446d1c31d22792ffe115822918392fe65fc8bff0456491a5ffcbf91b4609045ff4bf9848609141168bf8a96f45bca5b932cab7b)) (q (ReplayFast.packedGroup 6 0x1c7ca4f55d581f22d72208c71708210fb61f68634aba74084abc51338d4244cc48255d1890a3f1a7bec6a11ef94cbe2bf871f265d1f0635087c0ab9f1a8487055cda37e47b4133452f82c61d6c1c48aa7120e14baae5cc4f2b9309cc6d4467d875a0ebc33e55c78df21ad2796c7110c3a1bbc7968eeaab8b3adc96a80490a3e3abc39f8193090e409a7aece4d069e16e20bed24f0dea0eac28d8fbb0ade3d74264817d0eaa3e72ae1c2c31a09570692783ab09921bd42b7851b0e224014875874f28be516c39f87850c7e3bb419795290af616e2adcc1d91005187628d86f70c3a1cfa9f9d1ed038148b6075857f245913669f984d8ab6f04ec1878edca32b1aac7755111869a46541a946518ada19449379110a9031324ab494808f9312843e4558fa8fe38eaab5c47909161cc430983e11ca955461b98ba8aa47205c8314e6b82c6160c73554f78d5643a2735c7151cd553c676694e9894222242b694b39c9a52ca82ec7131e9a393482e50e1a1c24642a6cc04109953946aa88e51297317dc27f54af86e652baa29c7150a361284a298304a9631c541908ed69f7b3c4c1cb84df09a63ef2a57c6a12266496224cc6a109325362954c30f06e64aa2a55c4a1221a39daa40c57b2217132437a856f0942160c0b1875522161e143c083691cea05f41df545386160c8419350e1a1c2161a142c2851b0d22068108880a217160c0b1910aa87739d43454ed58a0a3b520d0c1a10fc150761878f28a80b0cc419b8304a7f71c4c38785be8497092c5ea53e586e61a849f28904886310c40674e6b9cd63e9a9f9c2812a114f96a5c8792a7af13fc76694b0a717195c43e44b1900e12c2986c1c90425460e1b49182954b1bac552526f8d0a49ba967c11104d90a0e1418bf2a55f4284923871b1ca54a5671d82bc9a33319c68984ab1a314a360ce8912a49b404c3398f80a48f0e2472151fda1420e2427e9052a3ef0e240b18356a3d74b3c95151dd84ca357413451c984ca4dec13451b3875e5202785cf0b23c94556926856b0de61e028a8c5a920fd3d0e7a190e8a0ff16bc35850318d3a4b727d2c7612952028a47ec6a111fa41fa7bec0db0e0929fe1bb8a7e9d2f436c435492b92564552374c1630eaa15ac2be83891efa1ba472184ef0e3611b48184a6984c6088453446579e46195a4a8c635101214540388fa488cf25441c581430e3a11fc2c88e97217215542339564a23f0d941d05103a3ee09926a0c65d13b119aea1d8e2e8423447c43e40ff8cd603fca8689e481ff19ac10880ff003625bca5491dc81ff28bc8a8866b042215ac0c8848d08f653dc7728a07144228c4280860312223d8c51a86df01fd08464d1813b146635048d9896f220628d478187d30fae207444993811462084409a89e4842325bc3358211142a281c8878479144146ce248866a9a8328bc6a09151853a25ba881c66b1f3227926a0c9a3146628bc33581911a8228d41088a151e92223c40e92f908f628827e6c00729d136f61bc83a29a830df41d283e52b1d212e388924d255d19ae3358d4106ce45444f2466b93ca35043aa83671f9a0dec0b18353122228d4518870904222854516855d1f4e0284097831522061b7c42587830cfe19ac111484b842228542ae8911146a1c2418a91030dbe0d9c5178dbd13760f9442592370f053f366a08911239135065168fcd13ca143c1088f17031635044b791eb23653f364f28a2d0a1e08446a0883d1e1228cc50a855d06f23e7c51a874d1f9a0c7c1d0835906ca1db433089d0a39328d48fe8a2ca36720fc41c8a33248e28c27e6c9a3145a3e7c7e68a349deb0d948d947718a7e15443c245758e821c3c381421184221dc477a9059134508463b88575090a11fc8678169090e25bc2368a2f042228c277ac7710aea12148678569261a28bc5198a31146a1c2477a907f219b223441c8efc9deb1a642368a208aeb1dc42428a2f0ee206444b7838f0aea537c15483f28aeb1dc40c8896f083e15d48e490cd145e28cc5188ef30a3e11fc2368a35140e28843a6869901b242d47bd8ef50f1d47264f28771032225bc20f85751f3228d486691431465467e2f6874694ff383c8154771883e15d451645ad9f3e29fa108ca070c06467a00ac51f0ee21c44a1280150b5a06a400681a70e8e18bc0428210a33f268c50390b514414336516818f134525468cf90cc929f25444a7802287030e04a7c51b9a4623e568af8b388cfb11a40754671a7ca22122baca1513ca19c44fb857514623e5418c850f05360dcc5179201209241941cb912b14660d6436f85710cfa1ad22bac67113ee15d451991b906ba52ec8428a34a37315d451989a323723e522bac6710b0a3e7c7db8a3513ee143c4d1813b06ea15d44fb830f072e0d6ca6f89d08ce3143c8e48a310ce228cc8f2883f1072491e7ca921b8e123bf27cacf9f146919c68e48a3106f2143c2b88f950eaa0d9c51a921b02c63e9c1a980a1062a38c441f883922561b7c35a93fb0ce1486e8e48f95146a47f67e689a2a393472478b818b12de47ae8a8836523bb0a3c4e851c99de628d48518a33134646e628791e510763c8ca098f49144211bc517519f8aaa3a5a8aec6a128e1131605e84c4a29b10f4136512f86ca51e2826c377295d244e4898f709f8f1d6c3744f69a3ba18d2374c1630b060e248508fc71c85) (q (ReplayFast.packedGroup 6 0x2e942c88a09142e0d1cb2186530cfe28ec2b2847d0d961b1c5118dfd1c06104c1ea83eb050221c42294fd18b22124c51b829b13f2572c70193190d3628f22c8c3470922164252bc10d1a3516462c8834708f604246278a572b9116461a3848d0b222a8c60e4e658d1a191459c4aa3868e2a3e0888d1a94af09e41408d87200e380a2c8c0ab0b22581c3b0856b0eaa1e143c380a30bb239945ff45918b2236a41398275189e380c9e78f9f29a116465d28027068e03d411280ab0b22042c7578a572c86094c9cb8d651bf607ac0d987df0f7602bc0018b07076628bc14d89f694af286414d829713e64db44db4591868e11ec5968b31189e04542c7851104fa37da1a3c3472c16295c60e859123f200e462780cb043e57222c8ca57183a16441a38971174a03ec62780990196001c0388a0908ea03b252bc591068e25c450b80fd01f22e94627805314ae58fc23a8e012a6a1b1c5388da894af0d1c4b880f9189e346c07e8ba5142e1644b0596430d8e380c52b8623a26a09fc6fb4591868e25c414e8a36868f0d1c31180cf183a16444b1891f97fe48c4122803d28ae38022c8c623019e30741a380f91a36313c2c8858f00a6247c24580cf010a42ac01e8e331bf648c4aa489d0923f581c3b080a3055202b450c4623923e122c1a38fd1123e2a3c311491fa9d62a3c4b9964b08e6247ca648aa2a9d72a3c4b589732c9a592c11092372c6e583414b856b0ace591c4b0934f26ce56441f28f9f267d2a3e1a38a8f09163f445478479068e02ac07c8c4f00a654d46d482690d8e29c2547d649068e2a3c7e8d4eb18392a3e1a380f9189e014c68d8a8f01090d1e5d28347019e307407e896317fe48c41228e01246e122c4b48e692c3d0d1e5d28347183a3f44245963aac9b380432c89770ad65292b1dcba5068e3074b2689731fa258dcb0682970ace25849b6818f2c75592668d858f2c6d3f46b2484791fa2313c5968b3104e609f468d8da91bee163c2884fd1ac9211e47e85649892e5924b26c0fb1a36313c04c80cb151f4bdc0c78299053a27ea1a3cba501fa0d1c245862392d6590c23c86c7123e380c9239640868f2e9407e896b015625ccb0682972c8e2584b2696370ad6159c54783e504da08643118346ac9b03f4b25d649092d1f963f280aeac9325ccb0696472b971184b2295caac8f380c98c8d40ac8b1184627827904fa361c6fb85f906fa3b2ab21c0ab1c0209b42109630ac8325b43508978ac7f1084b1c563d92c201c44da563b88e6247ab1cc4051bf558de239891f1f8e1acc5518e03144a1a8452156359c065514627563392e601c450540f7812203dc05756319cd237ea142c285189d58be28494c69f5f1b8476c8faf289958b61cb95090fdd58ae2308e52ac531c4c99f562781960274ae4561f8d96587ab12c0392681588e13d8d86a0034004500562181b627d2b0fd4871bf958762b5931eac1b0a7414d896695471acc7018a978d36584254aca950d66380c34d869d152d2a5654a8aa30d661a847015039a0723c4252bc2751b5125f6b06897d01b6295ab0cc9c11fe6270a48fd619123d0a261448da8ac3725844dc8f7b136958660778c4f01ae03744b6491f9342257c077891eac2f267c4ce83b3134558564d389a90c062672b09ca3f0d32289ab08ca430d3a28aab07ca1f076628429e7c26f04e609d49e7560d92ce03644fa560b93a6285c4b880cf015a3072547d0e31bf610845478e00ac1327f437189f6ac0f1a3c5508e00a22f1594a0b4d418d3625e2550ca9113aa28643308a4095232a44051865d14392a4632d911694db29b45508d4115214e8651d93a1142d2a3e91b85dd1b524954538c2751c0529b65478a710cb229b2b02cc5d047e31ba5c2c5a10b5e1a2a585cb0b044e2e129abc12b28724d5ab01c23d199d092e68b824b199d54ee01c953aabeb0894ae985170ace3abc2438491022257d2b00c03921a52a3e32d8661151d57fe2b691beabfb130473a543ba21a50eaafdc74d1e0957e60f18d36abef147c0a1950b1cd5569e11e95a6abeb0894afa55198b425462835c37720d64f6a908c11d242157d65f19173221a3992af9c661185157c60978cc4abaf473c8e6813f29814ca674a80231c9a4ca28c8c1912589446625095d6a1bb0ccc19c8304a11f1a648c8445588aa1a6488c90dd09be2074447908eabdf09cc62751a59e62469427590092399571638a86f52b89577672695dcabdb062c78b54f1894253c2af5c365227557a608c91cc8e331c6415c8fe2a9471c7ca5155e79a560f0a52fc37106e6297a834c58320d1579635f8d72a79f380c9e78c4eabc7476c94c506d8bb6132a1fdc3fb0c55383e707906cabc30da4a5291e31c6d577e0c68912abbb455c1a955dbaa1627a2849d09f212556be28b8567237e032c83b8d3288b7152c22d51eb8eaa47aa0f8c5bd03e12f761228bdca1fb040c87e43b98b820ee25e0ce3f178147de3ad91f6aa870954ad74e278056389aa94c4212a85549e387952892a7095c4a95135820e44d2a2ac05d28a941c62e1907093ef03fc4fb4cc9808a3322a37d0eb0d461a9ca3780eb1dd14cce1c393328c5b1ce4316445b8a7e116a743cadb1d0d1ffe12287feaa2f1784a8b50c58bb2549a5acc12921892d1e5ac80fb168d57662b3851704da099404e9388abaf026c9c4549f9eba) (ReplayFast.packedGroup 6 0x37c09c827d02b605ba066c6b90d92198c31b8e028007000c066803d022e17741a39273037e0a2470143478006033408b83470b0a094c7e7440b837e0a260ff9622819b35940018117068e16140668c1d246200bc14483e3081e37f42e18f54851335941a38003022e033460e802f246254bc6fd81e9123e1f7c36387bb1c063a7c6278275050b36a43118d1a81ef286434d8a1e813300ac8bc8e2680072e9404c8c1d0006045c07b83e3050a37f40fc8289091e48dc5ff840a85132e940018099183a03dc1428dfd03f20f8c08b85dd051249cc70185f5204237ea144c117068e161411282530e5e36a45388c4e850b045c36592371ec903de5d28099183a03f40138117000617747348dfb01ee37f4a4385c10f5e1ee414292730bea380a142c22504a602bc0498da881ef045c1a385850d9648dc2498da904ea380c74c846104020a1204cc09900072e943da80f707c603d46b281eb0056045c1448c1d24622a546fd84031bfa170c83887af0fbe1ee400142899aca07ac0158105189e4b4c3d687b30fb61fb41448dfd0b86389c93a8225241a2ce2144cd6503d633241448dfb044a06ca07bc7b5174a3594015811710e230749188a571bfa03dc8384a57822e1ed44389231183a2e946b281eb00562cb459885d10d9603dc92e81b30b9a37ec70283ab272e444c8079257096e002c656948905b2295c15e8ddb135e2acc1908b9894af495c2e8912904c619149b386f50c664b448048a6890e303d45d28d6503d616440828dfb189e013c4388dfd290e494c1128b0690e30a2412c95c88f6b2e946b28117068e16143da8c1d246203f44b18a5707c62a546fd83e3080621c252bc34712d6157408b86530b0a25a4285858b093a20f4365867f10223c246fe897707d64e9a3dacba5022e0d1c06782250f6a0f8c6b285851cca21c66fe8e5f1c4d1ed608b8347174a161473291351bf9083613c8c4e822f083408b88711749114e36487b4822f083407a8453183a38041228a57022e0f8c5518dfb080637f40fc840b88161cbc627411788a6307470081172c61295e60e80271c0209146b281eb298603de3ef87bb01ee313c205c10b1a35083652b8ba508a6307470083470b0a102c136925b1bf6394c106849c8817295c5d28453183a380412283470b0a258c4e680f9084258fc6278dfb093a125420591f294af114c60e8e01048a009c07e896b12c61084b2182691bf60f8c2018dfd0d8216f40fc85eb12e61cbc6c38475189e261602e953488a7114c52b845323f2313c01c962688a7261404cd223008636a42298098951f53848cd40998132032a4c2ca8f174a38046b2823f03d624e43f087ed0fbe1ec401583470b0a033c132809d019601040228cad130a380c93e8dfd0d82521c98192d31b0e4594627527d8d924b8424e8c4f07c64b4a4c2cba5047e07ac49c87e10fda172413d82811b0e313c4c28dfd290e3f424c2c985040a0b646ed519b84de361a066c039021e466c99580cd1b52026604c95eea337161408782591b5209d470186c7233657ba939c6c721a9494e6b285c3174a013c0f5802b1bf6521c9698b070f662ce43f69275241b3b3c70142898ba21b2c34690d50c8a0a247014e5f8b8607ac01587df0fc21ec43f692d324ea313c72f8e02a26b35942e18ba503d600ac24e86c71c0616446fd948724ea214442a87db0f6206cc9698225167251246274e659aca17443659135044a399289accc91bf6173c2c286cb093a0f8c0f5802b24c21f7c3d892d3189e397c701827522be36a2861c2f709fd42ae01c810f25253f4635d92728e5f009c07b872f25a5000e3d880af000601da7e7cda91f9e313c0848a719cbe29c27e7c27904ea361c4218e029ecb35846d44e5387c658fc2e39529048a2a8c4008a8b01f221740498c4f1ca636a27aad07103da1f7c3f087bb0fda3a7c93a8c4f1c06042472fc6c723352a2e0188a8b076d394e20795451bfa07c470147af83f2214c3d7927500ee4b4c7018051189e3d146c34d6184de361c13985f304022abe42f8c4e954700c412284212a52397c05c4a95983a03f40188d65246207ac0d98b070fbe000c93f46318212021a0f4cd65036641c40ec81e903b637f46ed8d870ba22abc2f9863105d21ce47aa491f983a00c41a385851aca48c448f87df0f763a7c9298c4e923f06cc83881d903b637f46c385d11ec9083670085c7048a00c41a38585092a08346278e9f0f7a1e9c9bf8e030d524dc4a69420d807a014c8f9820d010d21c60898d1a908707fc93e47b58bda083442147a3983a009c07e8d65246207ac2e7920d0171045e1d4802701fa0d1c2c282450b8e108405c87b90f6a1ef472e87bf0f4e5164424937f1bfa38d4701883b0d922e9c249844f08c2313c027809104e6037c6d4827d1bee0d046e081a50f46045c7e745f583f209d46d4864507d6170493a885110aa1f6c3d890711ac2359462782531d6116462ed90c2868f2a8c1a3445384e6313c0818d1a868f114c1a3848f08a616441a38477144628dc54a829b0d3a3e7c4fc8e03279e3bc46d485f51ca5114e60e859108a621c47e8891f13a53f461a38591142e042462796430d8e0a04701487188a616441a381090926313c51b829b04e60a044fc8da92c8a380a229c591141230747e8845313a648c41228e692c3e3802229cfd1183a)))) (q (q (ReplayFast.packedGroup 6 0x57e28d86ef0e7d04f609e815e8f4719143d147af8022449222ec45d0c9d1eb63138f828f4f2c0c11e8ac48f471d54aa9472f8eaa53922e6c03d0b9919a65e18c150956306a333c6270646084a332c5ff1dd1198e7f390128c8f1764a5046398d064932318c6d32615188e2f9921c8beb04440c045cf8bf251aa2e6d263238d172639d87828b8f001ca9c4599844a088a222c6c90889165e33285970cd1165602195b12bcd14e604e82512195114e1f5951b28b111162f6962a80ab01545c1443d807a4c9203bc2250191016602c811680a3014403b4433823a56aa207c3f70f0d102e0de81bb0b3e45821fbc54121590f3e5588b208777045c75d43b780de261a1a3c5e90b86182c8da925c85ff170c0f9929b1c4d0ace250950485131d448128646850b192c86342398a2e3692106cded1e021ada103c071142107c69e089fa83d3583401541bf8dde3b5a0b7d61b132904e609c82990526258209cc9b3052a259a08bc5832a01037e8238188819b04a463340b9ac02086205bc145060d02d67bd89a6800302d400080b880ef009c03b40b181b23b5204bc071151902562e48e591271023e1f183ce810f03d4074402b92e60a644fd40058cc639840498239016d000e01580050006110c043803d0bba023c1128bff037e07fc6c380950161023e0158087000a00f40018443183a10ec6fd841f012a380c0478dfd0b82025c6d4809315160f8c4218d8704f2313c08490a4812f001404380951c0600ac2ee803d04a655140df8c4f03fe534a04ac02b010e1774002803d04ea36a4129840a810f00ac0018443183a10ec6fd8031000a107c6b292310b9e021c3dc87dd1cba48ac0f44087810e380c0158003088648c460e843b1bf600c4002841f1d3e02dc62780932a8a36a2043c02b0006110c9188d65183a10ec6fd8031000a107c04a8dfd010e41c204ac02b0006110c9188c1d087637ec0188005083e103c0f480878fbe1eec74f80b7189e024c142402b805600140438e03108602546c340879c02000c002802b019a037c60e8117048a37f420f81f110ba1eecb11803d0006107c02b81ff012e021c62780f5012202d208bc0051ca658e206fc0df1086361c1378da904a23b3a06fce032c46043c01e805703fe020a066c02b28ee001204bc0530c61023e2078452805738046b2823f0006107c0158c1d04da00bc04b8d87019a37f436081ed20e2497c3ef86370c761eec7018da9016e023c42c4097805e08fc2e480050006107c0ed8bbb0fbe1f843dd87a704de025a066d2870009025e74f94972c6a36a2015ce011aca08fc2e480050006107c21e8dfb006e00ac6fe86c103da2eec40187e109521e9c3f685950cd2182c3b087210dc64fba015cd65006e380411f85c90056361c0ed8bbb0fc21e9ca4b8e03012b0334aa2820c8057015c10390aa800b2e94002802b012e0252058ce0320ea083204bc2250006107c21d84431bf630745ff802d01fa037c7019075189e024405887b91cba51646fe809729a5037e0018443183a10ec6fd85f51bfa3b8cb1140958056001404a8ba4812f1b142f6863f04023a6423586b0812b000c20f843b088637ec60e802d01fa02e43dc8e5d28b237f404a8d8704f6380c06f8f64812b08046b08f831b5100ae0028ba50006107c700802b183a009c12280fd01721ee43de87bb10a639743d387e9012e02546d44097848a18ec6b08dfd0d824dca04ac41f048a025c70180fd165a2cc406f8dfd0d8216f40fc94590b2a0acc6fd860b085a10e408b8d8704ee025208bc117189e09f418c8df726f2376a08bc5f90c9611848788f9f0d6d037e36485ed2c56313ca6985ed0bae401c100846b0c5d025ea4b827b03e2171c2e28d871bfa37ec702820100964c92015ce01000a00ac112957b1d9e380c8108dfb0b8e2e94001841f012e37f40fc948728b24fd47e8409795f20804b11402b9c0200145d28003083e10f46fd85c7012e00ac6fe86c103f2521c99d9458805738040158e0315f208046c38ecf019b09bc6d44097800610f46fd85c7000a2e9420f82511b5218ec04b8dfd0d823a24a2c4097800a09446d48003018a2e940158e03012e03340ec8d5c819b00144b082012335025e0028ba501f62a3c627402b887a37ec2e3841f292e216c72e827b28b2361c6fe85f304022be41288da904e62aba002cba50006107c5968b311aca00ac0f580050886307491887a301fa37ec05c83ab088a10cc2ed87b90fba41c49308dfd0b9a381406680971c0618fc67986c50bda1dcc06f8da904de361c9e781a91a763a8c77482ff07ee4e0a06fcb2d20ea1664a6d409784ea025c6d440cd886611141d584431aca44a41318687012e380c2f6926f0dae3704a4482c11d861ce46ed4097965a2cc413f8095868a37da002cba51aca07ac0158003083e380411f8bbb0fbe1eec002939f18390016001841f1c0235942e4823f174a00ac0f58bbb0fc21e9ca4b8e03000a025462782731d9e36a204ad07522ca466c6d440058006107c7008d650b9208fc01581eb17761f843d394971c061f7c400843d1bf651646fe85ed019a0edc1f183bb0752067c13280c50c9658ac62780fb009e001491f8970800b000c20f87e10f4e03345958b2f0b0a156c71a849b107620f42278ba70c22001404b80950a7218e47f08666800b1f643df87df000a) (ReplayFast.packedGroup 6 0x220e550868f062a37c242dc23307e2181c757839f01ea005418a86e506ca37d406795d3139a431490b4607862a3abc1b38015073e159c25080f50afa0d9406795d301462fdc19e88ef0552181a413c76111311dbe63995311a610fc600a88d310e2216c119835901fe291c50d874d0dd63f8441388830ede19841f848d38466216c1b38a4490b708cc1b3823301fe216c37f8a490dc6233e09793c51989216e11980ff10b61c248b6480b81ea033c05180ad1016122c44cc68f154230a2405c80b141d216e1198367002a287c00a8a1506b257ec50e44df87aa443c80e881d09be223c821483393e627fc4fb8561100e216a407c3b300e203d44e480ad101641bc87b8baa901701c41d98b5720c2308a404c2a913f51f2e96a8eb7076204943e54233853227f414c801506b208cc48f8a0084670a6407a80150afa230445f89f313fe15ac3aa8369062a4bec4e480cf13ee02b45698eaf0a2e03c46498c1303262fac19481631f4e050c1c28d5529ca1174a4f8c03239e08cc8628c288c0f11e452042a58ec20da4152452d956229021f6c31106ea202c7c44015890e00521dacf9f13d502d605a89f7134628d446788d3076902d62b186e307da266c49c89ac80b33dec79790b4805703e462d40158ad202d428f859300560e6c8eb848508fe11b4075801500b215a428f859306ce063c236847f12be25e44b4896d101e25da02cc569016a147c2c9802b0736475c242847f08da03ac00a8367031e01644f483650552271a02cc35900b21c543a386010a5a0d9430387d18552273a303d0b50552265a296ca25216a269a02cca0f140a28444ce8a0b0d32436c22a887d0a56277cad98ed8805715a405a851f0b26064c842802b00b2259c24289fb0ec2537c233c2a901450166015805929be2a3202cc485132225ca015c569016a147c2c9819302c611b4075848508fe15f41ac802b0536280480089ff13e222fc4b380712bf627dc4ee84a1111201640a18e51176100ae242802a816b11b405a414980e242ca05ac149016a1214233449f8c0e2d8a233ca3f16620fc61b289d6829302d41b38485016a119c0a483f11f5225921f8c3f11f32278a1f8d18b100a3ea44cc4149816a121423385150ad211fc5e183f112e625b44c689790c060f5438486990c6a1d3484590bd10722024448852d1ede052441943f1893e1f445128a2b0e120c541f847d18fa2269c402c3151ef51f463018951216a26b224fc18f1ebe164a233c51508fe282c5078969140a127c508918b133a119c07f8eaf07361d6c3cd879d062a1b9438386951d2e1ca224fc709219a422a233c5630dc60fb609d9560816b11b424283ed08fe02d44fa89f112ce27f44fd880512a228047f489dc816b119c0c98eaf090a0fb42b4847f016a25cc4af897512d225b44b7813b0632180c24f8d290e121f444bc40b5816a0ac451f40b58632226415880b51449119e242847f165e25cc4ba896912da0c644b28467151625e2597c3ed1323537c3b082a5854a028a44cc2b1141520164f8896713fa27d44fd8b2f13350fbe1f7880501b61a7496143ed87da3e7c4ee846d07da3e7c4f583ed1f3e12144f693ad12ca3e7c4f689911132269a4c8c3191f3e11fc8fe92472142035434a87070e3658ac8fb899123a230524c8c319132221ac1588817144a1c1450543ed88da0fb4500848507da27f423f89f112ce27d44a889fa90a740044fd43ed88da12141f689790562290a1f6c47f090a2f0c4298c1b1d5e064c28b856908fe145418c8c4f056225a41f6896c989f1c245128a0b13d23ddc4c38fa710d6149c06a952290a711fc2428bc318360d644294c1b853628fa595cb2b1461214e38488531fba0c6460aca2f07e2281a5e1ca41148a2924507897712a228a2438c56310e11db6094876c977715f425095d311de2f9a5acc5150e122d643738c96958b282c2368f7d144901662b3851f1c6612840b1857d111211fc82e87af00b202120b5c99b02d62b125ccc3690145013e524830f009d2e0e78b89ec96630aa44ba476d8aca12bc72d88270a66220c3b64b2b96562912597c60321692caeafd8a469643335c68182e519951a5e250943a842308444f94577a0ea46c224fc577093d08461088696960f555434b4ac593e6280423d8659222e1d344fa90011ffd22669d68898956328fc9d689a6955f28fc50c92fb145d2a5647188df151f0ed44d34a8d854e0ac44b148f38d32278a463c2ad05622582462d38b0d2d225646288990aca0ac444a48998562257a44ac979113222547d748c5943e231c46283b5133d23be19f8da68fe73f844b743b586ea0ed234bc659222d0ed67d7852b2b6d013e1ba813b11e623bc9788edd072e134c385870d0a5614d429b815b02ba1fbc3f887f31f7a2e9c9f8950910223d44a048a290d2e0554027802908e611b441b8a0f076a2872545c7091ed129c652191e1134d247e384891f13e510962b0842494d30dd452bc30f025256dc29b8fbc930f1d3438492f51eed24e67ee89a2923f1b9477e856522d121c62b28a148963158c258485da96a257a3dbc319149226ac09d87b690b727cc8d089f090a725e44bb8fdd12dd210e52386a1144d1fa603a8a0c8fbb024c04c47bf8b3a1efa3ecc2f521851efe2d38690877300b41dc47bd820252423dacfd90dba38da3d9c03d0381)) (q (ReplayFast.packedGroup 6 0x1d341f6848b091a0d6422a896d160e25ca22ac3f10e9a0fb42b2804f08aa12b421183650fa112b62b3848b009e12340bf8015134e289426b8365262605640678bbb13a911561f883ed009e0d9c245848d071e00541b280cf0d1e081c1f943f1809e0d9c245848d148225dc1b382a906ca27621f6c04f0916005450c848d12d60d9c1f6847314250fb600a804f143a05fc4cf835901b2115486b852b10fa0d945489416855b28445158a432c2221e20bfc0b5009e05fc0c784070a863cac4f742a586ca276a0bfc04f031e3abc09782a508f603ac027848d016a063c20385430a823abc28f801506ca469c7988f5906f6041408491a9154e3f7c0bf804d06462a7a152c04f031e02d420385431e5625940278365009e02d40c78eaf0a3e0a94a73801506b203fcafd880a854b013c0c780b5080e150c795801513c102c67d39294809f02d400a80b1009e55fc24682a51402287c4d68a11054e28d4ae289ee854b02c405a804f08f6147cabf856b1f96123400a82a513e6266c4f8885313ea144c8798819103618447a883b7095e3f044fb830d19f10a9605a804f016211ec28f957f0ad63f2c2468359054a0c3c1b98f111332542447989e8854b147c2b58fcb002a1c54ae291a9025e00541ac82a514d228bc510869906050a964d19617042304a465a404f809e0a940b5ca4305362802027c04f016a02c41ac89ff092227ec0b58015042103c65508d2c809f0d6407882a507e2013a152c491016103c60588359092203c4a8589ed118a27a2078c0b1002a542c4f040b181e20a944b382ad01610ede09284c928cd0ab63b083691012028a152c0f101620a944b98369151903c605a80b11dde064c24580f1055a259c4f8801506d2520440789f6855b02d40588eef0326122c07882a512d202d423c896d290225bc094964129f50a9615280b0855702b45ab41618aca0582153c51307d908e6aea8b56840f02b4af940b181e208e44bc8a010562290c1038193016226b2103c239140227bc4bc80b50ac20aac4e240b19d5e28d42458479040e28440588a2a847303c405a851f002a15f41ac82a712ce27fcafd89f71d5e159c0c98163047227eca558659084627d423989f12126466211cc35913fe57ec4fb8eaf0326259c00a848b08f227c4849807113ba159c250851f002a15f438a8143070a1584a2d8e81136608e4aa3830917222e1c39c81df17590a9e05a801506b20a9c0c98eaf076e0ab425643b7876e013e520804f13550ede44a8a94855b1c54757851f0916557404591a909c22de469083b72bf62602153c0b5054e0ab4303c29b13d10ab62b0860712e60ab44b046078556141a2b0c7150a3e0c847f187470e860cec3109141210e159cafb4507856226fa270c9c32bf626ea153c0b50a3e00542be8359054e25dc4b295fb061e1c540a18fa72aba25bc30e8e550916258404584a10ace08e4aa3805f12d201d423c8b872ad62e8c5d68fef03be2e42153c0f1016a00541ac82a709160c3c25690932b5e11e44f689e313be1594209851300e22d5c3e580f90dbe418c3d48ed8895b27b4afd89e4854f0e14aae848b01165544119c06f2c7903c600a89f3053225aa05ac359002a08cc05a8975148e0a9c07843ed8ac204a41d9900d298d0a9e2b5848d054e3abc248847b031a584c4d4830329ea27f2181c30f06ea58b2153ca0d143628c40978129076632d48829397214d03c650d8a450aca291c078848d29ea28345188161876614143758807095903c65228565148e23ac47389fd16563ebc757818d135102d605a8367016a08cc00a835901e253d44b589792a4225dc2b287091db20c0c77e40f182c202d4119801506b203fc37f80f1054e0fb452442a7891a03fc3848507054d05860b080b4854f45b450e4161831e3abca8691a71e6249b40bf40f186b225e4afd8976816b08cc00a835901e2058405a8761091a181c7e4847b09c228041538a4289c33f2400a87090f6e27cc4cd89f113f627d409d84e08f6f1d8453882a786d20a9c05146078c0e287c97d8a348c0f1c2430389f322da27da303c7090622181c3db813b25e11ede4ce8f8d1345181e8f0899e816b0d6400a823301e2058430380b50a2e159c248848d0f6e287c5008a4314220c54ac092ee8f6f00541ac891f07e30a6c54a43ed8dca233a0b0c96b12be25e44b383750e12217418889770ad60fb4789839712de1d5429b85290a661fc49c788110dbe4b549c3878081e308cc00a835901e2542c4f7848d031a3abc0b087b713c20fc4b04883287e3063475783f082c3063477284eb02c215ac75781630eaa4ae49a4917d0c861e023dbc9ff141e292450e8a3306224b92078c01512d625e44b380f112ee159428a898681e3259c4bc8709002a25ac2be856b22da25bc28b81630eaa0da488c8963192603c414d897281e3145c3aa80f1094215ac00a857d091611e4aa388ef0ef62f9a283c38f13ee1b8c28388711db221f44428f23105612b49c096168c0f1edc4ff43f188f612343848fdd140e44cc510423384660fc47578367031e00543038a4513520d9407a80cf13ae574ca928827091611e45069093144e01c485d8f7b05b22d22303c23306ca005407a823307e23abc067885b0c0e0d9c1cf818f0ace145c441848b08f2226433080ad1852443486295469133265c4e788051395) (q (ReplayFast.packedGroup 6 0x14344f689e9216247943729015024a20f44ef88111e12146476984c713122782419d1a507c918c628b88af0ace0d948f1918b0eb62a9c54a879d2136441c358863115623e021c1c83307051e863ad8869115a1e82563ca95124a5294af091110ce6094c56383512912059484e95ab22e247142f88214958f145c2be84a11d5a40240098ecd0be2567c10a4aa786ca478c8d992df154e19ec0db94f5090a5762558c56729ea11b488695d8954f46cc96f83a30cf606dc9678194953f4d341f24a95a39e3a3c8e64a91a7123fd2518c56d1f26472c756821f0016032c47e85d914612a2e73c94cf264a131c0058ead1f250f2654583c9008a28c2545c0cb11fa176c5184a819f0e3772534d1e32989027e287813b013d28c6131826d04421a22515c50f027650842c34a13821637724c8d023247a501a4c6cccb058633324c0c6df07d9254628d95d69273143c1f6491f909a329c16b8cac8f83036c3e048fda20609b2479d20f1a0923be8b7937b0f05234e3899002919f2de407e8bda90e316149a24383870646243ce86ab2b1e4b8c43848c5ab1e1c5c27e84e90ada23148e6909d20ee04ac76191d901da46fc8e1844c918b13a438b8ebc91330b846404895920e15bc71b95c70b71220e8648627267e17840e18b23000e075c9634693843e464a10ec63b0d260872438d1f7225e448a437c4a11f45217628d81bf2a9a53a242dc14306fe160c28d831f0e2a556c155830890670e0ca7c818b235e524c3ad8f7f18f242dc814918921be3d1c195926d0e2e038480f91cd1e364c2c7f68c4490531b7c2b78fd6904f042c78b481b820e06723eac7d516fa08ec2558be4903330946098723185915de4668577299108ce07a823290270c547c24347862a2d620efc1df068d1876277861c8c0f0914303480f802a57d2405c4031cd1116e2a2845a901300541d3415f8e1e057a403c1012c4906fe38781be8fa3005469a4591889216423e6c7512a4d1f2e00a94608ca3169c32847b7a40e45fa3d4c1431cd51b861ae86e08edb192c950475fa982514a3a1c55d2b9d17ae0f385ea869f1d7c1a7461d89c6543a303d24317b915e62ae90e08ac3241c885453181b623f2279c51f22a9118e27984628a5b0d9c5c04503863e31d2270ccfd220d135e857883e88530dd42144447802a279a21ac447086912be6ab95ac895b21f4ab9888488cf005451e44558a863e82214c7ef0f9a2e9c791852b0a524b2a213c1971a3910962818a8087e306b40d591f687db157c78542ab8942146c9eb42a58a361cfa0e2c29912e105fe0b494fc82c3071469640f19d7236da06cc22b1b6d013e60982451be1005602780150eb60364078819129ea05842b5836b003621bc777847b271a1e048be86b10b3a3fe20b0c0d901e253d4027875b02c2147c388849129f243a41cc847b284a3f0c3a387031dda41fa0b0d4f50dfe03fc3ad9029025e49b465289ea81e3013c06c84911f3e181c4ee40d9809e0364078816106ca3bcc4eb4161809e3e7c4b2804f1f3e0a644ee41499f3e42144f540f1809e1d6c078902901b20d944e340f181b2013c7cf814901e225920a4c761173103c60278f9f002a052407889dd0e420ac42964149809e3e7c1ac8479029226644ee831106e240e48468a288293013c00a80f19226163c7e340d9809e3e7c1478964816b34842108d2c80b333ec1378cea809f0364078804f002a287c524856500b23abc07f86eb016a2844b078ac71052204c0a48979092211ec5218ffd1455052602780591d5e03fc06c80f114921bac00a8a1f016a284456388291026583c21382a4816b013c1b280d9091a25e424582aa80b3036405a804f02fe26b428f819112f205845088059145611e40a442ab94860aa44ed405980b21c544f74161809e03640c889790916052652182a9054903c61b3804e81b3005405a804f02fe03c406c82ab07da3abc07f835907e205841f88015016a013c0bf80f101b2052415583ed1d5e03fc7778977148211ec5148699025253ea1f8c0b5009e03c41558eaf01fe3bbc1ac95fb141d0fb67778a03133e28744b5874d08f63f1450942ab82920364078804f002a0d641b3819112ee25a44b589730cb21db407f95af06ca4c4c4b195d3242d052605a804f01b205fc248895f0a3e04ec1558eaf1dde03fc0a48976855702d402780d902fe12444af813b01e225a428f801506ce0e7c4bb814901fe424c1b2849112ee25ac28f89630cc2259438a955b0e8e2584365807506262e820a4d17b06262594aad896081b30a7406c83ed009e0d9c07a80f102fe00544d39633027642cc07f90932b5e0d9434789d52ba62d4a06cc3ed009e03d407880b50a3e00541f88425027603640a490932b5e11e4502807105560d944e7414981fe052423c8a0481b304ec2b2874d0af20d6406c84d7085214c422a851300b20f54383907288ab0d944e54429815a19842b2874d0852135a212c17f084a11e44d04425809e05fc07883f1133a01c407a8015084a424cad783650556265a212c99d0a2601c407f8ed501f210921f8c0f102fe02d428f80151406267c23c8a1300b21c544f043ed809e0d9c07883f107da29021f8c04f06ce02d4507817f1356147c1f8847914510fc602c871513d90fb61b2846681e3013c05a848b07da3bbc00a8365262603c21f6c47307e2) (ReplayFast.packedGroup 6 0xab46a587390e761ccc0a388d30d9a13fc22f8494855b0d940b6802900be47a433f918307764bdc15643bba64a23f2156c0290eaa017ca81836523d219fc8c1856f055a3e4c1ce816d2392087c1dd83c9168e25921e4c8ef1c4a33fa1ddd197087a45da156cead1326002c47e405f80be05b44d840e987b20f7424b405f80521d540b68365055a07ec074858302c60dec195835306a25144a0a83a3025e05dc1e4805f00160af475685a10b521b643c1825304b2211474d804c80bf05b415680e906f60cac014875506ca058c1a883a302ee0f24a0a8f0f25460d4c89f81fb0196017c1dd868304a6211439c873d0e6a3d8cab1953687771e0c992826c80bf50542c181fb01d6563ca9a82bd00be168436c81c12a820eea1e4d41501164cdc11b85211fca002ca9640e986ca05b4156913f03f600a448892f701d22a04a22936f00be016ca6f80cb285608841959451025e1a4c0ca83a307920d043e6866529be244454083651ec61e0c1298e372906558c4224693a88a15ac7b18f8f0ccb1ce43998664855b00a43aa816d06ca0c34156816306f6469c8298e3b06560d4c1a8813728a23ab407f878304b22594349806f04711a4e0338ff713cd0ab60b682ad073a1a4c0e89289039e167400381c127491a4e3188029055a0e747779451025e537c4888ddd02da0d9461a86af07921a4c73c88ef038209a401e8d3b29151a4e13182651f9a34ec7f8884487931abc93b8755035608841a08ecb1e9a17dc67f825303821e0c3c3800700161cec29e92b2855b00a44888ddd0eaa05b41b291e30c620e8c0ca857d0ad6147c7b194a50de61ce437687330ce62034888825307922114156959101150f264198a6926b90ab64228fdb0bfd054e34d8a368053054c014818f0791054e014816d06ca1a4c0c8959d02a60ab418f89b0855b53d407f8191061a532c54f415386ca00a434981912b3a53d407f830d11120c7c248847b091a27b48c790cf0a120ab40948fe1104620b43c5815300ea26747918f4913d10ab61568a1e91130d940148693032236f4014869306ca0644ace830d13da27bc4cc94f501fe27ac1bb8ff28d2700a40b686931f320c7c44489c512c226544e1914313812226349831f00523e64186829512ea25e44af8a3112ed1a4e0b689b102da00a42be86310a3e2c141868693090a122c045898301fe463c444498382da0d945974889a2f627b2349c16d00522a9c318851f06ca0e74186888913061a4c2b38a911cf22a2c79c488982da00a42be86310a3e2c141b2830d08fe15a4045888913072ac407f4127824e260a558cab112c9222644493f3108a2b1c39c8f38965f159c6d28b2f2bb12c160e88b0526ba1674389950e965f1b2c4224b2b97662eac2558b66960f2e1c0ed8b90958f10ec8a64aa7805205b41868631154e3c5407f89b1156327b40378ef6954f3c5407f895f25fe25da54fd61913892a567c0909a8d27059c34940e9a27e03a2534c54f06a125ee50f8a430cb22922349c0190d2520de2d082bc906707440e785a90f43004c15e412786ee25ea014c029024e05b44de89e72bda0a544b84127824e00a418f816d13620c7c14a8ef512c91e7618f89ee824f00a40b68127065657b43ce89c3052a25da3cec50f23ca20fc41c921b13820a544ba412780521e740b689c5065657b414a8978805300a43ce8127063e279a014c79d02da0c34014831f0cbf26c44cc89ed13de157c1bb940d013e2244a0980751e92278c4ef847513d100a63ce816d005227144e094bd132900a63ce8069061a1e840148655935211944d640298abe19540149401091228fca1485868cab157c52385870dca1f1c41f8a11107244742478a42824f0c345348a3880d3291452494bd135500a62af874d280223ac4738a1b0a1e42c42c3809f275e0ddc7b98029024e01a432a865f1eae1c34385815d106d1e863d08a39061a29144ba883313511e8618687a114d3269451d8a3d146314548b347a1861a1e844d689ab08cb1c2423247a18f4252f452447a18abe4ed441d8f2327021e844bc407fa5124a9a03dc07f00f6051401182b70615231600e80110012006453448ad83da07ac5ba479d9f3e1e72419c55f0f4301bc04f479d9de618c60b6832a87070d941d1416d86ca0f9418e84a102da15f428b856729ea33d41c187552ad24164563438382da33d41f2831d06460d948e8834d044218c4aac89eb29ea46344f789ed133253b44b2416d87ca0c74191830d02da15bc48887552a062a7ca6f86df13ce27ac8c680f78a1a1ca443a8f370b16157407b8d8082db0c7419189eb063a279c0b6831d070646344f68465a78e3bf21e4c3651e0d0e0e1bd831d07ca0d943ad91232992087c11084650ada0e0c3ce818b231213a438b92e3242a38a40db83c91462132a1c1c75b07051e761f2836522461d6c232856d2992087c1bd91e30b0612847b88f59236221a43d084eb09f640242da9331077606d41e494d904d911963ad837b02c6160c1f284a10646155c419818b23121e747e391fd08ca23120b6c31d064627ac0b6831d13ce22b4488831d297a27ba0b6c31d064605b44f589991313279c09d89ed10fe27ba0b6c3e506fa2a9c0b688ad863a26620b6d1ad063a0f9418689e7027622b42ac856d0b0e278441d89ed13d219645d393af0a6e4aac13e816c915b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c4284846f00d61a7c036940314351426287855f1456027c16a82dd07d912de03d848f04b10aee1b2802904b201ec987801b06d6157c1ce8a47062a23dc47c89890dca161c04f8379107e019c41c8efd0e4e1c1c3008e710432085c0da81b703920aec00c852c873b125c1ce836b13cd0e76284849713620c4c12c807b003612dc32f436b84b200a407bc191101101ee1ce8029227a01ec1ce89e704b200a48c8407b873a0dac39e80f700f604bc014836b0252247a39ec39d0e7a27ac4f488070e1220c418a8f6d13bd20c64038709073a0dac12c909101fe120c18a88310dbe2dec4f048318ade3d2a403c39d0e7a201a411d1cd239e04fc1824807873a24444f7439d86ca096401494f3073919963778c3e873b208c12c839d0322201c4448ef3147628f43a68a170aca269451b93a10052199407f89e70a361c541bc815306ee413443e876728321b7c6ef8de129c61d1211cc50f23ca20ec5d3897b135a08e409d93af04fa20c2444c88904b20e740c88823147a28ec4d2874d027605c42388a2290472224411889593562924a078a409047125c4cc855f104627ba444cef3100d01fe03f8954901b157c406874d105b19c43b340b78016008408e80b68473157c4d6897b0472161a411c587285227a2406ca43052e2712403c807092e27aa403c4b704b200a41d0836f074e06444038a4913564eec51d480784b200a41d0836f074e064440384971311201e4d6906513491f26389919e8f87035c06d89a08be33f346af81468ab315bc86843d98a9a151c2f88fd884b309641ec90a307b21f0c2ac94a9053a27a23e1c3d904b2428c4b2425987b200a489e82588f173f648ea476fa3da46fc136473d805244f212cc2590ab21cf40c7899884b327ac1ec891104b252a44f4896513de1c2439a425982d2096239ec029258a0f6239ad0790a6e29fa349c51b2ab519963758129217d08e695593ae81f708e407d80fd176d18c654d8aa51531156601483650ab1188e30c94268aeb15d43a345fd85aa331215dce4d1d2a008c1a882bb2bb915661d38509032914b68f181b7036a4ca2284c02906f6447a25bc37d0052447a24bc0292bd50f661b283d888bf25dc22f897884b3065412c43d9805244ec1ec445f92e211944ba43d988be125c12c818f13de27b44cc874d027605c41ec847913c5125e12c819508c700a48a7445f80524c3a1ecc9ef13d21d344b2918f13323dac781439d80520e9a156cceb25fa310212cc02928c907360948caa82db19cc71b8f4d28850546a2789b88243143c28a8a3880f7128428d856f0dea493c26489252b0601ea07bc36b0ec203fcab884a10a3615bc37a924f0992249403dc7850f0647342bd80491c6e151c34391130232234a02fc1d919d63eac0f1843d16f100a6186816d02a20c7c02f836500520de40aa807b003624444e081210dbe0e744de89c50e1203da0aac191074501ee1b2816d0052244402f801b02420544af68379063e0e7436f82ad07461b7c03d8a39134a28f451b911d209a21aa03dc56f061a01ec99294cf27860f640aa8075052e282a03dd1e3142615bca52935f0de238dc2508755118a0c3403d825907b205540338aab108a0ba42fe81cd0fb20d4425d84b7009a3a521ecc297134d0556287813b013e05542ae87c31432413450f4259821a0964acd884480f7478c311807b0c650ab607f8f1d05590e76a6f802882a3017c014830d0c6205440c88eee82a3514407f91df13ce463c0a88e34870722b45b481f919a50486014805f02da0e0c1bc839d1ec615bc07f812113623eac73c83bb825e1dba090c3650f06048441982590a590e0e1b280290eaa23148f1805f003624440b683830322284c7b187830ade3e4c8e5825307760c7c9af82e907b20f261e489c087b30c7c03d86330226211203dc07b0c590546284883f1ea204a40a843bb86ca00a41c18f6300be15bc09787832396094c07f855903160c348c78129212a22646564347935228fc8268a46855b28f451c8153068d03a662f81e518d9017e1b280290eaa017c1bc91e3063e24440b682ad29be0f641dd857d0ad64164a5494a515021a0c9af845f0942145c49295e101d213fc175835102b226544e089c5205a26fa22fc37906ca118a1ddc3d900be0de41b283a30052537c1568755118a0c7c0b6819523a63e9c1a886d708be19fca8183bb0ade001c38080ed204a47ca22fc05f00521d541b2837906a20ba417686d706a608840b6831f1382050c7d3858323c624441e484a10ade117c44a43c9879203fa1ecc05f06f20d9401494df0eaa23148f1891102da0f642be856b20b252a4a528a8126be125c2508517124a1f24af080e909fe1f640a291ed0c5b2c1c0f595f8892f00a41b2805f06f20f642b594a50d060ab418f8463825e1c0415c834d04a652221ecc05f06f20d941d1802929be0ab48f1831f0eaa05b40ca91d30b063e9c0a1835306a2088436b82ed05d20f64250856f112a540c22fd06908c618b42ff43d98dae264c38090250d062114403826c855b017c18f80290eaa24440b6836514d6460c7b1856b0ade03fc15689c1079327148a289bc855b0a5c557405f80521d540b6836500be47a433f950323060eec0058ead1f260dec1b2816d0052017c8f4867f23060eec007800b000e472411087552a0614f48f58a652952) (ReplayFast.packedGroup 6 0xaec5fc86cd0006173c1208b4a870301ac1bf838113850dfe1a3806b005227641bc83a107e6484c7ad8e7d0d9a118c1bf89c287e701ac12c89c306f20e940898dd685770e7c15d438184b200a44ec9305073e0444918437f862648621a3c06b005227644e182a3148109661bc834706ce09648f48f3306ce00a4a8880cf0eaa0de41c78585074648c48e9819507e60d4c2c18fa708ba539212cc259063a0dfa12cc02904b2258c4ea82af135d09661a3802906ce544401483470eaa0d9c1bc85850702474c1a981951f4e39cc91885c71fe218b412c43819eea0d1a1bfd13d068f01ac4bb806b00520a3c4ec41b9a236283a09acbd504762f3a035c06b28da03fa035c1351f5201ac0dc42bb96f207e469442a983f22dc20dcc02913ae11944ed41658b2a033a035c06b1f5204d42af8761005216141bc82bb2bda3e9c22f816520420aa418e871926160d1c2a081b90a02398c29c89850a5a47942378c0d107a2044784837f0cc202b487d941886ff0e0450f434780d60c74014902106f23ea409a855f0ec216141ac869b0a0214649a58e6323ca0adc100883d0e0e3c242b686550ca647d2154c02920423e9c78b8379178206ec0de92131eb6001c2ce81d31cc60e7c36690750371059615482bb1e2e3e9c0b195ed06f23ea409a8029073e0dfc1a3921726960cec0b2437f86b2157c32986710ca90aee1bc806b1f5204d42af87610052161415d831d06fe408424b81950a1e479441d883d1e463c2432f852d037212249118c0d07020c5452343818e9a157c1b0941927fa19841c0465fa0421d841ac869b26960adc99a87070ada1954330899f143e4e0450d4655a82e1da43728a4686ff0de415d831d00d604d40148585092e0654799865f0ec21224862837f066e19140ab934b0d2241dc8364541a04212dc2a0869e83730d348e582b7037114b6014902106f24cb4004800b02ae0d348e581b8898b12842b680c3276d12761b284ae892f0de429682bb9f5204d415d8497073e0aa224bc70b0a1e479441f88390052125c5e0953d0a322de403a87e92436284224bd3050e150fb61228bda85770de47d4813500520aec1d083a50e160c4c1f68bc1242639f49a5833724310fb66eb8d5b021a08f4609437f895e3d04a2e42bb9f5204d415d4365866e0d8a15dc585032a1c2c11cc3131a1d027e28686e506c901ee5f18ec51a8501ae04f802900d62754af6829d12c501ae7d482a90ec2027c2c295ed026a050c03d831d06fe555c7d38163005201ac27485192696501415b833b02ca12bc0ad90210e0e15b424e4165819e21bc8db406b8ec2027c2c295ed026a501c41e8f0906fe01ec18e94cd005205941a384b70ada01ac15d849c80f7027c759813500f61b9411c43479e2e3e9caf68029242e033caff90fc847327041518a3e813f0fb409a8029013e27544eb8997276a1b9418a90b1027620ec41f812510fe205c41c89db20364e644e5869508ee3b4c4e793d51399027e09a809f063a3ea43b0855f0e160d840d882390546146451f87c7141508e60148bc11aca0e7c24b409f9f52027a0dcd3350e0d027e3b0813507da027c32a850123ca20ec1bc934b056e13acaab94a309d239c427294cd00520d1c1d283a11426501486e81b908ca08e20dcc4a10ada1314a5984af0372579a32ac6970ca9027e09a870d0a323ea4319855f0e160c4c6f586092c2a1fa404f470d86f253341f681350ec200a45e081651f521c2c1d29217021a375a385c9c5132a50044e04707a3de245234fcf93266a132c44093568d2f0de401486970d37408425b85410a861a6c26590771a5638b408e93be8d374d1c99a882f22c20d5a34bc02906f20c74a6681650cbf044490b465586f214b618e83a4896f408495f41658d1e15b44578b85150e476488691cf239a16e472681650c8a0d5a24bcafd00522f0466c823d047e089c5ed8d2d19f64c4c225833d0d2d118e19b85cf06010fb67d4813500520fb44eb89972802276a1f6c1350ec216140ca940708be20ec1f6831d1a1e0c541a343ed854209621cec11d1a550aee3b086df05760ef434780cf040e0e063728a1a86d70b6c69842bbaa4225d2154c361000509664df82a912c1056e99a91d917cd04d60ad885b0e2a0c7c0ad8ed70dbe146caad8fa9026a0de4287855f07420d641f6874d135a2714508831300ea027a0adc0290702056c4ea8a430a1e0d843a6898104b1056e0ad837f0702146c38a831f00520aec4ed869b06d61d144a886010ada26444e6436b8052056c1c082bb13b61d340a1851b06fe0c7c38a8309299a559c377836b0cb227342c1851b02c653c215dc2590dbe0aea1b5c55f0dbe20b20adc3810052096436f815b02ba01ee15d807b14850d963a683ec8577157c8a494bf1109096628d8ee684731d8411c415d93aa503c4ed415b932e26b403dc36100db1d3449c406b8abe01ac1b0932727fa287a035c9d513b627343a687ce805300a41b5849713cd00a6014849700f6096400d89ec805300a403d839d00d6432488f86df06de056c329806d0abe1d34256876682b700a403d836504b20e9c313930f02221b34089847d04d249ac963406d892e00a41b2930f13dd01ae1b2846300524c3c32a807b0abe0aec3a684b728260ddc832888711ce23ac5068a2702ba056c28785871ee620ec9d7870d0e16)) (q (ReplayFast.packedGroup 6 0x5c27388dd0cbe391c9cc891c8cbf4e6448c401791ba05340078021003a005c4a792811c8e250232ac373208910360a780eb0d561a5431788dd081a23e2317c0850c5e0a6c4ab462f91ba02144a5849f128a05340758475127a256c723449f81d611bc24f462d810a23b22e3c14d0ab6157c4a644e7829a02144ad449f88ca127c45544658c5a23720a6c4e7029a11940078021003a005c47c88d1116623742e3862d80d622f22e3cc7b1136021447688c107d23c6434a810b0cf9139e23280c91faa0534540402b805630b20a6c4e7005200742d883670eaa0532273c4e72ada2372273c465001e008400e801711f2234404288ed0a1a230471a883f1072139a232c46501d622f485c84611f4d119648888c12366053a0a6c22306f6565a042c465005200740a685b10b46021434692250c59161e014921701450216042849f88e203aa232c14d04d723040a7c29b11c905367bf8085810a23740a680c988f203aa042c0c90a1e021413584651146053c8f2889d107a184445095670a361fca232c0c905322302135c8f9029a46540754085829a03ac2378085095255c2042c585029a1194042896f025209aa042c8c9001e005c010801d11a2003c00b814d08ca02141d5849f00e20ecc5d5449f829a230c232c47501d5053e2878375281a4aac44887930d2a19f406a8c7f0b19053644d814d024a239495a80c911820eac254851b2ad25654265957108ca232436f883d0cb23c249ff414d819203ac00780210b56168c00b814f0106230447288b7062e01bc0a68f51107e1194ab48473025a230c317849e88cb2374aba8586829f03ac2bf800f09460eb400b846500ce0214290847311ba55d4287858b107e3d440a7813709fe1c5445e4465819211940ce88b90325119607583ab001e008400e801708ca55a42368473025a2344464903f1185119607583ab11ba55d42c3883f1ea222f42e388c30a4211922e3c00f004201c47b08b5f026e48b4096446588d61192064c6550b6200a400e82230b46171c34580c88b8f3bcc32a8a810b6200a400e8223075e128c2d180c925b61a32064c029001e007406485c68cab00a4007801d019203ac1d785b1075a088c32f8f870caa11a232fc5b100520074111800f01920dec2e385b100520074111800f0b56168c0e1865f0646189c441911b21a5197e075800f0b56005c04181d3171211d43658845113d195636385c68c5b088c2e3c0290146003c2d181c317cd1656a0d846f0d1509a65fc8269014509ae453896f1152412c452422f84d608bc051451da91a3362273c7091f15125e1ae8dda88cb18a486c442383220f5e00a959c8147139c33880a30b8e16544ea84e707ae53d428e8eef219e274424689cd0d1e2a8423d83b31c26273c8829395084641444ed40a38b8e16544ea83d713ae125c4e980a30a3a119443684871399125e24b84e68b8f139c1eb81910ce11656273867109220f5a273c4e713a6028c3b0801513920f5c24884870d1e2a841ae8e008847028c211869910f22742296c1971a1d139e2ca89c9138e139c4cb850f0b1a136626c883a89cf0f5c27384d30b1a20ec40b8f231f4e035407293e5139d139e1eb850f0b1a20ec7918fa7120a46721ebc9c70caa274c03583d7268a265a1ebc3d71396258c32a89d300d62724924883b0a5a4c0427389da87af14b44b186971392171c41d83d7132e4c044ed89c709cf4e7431643d789ce275c29086550d2e14b41eb865f0afe06744e3814315f613fa34bc6550ce3125c4e9465f89ce275c38a89c68b8f19542e389d289cf195427389c710e619544e99187132e271c03593bd13911956296896308f20a744ea462d951a27522e7c74d10c9171e71a9407249251cc71789d113b2272c4eb943f139914b6296859593b63e7c4e3452d939e14b44b14541a81614c671e87968a5b036c350854113a614c4296878f2102272c209847f139914b606d86a10a82274c29689970a62136cac289c706e62cd22a0c50f28e2405a298c5290e9a028c3e089d28a5b1a84a1b813b13a605c43a680a289af01c426b924889cf274c0ce849780d6271a232c9d1092e1194757818d12c511964cb89d108ca272424b94f512c5125e24b84e70a5a462c7cc8a4e8a5b272415884e7092e3e444ea85672ba1139e4ed8497053a139c52a84970146121452884790a62294a273d5590532272224bc4651392271c7cc80a32286276a232d3ad01451026abd8229048636da1fcc3f9081213fa231c35d1481117e47888e9211a22c2176c2f305da0d3220ec0630fb10fce0d5915687930d4c17393848703095484143478e3e0c26184832f060d09662d3932f083909365618afe849328041bb899a848f0934124824717b109365e7824d19a905761148bbd09562fea035cfa900d20c740ae406980d60de403483670052487c90986b50816472a035c029068e0964af68069003601aa1a3c15d063e0964034836706f216141a39231167204341c0812f07925224174862c870315bc8af8c00868f347466c81b129950aee11d824319a9057689e806880d705744cb406984b20aec03595ed06f20e041a38069063a556c864851b29fe4d2a1c0c259057601acaf6834700d20dfe1bc831d074a189c273434784b201acaf68894857701ac01489d9068e0dfc4e183812a7a06ec9098f5b0086) (ReplayFast.packedGroup 6 0x4764a0f8737098213da1a3c04106da09741b5833506660cbc1b191d9283e1cdc260834709ef52ac235cb27161e0b0458f4347801e0db412e8363283e13048de800d24de17cc1a384f720150dae1b58041002a065c7d3810b03d10dae020836d04ba16d41b5846b283d0dae687836b19b111ae00a93430e6e11ac32ec04106da097457e8d0f19b252ac16083391a0916d6007825d044a003420f926f0be60d1c1808e6309e213dc19c833b1d0a04bc254856d239e348466c805f100516ce64385b50b6518c600a86308cb746bc78b82bd23ed194651e8377134912760ec81d112a9086e10d8c11059e301210dc2c105b63022020c00f00522e141f880a3001a01048ec905f283e146c31f86410c8a194422184ae80830fc432d804104360d8ca2e833906760cdc56d8b171d55086e32d8029093a028a034cb0f047a2b52020c3f10cb600a4051821b095e11242258a87002a19740208adb025e0ef479c95890256139427493832b62336c77883a52416062c08682191bae01a232ec0290146086c2578f3b01fe089c6ba8d6b0956320232dc029170a0fc4051902114de45bc40a860701fe18bc1158655985a2434611462f9b7232542558dae8c5b2c541158ad28c5704bca2e46078ada564c8ec84cc8b8f0104095811d06c516de5e980a28b6b0b741688d6e8b6708ac49d45b19dae04ba2d2d1af065e40d22bdc00f2a9a16fa125c0290146091e123824a895b08b425682c30c0d12b61228bf487e300a41f8801501460d9c25643ed80520fb405144a3a432128c161857a89cf139c2d28dbb05a237ba2d2c4e705ba0b0c6e744a3980e08ac6c943f187e24c4c69643f187e24c4c00a8029073e128c6f885a51982390471594231c42168470c8741058a1c8c6e88e290b5701ac51c45a58052028c16e82c31c423744ad1833701b230a2251c3670052005453684a30145168e0148245014516561618c068af7523c64844e7997e32641628ca289a72c4c11e8c0687e34c4c00a802901460d9c1f884ad94da128e03584a287e300a40518d71242e089c6db83372a860fc46a644a393d2197432d8a7a893f00a405192171e824a6419b84739b220b645854069949601a4526446b898215ca232c02917ce028a22fcc9b25823642206c39f19ed0fc616695b4875b2c4c64082c312b90eae1cf8b8e84cb2d446a495a718220b3c5f04231802a3cd2111c2311ab506b6007800d29dd03c607888be819319fc051400d81e222fc2bd800d01920dcc47b40c9844609941d68359034e06b41d584d307e21d3477d80c91e250fc600688f68757157c1ac81a7035a162c42387f72b7e0e5a006c00d07e222c2006c371035a069c1118265075a0d641d5800d11ed0eae2148f0d072e032636f830d18ed00360b48265075a0d6400683ab0446069c0d6845f232a232c94c80dd061a03241cb43ad801a088c8f188f1075a23dc1c388ba875b0d748f1836f0356069c1d643af9c6a3d4cb1743ad895a157ca0b865302990eae14d88e084cb0034478401f99b234141678d30801b0994111858501e2069c00f800d035a04ac135c1970a3909960d581ad02c61d541ab83851175088e46c81a7035a003400f812b002a52220d4cb8b1285053e0d581a7225245cc051414d84ca350c05140f1829a0d9c078814d029e0e640d381a9044633c4487422386f2053a078c14f06f2069c0a6814f073206a41098029014616cc2d2826b0c4e1a2c078414f8052028c0d381a9029e088c1d5866704d7249c2db85a50dfa09ac49143ab8052028c145890e8447088c0a6426b8356069c3728db9044e35d2111c01500d623620a7c029014616dc2d981ab034e007c00685a5035a1a2c64d80f1299a0c7c37e8d4505a204ac58540f18356069c49389e90cb603c20a6c029014606ac0d38b3881d716748f340c98fde1fd45d38f3729ae05ca05acd9d045a37c2042d2130376010c134402180d627a200ec00f0f06191c2b5851f2959005e20f80ad0cc21a3c0678c18801f003c0a78464801f09ac075847d016a0214010814d001e007479280cb01d6005c23c85a30192028c0e1890706ce0664a8340c9810a0da401040b5810a008400b80eb0afe0ebc19e872e810b00742d880850446005c010856f294d0216007801d00423c9406580850cfe09a2042c00f003a3c940658bff0145008601080c90756021407583af075a3e1c23486c7016900861d580c90042242a064c0c901090eae7bf80858b4610342d886890c5a02142da88e511ea232437286590dfa388205ac40d00420eac007801d0196067446480b517b51036075846d0042021431680eb0b56168c237846b08e218ac0ce91271a5100860148017010a0eac0078021081a48942b68916881b00a400b80eb0b62168c206856d0b291036014800f0b62168c34881c30b0d053eab48016829b005c2b780eb0afe0eac00783af09461dec3bb94390999005e0a785b5010a168c0a686fb0b56139c47680170c56449c70e4017802e11cc075414f81d611e400bc14d010a03ac23288dd093e005c49b8935126224bc3718e47125a11d40a68465002e24dc042893512621b8c24f892f0b6a168c37d85b10d123d3c4994017829a23d40a7862f093e237400b850d01d6479441d891b1e4619549ce8948802f053c46e862f0a1a171c075840d08ea162c41d8f230caa))) (q (q (ReplayFast.packedGroup 6 0x28fc53889fa819f28dc00b8a3f07d2033a062c0c50145033eaed89a6802f28dc07b8a430fd2081c0c78017148225cc01480cf0145005e52089730052028c00a8a3f06c2486c00b886b1432205c23f8ac4819f433c067420781ee290c3f48514819f286434780cf040d14564d38a410e9a25cc01480a3002a0d8400b8a1913d204ec7828a2f0a2e145451f831f0e2a1d1c236847f0c02289485a8a0a8a2b145490d8709062a3b1c43a963322411fa607b89730fd2368c4f447e98052028c15089be8f9f19f438f87448d1b122c34647c78052028c1b380ab0f831e74918479f848208a45a6440d881a09041218c21184e12ac5e4479d80520d9ca88415d97e20574334822b191612ac6cf468d88fe1a320aec24102b9127e01483f10036033a206c669048a32a46fc84ab1bfd0aee15d8d17047e333a1ecc3d90052028c3ce840c87b300a4051879d07b22c9416c849e8f3b1e743cf839f0052028c11f8d2c8f3f0e7c66c43d98052028c1ec839f0f3d1ed684e92268f3f1e7c5c743d98052028c3ce83d8893f127c6ad479f9e8258123cec331074a04442c343d997ce3d04585400f801e0f62262c00f0989156600785588f17003c3c543f3801e0fca0b6c00f02d902fe00780be8f1f003c54a476d801e21723b4c00f0f690a2600782888cc7003c3314117801e045a06fc00f01bd1d9e0078f428ebb003caee4759801e52ca3abc00f1eb91cf60078f2c8e5f003c9fd4639801e18e2393c00f1a951c8e00795a88e3f003c7a64719801e552a386c00f0ed91c2e00792de8b7f003c2df4707801e1fe237dc00f22711b8e0078fea8db7003c82346d9801e3efa35ac00f0ead1abe00793328d3f003c7ce469b801e511a34bc00f1ecd10ae007842a8d13003c9af467f801e4baa0a2c00f028919f600790e48ccf003c88a465f801e3a5232ec00f1c95191e0078fd88c87003c7744635801e3e022e8c00f1c9916e60078e4e8b6f003c71b4155801e16e2011c00f004503de07b94f50b6e49b400a837902a916de07b879d29ea03dc1f280ff032200a405185b71dde0a2c4e183612bf516dea7a80f707ca0c3407f8191002a16dc2e8801b262e2a7a2e8d4f501ee0f942db830d138212344da8709137e3dbc41c863508f626e2195c3e506f20caa2dbc0290516028a2b1c563111514ee0f98ccc89ef00a484144bd805216da208c0292462028a199c36106b627fa046c31314c10136199808d0a360132046c411011a01041b6825d2bc5013600784110bb20ccc00686ef009a18fc3e485b8809b0234020836d04ba34fc026449d89423a1425e9354809b1e7c19984a1011a01041b6825d25320ce419d804d2b263a145938b0f05b22b9a026c0410666104437785d9094202341b6825d04ae0984329934f0d12190c27b94690a76013494c80150a0a06742e8404d802a4a6419c86df0a0a12747f684fb009a17462d28f171d590136083804c89f738ec7d38eac809b003402685d109f617be08581888ba3003c27f811702ee391224ec74709fa1c542928189093a041c74989e7101a270a282c19724a113de020808d06da097494c833908220ccc25084bd26aa160c32e44f589ea240c4c644f598c631941608c5c88230234020836d04ba5172199c08d00820db412e945d25320ade2ec943c811b0234097415f8b021d6419994aa80ff076403f408d801e0adc28d808d00820db412e8257001a1d040af86470e8e13d438a8f4d1c5218fc28284f6856f0234020836d04ba1044998934306c638a47cf82b70d5e495215bc2b7267237d452086e5147d0ade1b182b70b6b04ac189803b043216c618a830f14cd12c610c81d28823003c020836d04ba0034208926f23b20d8c1978339067638a438f856d104610bc95c441180820db433a825d0b521d7425884110b5201041b6867504ba00543ae84b10d5a15b412b842f087616c461f83630b6a047436d852c8b631d7425086d708d6155c282c3330cf912c600a886f0672058c2388425833219c4687408d801e02342f6863f084a00342e88e910b711096007808d0bda00342e8863f0b72393492a8717084a1e6c8a88333065e21bc37f8f3e884b003c04685ed001a174431f85b90e2e16c4007808d0bda00342e8863f0b720d1e377812e811b197c7f68799068e197c36b804106da097412b867d084a0e140f4867f1fda12942d488d51c721bfc0408519011a451a212c04106da09741a393310cbe005434b86d70dbe107c2d48125044a194c33384251c723b0c1f185ef090619c2212c01506b206fc3148425147628f45168a090a0a12c2212c4250d362134519469b8ed222144159159146a3c344d1442593ee109450084b113fd199e02086668d2f16a40ec8ec10cff06fc097467d8cfa378c1388d9c8cfb0dac1608dd304ea365a338c19911e5197e1a393310b5201041b6825d06c61b642d88ea1270517be6ad8bbf1bc90dae6a382751ae50d1e020836d04ba0d1c714836b06c6003c020836d001a49bc2f78257237a507c26084e10f3236ac19a83330cbd199e00a8359132a26cc4e289c31e1a26f232fc38d0b06402a1b5c00f068e38a42e8804106da097412b800d269e39341b583570a86058c1b191d9283e1cdc32ec041002a065c32e45b59e72146c53a436b868e38a4020836d04ba0ccc1b544f7a37a57f4a0f436b86c6) (ReplayFast.packedGroup 6 0x2a7414d8a8483b70efc21f843b083e0974254830b09ca2c3c46c8f3903d6076c0ec9107156a4a2c588430b80520c2c342c1d906590c2e014832d094212a4217843f087619d434283bf001a00a446f85570d2e0cd419d91011e720ca427484eb03920c2a46fc0290876107c12e816310de33644018d2091bb351c6b982871a6d236e6d782751c2923665878803166d235e2bf93aa91ab2c7c58782cf1685234e21f900a91231b5ca34486f802a065a42dc2ef06491fc638e830a835306a46a787f11ba920a67088d6905ca32c2395c72b19b1207e19785d924aa390c99e800e8fe30b9464e47cf82a627e23b5cae915ae0b3457646e195d62b641668aee88cf365c1678db886072bac11e8ab882a7054c3e7801513ce05a400a83591f3e297c2338a571459054e1b8830302a61f3c370801514723e7c9fb46e1801a00540be8f9f14760d6418783970fe23c24adb85370a5600543b588d711b61b8451e43038f9e111a0a9c7cf002a279c3e78f9f002a0d6451e815306051f3e1b883590a1e04ec18791528f27363c69b82cf1af91ca61b48a3a8e4b33b422647138bae2194134470f90b6532232dc9f50536289232bc30f13b9162e05e848908e24abc0b183892afa162c07291510216196a2c5cfa71c760af42389150869f47f4085891282d70d3c44d40bd8912003c05e8471152d02f6244871302d602f4244800f090e1c4c32b89f90e1e11c44fa858b0a16120c4f8458b8abe1d342c5883b1e46435c3c980d520a91c3e0a189dc8caf02f424487130e1e003c32b883b280d1c3e243800f053627e205ec0bd09121c4c007829b13fd17d623886b2817b121c05e84890536003a05ec71313f212243948713034e02f429485330e960a9c2388ced0bea20c441f800b0e4a3224241870e8e4b058c3bd938506a60e1475645f5801e11c450085710f02120c36f89f10e1e1c942b089fc817b1ca43898489034e0a9c67687cf017a030c36d85f48f9f11c43e789fd249e0edc0978bcd045632523e7c50d1402214c4fa907d111e224440e8f370b16149c24192dd13e11e261208ad28e530a9c244885925b611c4359800f152e2cf2389c47109121acc0c5800f152e34ba387c9f713f227d44f88853248a38d22fac163020a17d2252c4e3094a1f3a159c71f05651a364f385eb8a1e27b48f2855f107a3c24a0b89ee8b8327e450089ff0a1e1d3440f45b7a622346a267c5c107d617aa092cc0b179a0b4461640b78a3652aa010c70f0e26191c2db8788801f003c0108016801f27ec52183730532033c521800f147e23ec52083110a1a1c2482492011dc21ca41cb8a2f0eaa20a2007c1f113d20a640678a4311c21c54190800f14823bec2e786df1dae28ba007c3210e2a0c3c34684a10ade146c264924f0dea473409290771d6a1d1492080b7027e046c267900f001e269c43785831d011a36517812f075e04a44d3838519410896112868c8af70894a8c40a38af6028a042c22501091dbe3b780a28ab3156405143f387e6028a25bc225096d01ee112807a817f02fc05148d1958e028a014c02901451efe11287be886b089421a4577844a15da465c2252a75102e112840a8ed31da40514165844a05923d1c2250f4523261128b008863089421848c5844a29b2461c225170923061128e2a917f08947e948bd844a422245dc2252ba51d763ae80a291735734051472f8e5e028a45bd183014518e631c80a282af08940ab48b3844a4bca458d1dd014522be8e480a2915b468c051487b844a21ea053c225014d04ce112813291570894add47e7844a1f9a454c225296d229e112955e914b089455948a3844a55e2450c2252845227e11295a2913b0894865489b844a554a44cc225164522561128c9291170894ad84889844a417a443d2ed014522161128e728b7f16fc0514883844a38fa440c2251eb521fe112944890fb0894a8b4879844a435243ac2251d5121ce11290c481a70894069486da1de028a435c225243d2196112912c90bb5294051485b844a51e242cc225226121366bf80a2878708941e1482f844a20ba3e8c7d1014520fe112932c906308949b0482d844a4602344c689014519fe33f80a29057089457c482394ca028a408c22520e920361128858901308949094807844a39023fcd17701451fd61128f408fe7089475847ef844a3b223f4c2251d9d1e2e1128e6e8b6f16dc05146758cea028a339c67301451a461128e2c84bb0974051425f84be028a0dac1b50145070e11281c284c30984051425b84b6028a1b4c3690145094612880a284ab095405140c7818e028a12bc2570145094e12980a2849f093c05142218442028a0dec225037906ee11281ba8cdf19bc05146818d02028a347c2250d1d1a2e112869081a30894068426d84da028a133c26701451a1634280a28d071a0c05141b7836e028a33dc67b0145098e13180a28d0f0894345436d844a0db205dc0bb0145030606080a2843f087c05143bf8d0e028a153d4df014505b62b38517002a132437a924f124a0a9c118878300921d4c21d911302da0efa28ac1432735118e3c580a2854f005491a86f925a9081e00a86f5249e48d4aa340cf819e28dc4b9820711be238c52182a71482118caed8a8e854f00542b5957f091a121c4d38a0b14320a9c6a88a2e840f005c4fd40cf92e6005c51b80cf031a)) (q (ReplayFast.packedGroup 6 0x16e014802b019200bc026801506720234051825d1e2e14940c291af0cae04dc02d82bd0b52075c10a806713ce27b428787ab280d0236051802f04ba00a40468833064a25544d8408d805200ac340802f001a19ec026870b011a028c12e80151e2e3e9c06a80b301ca041c0cf884505d2375a0cfc9b7137a27143a189b8816700540ce408d801a00ac33d804d0e16028c12e8029023602cc1498249011902ce01782ab04ae01346c4408d9ace07dc0f68d52809b0cbc017403397be0b145f4402f80561b1c017825704ba0daa017c25d03b618040178033042a00a4059832d0e42023401586b904c21e4c0ef92e8806700bc059808d03b600cc01586b904c2003401481a10366067c19482f7039201320cfc1d90b861c8419081d70bca0bfc30588510fb649740cf41b38cf619bc006802900c601847cb81cb038e16fc19490f90a8e0aca0d0c033213a00ac01480b3065a216c390802f03b61ae412b8acb03a6179417f8b8c805f00bc059803300764a7c0d0808d04ae09bc23341a1811a09743c9402f805e023413092e8833f2d541678b4e815f080c193402f83b607b407a808d0b86095c017925d0fbe1eec057809308cd02ce12e8363011b00ac04680330d021d2412b80b30d8e3852059c2751b5d023604686070056076c2e1819f0192095c1d481b30fc21fb405985e71d1649d439083eb220e4764367884f0c7a2e6c6cb928b0582080c6ce40b38c0e06cc3ef8801011a00ac01991bd03b6180433780c904ba0d1c39091070dfe068425480b307720c1a1a3c60703661f843f6808d005600cc8de81db0b86180433786b904ba182c30785e507d6068405983078d8e374c5d882c1040637ca0d0c5810afe1adc59f40b383a607442e0841d0be90236303802b00661a043a481db0b86095c1308673068e00ac06491d90d9e09740ed86010166084c0148607006e00cc34087490b86095c3638307011a360c6f28d9d1be60ea40d9863d03410c1e12e8033002a00a41838119028616d429640b380561a0c064867b220200a4194825701651a0e01981db04c2095c01586810e92181c33985c3068d19ce2e188510fb606cc92e8bef04de2fea1a3c72100561ae4006860b0bca0d1c2df460783da076a01bc0c9001a1cbc01b45f5801a018402b82190b823b349eb86d30b7d17060098007097604c20edc0a30056095c36391371c3502ce0ed8163070a0d5a051c6cb005500ce3038033210a17d2019c0b300560324051941f0daa16a430387210bea19bc35c825704ba0984014816306ae0e1494c87390b821a0c07a80331a8e09d46b9847d0d6d17066408c95179a32ec049802f03be41c464287df260e1eec5b380fd015d028e0158607001a02cc37785bf0c2600a412e80c90bea146c8de867301460c9484286530d060d642c180150a3a170408982151d9a05e49c9868586e627ba341c015033a1472339c58302860e143af46078bea02cc015867b0192095c12e80292202058c1ab838506524a622fac25d093b1474185c0150052065a059c25d0351013633d85bf0ba21b72015c49d0616095c01491f7001e07a412e80b30352176407a85ef009a095c130802b0e7217d4303803319761afc6614607abca35b22fac6b308e24952019c033059a365c6058dcb012645e483845ef8ef606a224ec32f093914566b68cbb05ca387224ec015005214540ce830b009a127480483390bdd1276059825704ba20a41388d47093a325228ac30b0166013412e83350e5512761728db8866b402419c832f03050c2e059804d04ba0054014819715fa14746398cd905ca34c43bd85d9056e1b5c19c8e6d06761ce424e8607103d0aae1748832850f0cbc6c441eb96424ac463840b3809a095c01480b303b602cc0f5871502860134190812f0b060aac12b83851b1107ae059802904ae01340ed8eb3001e0a6c4fe80290166095c02681db1d662804384801513f2003c2c1812f09420c340068359013e3db44ff89f10ef61dfc34186890a3214548e7876883b700540cb8cfb032e09bc1388ceb05de109a0afc27119f5046e4ca8153136500ae3bd804d00564d0a05bc1db163902ce026800d005204bc19483250a3602cc3bd83bf0d0619cc927871f009242a439f40b3809a04bc01483290a36057c84e800d002a02dc2a1811b0cbe058ca6e803b032e02ca0afc12f22c638a48e7856d266102de014804d064a076409784a109520ca484e825704ba005405b830b032e06742c19085001e057c2ec84c3098239dc20f85f511b611c44018a971ae5057e842825704ba07ac238934f03ae46ec92a88dd02be381c1678d97050e35f20f5c00f0d6607aa185c25d0166007a0f5ca971ae6057e6e982cf1c4502ce014804d0652095c12e82610e7202ca05bc04d00520ca4329801506b202dc0cb90850d1902de12e801f009a00a41929077213a003401d80230232080c09783290a3612842ec8733098613040f5833502be160c46980b682bf00a402683290e660c940ec851b095209741c68cd91a42057c20f880283d7095c00683570ba255942fb890083b72c341678b40816733ec5bc8bdb19b234a407e87dc809b0da402640378da64762015c43b077e107c12b825d04c2005401481db0dfe1a140f58e171b7235d461681b3012600dc5df87df07c61eec13a80b31c4603d4746802a83d7) (q (ReplayFast.packedGroup 6 0xcf40d0855682b7028c29f887d02b610bc2bd425996c208ac5a2421d991e08ac5e3415b814614fc2f0880719da2244093804f061a227c0ad4037861a080440686cd006e27a2051c127009e0c3444f88070ef60874051815b90b2128a051c21d0aa615142a581b30dda1df43bd882f001221ac00a85e1034e1e2c051911b040207240ad421d83661df43ba877b024e013c186889f10d6201c10e878b0672028c38a92b904021d1a10ec30d0946087419e855716360b0c571421d96320b0c57041b3824e013c186889f105e201c0d993350dfe4d1c1b6821d10e62d6c12b83792695095e18a89ea843b0c3400482138b32128a0f6c595179106ce093804f061a227c403877b0366128c0f6836714e906ce3be87750ef6013c186882f001221ac00a88070bc2069c36b878b06720cbc4c984a1112a4f0c27284eb1cc64ae4a51820102b705543ac84190366124a093c04f105e227c4358015100e17840d38653024e12b40ad86d70f160ce419d820103920554109836d04ae1df44c984a1112a4f0c10e425784261784329804f113e049c25686d7034e056c435878b03920554100882f06760bf419c830d007a33b400a836d0efa13e43a384e3043b139495c8b9f0eb2106436684928427049c2f0804f100e227c256878b19da21ac00a836700d64cd4a1e95930d2623120f6c82f00120cdc18683312696166444a917c83b71b340c3c9e91f3e003a0adc04f061a227c2f084ad0dae1e2c1978e630146056c44a89928147201c2f0882f065e013c186878b1cc621ac01e821719da1b7c39886270612050c051943d2b260fc41b640a386ce225443780a2824f0cdc027889f100e091406ccc0b05862f32027c1db06da061c44f886b024e013c0fe87750efa036419b80d9066207b470682771b1907b60f6816b048a2afc13b8ac883db091456040d983be091406c41df980608b461441db809e0e7c44f818703972f6c1228d2c809f227c0c3804e8367116c36641a1900e33b40d0882f007a001c0d9886a830f201c67681a1105e00f4003886b0366061a0d0c77b03421a3c4619593283d06ce21f877b10e621d42bd87bf258e507c34981d6830f1dec093880706da20bc43e86d50bc233b4448800902ae072c1ab4127905e00f40048007113e21ac2a1855503661dec19e887d0da615ec461936b091211bc0ed836d03960e9418e83e5096e03b42758b47030e049c90541db802a474a0e5c3992b4106ce0d9833d113e48641cf95328367227c0b18015032e0cf4a9941a18ef64d1c444419f841254fa0c2c3890aed057e18985b082670cf40b5412b8f023ee42b781328067086c01940bf80524f641ac89fd013e280205ccba710761f4c40e91ff09a240ea02dcdc51bc5013602d804d02a60a6c4d3404d8052016c4fd804d061600ac69486c11a5901b600a835913f2280403689fe811b00541ac8153134a26b403689aa80b702e40da85e104b6093c01486b9009a0c2c36f802b011a556c28d812f00b602fa046c0b9036a178412d824f00521ae4026830b00560034046873d025e032c05fd467017e3182065c153133102fe6368c6f177216f404981a3043a31ac20f8e82811b02e4185824f00520e3400a808c81730134185802b01720c8439d87330d9a02fc00980190016032c01586cd206608540958147866e1472095c267110e21dc8cb40cb894e002c00c80130052003408e812f28720464377873d0dee235c0799499019617dc87f40cb8ba20fcc1ab40bf809a00ac05c86cd0e661cec190830b1d5a02fc10a85f927a602e41908ead093902fead586e10ed601540a384ff07fa235c9ee40b9809a0c2c10c80bf2b5613d475683690e2a02e205fc04d00561b341098019001604ac24794d5090211d4065926b04cd02e601482190426015c0ec802b001a56ac27a8ead066e0cbc19d82fb04ce404433f80bf007202e40658475030a057c56c82d915e5057e0cf83e3002a0fe404d815f095215ca0cfcaf105b22b5a0c2cc33072625f20afd09718d60b64683412b809a002c869815f0426086401587470d9a043c27585f90255057e38a9628825700ac1339405267d047e10f8022809b0c2c026801500520cdc197808c822f00ac006812f20ee427419b811d098222e401140e191e6343a026c04d0c4e186439b8621061600ac00680e1025e1bbc260867d0ba20fcc45c9439022e003c57e8d2d0c92339a08bc5810c9243a2070c739061613d4127820101c2570c68740e198be09bc63040a380b6519c639405b802a054c4d28f1d134501363108369210d00de01b86bd0d8232e46e482c31bd100de6f38037058632dc35f8cbc806f371c35f8dcc805f09f41388c4680570054014815f01c200ac064802f00b61b5c006867b009a476c2df82b7006e46f4051868104ba00a42c1800d0e16146c36b8015016203540958ead0032002c08f85a5022e3b341ee947f020e211410a819e825700547da40e180560324017805b0dae003402691db067616fc15b851b067246f4051868104ba00a48b1811d098204ac2c180b102861ea42ab80e104b104ae0c280150236065c095803b07050616190930c80b700a400a805b02bf065c0268257011b057c213405b811a0134051802f005619ec064825d0ca6003400a80290e16016c0c282b91f4e16fc0e4881b0429061622383590bd5) (ReplayFast.packedGroup 6 0x104600d84110ad600a42be80d315a61e8a0b7c16f009e48da208c01b002a191406980290d1617742ec85db25aa03fc20887d50cd1104600d864500521a2c2ec85db25aa34e40ab43bb961a2c3c2ab423b84762aea00dc2b5032a19141dd8029293a006c34543bb8bba0ad4069802907760f5e1cf9230877717642ee802907330d9491842b5856a191401483990d1617642ee83bb079f0cdc00f43bb856a191401483990d16034c2ee83ce873300a415a8645073252742ec85db07ae15bc1dd80fe87af0ad41cc80290c8a52742ec8f62879f049c0144399856a19141838367001219dc18f837f81a6104218fc1c300510ad615a80d309790ad615a8029107e0c7ca8f88a908fa4a9218fc029056a0c7c014883f001617742bd868b0c820dec0b18f172b150c7e00d951e856b00a41f8828b81a62ffa113c5651475034e8b7915f0052034c59c41b185d24a3a069d16f00561fd418f80d3066e254c63b40d3863e00ac3fa916f28ba0fc4015849f0af6545418f87f522de034c2ec8641091e1644a34854303620d5c1cd84f4836300ac24f857b2a2a1fd42ec83f11156034c9a3848f0b2251a42a1941f0a361b7c18f87e722de0ad419782bd074a0dfc38a810d0e8e0a2c942822722de02ac015865303622dfc0f18bec863f0e644a9831e87330e7c01587f522de1caa18fc39907e2127c015857b2a2a22ac3fa80d3268e1764320831f091e3ab42c883570a8651a2113c641002a089c1cc8357057a0c741e7422780560054113957723b63ab431383ce85170c3400a87f511560a2ca2e92991d5a0f3e03589bc844f366c1138d5886170054328426194b6262c4bf424790b21294392420d8a4a24fc36d405580aa020a032c4f109da129c032416f805200549188029061654520aec0ad12ed04b6721879b101a13bc77c408b802a15ac95e404f825a00541d38491011604b47578485002a0e8c1b7815d07ae013a0aec15d1ef1013e0148721009e25da045c12d01160054783408b88f204b424580f51d5e0f94045830d02de01bc3e180f501de2d720b7c0f502dd05760968eaf090a08343908029002a05746f68261029a13dc12342618af64c8a0aec48500520054248951504c63b9423c856b090a193c60084d50ee6029495c412d890a00a400a81912a2a04b40ae820d246105760c8848500525454096815d002a48c4014838f002a09844fb90e307ca1e74441840d0c8a17743454261917600a20aec485002a098c13485dd041a0574245954682bb098c014838f13ee438c1f2888302b90836014886b11760f92096c721025a00541d08191090a00a4a8a858f091611e45ff9515002a15f432781570f5e0d142508d390f120f3a096c015032212140149515071e09a412c847904c21b34325858f09160c1c734800900324c3c60088a3025a083420689f684c30e3c0c884850052545400a82591016228c4fb85d704d211e432783a1029e15f42c784e304c237b42068f971a72011c01184a70689138e2eb8029060e22cc05286150d2d1356322830689a306ec0de800b106d133e014846788ce2ce2256c4432a2912960ab800928ad11262ec84491121128e3658258893b4b8c850445386ee114a249c6ab0cc5119e204916f17fd09862d3826088b72ce44328bfe88a74c0441d92090a5614a4707443f813a1662130c5af04c110be35486a50c85108e32791c10299107606490668173104c1b880dd017205cc9d984dd282110661ba915a87fb479491984d520b50fe61c491b08793218443388171e6e40c4293858887673e6c92c43939f4e206c78b4383801a1292124c755079104d609a824886f33b7c131402d805a133a1b5c8bf00510d1e0cf88988617108c07b430997ce099a069c0d300550c1e2cc802885ff1d3c76d946f0db243a438887a485fb478c3ae42cf952e003a131cbff04c50ae614c82118922122c4b4848512d60b3c00a82b912ee081c9b4896f076604bc10842b989220ae217dc0dd0d421502167c49112ea122c4b48709090a25ac23c913312d90ae6242896b0e9a122c23c8969295e25b2136c51f002a08c43c18fbb0ea21c1a130c70704bb191c3c3425997c609b210ec567002a4ab4699935b1cd22f8c3b74213871a43020f6c3770d4214c43ca406580ca008a0d0c1a11612090c58141a1847608fc594415b8bba48c2027c04f0cc225aa0a5c29912e904d61b883731359049e09a82412c05013e4bb897512f2158c4b74037900e1784417889f007a049c051908702b600dca1786d50296013c5b28aa904ba0962027c807024e028c01b94ff285e16bc027830d105e002444f81a11112084a0d0c14b014600dca1785af29fe06cc3908127009e0c3443581d919da227c40386b90c4e068420f857b03da128c6598cb701fa1fcc6778c30834306cc43586270d72052c390812703b233b440381a11966114c65b41a1836621ac31386b90296028c01b942f0daa056c2f090870e420764676889f100e06842298add178a08ac12e8c8c8343052c0518037285e1b540ad85e1210e227c403821d15be09720a5c04f0586052c1308037814606cc67688072b260db41f881b319da201c95b81a10a36049c027830d105e00f4004889f10d6189c10b955b0f1600dc251426182b617840519087024e20bc01e889f29fe50bc5ce8aad169e1b541158b9304bb))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c01b88a10e820dec2d18e2086ef0d5418f8ced056a0db41f883f7073600dc2b68377089a13342748415082e2304450879b0b3a1ab400785a31c3e38621aac36d006e003445f88650b3e168438c835506f604440b2437b81fe1bac3738a4486ef15b425b435590ca0db401b85d7056a0d5c3f483551c410d5e98c8b95001d0d5601b822d1b710c7e15a81df06da0e7c01b8337185a304c1628c0a863b0c7460482c318210c7616e82d118090c2e27381fd063a0c2c6c582771c150c76657827719050c2e1688d7b04ee370a17dc20b110100d6115824500690ad61b682b3873e0102028c55707760b9457240359b6a00d46488ced1b5a172c441805124320b141ce8d9280a333b46d6819f00a22e5a01acced1b5a172c16e82d11b32364c0cf8b9700a222042688db105d200d46bb87fb0bd2079c93d405183b2082c0fe8db11aee0fac2f4805105221832052c0a51cad0a2e72e884884db2cec11f8b0e84771d54099c331066e04ca119c64b07e61c7ca5c4229915a0efc1fb401d8ad6147c00a8623003a1bb42314177802a1dc41188eef0a3e11ec0c987530c8e1c7c1ee873f2aca17b40bb8468844b3a946b1421d801a1bbc37b82b307be055210dd17d0e025274259406380c60184aa7935c8403069c0d5814c83e34e442ab41cdaa9a05520d6c37705f5062e245823312d201d4b1e4175895628520b7c1e7198d056e4bb815b12f105b62ad81cc82b344041ab412d9ba20b4466040ad9b2e32541688db880a30fac42888550ffa1ec4a2c80ad00a10336014801b088648c200ccef10e3a1c5c01480150eb60df498c80cd0c961664096801911fd033600a837d0eb63bc438e87172221019606680651de607a209bc0152c3900ce01982410f4d019609b851f019a121c032884b002a16042b3848d02b211ec3ad880f043a09a4874876f0c961eda0acc111080d04de23d875b019a01940b781f121d1019628f848702de1b7c00680cd0e2200542c0874f0ad63bbc33384f302da401487586ed2afe24ac98f836f0d2a21e40898111021611ec2318eed0bf21f242fb818b042a06d4129806509fe04dc804835502b206b4100821b145e285451081751345086e3e28129134253ec4cf4201933a1f1450341f1a2a203ac38141ad933627cc4fa813b0826037484c4191903a11620c5cf9f064905be7e19051001a00540b7820b0c3218843b3818b0c9618fc0a6418b801a41440b786190c421d9c37d8fc304161f2c066851f002a19f43588f3f08da0d04425814c82df05bc82880cd0e22147c3ad90e91cfe3bcc7cf859f0b4206b20b7c711019a414430f8617001a1a6c37d87670e1a18a428f87cb08fe212c00a814d031609a20aec26106ba25f2066cef302de05748428491002a3f240c9812f019a25ba0b7c16f0a3e3e7c00682ff13d905be7798f9f06ba27720aec299210a3bac36380f508f23bcc4be80ef0e22122c28f848502ba46a40b781910a72314c5db8c57084227ca0c8c16f01ea53e4242801504b202741a08e25291105be00a814d1de603d40c9816e83174dec6ae905082df3bac353800d091603d424284790e22147c00a8581080e14f435a826920a23f349bd83e12aba17c427f415d890a1c442b3945b2a8e003439e415b871e056c4af8375275a25d44b285cf1df625bc36f94b10271056e4b2838f10e101ae0ad896500d600540ce8f1712be054c4b3415b802a25c2054c64b0d9901962a7854b0152019204fc54d0a7a178404f40d98d9648da069c29703e1027e3c39086805b03f4148802c806708ec3d3401b8052036400d816f002a056c03582b506ce05741cd839f07e20d6400680330bba063c3859525013e27ba00dc01b01a600a425782b502de0e6c00d80d9040200a42bd819123b21a3c3df818b001a17740e1883119da1744385920b043647bc07f822b0c5d086e005854306ae0af4035830a840300a41b382410005064600d802903220d9c2334191856a006c06980290d1e133c1cf84af031f202401b90c882b7285c056897081b30ad4069816f073e304c019802902b605bc0e1800b056a0e7c0c8818f006e43241b3857b102a005400d80d301b2206410085ab057908062d9893b0586302206cc0330052056c0b781c3001606441b3857b102a034c100821b057a036210dc2b502de0e7c0c8818f005200cc01b90c902b60d9c3458ced102a0e6c00a80d300d6398c18084cb067218c42b98acf15a239d20b7c16f0051081e5fe8229182d064601488090065063e01483f102df006c145415b8bba00ce00d80d3095e00a200dc2b501a600a4322816f031e006c34585dd02b60e7c19b803304362f820adc15b0051006e1b3801b06f60e84069802903220f943e04191a69a063e32280290bb21a2c3b9895300360dec15a818b031e0e840c8879d063e0c7400591d3286906464a9837e82df1914014816f0d16177415a80d307ae1914014816f0d1617642ee80d3073105be00d802906ce0dec2c187c7244212842b787a2803719140d582b50052006c0c8816f08225494103868f105a229432187190f8d081e00d816f056a064401484112a4a147c32281ab040e089413686430f8e0c8caa64225856a064400a80d300521a2c2ec85db25aa03fc5be86eb02bb057450e42078a3e19140d580290bba1eb434582250e3e081c3ce83e50e8d) (ReplayFast.packedGroup 6 0x1d618683591e520a4c1b989c480df01b4097801513ee27e478e86df00ea26cc1898ca702da01bc0fc8cba80eb013400a89f913ba3c74639819d0642446cad289f1017a412c4f9406d86b204a400a8a2d28ce4f141b98824809b00540cb804d025e09d4639404d809a046c00a819700ea0db403d8cd900be31cc172808d00d901ee0158d2d1cf239f41278d2117b633ec0d182af07c1013600a8197015201ec2648c7306da01341278d3105ba0b446878d0503fa0a1a054c015032e02a426483d70e5502a600a819719b2076428d84a907f63484927836d005601344018d2d003e10847538bda80f700540cb8d2b008e0474682807b105e013203dcd31058a343c19081fd19d609dc9e4405f802a065c03a836d00562bf408d851b094201ec08b83a1064e017a03dc015032e0c2400f40758a361bd42b7924f239e39e400f406f93ee57c4375807b13fe04bc65680a919020bec1058e791aba51dc01589b3196a2cac5e68cc100ea01bc55140a9802a27e45728ae7001a06bc0d480a90c521864310833913e2191c82589f311a63ee2054c9b3064a0ba4a4a407b85960b8403d82fb1a9e3204908922e80f70d644fb86eb13fe1e0c06483bf13e602a44fc904b00f627c2054c783019240940068065046205dc097828910a6330a03dc62900f5022e023930880f7034c4d94019815209a200bc015003203dc03d80cd219e005c01495150036092a00bc07b019a433c00d8eef0a3e3abc00b8029002a23040de808b07ca1c4c2ba41578886006a066c07b1d5e00541d3832b074501ee03d85670a2e070c00d843b098e41dc0668029117600540ab9172838701ec01488bb082a033603d801901ee00a444582252a2901ee00b8029002a04bc03d845b0117005c01481c30012219467680ff002a0334242801b0436022c15a40cd802e00a40de886504ba0ad42b5824701990ad600b8029038600244a3830684bb005c01481c30012219467680ff002a086e01484d5081903362b583e5002e00a4006801500361e0c066821b0a3e188a066c0150ad6097203dc029002a48c403d8029002a3e5203dc0cd003203dc014801500f609640a680092a2a15a460081a1928e1662066c0cd003200a407b801504b2545424285690f0605340d0857d0862105c326855706920ad2066c017003612142b48029002a2ce401486451ec61a1a04bc6450d0d005e01480cd117604bc00c858506c2005c1b58015019a17842ee87830bae00a467688bb0b3e167407b80ff084a5454236847f0d5a232c04b44258052033445d80ff002a17842ee8ced0819025e5ca898f16561bac373809686c30dac00a80cd0bc217743c1802919da22ec00c80f7090a013c07f95152a4a04bc334836114890dae00a80cd0bc217740148ced117616842cf800d0e320dac07f8883081903362128015019910962cf84178052005420b843f1a85105e0148415802a2f8a208cdf505c6329a203c7e529350fee26184bf239e007a1f0c0310126526c2109362834734840d18d2c87bb1dfc73a43d786da01321dec2091191055637886f902a9081e9908206877304bc1de87b4875b2adc1208af4875300f441f439d8a3650b21c5c36d049d0dfe00a87cf13490df6223835913ba27b42af868528950dde38a924f0a3650b473c431d86fa165a052c015014a054c4d289a9135a415c4d140a5814a27f213ad46702a604a44d1424d957a0cdc126409b81360d8c1bf802b0611026e00a802907160dfc36f85d31d86421c88086ff1fda39b437e84c10752026c7f184251fc600a404683770639026e23584a906fe00ac014839d14c6076404d8a750056356c6f28803083e4b9c71295431b3a1b240828274873b00a41f18a7522ea0e721d4c5d31cda0dfc37f84c109523fb488390871d86442475f83e303b20e74235837f005600a400a83a91fc619c423b848307f636fc08c8ea504cd0ea60148a74873b356c84b8de487170dfc3ad838b005200541ce8fed21420e860cb80e0873b0dfc3ad83630717047419792e30f350dfea2e85d300564a64736877d10b90df6730800082870e2c0a14377802a05fc4cd40a5802a27dc1bb8a008137026c052826684eb09cc13a8c48862b0c3c18a89fc86ef415c4fc40bf802a27e405f89fe863b005454480bf148909162738245063a24ea0a1c1430fe10c2619b8ea70611077e06589dc837741dc2cc4131808e4c241528130834b485c01681df185206941218c2b183a20441988bb704fa307a016c245048208ac7008db7006e38840168047066e04b2016c245048238046768e13006e38841158db7038606ec2eb83371c3237441628df1033e07f45d7802d1b19069690b81df18521af431b8243183a00dc6768c2d184617141d4837d03b20ddc0e185d7066e309460585e7034a0b143688c13106a166c10486e70ff60ee45ab4377808e0dda1bec88306ef0cdc0924365842225e215ac133029a096404e82b506ab044445e42b5a91204ce099836c847b08f41d6413386aa00d415a839f2532117c15a803506aa0e7c2c3833f07e22b6c097846b0ada04ca11ec23d047e303c16084d286ab00d415a836d073e0cdc59283091d4e11ca18fc03506da0e7c1b2836d073e00d415a8d45164a0b6c6c84035856a00dc1b6839f06aa0c7c1bb8035048a0cdc2734377856a0db41aa831f06ee)) (q (ReplayFast.packedGroup 6 0x17e0168d911d723652009c03b00be004c9dc8075021a1472044c02d00a901d6197803b00be0434080807b18820cb410193ec80bf00b402f832f00f60cb41018d8880bf00ec05993b90026147201dc0130002017c01d80751f5a0494197807b065901d6000801300ea00ec02f832f183e00b4601832505d20a0a002c02d000900ee0168088802700b4009803b00be0cb4044c029033e12ba01dc01301120ca405580a91d4a0464097803b027a215c08087bd05e64c7484f40ab821a02ca054c01301120cb4101802d202221bc1564089805a00a41cf819f00ab4c5467d4013805a01540098029064654fc25783b90fe9004e02a92cd007603dc0098ea5213a04bc03681190a361c4439f84ff07fe0222009c00100aa017c192871508664ba45f594770b9a004c098405f805a082400240559f5a0154191805e800b12bc002405f825e01b403d8389015101567d6802d00aa00a42578ea50fea1ed4241888a80ab1cec3998fad259a00ec016832501ee02bc02f805510de04342578117028601b202fd2cd0e7600043998fad007602ac5ed81011d4a04bc09e805e81ef160403640ab95fa0152018c2e928f5000600080ab005a12bc00080ab005a00160158266800302ac01e9477025200ac07b81c11cf216ec000803102260012018c0ab007a04a401480b3000251dc055803d025200ac07b8e79038216ec002cd2d1a52348431d86c1006210840024001807a03dc73c9325015604a40159477005a36cc6db81331b7236bc3608001005a00f407b80f501f24d04623400180020c743dc86eb051503de055803d025200b40ff80f71af209e46238cfb020e00a40594133805a02ac01e8129005636dc20f842124b636ba094c83f034903de137822b03fe00b41398d89188633ac014801502f6041c0cc409b84121eca03fc0ad0456049201acb2b01fa1952016c03506d200b202dc6cd016e003a016c035049e00a400a8337005a09ac01a8029066201ec1278337005a4a6419480151f6d00b601a8029005a0cc403d86ff002a130c07b805b033a01fcac6832880ff00d4014802d066201ec37f84c301ee42748838337049e005404d807f072612c4180407f806a0cc4014807b049e026c01686ff0976130c25084a90056095453a807f1ab64b9c4018de480b700d4014802d066201ec37f84c301ee12ec19e81831e2e13f4194805a81ef00d4014802d066201ec37f84a9066e093c0158255002a065c1d08d2d19b22f6c690832d084256e202dc035005200b4198807b0dfe12848838337049e026c02d846b267e29d472482771b0502de70f8e1b0d7a386203bcb4307760b94573406f8012068201ac077006a21d403b803700de485a03bc035005901be01a802d00de00d4198807b22fa0e02037c4a100de02dc3be8077237e139411d4077813a03442448076816f00d41b6406f80de02dc19b8133006e147205bc4a1006e1dec3be826d047501be2508037067e00d41b6833709821dec198833d04da05aa01ac03522be00d409480b700de0d6419b816d02ee00dc07b837b198a4c6c1618dd482ef01bc05b8337253105b601a8041066e063c94c4147801a05b205bc06f006a006c322800d028e010405b8679025e05b60df851b0399051e01a81298efe1dec7b140b7806a04a44188069016d04a601a883100de1bfc1cc406f80de04bc01a806f10620e7c18180b7806a006c2b684a1067e191444d406f80de0f9405b80f7806a006c01b8ed128ad01be19b8035101201ba05bc33700df0e7c28e403580de00d401b83ab006a00dc0378129001a0d9c19b8331067a093411e83a5025e04cc25081bf0982146c37b954d0ead01be1988129016e00540a383a500de160c088819480df04a41b38147074a04cc19e816d0ba600dc00680f707b21db4097806e81ef051c01b8337013a03da0b6c33f002a04443669515032a204421884410b0624a40c44147806e027419f800d073e051c3f788bd025e427442c8acd098904a601a81b3242e00d41b39347070103de45e92988113083c0444035806a0cdc07b8129073e099404e8354825300d41e740f7806a0cdc63b839f03d500d605b802d005200d417d80f702da2044094416d86ce00a4366835707e20dec76883c2825300b401a839f005205b4453812882db03dc0168035073e00a4676833706620f94266856d24460fb41854129805214e40e54035805a00a41b3833706620e9401a8129048a2284366802920ee2032094c1110a7103de01680f7005102de01680b7019a00a419b81290e8222841224129805a02dc0148323081503360148e7d186e561a05bc02d06620cdc2818029067e0cf40d488d5016e485c0979543086a5622016c33100f60334127802d01ef1a440dd402d819a093c252802d01ed046e2b88246817b065c05e819c81ef033419f8337023603dc7dc916f0249046e1c580cc81ef033419b92230249033619b8015019a3edc00a8197003d033619b832906c50236325878e80f753e4036407598162fac1668bcc80df4a64a1e945c80db00540378fb3009a003403685611e2e0df2037c04d001a01b42b08fa706f901b6036806f00ea01ec19089e5002a279c8d589ed051a0da203dc06f025e01b403d407580de01b4097807500f70c3c653407580de01d414989ba80eb0d6400a8075147a26f4afd829f0e51) (q (ReplayFast.packedGroup 6 0x41ca42078002081a100c001040100ce0008032845f00049f441f1800207c2114c0010451049e0008126845b0004251422b8002108a109c0010425029e00080a6844b00043fc402180020082111c0010e1d086e000886c841f00044264085800202120a7c001029d07fe000824883fb000417641eb800215620efc00111a106160008184839b000468c41c380020bf20dec00117fd06ee00088b08367000445741af800224920d1c0010e4d068600087ea833f00041bc4195800209a20c7c0012245062e00086e2831300043574183800252220bdc00104b105de0008f2082db00043c8416b8002478a0b2c00126d1057e0008c9e82b700048b541598002208a0a9c001253905360008262828f0004434414380023e4a09ec0010b7104ce0008d84826300043c2412d8002344a095c0010f0d04a60008e02824b00040a64119800232b208bc0011a2104360008b2c820f000457b410580020d4a080c00106a103fe0008cde81fb00045b940f98002313207bc001069903860008da081bf00046fe40cd8002376a065c0011c0902c60008029016220fc00484d508cd02fe11f8036816b000423340b38002346a058c1a5005102be0008409005102b6000826308860532055c0010b6d029600094c881470c5c18d89fc80c30f7c27f80610bfd024e0008f1e8113000439c878280ff08444e2407b80023ec203bc0012371013e61182351b5d005e027801700ee01944ba404f809e00c403bc36512cd000e000800280eb00046b2406d828a0c12035c38901bd017e31a8f3c80a300040c58237174901360ad8970808300042fc91652c5608ba01dc3e30e5900e64158250806f000470040319f3e2592017c001071e0ca424b402d800248c2015c0010b91009e00093f88037000468a401580021e0a009c00105750016684853b16e1000600a800500520004842806c800300540008013104e3e9c00a4001800a00a453a802b004e000400d83291be10006002802914ea00041948ba2804f00140148a75005a0ca46ce401b800a00a400980f504e6009c1948005005229d4625801b1825009e0498027080d006e0828012802b00140148015009a3e7c0ef4015800a0da40028029002a006c4cd837f135623ec4d68f9f0195006e002802902a60da405f40159352054c4fe4005805e069400d8015006200140cb802f005a20c45e94005806200bc002801b06da1d54009800d0b06058c83b812f0ac2539418a803706523e9c07291c1034900de01692191826367441882228063006c0188339005e00141b68013005a00dc3169291095e0f743bb81290bba0024a4e847d238100de01781a4806300bc00d836d034a1dec018402f805e00dc01c889f00760104057822d0259010600d8039000a010c43d88650b4222ac016832f057a02c47cf8135241500ee01b801b06da00e444f8ced19120014021887b10ca1684455802d015a36e464a832f057a0b7403d80b11f3e029201cc02f00bd00de00287f4805f001400d8015005e3a1c2c1819715f900be00d836d0ef645bc009802d0bde0cbc4148037020600ba01bc01b06da45bc3bd872a800b006c1b687550ae2001401b916f086e1dec01c85ef067201dc7558051168100e6002803700360db43bd916f0026030c3aa8adb1d4e50e446a8eaa806f001400d836d0eaa3ee444f805e806b1b6c8204005800a006c1b68755005a06943169291014620c4018833911a500c6016807e80370d9c0098035003606940888030806b00d401b916f008219e4336803b00ea00e40a3812e8077010401b8679006a004c8b780c3005a02241cd839f007200ec753943902b1010601a803722de0acc044403780be004c01a802d113e122418f8160806b069401684af025200dc676883110123b4405a80ff008218bc0c7822b06f630b2009c001005a004c0558029095e04a40d2803719da20c400d8ed101fe00d403540ab816602aa05ac01b1da20f92055c01300022f6c5bc80fd00d502a63aa8fb88027004c01880130052222c7529515073e0d9c01c889f22de0594066837b015d00e602f945d2532112c2244031805200b40b0916f0111004e0168015033a004c018825b22de0582018c02d19f6005439592510a3a0cd4197842700f600c41944013802a06740009077025e3a9c45e8e250952096c20f93a519b2007c40184c31a4100060098039000202a405a80ab1d4e038205ac0a900264a6405a8013005a367419782711bc502d60548013253200b405a8d47065e31f205ac2d9005a3254054801325320cbc1388cb081530004009802d04b645bc05a800104b651dc01680f7015208b46d940f78002096c8b7889f015e0b741628039198237441b6833b025502a6000825b22de227c05782dd058a21942cf859d007200b4006822d0d8232546cb836d067639eca2f869f001d000601c8013000200b46018c13015200f4a3b826f17e607fc992874102bd02a6000801318262fac16c82c1179a10cc605403980260004016800d005200e456a8c1301522fac23282db0582006c616956f0ef60ce48ed82b70eda0102054c039005200f40944039805200e4054889f22de0d1c05780f7113a545483b83c306ce0dea07bc0a9005245bc016810d02c102be0168db9045a3882054c15700be00a201dc5c728b9004e01d93b9002600a403ac39f0111) (ReplayFast.packedGroup 6 0xba40a5cd2916f2079c675414980520c941968715025e533c9d482a4825706f40d28a6f0059036e06d8148805f11d401740db8256052c06d847d144d04e61b880dd0d3a48140b986252766137429a941081b7036c22783b51086291c09bc1ad0a6e04da06dc0db1352113c4218695248d036e4d48151027228fc0af8a39091e12044ba8a1b01b615e20afca39025602d4017850b148e0dcc1d993b10b19054609581490922052a0a4ca3f02730a6c095413781ba06b49ed906b0a661f4c26d8190825700a44fe411b891602d2075c755025500be05a8149071203ac017811b0a5e05b48178223116e1a543558fa50dbe288c516937d142d046e01786e9023603ac4f3411b9fd200be01793a281d70d3c2c280292519034e7cf80cf80522772017cf9f069e033c06980eb02920c44032802e81d742840148967027200a41c4816b011a088c0db871d0e3601940758329267d03ae1c4924709fa414c22280a481a7428438e89e6819f033c06980d7871205ac72191fd011a039407540d3819e00a40f440cf819e0e240c792470d56563c24e40cf8abe02d406785891076211c3fb80d302920d7418c839704fe205c13e870481a700a440b80d30d2a1c1406a8fa713b9034e014939913b9033e23e8eb313c5033601480cc80833d1402040cd81a6014205ad3e302ca02d40668a08816b05942c280b501ad033606682b91415033614d8164816b033c50780b5141a282402c80cd29762842067c0b5141228340bb8a0300b2284424c8a05053211f44b440b58e4202d40b493e7026d02d605a89df133a3fa40678a0e816b1c8408d80b4826f046c5068a091422267422989688237283408d8137005205fc4ce413781ca3e9c4ef411b94122834502811b02d2033c5088a0f02ee1264501411b94222814384899d020703740f640d78536282a067c0cf14124f9c47d8a10819f033c4098a06819f267428b85670b26063405ac29912d102ae014819c80ff01fc055878d016a25d2055c0cf00fe05a4055845306b60a9c3358a1a819f01fc0b4878d01560d7408d8a4480ff01fc06792491076040c09b94b101ad04de1ba86df1df5040e9808976819f38c441d80cf01af4c044b240cf80fe0dd4a5886df1df606e203fc41910764c04826889702fa25ca028c051137a01fc0cd89c506e6040c4ca813712c24c04335845301ae20ec4db89c107fa38d492480cf138504de0148051137a01fc0cd89c50206265421488b5026e26fc0a889bb02fe27040be944d1385054603f8103132a01440cd89c5137a136471a413782062654028819b138a503c4de4103936200a403f819b138a01444de8f171f4e067406a80e5020626e43a189b7017a05340bd887f041e0a6c4df40cf936a50fc4dd407f805226ca028c02900a226dc24289bf1366121c4634051805201444d9807f138a01944e0813702be033c4b0848d0c120c641968dea819f00a403f89c500ca270409b815080ff01fc23c8029019e054628389b2819f01fc23d896080ff00a43c689b30b0a26e409c807f12c2033c2468699136a43cc410881d13621f5c447950b132a0dd49644139805203d409c4137890a26dc028848b136a22d43e581370316198c24986df02a226ea028c199005226cc0cd89c500a20dd44e1848500fe122c4db89b509be11e44dc4051932a26c401489c313663e9ca85819908f20d74028419b9f3e26c20ccc029137e0a6c4d94165805227c2093c029032e049a08ccad905be2baa065c0cb0231024e049808481970b94065415d85d21e840ea40ef805203d40ce88ce819b00a44f8835d141d02ae01480aa8173104416b85fc81270b8416f8cc4810b35d403a82e319010166006809300b21ad48764059a9f23bac0498711001a016439f86d90c4e1b141a08125010a06ea02cc02900ca01648428234815f00a40ce80b280b300a4006809305fe1cf47cf873929f23bac8ca806502ae421405c8325025e02bc28e81b726f2187402c80ef02ba30e41648c2e80b302bc2c084890ae6144402c40b9868253fc15b812481570664059409381560034049828d0479024e0498065147602ac1ae80930a3602e437580cb0e760c3c06640b980ca16b2049d195210a1d6c055851b001a3b6c1b78165012651f450a944b06ba0d6c11e8a5d01722a4a049c1650156146c0328093039a0d745194165805202ac0328165012607341ae8489033603bc1308c40839b00a411a416580523b6c1b790e90d2a02ac290851b00ca003411f946f02ca08f4097819706b6073211fcf9f283a0d7453e8a7b279a29e2055c51b0a021c440328f9f210a1d6ca7b80ab048a090c11f4245805229ca121c0290eb651b4541920314b108fe0148a76815700a438887990d461a9c84d908500ca0034a3788b70346065c38380ab06821f3211ec0c928de005211dc72f00321c7a0e2c02913e5055e01483328237043405a81c4821b00a40bf40b5a77a02d401483e9053225e205ac02921cd01be037802c81631e24086406f816a01bc2b6824680df02d408d806f105d02369238389011a0292057c0290712065a014c23b016208ec01480af013a16642cf8864815f055c057423b805202fe03b823b017e01d211dc24326b104a64908160806f00dc06f86bb02510006000840e846f00041d640198002006211ac0012865027e000809e8463)))) (q (q (ReplayFast.packedGroup 6 0x464083417f8e2a0e720bbc55d1ff505c60d5820c82db004c31c40978026025a0b4c55d044d059e009822482c3004c10d415f802606720abc01302ad051600983be827f0f8c24d413b87c60f2a09cc3e307a104de1f183cc82470f8c31940b5878202d2086c4750169041620180b48207101405a40eb890602d206cc4770169032e1fa80b48103020405a40c9880202d2061c35f000502fe2a885530c9e0412058c13f024502a600982a6814f0b3c9ef4093816a123400b406380c6074a03bc487002d01be248801680b71d2c3a6807f00261f4202ac6a1026d00ae00681868043027c0a487090205003e871804b0bc648ec007930900aa1bd41bb84c92b82004c85382530042160c2a4817e8043004c02585e32476438c02a86f5034e0084734851907ea00ac74e40558096003c87185e3247639a40d3815900aa07f40ff854902ce197c0a283da80ab004c129885c8063004c0f5400f801e178c73490e3034e004c73c861b03d5003e73485e321c6069c00981eb009648ec28c8031005a39e410b81c90bf617e412b901300aa032499c800e80ab404c02d403180261bd40108744805b00fc117856f080a00b401f903d214d00b6202952e805757a49f54013805a03ac0158013095900ae0188013005614e401581dd00dd00ae04981bc8027029c01586cb002606f402a801300df029c016923700de1d5409840138222004a02ac077014d00ae0098111005600c60168031014d00ae01580a7037a120c24792368057015424880a900aa029c24392370056081a054c11300250156053801302ca160c058402b800602d473492370055004e02a816100aa02fc0549223002502a605f80c300aa02a4417801280ab02fc8af916f00a902fe0e5802d017e547411b87a2816300b405887a3037902fe0018241157102be70c8baf07d6384a053c0eb005b00b41208002805b00b405f80938086029a016c1a5012615ac2b785710ef206f401680d921c648dc2ee8c251846003424780db016a20641f583bd16ad024e1478016811311f400b407f93da024c7cf8a49015e0ae451d8089135601fc1d78a3280ff02bc0498f9f14920ae451d808913560dd409d92ab0196014403f817108fa28a2065c293015d02260448f168127022452080931452032c9f08a48819702bc52080cb0562005a065c0af1482024c51480cb1476043409c89aa821b02245c140cb815e022403280db08ae577c4d54093a746032c00b8a411492043451d809308e22872049ce2f1076024c4f6410d8196035e23d801681270224826809281970a6405740939e2e26aa044c9ed0112024c0c680af0532005a049c165015606747d380e51452035451d819714924e6434a8579143a162c10780d6811326ac057816902ca057c07a819904223e7c52440858276043400b9019100a0c640a44059810a024c065400d801a075437a8017015604bc639829902d900360bb80590112077400681d50dea123c088810f016a43d40dc405983ba00340bb81d50dea079c24780b521ea01643138111021e06e202cc00d00b206ca0f3c0ab023907760bb81d5017e227c0d241d5802a05de06480bf22de12940de4059840211f402c801502ee088491187230d9a043c935804c839b080c96b41b9976a2de20d6c21903470d0c028419d82ae000a0cdcb5d18a60fac62a40fd81fa07e400d418f890202d2096c0fd00360fac096417d8a3a0b9c66882df18d1054607e8b6f05962dda094c17b0bb2006208ac115168e005a034c12900a900ce24780b48063053403480330f4500660bd93510299005e0c78017006200640cd8031031e225c0a8818702fa25bc0bb896b12f225c424c896d08ea02d472386df051a22da0a8c19b0eaa00c40c7897912e206744af8d411e3205444b7419d81563c5c4b2419b81b600c40c7831112f21c244b8850d0eaa0dcc8248ee1225625bc36f856f0261005e00b81998536061a0cbd15d107638c2051c221043e10aa014c029014502f601480bc832700a4282419180520c520c7c02912cd062e014962082ff00a410941738052196a0b7c0290cad04d6014813482db00a41db416b80524a5a0a9c02902a50596014819682bf00a40c9415980520ca20a4c02913e9050e01489f8815f00a44ff409f80522802027c02913350136422821500a100ae3cf83eb009d007691481f302dd0066014804d12cd0036014809f001a3e940ce8149015d003604f80c9002a1bd40068627083a0064217817b034600740158fad02b23e940a141598902438ca42401d819205ec0068015083a10bc31386f304761bd400e8f27028712547338228813f032400a817b013e10f410481130239027e01480c9032a05ec00a800d08fa1bcc02c815902be189c20e81b5047600640d193750bee00ac190809f09fe402442e821f02861b6c1c6415f8192065400680150de61bb4028815f02ca184c1f9416580321b344ac85f90345057e01480c9032a05ec00a86f30dda00340ac802b01120c9404f86cd10ba08cc17582f1028505462b786f50261047668780b3023a0b4c66c411d81660b54059800d18e6427483b80470046047415f8d048293052468782d305ae0b5466c8d31299e31ca0a4c02900a20c940a48cd9058e0b7c6828c73023a0ba4ad581dc829300a4192832d00a2052463982e3059234c46828739087a) (ReplayFast.packedGroup 6 0x11401f822d0076022408a81ad01e63c5c0ac403b801a011401f802d01dd003601a800d0016036c01d802d001e010c041808f0bbe06a402181ab011205ec82783410cba01ec0a18085009d00d600580db0076003c0c38603006a04f404790270bbe145201ac00f03be0114007817b005a4a0c2bf803f008a003401d800f0bb604ec0518115094215bc22e907b03050036007800d00b1002e007800b006a01660218124806b002c007800d808a0532005c03b001e06ac01a800d00b2177c047813b00161bbc39e818306820d2c7568097026a04ac08b4059801e00ec02c400d805a00d4006807f0076003c21d8439085a02ec0d4815b013902ee00685df210e060c083907a806b00ec007803501760f1c1e28059015250f40c140bb806a011401d800f02f6176c05184c9027500d60d58063007600b400780bb0046030401a80e301ce03b2060c1ab00c6003c016803b0176008c11081830326041c3959009043a04e205dc0bb0a3a0d04a7c80c0817705c41a090348133461406d40638012026201dc0630076012404cc043001e026405d817a8133010c0414063809210e425f8136807701240218083009204f404785a10b3a04dc25c90270076010c853802d001e018c044817b021e06b4026809902a60ba47144099801e0124092822b026e128401d907b003d018e941857f030e128403f817b021e013403180d101b6026400140d182fe4f4a031c06301a104f600781de818304d468e409d95f641ea04cc6031bb1020e00781df0105010e2ed8042812335a460f8c511c122ea4037c091013100b6007809d00de061c0ef802d02a2020c0bd812501ae03040ce81110279054604e800f03be01bc0c3856b0afa176c047813b0012011402484a1029a3adc3b9818306920d040f8829d01ad027604e818700df01bc23c8485001e020c33d808f000e0024022803f01d603ea041c17b024a0114041414b8142014c075414786ba01fa04ec6b9001e077c05185db0baa05ec0928045013a49c406b804b021e04f6026811ba00e2422051c08f008a006204dc6b902f6049401b810f200e0132025c11102f6176c00c400f8762178c025800f0136023c242807708da061c1588485030e0524289807107aa0fba04dc00f011b046c0498081853a061a036c189043e028c1c3806c801f39e402585e3028e003c04d8079010204f408e400f828e052c062800f00fe178c0d38017032e06340c3800306ba050c0a4855f0d3a452c06a80dd022a013c04680bc8297051c007807f0096178c1d8808f006603640c3800306ba050c0e281490a1e479432c92bb02ed051e73c80ab023a0824077904f23f502de0c386b3016d04f607a8112823f06fc1f940ff838e072432f83f3027a0be40e1400f8152003a07ec165002903de010804e81a3061c068800281d302ac00a40d180a201fc06d86051bb102c62af914a804f01fc0ab8026812f0d040a3409588f2061a043c59d2a5501ce039809480d3177404b8252808710ec0474039816e076a00dcf9f13cd005600d804303b200e40f1801519ca1b2c0664015803600540ec80690ca606ea021c01b002a010c0929477010d010e0ec80b11242010a058c01b010e0054a3b814c810f005401c8b6d04de2daa00ac01516f200e40f18cea810702749384015802a010e01c8faa802b08e401e801b179634f400a807f016634b43b18d308073006c041801b0be6076442f801b022a010c0ec80392b79020e2f981d92515010e0ec801b0be64a2c9d2401b8a46020c0ec80e90036010c49085dd010e01a444283bd0229021e0ec825301ee51540cf404381a2006c07480830086021c12881cd01ed021e02180d1003607640ca8057007a069c944811f00ae00f40d3865f251602c42ce93648087006c07481d901fa010c0ca8115014207ec78b808680870764021932502a207e469382cb1a0103460ec82a1054601a40e58187013a010c0cb80d08037020c0ae814b1f5a03fc00d817503ca058467241759a4605863b1801500fd05760a5803d03b24d4a074c08303b20aac0a58fad007a03fc9a980e881ff33a40f28d2681d3020c0ec80ff05561b7c0ec8e790036052c01e80e91a462f5c68f8763084201fc0b087e318da32240ba40e9803607945e88ce119ca1d8c3ff84a9095639ec07440ff83b2020c02181c10b3a03fc0a585a10b3a057207fc08303b23a9c0d880e905c6006e07f81e50035021e02e926924ca021c48481b38112061a041c1d9036607dc0f282a919ba015c0418acb1a1a04241408c3a8107518c0ec81b303ee0aa401e81e5010633720d9d4631a1207d40f08b7519c6015c0e9803d0bf2349404181091879020e02b8082833f097c08a803d033d040617b82e905de0bd4ab281530fb2153c08041a5a79a0a0496c419d80ee409a0ccc033030d04fe03781868273177c09c40f581ea544a076c0f5027d020e07a808281d703d407640ab81ea02aa00bc0eb002d036606c8016806700cc00b40818102005a062c0c5002d065e2448016831b11c400b410b8216005a088c111002d042608480168227044c00b410f821e005a03ec07d002d05f60c6801680f301e400b40e381c6005a072c0e5002d02ee05d80168183030400b412b82fa4942051c3410145017e0d5805e803b019c00e4119802604aa035c16300d501a6034951c820f)) (q (ReplayFast.packedGroup 6 0x66400380050366278a002d2491076205c3c6800521e50036001858502ca042c7d3400780022782002c6a113dd000e09f816513ce00148428a3d005601fc3a680031f4e0394511835d2551001600d80db000a279c000875502c6160c50b8fa7070a039405f92fb29ca28b2002c001147a000c06d8121142e01fc0b489868007000c02780050286036c0698095004100160a18001012a01940e28135013e052401386a1082603743cb87d30fae2074449944108b1000e0be81428003000c000800f00a1000e0018007001a057c01280c7000202ac014800101560094002802d0372082c08e402d801a057c00080ab004a110c20f802d002e34b466c8d2f16f218dc039402d82be00040558025015201fc0ec8005083e0864096830d06ba050c0388ef709ae200c5b4402981ea015c02993ca800b057c002402780b6061a012c18f030d008e0178186803f07540c3401d82ce061a00cd55d030d005e36481868023189c0c3400f81d2000424282af030d00360068011001e000493c87c318810036237800c80230004008846f010100460008081001e057c0028001031e1a0422a817b032a233c0a5803d0302050407a400f800602ac000400d830e001e14e80008007000424280808003000c00981450ae2031400280008007003c0cb818d014e003c0018197030e063403b800d000e026c2218011030a049a008c011002e065c001800f001a06340c380ad000e026c21d812d035616043ad821f0031001e006818d032e01fc00880ad035616040078003000e0d7c062817b0eb6087c00c8115009a01044669264803301e403e865f0046129c469400780ee005c0c68197030e01fc00781490286001c2af914b01aa03741fc804e8023065c066400d832e061c006829700a100360078003032e061c00b809900fe003c0018197030e01dc0c680170022009c0628019022a035400e869502e602c4006401d9212061a00cc011032e061c01381b5036e1c440d3800f00060824036816f1a121b0468540118eb6069c2c0800f0886177400881150752082401e80790cea006432f88d28033421c1c14011821210ec00780030372005a007c003032e01dc00b8113001e001400c8011003a01a400f80a502c9007e00c8077017900760c386c1015d004600c800f0222053c0858003032e061c03b818d002e007400f8253015201fc008835d043e1af43b28149028602dc066914b036a0374035804e803f005c0cb818d00ee04440ca8653030e0a6c0b9800d000e0f24361401d81f2007413980e0803b061c1298037200e09e40994019802e065c00181130216003c00280ad031a0134803819b05024f42008c07f06ba001c0a484510285003e08881970231000e0c681970006194c0c3860100ee005c0a2807f001a492c42088630d861a740b9400d8536050a001c197031a00340628195050a05ec007800507ee005c05480112b2603340bd8195050a082c874800301720b3ca7f81a11be5004603f85d701b6048c91c86e51dda082c00c400f801a001406283f7031a065c00b80a900fe003c2eb80470116065414294750022036c91c86e51dda006627082cf1c450046006804728ea186404585d7023e04ba007c00d018a05ea006c1970522061a003c69d02910016006808d000e020c00240099e2e033a003c00707a6003408180ef0009001e00680b50942001c21d8005020a032c08180c9001e00242bf804d035a413c93887d90022106c9bb4009801a02d42508007021a15fc21d85db000a041408180c9001e05340a780fb00321174230875529ca00c4026865f0bf60182003c00d02060014082800f000e00240a680a101d601740264009800a0034081904f000f02ac8fd4005800a00340818105004a003c004805124520074acc400580120144012800d020a040c064800f000e007c250802d03de4d7477f8029000900b6006801f0942002406c80330196032401685830b0249dc167813502d62cca00fc007003e003c315401f8012003400b80cb019204040e7808703a1001e004800d002e041406581030192003c2ef801f1d06001c0d18101039d007e0068009020a032c08180c9001e128402881a3155600b2004c00d01b200cc0828103001e08540048125200e00e2004c01f0bbe003400b800f020600cc06c8025020a08540048e8323e200d492a863f0bf2055201ac00d004a0414019933d030d00262ef8009008a08ac0a6817b022a04a480392650c8a499c3b9877900be058c1678b3d0aad007e0068103001e041410c8215004a00cc0c380d9002e00d4395801f0236049200fc01f07a60ba471481af266100d60a6817b022a193c2ed926724ca017400c8f170eaa058c0eb94e50b520f9c04b81a8805b1f649ae4025801e04440068033002e012c08580d9020a040c0bd814f029a0134803816d059e386c5d88d7318b201bc615400d801e002c006811102f6010c02481df0bb604ec0a6810b005a009402587550ade04c40c1834109f60592012c00f00160034088817b008600240a681df0bb604ec2508025000e042c089802d0d7208b404481ad009a08ac0b285831f4e073c0eb80cf03b2179401a809102f20d1425a91c4806b00d401d839101bd00ee2e190370fc21fb4305872102b100d61c88074801b002c01680aa8017003c0ef80350016018c007800d000e) (q (ReplayFast.packedGroup 4 0xc02a804f001605f2001c001002e0024027800300fe0034447881d00220524007c00b01ad000e3c68017001204d402787611dde006c38480130006223404988390322003a00bc009009e005c0a1401b80fe3bbc06d4001800a000200cc0d3013d000e39a8002802f503c0014015a11e000a009d02b0005004697c8002801f3dbc001400d9e92000a000c0010389002e14e8002800b0a6c001c005019e000400281c500160524209800d013e000c0c587430286009c84082950e12014400c80da801700040068005013e002c00180950156050c0e28f170cd6013a006cf9f0017033c002c2990007000c059800d000608c40a38005003e3eb4087801c800b066400680050016003c0018d208017000c005400f8762000c00781b9002e34ba007c003002a01441d881b900060034118820504f633aa006c0cf00063c5c7cf800f03660032007c001000604fc015807f038a3c5c0078661000200ac03f8f9f013e1d3402781c502864ebc717400f8002000c09f802b00fe3e7c04f874d1e2e013c0e2814301e203f47178051107a004419086110a12019c10c82171fc206dc0da89f70cca03fa006c0f701b5001e7d380ce800b004c061807e8007000400689e100060664924883b102e06940018585000a00340b289ef0046278a002c003001a) (ReplayFast.packedGroup 1 0xa00640008003001202ac0a181650a1e47fc41d8817000e000406a80e5002a0522004c00f0292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32840 : (runProg 6 (evenMask 217) (s32840,get4 s32840 0) p32840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R (R Z5156 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u104 Z1874 104),Z6969,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2628,(R (R Z7793 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z186,Z3875,Z186,Z186⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5755,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u104 Z2087 104),(R (R Z7201 u64 64) u128 128),(R u104 Z2087 104),(R u104 Z2087 104)⟩,Z2776⟩,⟨⟨Z380,Z4220,Z380,Z380⟩,⟨Z1407,Z6312,Z1407,Z1407⟩,⟨Z2242,(R Z7348 u16 16),Z2242,Z2242⟩,(R Z2996 u90 90)⟩,⟨⟨Z772,Z4793,Z772,Z772⟩,⟨Z1605,Z6784,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7527,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,Z7018,Z1962,Z1962⟩,⟨Z2669,(R (R Z7851 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),(R Z4004 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1213 24),Z5864,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7249,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u23 Z2807 23)⟩,⟨⟨(R u65 Z449 65),(R Z4500 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1448,Z6534,Z1448,Z1448⟩,⟨(R u107 Z2276 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5066 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6844,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z7600,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1109 24),(R (R Z5188 u14 14) u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u104 Z1984 104),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R u113 Z2712 113)⟩,⟨⟨Z285,(R (R Z4152 u14 14) u78 78),Z285,Z285⟩,⟨(R u26 Z1309 26),Z6048,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2200,(R (R Z7289 u64 64) u128 128),Z2200,Z2200⟩,(R u24 Z2853 24)⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1503 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2316 109),Z7418,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z933 u90 90),(R (R Z5085 u14 14) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1772,Z6907,Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5353 u27 27),Z1141,Z1141⟩,⟨(R u104 Z2032 104),(R Z7175 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2754⟩,⟨⟨Z328,(R (R Z4174 u14 14) u78 78),Z328,Z328⟩,⟨(R u26 Z1325 26),Z6218,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2225 43),(R Z7313 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u109 Z659 109),(R (R Z4752 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1537 26),Z6751,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2334 45),Z7457,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨(R u24 Z994 24),(R (R (R Z5130 u14 14) u27 27) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z6936,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7745,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5160 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1878,Z6990,Z1878,Z1878⟩,⟨Z2648,(R (R Z7811 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R Z191 u76 76),Z3881,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1164 23),Z5780,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 Z2091 104),Z7217,(R u104 Z2091 104),(R u104 Z2091 104)⟩,Z2781⟩,⟨⟨(R u104 Z386 104),Z4246,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1411,Z6334,Z1411,Z1411⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7357 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z776,Z4881,Z776,Z776⟩,⟨(R u93 Z1614 93),Z6793,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7545 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1097 24),(R (R Z5176 u14 14) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z1967 u40 40),(R (R Z7033 u64 64) u128 128),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2674⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨(R u24 Z1217 24),Z5964,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2155,Z7261,Z2155,Z2155⟩,Z2819⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z4508 u27 27),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1462 u76 76) u90 90),Z6586,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2300 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5070 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6862 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,(R (R Z5192 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1988,Z7134,Z1988,Z1988⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4160 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1313 26),Z6070,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2204,(R Z7294 u16 16),Z2204,Z2204⟩,(R u104 Z2872 104)⟩,⟨⟨(R u12 Z573 12),Z4648,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1509 93),Z6716,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2321 109),Z7434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z971,(R (R Z5092 u14 14) u78 78),Z971,Z971⟩,⟨Z1777,Z6913,Z1777,Z1777⟩,⟨(R u49 Z2529 49),Z7724,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3854,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1145 u88 88),Z5384,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2048,(R Z7180 u16 16),Z2048,Z2048⟩,Z2760⟩,⟨⟨(R Z347 u87 87),(R (R Z4178 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,(R Z6234 u16 16),Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R Z7318 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u26 Z2964 26)⟩,⟨⟨Z724,(R (R Z4759 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1554 93),(R Z6764 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2357 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z5134 u14 14) u27 27) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1847,Z6944,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7760,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R (R Z5164 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1887,Z6999,Z1887,Z1887⟩,⟨Z2654,(R (R Z7817 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5830,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u104 Z2095 104),Z7223,(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2785⟩,⟨⟨(R u104 Z394 104),(R Z4268 u27 27),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1426 26),(R (R Z6400 u64 64) u128 128),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2250 43),(R Z7362 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z823,Z4892,Z823,Z823⟩,⟨(R u24 Z1627 24),(R (R Z6805 u64 64) u128 128),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u104 Z2479 104),Z7578,(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5180 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u104 Z1973 104),Z7049,(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2678⟩,⟨⟨(R Z269 u14 14),(R (R Z4122 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1221 24),Z5994,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2178,(R (R Z7271 u64 64) u128 128),Z2178,Z2178⟩,(R Z2836 u87 87)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4568,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u93 Z1494 93),(R (R Z6600 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3080⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5076 u14 14) u27 27) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,(R (R Z6882 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z7623,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,Z5214,Z1127,Z1127⟩,⟨(R Z2017 u40 40),(R (R Z7151 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2731⟩,⟨⟨(R Z298 u78 78),(R (R Z4166 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1317 26),Z6096,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),(R Z7299 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4692,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1515 93),Z6726,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2325 109),Z7444,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z984 u87 87),(R (R Z5096 u14 14) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1781,(R Z6918 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3861,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z5499,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u104 Z2079 104),(R Z7186 u16 16),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2768⟩,⟨⟨(R Z351 u87 87),(R (R Z4182 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1392,(R Z6254 u16 16),Z1392,Z1392⟩,⟨(R u107 Z2234 107),(R Z7323 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2978⟩,⟨⟨(R Z748 u16 16),(R (R Z4763 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1580 23),(R Z6769 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2363 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1004,(R (R Z5148 u14 14) u78 78),Z1004,Z1004⟩,⟨(R Z1862 u40 40),Z6954,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2604 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R (R Z5168 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1930 109),Z7005,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2663,(R (R Z7845 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3979 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5854,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u104 Z2099 104),Z7244,(R u104 Z2099 104),(R u104 Z2099 104)⟩,Z2795⟩,⟨⟨(R u65 Z434 65),(R Z4480 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1432 12),Z6518,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2270 107),(R Z7368 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z827 u78 78),(R (R (R Z5061 u14 14) u27 27) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1652,Z6815,Z1652,Z1652⟩,⟨(R u49 Z2495 49),Z7593,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5184 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u104 Z1980 104),(R Z7057 u16 16),(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R u49 Z2686 49)⟩,⟨⟨(R Z273 u14 14),(R (R Z4132 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1293 93),(R Z6040 u16 16),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2196,Z7284,Z2196,Z2196⟩,Z2840⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4588,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u93 Z1498 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z7412,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3093⟩,⟨⟨Z925,(R (R Z5081 u14 14) u78 78),Z925,Z925⟩,⟨Z1755,(R Z6901 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z5271,Z1131,Z1131⟩,⟨Z2022,(R (R Z7171 u64 64) u128 128),Z2022,Z2022⟩,Z2748⟩,⟨⟨Z309,(R (R Z4170 u14 14) u78 78),Z309,Z309⟩,⟨(R u26 Z1321 26),(R Z6172 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2221 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1519,(R Z6732 u16 16),Z1519,Z1519⟩,⟨Z2329,Z7451,Z2329,Z2329⟩,(R u109 Z3145 109)⟩,⟨⟨Z989,(R (R Z5100 u14 14) u78 78),Z989,Z989⟩,⟨(R u107 Z1818 107),(R Z6928 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z7739,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z5678 u27 27),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u104 Z2083 104),Z7192,(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2772⟩,⟨⟨(R u24 Z356 24),(R (R Z4188 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1397,(R Z6280 u16 16),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z7330 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨Z756,(R (R Z4767 u14 14) u78 78),Z756,Z756⟩,⟨(R u93 Z1599 93),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3201⟩,⟨⟨(R u24 Z1008 24),(R (R Z5152 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1867,Z6962,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z7778,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5157 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u104 Z1875 104),(R (R Z6970 u64 64) u128 128),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2645,(R (R Z7795 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R Z188 u76 76),Z3876,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1159 23),Z5768,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z2088 104),Z7211,(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z2778⟩,⟨⟨Z381,Z4224,Z381,Z381⟩,⟨Z1408,Z6314,Z1408,Z1408⟩,⟨(R u43 Z2243 43),(R Z7351 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2997 u90 90)⟩,⟨⟨Z773,(R Z4848 u27 27),Z773,Z773⟩,⟨Z1608,Z6788,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7530 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R (R Z5173 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1964 u40 40),(R (R Z7021 u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2670,(R (R Z7852 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1214 24),Z5865,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7253,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2815⟩,⟨⟨Z455,(R Z4502 u27 27),Z455,Z455⟩,⟨Z1457,Z6552,Z1457,Z1457⟩,⟨(R Z2294 u76 76),(R Z7388 u16 16),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3067⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5067 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6847 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),Z7601,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1110 24),(R (R Z5189 u14 14) u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 Z1985 104),(R (R Z7094 u64 64) u128 128),(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z286,(R (R Z4156 u14 14) u78 78),Z286,Z286⟩,⟨(R u26 Z1310 26),Z6052,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2201,(R (R Z7291 u64 64) u128 128),Z2201,Z2201⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u107 Z557 107),Z4636,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1504 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2317 109),Z7419,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z934 u90 90),(R (R Z5086 u14 14) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1774,Z6908,Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z7708,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R Z5354 u27 27),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,(R Z7177 u16 16),Z2035,Z2035⟩,Z2757⟩,⟨⟨Z331,(R (R Z4175 u14 14) u78 78),Z331,Z331⟩,⟨(R u26 Z1326 26),Z6220,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2226 107),(R Z7315 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2958⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4753 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1543 u14 14) u29 29),Z6759,(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u45 Z2335 45),Z7459,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3176⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5131 u14 14) u27 27) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1837,Z6937,Z1837,Z1837⟩,⟨(R u113 Z2558 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z5161 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1879,(R (R Z6991 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2650,Z7813,Z2650,Z2650⟩⟩,⟨⟨(R Z192 u76 76),Z3882,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5786,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u104 Z2092 104),Z7218,(R u104 Z2092 104),(R u104 Z2092 104)⟩,Z2782⟩,⟨⟨(R u104 Z388 104),Z4248,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1412,Z6336,Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R Z7358 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3011 43)⟩,⟨⟨Z811,Z4887,Z811,Z811⟩,⟨Z1617,Z6796,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z7562,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1098 24),(R (R Z5177 u14 14) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1969 u40 40),(R (R Z7035 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2675⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨(R u24 Z1218 24),Z5972,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2175,Z7263,Z2175,Z2175⟩,Z2821⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4512 u27 27),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z6597 u64 64) u128 128),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2301 45),(R Z7392 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3076⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6868 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5196 u27 27),Z1114,Z1114⟩,⟨Z1989,(R (R Z7136 u64 64) u128 128),Z1989,Z1989⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4162 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1314 26),Z6072,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2205,(R Z7296 u16 16),Z2205,Z2205⟩,(R u104 Z2878 104)⟩,⟨⟨(R u12 Z579 12),Z4684,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1510 93),Z6717,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2322 109),Z7440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3105⟩,⟨⟨Z972,(R (R Z5093 u14 14) u78 78),Z972,Z972⟩,⟨Z1778,Z6915,Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3858,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1146,Z5411,Z1146,Z1146⟩,⟨(R u104 Z2076 104),(R Z7181 u16 16),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2762⟩,⟨⟨Z348,(R (R Z4179 u14 14) u78 78),Z348,Z348⟩,⟨Z1389,(R Z6236 u16 16),Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u26 Z2965 26)⟩,⟨⟨Z736,(R (R Z4760 u14 14) u78 78),Z736,Z736⟩,⟨Z1560,(R Z6765 u16 16),Z1560,Z1560⟩,⟨(R u109 Z2358 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z5135 u14 14) u27 27) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1853,(R (R Z6945 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R (R Z5165 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1892 45),(R (R Z7000 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,(R (R Z7829 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5841,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u104 Z2096 104),Z7225,(R u104 Z2096 104),(R u104 Z2096 104)⟩,Z2786⟩,⟨⟨(R u104 Z397 104),Z4280,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 (R u12 Z1427 12) 26),Z6436,(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7363 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4901,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u24 Z1630 24),Z6807,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R Z2484 u128 128),Z7584,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z5181 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1975,(R Z7053 u16 16),Z1975,Z1975⟩,Z2679⟩,⟨⟨Z270,(R (R Z4124 u14 14) u78 78),Z270,Z270⟩,⟨(R u24 Z1227 24),Z6012,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2179,Z7274,Z2179,Z2179⟩,(R Z2837 u87 87)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4576,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1495 93),Z6620,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),Z7401,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3082⟩,⟨⟨Z906,(R (R Z5078 u14 14) u78 78),Z906,Z906⟩,⟨Z1742,(R (R Z6883 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5215,Z1128,Z1128⟩,⟨(R Z2018 u40 40),(R (R Z7157 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2734⟩,⟨⟨(R Z299 u78 78),(R (R Z4167 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1318 26),(R (R Z6098 u64 64) u128 128),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2213 43),(R Z7302 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z589 12),Z4704,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1516 93),Z6727,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2326 109),Z7445,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z985 u87 87),(R (R Z5097 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1782,(R Z6919 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z5667 u27 27),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u104 Z2080 104),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2769⟩,⟨⟨(R Z352 u87 87),(R (R Z4183 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1393,(R Z6256 u16 16),Z1393,Z1393⟩,⟨(R u107 Z2235 107),(R Z7325 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2983⟩,⟨⟨(R Z749 u16 16),(R (R Z4764 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1581 23),(R Z6770 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2381 u78 78),(R (R Z7487 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3189⟩,⟨⟨Z1005,(R (R Z5149 u14 14) u78 78),Z1005,Z1005⟩,⟨(R Z1863 u40 40),(R (R Z6958 u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2605 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5169 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z7007,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,(R (R Z7847 u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3980 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5855,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u104 Z2100 104),Z7246,(R u104 Z2100 104),(R u104 Z2100 104)⟩,(R u23 Z2796 23)⟩,⟨⟨(R u65 Z437 65),(R Z4484 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1433 12),Z6520,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u107 Z2271 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z828 u76 76),(R (R Z5063 u14 14) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1654,(R (R Z6817 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u49 Z2505 49),Z7595,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1106 24),(R (R Z5185 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 Z1981 104),(R Z7058 u16 16),(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u49 Z2688 49)⟩,⟨⟨Z276,(R (R (R Z4142 u14 14) u27 27) u78 78),Z276,Z276⟩,⟨(R u93 Z1299 93),Z6042,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R (R Z7286 u64 64) u128 128),Z2197,Z2197⟩,Z2841⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4592,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u93 Z1499 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z7413,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3094⟩,⟨⟨(R Z930 u90 90),(R (R Z5082 u14 14) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1756,Z6902,Z1756,Z1756⟩,⟨Z2522,Z7693,Z2522,Z2522⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5296,Z1138,Z1138⟩,⟨(R u104 Z2025 104),(R (R Z7172 u64 64) u128 128),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z2749⟩,⟨⟨(R u23 Z310 23),(R (R Z4171 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1322 26),Z6198,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2222 43),(R Z7307 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 Z631 45),Z4724,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 Z1530 26),Z6745,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2330 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u24 Z990 24),(R (R Z5101 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u107 Z1819 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3489⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z5685 u27 27),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u104 Z2084 104),Z7193,(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2773⟩,⟨⟨(R u24 Z359 24),(R Z4206 u27 27),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1400,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2993⟩,⟨⟨Z758,(R Z4772 u27 27),Z758,Z758⟩,⟨(R u93 Z1601 93),Z6779,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7518,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3202⟩,⟨⟨Z1009,(R (R Z5153 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u104 Z1869 104),Z6964,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2616 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R (R Z5158 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u104 Z1876 104),Z6982,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2646,(R (R Z7796 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z189 u76 76),Z3878,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1160 23),Z5776,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2089 104),(R (R Z7214 u64 64) u128 128),(R u104 Z2089 104),(R u104 Z2089 104)⟩,Z2779⟩,⟨⟨(R u104 Z383 104),Z4232,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1409,Z6316,Z1409,Z1409⟩,⟨(R u43 Z2244 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2998 u90 90)⟩,⟨⟨Z774,Z4870,Z774,Z774⟩,⟨(R u93 Z1610 93),Z6789,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2435,Z7534,Z2435,Z2435⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨Z1095,(R (R Z5174 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1965 u40 40),(R (R Z7030 u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2671⟩,⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1215 24),Z5866,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7255,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2816⟩,⟨⟨Z459,(R Z4504 u27 27),Z459,Z459⟩,⟨(R (R Z1460 u76 76) u90 90),Z6556,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2297 45),(R Z7389 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z6855 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2510 113),Z7602,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),(R (R Z5190 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1986,Z7098,Z1986,Z1986⟩,(R u113 Z2714 113)⟩,⟨⟨Z289,(R (R Z4157 u14 14) u78 78),Z289,Z289⟩,⟨(R u26 Z1311 26),Z6066,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2202,(R (R Z7292 u64 64) u128 128),Z2202,Z2202⟩,Z2867⟩,⟨⟨(R u107 Z558 107),Z4640,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1506 93),Z6714,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2319 109),Z7421,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3102⟩,⟨⟨(R Z960 u27 27),(R (R Z5087 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1775,Z6910,Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3433⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R Z1143 u88 88),(R Z5362 u27 27),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,(R Z7178 u16 16),Z2038,Z2038⟩,Z2758⟩,⟨⟨Z335,(R (R Z4176 u14 14) u78 78),Z335,Z335⟩,⟨(R u26 Z1327 26),(R (R Z6230 u64 64) u128 128),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),(R Z7316 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u26 Z2959 26)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4756 u14 14) u27 27) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1547 93),Z6760,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2337 45),(R (R Z7460 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3178⟩,⟨⟨(R u24 Z996 24),(R (R (R Z5132 u14 14) u27 27) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1840,Z6939,Z1840,Z1840⟩,⟨Z2575,(R (R Z7753 u64 64) u128 128),Z2575,Z2575⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z5162 u14 14) u78 78),Z1031,Z1031⟩,⟨(R u104 Z1880 104),Z6992,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2651,(R (R Z7814 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R Z193 u76 76),Z3883,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5814,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u104 Z2093 104),Z7220,(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2783⟩,⟨⟨Z390,Z4252,Z390,Z390⟩,⟨Z1413,(R (R Z6346 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u43 Z2248 43),(R Z7359 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z812,Z4888,Z812,Z812⟩,⟨(R Z1623 u87 87),Z6798,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7563 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1099 24),(R (R Z5178 u14 14) u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u104 Z1970 104),(R (R Z7036 u64 64) u128 128),(R u104 Z1970 104),(R u104 Z1970 104)⟩,Z2676⟩,⟨⟨Z263,Z4044,Z263,Z263⟩,⟨(R u24 Z1219 24),Z5988,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2176,(R (R Z7264 u64 64) u128 128),Z2176,Z2176⟩,Z2834⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4556,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z6598 u64 64) u128 128),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2306 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5072 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6877 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z7614,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3352⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z1115,Z5203,Z1115,Z1115⟩,⟨Z1994,Z7140,Z1994,Z1994⟩,(R u113 Z2725 113)⟩,⟨⟨Z296,(R (R Z4164 u14 14) u78 78),Z296,Z296⟩,⟨(R u26 Z1315 26),Z6088,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2206,(R Z7297 u16 16),Z2206,Z2206⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4688,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1513 93),Z6718,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2323 109),Z7442,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z982,(R (R Z5094 u14 14) u78 78),Z982,Z982⟩,⟨Z1779,(R (R Z6916 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z7727,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3859,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1147 u88 88),Z5483,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2077 104),(R Z7183 u16 16),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2763⟩,⟨⟨(R Z349 u87 87),(R (R Z4180 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1390,(R Z6250 u16 16),Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R Z7321 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2973⟩,⟨⟨(R Z746 u16 16),(R (R Z4761 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z6766 u16 16),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2360 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u24 Z1002 24),(R (R (R Z5136 u14 14) u27 27) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1858 u40 40),Z6949,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2602 113),Z7763,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),(R (R Z5166 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1918 109),Z7002,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,(R (R Z7831 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z3977 u14 14) u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z5843,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u104 Z2097 104),(R (R Z7226 u64 64) u128 128),(R u104 Z2097 104),(R u104 Z2097 104)⟩,Z2787⟩,⟨⟨(R Z400 u88 88),Z4312,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R (R Z6446 u64 64) u128 128),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7365 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5057 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u24 Z1636 24),Z6810,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u49 Z2490 49),Z7586,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,(R (R Z5182 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1976,(R Z7054 u16 16),Z1976,Z1976⟩,Z2680⟩,⟨⟨(R Z271 u14 14),(R (R Z4126 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1254,(R (R Z6028 u64 64) u128 128),Z1254,Z1254⟩,⟨Z2192,(R (R Z7277 u64 64) u128 128),Z2192,Z2192⟩,(R Z2838 u87 87)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4580,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1496 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),Z7406,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3087⟩,⟨⟨Z921,(R (R Z5079 u14 14) u78 78),Z921,Z921⟩,⟨Z1743,(R Z6885 u16 16),Z1743,Z1743⟩,⟨(R u113 Z2518 113),Z7628,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨(R Z2020 u40 40),(R (R Z7166 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2742⟩,⟨⟨Z300,(R (R Z4168 u14 14) u78 78),Z300,Z300⟩,⟨(R u26 Z1319 26),(R (R Z6100 u64 64) u128 128),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2214 43),(R Z7303 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4708,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1517 93),Z6729,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2327 109),Z7448,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z986,(R (R Z5098 u14 14) u78 78),Z986,Z986⟩,⟨(R u43 Z1789 43),(R Z6923 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3863,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z5669 u27 27),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u104 Z2081 104),Z7189,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2770⟩,⟨⟨Z353,(R (R Z4184 u14 14) u78 78),Z353,Z353⟩,⟨Z1394,(R Z6258 u16 16),Z1394,Z1394⟩,⟨(R u107 Z2236 107),(R Z7327 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2984⟩,⟨⟨Z750,(R (R Z4765 u14 14) u78 78),Z750,Z750⟩,⟨Z1582,(R Z6774 u16 16),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3191⟩,⟨⟨(R u24 Z1006 24),(R (R Z5150 u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1864 104),Z6960,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2612 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1067 u29 29),(R (R Z5170 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1939,(R (R Z7008 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2665,(R (R Z7848 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z5857,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u104 Z2101 104),(R (R Z7247 u64 64) u128 128),(R u104 Z2101 104),(R u104 Z2101 104)⟩,(R u23 Z2797 23)⟩,⟨⟨(R u65 Z440 65),(R Z4492 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,(R (R Z6530 u64 64) u128 128),Z1444,Z1444⟩,⟨(R u107 Z2273 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5064 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1657,Z6835,Z1657,Z1657⟩,⟨(R u113 Z2506 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1107 24),(R (R Z5186 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1982 104),(R Z7063 u16 16),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u49 Z2694 49)⟩,⟨⟨Z277,(R (R (R Z4144 u14 14) u27 27) u78 78),Z277,Z277⟩,⟨(R Z1304 u90 90),Z6044,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2198,Z7287,Z2198,Z2198⟩,(R u24 Z2844 24)⟩,⟨⟨(R u107 Z551 107),Z4612,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1500 93),(R (R Z6706 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2314 109),Z7414,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3098⟩,⟨⟨(R Z931 u90 90),(R (R Z5083 u14 14) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1768,Z6904,Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z7695,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R u104 Z2026 104),(R Z7173 u16 16),(R u104 Z2026 104),(R u104 Z2026 104)⟩,Z2750⟩,⟨⟨(R u23 Z320 23),(R (R Z4172 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1323 26),Z6208,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2223 43),(R Z7310 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2942⟩,⟨⟨(R u45 Z633 45),Z4732,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1532 26),(R (R Z6747 u64 64) u128 128),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2331 45),Z7454,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z992,(R (R (R Z5128 u14 14) u27 27) u78 78),Z992,Z992⟩,⟨(R u107 Z1827 107),Z6933,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),Z7743,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3491⟩⟩,⟨⟨⟨Z179,Z3873,Z179,Z179⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z5691 u27 27),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u104 Z2085 104),Z7198,(R u104 Z2085 104),(R u104 Z2085 104)⟩,Z2774⟩,⟨⟨(R u24 Z365 24),(R Z4208 u27 27),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1401,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1401,Z1401⟩,⟨(R u107 Z2240 107),(R Z7343 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z762,Z4774,Z762,Z762⟩,⟨(R u93 Z1602 93),Z6780,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7521 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3203⟩,⟨⟨Z1017,(R (R Z5154 u14 14) u78 78),Z1017,Z1017⟩,⟨(R u104 Z1870 104),Z6966,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2617 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5159 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1877,Z6988,Z1877,Z1877⟩,⟨Z2647,Z7810,Z2647,Z2647⟩⟩,⟨⟨Z190,Z3880,Z190,Z190⟩,⟨(R u23 Z1161 23),Z5777,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z2090 104),Z7216,(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z2780⟩,⟨⟨Z384,Z4240,Z384,Z384⟩,⟨Z1410,Z6332,Z1410,Z1410⟩,⟨(R u43 Z2245 43),(R Z7355 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2999⟩,⟨⟨Z775,Z4874,Z775,Z775⟩,⟨(R u93 Z1611 93),(R (R Z6792 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1096 24),(R (R Z5175 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1966 u40 40),Z7032,(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2672⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1216 24),Z5869,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7256 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2818⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R Z4506 u27 27),(R u26 (R u12 Z462 12) 26),(R u26 (R u12 Z462 12) 26)⟩,⟨(R Z1461 u90 90),(R (R Z6568 u64 64) u128 128),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2299 45),(R Z7390 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5069 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1677 u88 88) u128 128),Z6860,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),Z7603,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1112,(R (R Z5191 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1987,(R (R Z7106 u64 64) u128 128),Z1987,Z1987⟩,(R u113 Z2718 113)⟩,⟨⟨Z292,(R (R Z4159 u14 14) u78 78),Z292,Z292⟩,⟨(R u26 Z1312 26),Z6068,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2203,(R Z7293 u16 16),Z2203,Z2203⟩,(R u104 Z2869 104)⟩,⟨⟨(R Z559 u76 76),Z4644,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1507 93),(R Z6715 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2320 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z970,(R (R (R Z5090 u14 14) u27 27) u78 78),Z970,Z970⟩,⟨Z1776,Z6912,Z1776,Z1776⟩,⟨(R u49 Z2528 49),Z7723,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R Z1144 u88 88),Z5379,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R Z7179 u16 16),Z2041,Z2041⟩,Z2759⟩,⟨⟨Z344,(R (R Z4177 u14 14) u78 78),Z344,Z344⟩,⟨Z1387,(R (R Z6232 u64 64) u128 128),Z1387,Z1387⟩,⟨(R u107 Z2228 107),(R Z7317 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4758 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1549 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2356 109),Z7463,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z999,(R (R (R Z5133 u14 14) u27 27) u78 78),Z999,Z999⟩,⟨Z1841,Z6942,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z7759,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R (R Z5163 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u104 Z1882 104),Z6997,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2653,(R (R Z7816 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5828,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u104 Z2094 104),Z7222,(R u104 Z2094 104),(R u104 Z2094 104)⟩,Z2784⟩,⟨⟨(R u104 Z392 104),(R Z4266 u27 27),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R (R Z6348 u64 64) u128 128),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z813,Z4891,Z813,Z813⟩,⟨Z1625,Z6801,Z1625,Z1625⟩,⟨(R u104 Z2476 104),(R (R Z7566 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R (R Z5179 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u104 Z1972 104),(R Z7037 u16 16),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2677⟩,⟨⟨(R Z268 u14 14),Z4048,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1220 24),Z5992,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2177,Z7268,Z2177,Z2177⟩,(R Z2835 u87 87)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4560,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1493 93),(R (R Z6599 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z883,(R (R Z5073 u14 14) u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6880 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1126,(R Z5210 u27 27),Z1126,Z1126⟩,⟨Z1996,(R (R Z7144 u64 64) u128 128),Z1996,Z1996⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4165 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1316 26),Z6094,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2211 43),(R Z7298 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2893⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4690,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1514 93),Z6720,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2324 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z983 u87 87),(R (R Z5095 u14 14) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1780,(R Z6917 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z7728,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3860,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5494,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u104 Z2078 104),(R Z7184 u16 16),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2764⟩,⟨⟨(R Z350 u87 87),(R (R Z4181 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1391,(R Z6252 u16 16),Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R Z7322 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2975⟩,⟨⟨(R Z747 u16 16),(R (R Z4762 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R Z6768 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2361 109),Z7484,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3183⟩,⟨⟨Z1003,(R (R (R Z5137 u14 14) u27 27) u78 78),Z1003,Z1003⟩,⟨(R Z1859 u40 40),Z6952,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2603 113),Z7764,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R (R Z5167 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1924 109),Z7004,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R (R Z7832 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z3978 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5846,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u104 Z2098 104),Z7238,(R u104 Z2098 104),(R u104 Z2098 104)⟩,Z2789⟩,⟨⟨(R u1 Z423 1),(R Z4476 u27 27),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u12 Z1430 12),(R (R Z6448 u64 64) u128 128),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2269 107),(R Z7366 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5058 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6814,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R (R Z5183 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1979,(R Z7055 u16 16),Z1979,Z1979⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z272 u14 14),(R (R Z4128 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1292 93),(R Z6038 u16 16),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2195,Z7283,Z2195,Z2195⟩,(R Z2839 u87 87)⟩,⟨⟨Z512,Z4584,Z512,Z512⟩,⟨(R u93 Z1497 93),(R (R Z6652 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2311 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3092⟩,⟨⟨Z922,(R (R Z5080 u14 14) u78 78),Z922,Z922⟩,⟨Z1754,(R (R Z6900 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,Z5270,Z1130,Z1130⟩,⟨(R Z2021 u40 40),(R (R Z7169 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2746⟩,⟨⟨(R u23 Z308 23),(R (R Z4169 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1320 26),(R Z6170 u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2216 43),(R Z7305 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4712,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1518 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2328 109),Z7449,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z988 u87 87),(R (R Z5099 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R Z6927 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),Z7737,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3467⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z5670 u27 27),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u104 Z2082 104),Z7191,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2771⟩,⟨⟨Z354,(R (R Z4186 u14 14) u78 78),Z354,Z354⟩,⟨Z1395,(R Z6260 u16 16),Z1395,Z1395⟩,⟨(R u107 Z2237 107),(R Z7328 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2986⟩,⟨⟨Z755,(R (R Z4766 u14 14) u78 78),Z755,Z755⟩,⟨(R u23 Z1592 23),(R Z6777 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7497,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3193⟩,⟨⟨(R u24 Z1007 24),(R (R Z5151 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1866,Z6961,Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R (R Z5171 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R (R Z7015 u64 64) u128 128),Z1943,Z1943⟩,⟨Z2668,(R (R Z7850 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3988,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1212 24),Z5858,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7248,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u23 Z2802 23)⟩,⟨⟨(R u65 Z446 65),(R Z4496 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1446,(R (R Z6532 u64 64) u128 128),Z1446,Z1446⟩,⟨(R u107 Z2274 107),(R Z7378 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5065 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1663,Z6843,Z1663,Z1663⟩,⟨(R u113 Z2507 113),Z7598,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1108 24),(R (R Z5187 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1983 104),(R Z7065 u16 16),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z283,(R (R Z4150 u14 14) u78 78),Z283,Z283⟩,⟨(R u26 Z1308 26),Z6046,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2199,Z7288,Z2199,Z2199⟩,(R u24 Z2847 24)⟩,⟨⟨(R u107 Z554 107),Z4616,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1501 93),(R (R Z6708 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2315 109),Z7416,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z932,(R (R Z5084 u14 14) u78 78),Z932,Z932⟩,⟨Z1771,Z6906,Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5306,Z1140,Z1140⟩,⟨(R u104 Z2028 104),(R Z7174 u16 16),(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2751⟩,⟨⟨Z322,(R (R Z4173 u14 14) u78 78),Z322,Z322⟩,⟨(R u26 Z1324 26),Z6216,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2224 43),(R Z7311 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2946⟩,⟨⟨(R u109 Z657 109),(R (R Z4751 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1534,(R Z6748 u16 16),Z1534,Z1534⟩,⟨(R u45 Z2332 45),Z7456,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z993,(R (R (R Z5129 u14 14) u27 27) u78 78),Z993,Z993⟩,⟨(R u107 Z1830 107),Z6935,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),Z7744,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3495⟩⟩,⟨⟨⟨Z180,Z3874,Z180,Z180⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z5693 u27 27),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u104 Z2086 104),Z7200,(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z2775⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4216,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1403,Z6300,Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R Z7344 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z2995 u90 90)⟩,⟨⟨Z767,Z4782,Z767,Z767⟩,⟨Z1604,Z6783,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7526,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3204⟩,⟨⟨Z1018,(R (R Z5155 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1873,Z6967,Z1873,Z1873⟩,⟨Z2626,Z7792,Z2626,Z2626⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32840 ok32840)
