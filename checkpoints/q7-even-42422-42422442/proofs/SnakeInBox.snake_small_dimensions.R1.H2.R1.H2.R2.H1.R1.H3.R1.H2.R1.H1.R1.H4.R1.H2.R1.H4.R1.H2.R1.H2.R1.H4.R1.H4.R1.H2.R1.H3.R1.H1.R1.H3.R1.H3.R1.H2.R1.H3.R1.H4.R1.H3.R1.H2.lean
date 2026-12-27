import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s15221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 950373882530496562) (lf 90117) (lf 90117)) (lf 532529) (lf 14832804045) (lf 918813493921529872)) (node (node (lf 10403045515) (lf 828750301762093068) (lf 10403045515) (lf 10403045515)) (lf 4362510365) (lf 15906726059) (lf 116553870213148)) (node (node (lf 29139004497941) (lf 1098975076840013872) (lf 29139004497941) (lf 29139004497941)) (lf 15772262603) (lf 3252619) (lf 116556688949312)) (node (node (lf 99517413499013) (lf 15570698288) (lf 99517413499013) (lf 99517413499013)) (lf 9003002018649834406036) (lf 3375457) (lf 122606687879206))) (node (node (node (lf 1409392645) (lf 14966784056) (lf 1409392645) (lf 1409392645)) (lf 7852171315) (lf 1892581) (lf 83569326391320)) (node (node (lf 918828891447050372) (lf 738678309751390228) (lf 918828891447050372) (lf 918828891447050372)) (lf 117111747322053) (lf 16040943823) (lf 98960341893150)) (node (node (lf 954862087049461892) (lf 1071971071261786192) (lf 954862087049461892) (lf 954862087049461892)) (lf 8117504253868195217548) (lf 3375385) (lf 950357387037261832)) (node (node (lf 3288637449) (lf 15839592556) (lf 3288637449) (lf 3288637449)) (lf 1728711) (lf 3506545) (lf 1826976))) (node (node (node (lf 7231862348606289805445) (lf 720652915320127496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 134702322458773) (lf 7852564549) (lf 4295213084)) (node (node (lf 44531361882121) (lf 134150351650836) (lf 44531361882121) (lf 44531361882121)) (lf 15503843527) (lf 7852433461) (lf 954875282731991116)) (node (node (lf 119307817394325) (lf 7674674287159932289060) (lf 119307817394325) (lf 119307817394325)) (lf 53331750395977) (lf 3244331) (lf 1071972719187050508)) (node (lf 95119232770189) (lf 729161) (lf 3473791) (lf 950360687585460262))) (node (node (node (lf 110511187370117) (lf 1044925282630533128) (lf 110511187370117) (lf 110511187370117)) (lf 1107986675349635222) (lf 16577798375) (lf 98960341893148)) (node (node (lf 97317584773257) (lf 936839992696242214) (lf 97317584773257) (lf 97317584773257)) (lf 128107668906181) (lf 206715971371064) (lf 109959619084346)) (node (node (lf 10551960965571011592206) (lf 7674638261661448142890) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 114912791167120) (lf 3227973) (lf 1004393986301149204)) (node (lf 1450151) (lf 1827019) (lf 10939269178) (lf 1004400585250062384)))) (node (node (node (node (lf 1138821) (lf 1071972721737187378) (lf 1138821) (lf 1138821)) (lf 11289668610479358230546) (lf 778319) (lf 79171280175120)) (node (node (lf 7453250302387237781643) (lf 7674638245168773726220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 173727132581916) (lf 15772246187) (lf 954873077803057180)) (node (node (lf 83418980840616371454885892) (lf 1071954578587369522) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1679437) (lf 3227913) (lf 927851480844189768)) (node (node (lf 1026919682161262724) (lf 8707746009480191049784) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 974937) (lf 3490145) (lf 116010423418930))) (node (node (node (lf 4630683653) (lf 127557510496336) (lf 4630683653) (lf 4630683653)) (lf 7852204085) (lf 1876131) (lf 83567179153432)) (node (node (lf 9731956871) (lf 828750302298963988) (lf 9731956871) (lf 9731956871)) (lf 117111747289221) (lf 7449976881) (lf 109955995140126)) (node (node (lf 10268893319) (lf 130857454272622) (lf 10268893319) (lf 10268893319)) (lf 8707854109071898083468) (lf 3359007) (lf 1062965519663857672)) (node (lf 1333096279248764936) (lf 2023647) (lf 3408249) (lf 950360687451242532))) (node (node (node (lf 13355786375) (lf 720657313366704136) (lf 13355786375) (lf 13355786375)) (lf 1098979476296204436) (lf 16443580645) (lf 116553869934620)) (node (node (lf 79724190736521) (lf 828752502127525924) (lf 79724190736521) (lf 79724190736521)) (lf 12101460473106039095364) (lf 16443547861) (lf 98964502691892)) (node (node (lf 6789122479188201341064) (lf 1044949473765752868) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 53331750395921) (lf 3162419) (lf 116009215311886)) (node (lf 130304007577765) (lf 14564270233) (lf 11544059932) (lf 950373881725190182))) (node (node (node (lf 900799099506311300) (lf 1044931879700398088) (lf 900799099506311300) (lf 900799099506311300)) (lf 466997) (lf 16577781927) (lf 98962489376796)) (node (node (lf 6493974569610265067656) (lf 1098969579281874982) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 119311039013001) (lf 2056427) (lf 116554675683386)) (node (node (lf 1319056) (lf 1044932981896396848) (lf 1319056) (lf 1319056)) (lf 1728707) (lf 3424585) (lf 950360686377500692)) (node (lf 1958065) (lf 2056403) (lf 10939531328) (lf 1004410480854859824)))) (node (node (node (node (lf 1138823) (lf 1004410481391730744) (lf 1138823) (lf 1138823)) (lf 16308936883) (lf 12986944728738600517712) (lf 7600977371862391160848)) (node (node (lf 9887797105876965343236) (lf 8707691942095406694412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1614019) (lf 15906726093) (lf 954875276826345500)) (node (node (lf 117110136283283) (lf 127555698163768) (lf 117110136283283) (lf 117110136283283)) (lf 59928551661581) (lf 3293453) (lf 950340894362599432)) (node (node (lf 1892519) (lf 114361557975096) (lf 1892519) (lf 1892519)) (lf 974919) (lf 3342691) (lf 116011631378500))) (node (node (node (lf 11074084997) (lf 14966980688) (lf 11074084997) (lf 11074084997)) (lf 101716973740197) (lf 1892515) (lf 918817891968090136)) (node (node (lf 1187857) (lf 10738630676) (lf 1187857) (lf 1187857)) (lf 8412634141899923931268) (lf 202317522141232) (lf 6442975262)) (node (node (lf 1253401) (lf 15839002732) (lf 1253401) (lf 1253401)) (lf 8781650092566125265038) (lf 3227941) (lf 116009215295500)) (node (lf 1342130965958639626) (lf 9076798002143725928598) (lf 3506553) (lf 127557510135844))) (node (node (node (lf 1677860873) (lf 792721504474628104) (lf 1677860873) (lf 1677860873)) (lf 1515687) (lf 15906676933) (lf 11543248924)) (node (node (lf 114908697059465) (lf 1071946882005975076) (lf 114908697059465) (lf 114908697059465)) (lf 12101460473106039078920) (lf 2023543) (lf 98964502741044)) (node (node (lf 7969822190145161576584) (lf 15570599972) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 5436416017) (lf 3277117) (lf 950360685974847502)) (node (lf 1062946280693907620) (lf 1007691) (lf 13086752796) (lf 1098994318696153126))) (node (node (node (lf 1138699) (lf 114358336749576) (lf 1138699) (lf 1138699)) (lf 4362543129) (lf 15638249700) (lf 112155286781980)) (node (node (lf 7674638256168252833928) (lf 11409817642) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7969930299079227113608) (lf 16779149532) (lf 109957605818432)) (node (node (lf 352291) (lf 8781478938181588418608) (lf 352291) (lf 352291)) (lf 64327135043605) (lf 3359055) (lf 127557510004756)) (node (lf 1958059) (lf 2056347) (lf 79168729743376) (lf 1071972721602969648)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062965522885083192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3825639475) (lf 876645) (lf 83567178907672)) (node (node (lf 95117487743109) (lf 801728704132038670) (lf 95117487743109) (lf 95117487743109)) (lf 46734412161093) (lf 15906480301) (lf 113256140750876)) (node (node (lf 117110136283269) (lf 936856485370658884) (lf 117110136283269) (lf 117110136283269)) (lf 130306155323589) (lf 3178773) (lf 950350789967396872)) (node (node (lf 3825606695) (lf 1062977069367787600) (lf 3825606695) (lf 3825606695)) (lf 1827033) (lf 3285391) (lf 15571083424))) (node (node (node (lf 13221601413) (lf 1900767) (lf 13221601413) (lf 13221601413)) (lf 134702322573477) (lf 8929278100447367282850) (lf 954846690329395224)) (node (node (lf 26939175854089) (lf 97866467393556) (lf 26939175854089) (lf 26939175854089)) (lf 5302198343) (lf 16443662515) (lf 11543511098)) (node (node (lf 10330573028832560988168) (lf 7674638258362913259556) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 53331750412361) (lf 3227943) (lf 950360685840629772)) (node (lf 15772000427) (lf 5973385241) (lf 3359103) (lf 14161313828))) (node (node (node (lf 84122371432583) (lf 127554087354376) (lf 84122371432583) (lf 84122371432583)) (lf 16577405095) (lf 15369543845) (lf 116559775957020)) (node (node (lf 114908697043081) (lf 792724804620124198) (lf 114908697043081) (lf 114908697043081)) (lf 114912455614601) (lf 206716105818200) (lf 116553870213178)) (node (node (lf 3959676955) (lf 1044936279760240678) (lf 3959676955) (lf 3959676955)) (lf 114912858284177) (lf 3506497) (lf 116009215361044)) (node (lf 11879669927) (lf 1810643) (lf 13087260700) (lf 1004399485335765034))) (node (node (node (lf 9597722763) (lf 7674485122781442850828) (lf 9597722763) (lf 9597722763)) (lf 3959840811) (lf 7449976939) (lf 8456192028)) (node (node (lf 12013723795) (lf 936845490254381104) (lf 12013723795) (lf 12013723795)) (lf 8560262142083443753096) (lf 1720444884832141406) (lf 112156629106752)) (node (node (lf 1400995) (lf 114361021104176) (lf 1400995) (lf 1400995)) (lf 134704738771141) (lf 3424597) (lf 1098994317488193556)) (node (lf 1958031) (lf 6510321693) (lf 79171279880208) (lf 14161412144))))) (node (node (node (node (node (lf 155655) (lf 127557510250546) (lf 155655) (lf 155655)) (lf 401425) (lf 1810645) (lf 954842291477364752)) (node (node (lf 11476787339) (lf 882793497290637324) (lf 11476787339) (lf 11476787339)) (lf 1423172670513905692) (lf 16846282987) (lf 6442975260)) (node (node (lf 46731190542357) (lf 828760198708920370) (lf 46731190542357) (lf 46731190542357)) (lf 13758980235) (lf 3285391) (lf 8456503360)) (node (node (lf 125906229502117) (lf 1044936280565547058) (lf 125906229502117) (lf 125906229502117)) (lf 9002984002601856041108) (lf 3408225) (lf 122606956314666))) (node (node (node (lf 2483134469) (lf 950373883738456132) (lf 2483134469) (lf 2483134469)) (lf 64324987412501) (lf 1925349) (lf 83567178924056)) (node (node (lf 1171471) (lf 747685509006147604) (lf 1171471) (lf 1171471)) (lf 125907840344261) (lf 16040911055) (lf 4295442462)) (node (node (lf 954862087250813060) (lf 1098992669026058320) (lf 954862087250813060) (lf 954862087250813060)) (lf 8707800064226900869260) (lf 3424537) (lf 950360685572194312)) (node (node (lf 3825508361) (lf 15973810286) (lf 3825508361) (lf 3825508361)) (lf 2023635) (lf 3178869) (lf 1004393987374891044))) (node (node (node (lf 9597689991) (lf 6493884492663606050824) (lf 9597689991) (lf 9597689991)) (lf 828761849185206420) (lf 7852564517) (lf 109955994861596)) (node (node (lf 44533509398541) (lf 747687708834709540) (lf 44533509398541) (lf 44533509398541)) (lf 13893165191) (lf 13724904574675183108148) (lf 98960341942324)) (node (node (lf 101715094446217) (lf 1044936279626022948) (lf 101715094446217) (lf 101715094446217)) (lf 5436448841) (lf 3260715) (lf 1098994316951322636)) (node (lf 130303739125925) (lf 729113) (lf 3506559) (lf 1004403883113906214))) (node (node (node (lf 110511187435657) (lf 90169080578056) (lf 110511187435657) (lf 110511187435657)) (lf 1515577) (lf 15638257863) (lf 900818886352863260)) (node (node (lf 114909770817673) (lf 127554490204198) (lf 114909770817673) (lf 114909770817673)) (lf 119310502109321) (lf 2056315) (lf 927853678659469370)) (node (node (lf 1288081172555055126) (lf 1044936280028676138) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 114912656949392) (lf 3260741) (lf 950356288330924052)) (node (lf 11879637135) (lf 2056415) (lf 13086752826) (lf 950360688256548912)))) (node (node (node (node (lf 1204357) (lf 1098994319501459506) (lf 1204357) (lf 1204357)) (lf 11289920815357093109794) (lf 1040479) (lf 79173293441040)) (node (node (lf 1155085) (lf 7231952416195958210572) (lf 1155085) (lf 1155085)) (lf 4362543153) (lf 9224444023324234301610) (lf 109957605818396)) (node (node (lf 83418980840616371656237060) (lf 1098976176351641650) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 59928820162629) (lf 3178765) (lf 927853679867445324)) (node (node (lf 1368103) (lf 1044949475107930168) (lf 1368103) (lf 1368103)) (lf 729111) (lf 3514795) (lf 122607493185586))) (node (node (node (lf 4630814725) (lf 1062965524495695952) (lf 4630814725) (lf 4630814725)) (lf 3557072917) (lf 1925351) (lf 900803493190123544)) (node (node (lf 13892722831) (lf 936836693356052500) (lf 13892722831) (lf 13892722831)) (lf 125908377182341) (lf 7449747505) (lf 112155286831134)) (node (node (lf 1253527) (lf 134155989155956) (lf 1253527) (lf 1253527)) (lf 100949364644900102929465414) (lf 3490079) (lf 14161084424)) (node (lf 1400875) (lf 1826967) (lf 3424633) (lf 1004403882979688484))) (node (node (node (lf 11208351879) (lf 738678308946083848) (lf 11208351879) (lf 11208351879)) (lf 1515699) (lf 15638241477) (lf 6442696732)) (node (node (lf 88520417992845) (lf 936838893184614436) (lf 88520417992845) (lf 88520417992845)) (lf 12101424440460528091144) (lf 16443547829) (lf 900818886352961588)) (node (node (lf 7969714099905612644488) (lf 8707800041680603316260) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 5436448785) (lf 3227955) (lf 950356287928270862)) (node (lf 130304007577741) (lf 761931) (lf 98966985670684) (lf 127557510152230))) (node (node (node (lf 900803497552822404) (lf 96766150443016) (lf 900803497552822404) (lf 900803497552822404)) (lf 3825639449) (lf 15503777959) (lf 98964502642716)) (node (node (lf 7674566190327676371080) (lf 792727003643379754) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 128107132035209) (lf 16846332141) (lf 116556688949306)) (node (node (lf 10805772432) (lf 7674674293757002055728) (lf 10805772432) (lf 10805772432)) (lf 1990867) (lf 3457353) (lf 1004403881905946644)) (node (lf 16040468623) (lf 1728667) (lf 13087014976) (lf 950373882396278832)))) (node (node (node (node (lf 1204359) (lf 950373882933149752) (lf 1204359) (lf 1204359)) (lf 16308920467) (lf 12986944728738600517712) (lf 83564897206296)) (node (node (lf 9887797112474035109892) (lf 7674728317161321299980) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1630403) (lf 15906726061) (lf 112156629106716)) (node (node (lf 99516071190661) (lf 1071957877122252856) (lf 99516071190661) (lf 99516071190661)) (lf 100344827885064449117683724) (lf 3326221) (lf 116009215262728)) (node (node (lf 3288653861) (lf 15570763832) (lf 3288653861) (lf 3288653861)) (lf 581655) (lf 3178861) (lf 116012436684880))) (node (node (node (lf 13221568645) (lf 129757943062636) (lf 13221568645) (lf 13221568645)) (lf 101716973740181) (lf 1925283) (lf 927825091357048856)) (node (node (lf 9346855575561) (lf 7674584206371291693076) (lf 9346855575561) (lf 9346855575561)) (lf 8412670170696942895236) (lf 202317387923504) (lf 8456241182)) (node (node (lf 31337759285257) (lf 15973220462) (lf 31337759285257) (lf 31337759285257)) (lf 8781650092016033906830) (lf 3260709) (lf 950350790235832332)) (node (lf 10994736881380117200906) (lf 6510288981) (lf 3539321) (lf 127558315442212))) (node (node (node (lf 40133852274697) (lf 801728703729385480) (lf 40133852274697) (lf 40133852274697)) (lf 1515671) (lf 15906676901) (lf 109962706092060)) (node (node (lf 114909770817679) (lf 1098968479770247204) (lf 114909770817679) (lf 114909770817679)) (lf 128106595147973) (lf 1040503) (lf 109955995140154)) (node (node (lf 7969822190145161560200) (lf 134151425392676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 6510223377) (lf 3350935) (lf 127557509955598)) (node (lf 1062946280693907596) (lf 1007643) (lf 112161125400604) (lf 1099000915765919782))) (node (node (node (lf 1006739467) (lf 15570370568) (lf 1006739467) (lf 1006739467)) (lf 466969) (lf 128108541542600) (lf 113254932627484)) (node (node (lf 3422724115) (lf 801737501433020464) (lf 3422724115) (lf 3422724115)) (lf 8560226109437932765320) (lf 137455329968348) (lf 109959619084352)) (node (node (lf 417827) (lf 101166881374256) (lf 417827) (lf 417827)) (lf 102762974726248130400632900) (lf 3457359) (lf 127558315311124)) (node (lf 16040419471) (lf 9224371956932425629850) (lf 79169132396560) (lf 1071979318672736304)))) (node (node (node (node (lf 872488965) (lf 1071972722139840568) (lf 872488965) (lf 872488965)) (lf 31339638579221) (lf 942183) (lf 900803493189877784)) (node (node (lf 112711552868493) (lf 828750301896310798) (lf 112711552868493) (lf 112711552868493)) (lf 97926681079912863791333380) (lf 1067481769849749676) (lf 116556688949276)) (node (node (lf 810731505810817156) (lf 127556503470148) (lf 810731505810817156) (lf 810731505810817156)) (lf 114912724033677) (lf 3227925) (lf 1004393985495842824)) (node (node (lf 3288653833) (lf 1071984268622544976) (lf 3288653833) (lf 3288653833)) (lf 1777863) (lf 3441009) (lf 129756533358700))) (node (node (node (lf 11074183301) (lf 1099008065611399276) (lf 11074183301) (lf 11074183301)) (lf 134702322573461) (lf 7852630117) (lf 11542970396)) (node (node (lf 44531361898505) (lf 7674674278363839266836) (lf 44531361898505) (lf 44531361898505)) (lf 13893181639) (lf 16846315699) (lf 11543756858)) (node (node (lf 101715094462601) (lf 1044931881579446308) (lf 101715094462601) (lf 101715094462601)) (lf 5436465225) (lf 3424553) (lf 950367282910494732)) (node (lf 97318390292645) (lf 6510288969) (lf 3383707) (lf 14966620196))) (node (node (node (lf 110510650499207) (lf 1062937482117349384) (lf 110510650499207) (lf 110510650499207)) (lf 1466535) (lf 1892455) (lf 11543511068)) (node (node (lf 97317584773261) (lf 801732003874881574) (lf 97317584773261) (lf 97317584773261)) (lf 128106595147913) (lf 206716105818168) (lf 6442975290)) (node (node (lf 1946378261) (lf 1044949473899970598) (lf 1946378261) (lf 1946378261)) (lf 114912724066449) (lf 3522881) (lf 122606285127700)) (node (lf 1450155) (lf 1810635) (lf 10939269150) (lf 127558315491370))) (node (node (node (lf 10403029131) (lf 747685508469276684) (lf 10403029131) (lf 10403029131)) (lf 4362559541) (lf 7315742763) (lf 109955995140124)) (node (node (lf 12013756563) (lf 127555161292848) (lf 12013756563) (lf 12013756563)) (lf 1663051) (lf 1720444884832075870) (lf 112158642372672)) (node (node (lf 1466531) (lf 1062977067220303920) (lf 1466531) (lf 1466531)) (lf 134704470204565) (lf 3391835) (lf 14966489108)) (node (lf 1071953479747289230) (lf 6241820749) (lf 79173293146128) (lf 14966718512))))) (node (node (node (node (node (lf 155659) (lf 127558315556914) (lf 155659) (lf 155659)) (lf 11879686289) (lf 1810637) (lf 918813493921579024)) (node (node (lf 11476885643) (lf 936836692819181580) (lf 11476885643) (lf 11476885643)) (lf 173727132631092) (lf 16040943819) (lf 8456241180)) (node (node (lf 46732801187861) (lf 936846589766008882) (lf 46732801187861) (lf 46732801187861)) (lf 13893197963) (lf 3350935) (lf 7600977402648716738632)) (node (node (lf 810742502000967812) (lf 1044949474705276978) (lf 810742502000967812) (lf 810742502000967812)) (lf 9003002017000365523092) (lf 3440993) (lf 116010289201200))) (node (node (node (lf 4630618117) (lf 1062965523690389572) (lf 4630618117) (lf 4630618117)) (lf 3825639461) (lf 1990885) (lf 810731499703140376)) (node (node (lf 9731956875) (lf 792721505279934484) (lf 9731956875) (lf 9731956875)) (lf 125908377215173) (lf 131407344877774) (lf 116553870163998)) (node (node (lf 2080579607) (lf 13959954512) (lf 2080579607) (lf 2080579607)) (lf 8707854109071898132620) (lf 3391773) (lf 950373879711924232)) (node (lf 3825606665) (lf 1728663) (lf 3252619) (lf 1004399484933111844))) (node (node (node (lf 10134560903) (lf 720654014831771656) (lf 10134560903) (lf 10134560903)) (lf 1098979476296319140) (lf 6778560549) (lf 112155286552604)) (node (node (lf 44533509398537) (lf 792723705108496420) (lf 44533509398537) (lf 44533509398537)) (lf 15503777927) (lf 16443662549) (lf 900818886352912436)) (node (node (lf 101715631349897) (lf 101166076067876) (lf 101715631349897) (lf 101715631349897)) (lf 44535388905489) (lf 3309867) (lf 14966423564)) (node (lf 130303739125901) (lf 14564368585) (lf 89619861569552) (lf 950367284655325222))) (node (node (node (lf 684626317392527492) (lf 1044926382142177288) (lf 684626317392527492) (lf 684626317392527492)) (lf 4362543157) (lf 15638257831) (lf 918833285130780700)) (node (node (lf 114910844559497) (lf 1062940782262845478) (lf 114910844559497) (lf 114910844559497)) (lf 128106595131529) (lf 8523833403) (lf 954875276826345530)) (node (node (lf 1288081172555055118) (lf 1044949474168406058) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 696403) (lf 3293509) (lf 1004399483859370004)) (node (lf 16040468647) (lf 1826971) (lf 112161125400640) (lf 1004403883784994864)))) (node (node (node (node (lf 1335429) (lf 14966734898) (lf 1335429) (lf 1335429)) (lf 92487031319405306755432466) (lf 778271) (lf 7527172381168909221904)) (node (node (lf 42333143965709) (lf 7674674273965792755724) (lf 42333143965709) (lf 42333143965709)) (lf 175926222979120) (lf 1941613) (lf 109959619084316)) (node (node (lf 99516071190675) (lf 11946688562) (lf 99516071190675) (lf 99516071190675)) (lf 44535388872717) (lf 3244301) (lf 950336496316022792)) (node (node (lf 1324114368157466630) (lf 8707800052675719594040) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 680007) (lf 3539297) (lf 116010826072120))) (node (node (node (lf 9463472261) (lf 1071972723750453328) (lf 9463472261) (lf 9463472261)) (lf 7852171301) (lf 1990887) (lf 83569326637080)) (node (node (lf 13892706443) (lf 127554087452692) (lf 13892706443) (lf 13892706443)) (lf 8412670172896167502018) (lf 7315529777) (lf 113254932676638)) (node (node (lf 1237139) (lf 1900704) (lf 1237139) (lf 1237139)) (lf 8781650092566125297862) (lf 3522847) (lf 14966390792)) (node (lf 1342104577679573002) (lf 2023623) (lf 3449251) (lf 950367284521107492))) (node (node (node (lf 7305658333200028598407) (lf 747685508200841224) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416606375) (lf 15638241445) (lf 8455962652)) (node (node (lf 114908697059469) (lf 127554355986468) (lf 114908697059469) (lf 114908697059469)) (lf 12101460469257547055112) (lf 16443416757) (lf 918833285130879028)) (node (node (lf 7969822190145161576596) (lf 9002947946860493013028) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 6510223433) (lf 3277107) (lf 1004399483456716814)) (node (lf 130303739076749) (lf 1007709) (lf 10939219996) (lf 127558315458598))) (node (node (node (lf 900803498022609030) (lf 101164197019656) (lf 900803498022609030) (lf 900803498022609030)) (lf 4362543129) (lf 9076870068535266164902) (lf 4295442460)) (node (node (lf 7674638247921714299016) (lf 936842191719497770) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128107668906121) (lf 16779215084) (lf 8456503354)) (node (node (lf 303139) (lf 1044936280431329328) (lf 303139) (lf 303139)) (lf 1728659) (lf 3490121) (lf 950367283447365652)) (node (lf 1400999) (lf 2056395) (lf 13087260736) (lf 127558315540528)))) (node (node (node (node (lf 1335431) (lf 127557510299704) (lf 1335431) (lf 1335431)) (lf 1089970077883973778) (lf 1585320401457348696) (lf 810731499300290584)) (node (node (lf 95117487743115) (lf 107761535320076) (lf 95117487743115) (lf 95117487743115)) (lf 1663171) (lf 15906676941) (lf 112158642372636)) (node (node (lf 117108257235077) (lf 1098979474886524984) (lf 117108257235077) (lf 117108257235077)) (lf 100344827939109294114897932) (lf 3375377) (lf 950349690455752712)) (node (node (lf 3825524773) (lf 8781713129760258621496) (lf 3825524773) (lf 3825524773)) (lf 974871) (lf 3244397) (lf 122609506451536))) (node (node (node (lf 10000375941) (lf 130857454788718) (lf 10000375941) (lf 10000375941)) (lf 134702591025331) (lf 1990851) (lf 83569326686232)) (node (node (lf 26939175854093) (lf 1044925283435839508) (lf 26939175854093) (lf 26939175854093)) (lf 8412670172895966150788) (lf 7852679219) (lf 98967589699636)) (node (node (lf 10330573011789929414664) (lf 1044926384021225508) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1712209) (lf 3309861) (lf 950356287794053132)) (node (lf 10994736881380117200906) (lf 5973385289) (lf 3187075) (lf 1062965521542905892))) (node (node (node (lf 4899086345) (lf 828750301493657608) (lf 4899086345) (lf 4899086345)) (lf 2023609) (lf 16443547845) (lf 112161729380380)) (node (node (lf 88520417976457) (lf 11007164452) (lf 88520417976457) (lf 88520417976457)) (lf 110514274869385) (lf 2023667) (lf 112155286831162)) (node (node (lf 2080612379) (lf 1044931881713664038) (lf 2080612379) (lf 2080612379)) (lf 114912858317001) (lf 3375425) (lf 127558315261966)) (node (lf 1062944631225090188) (lf 104576584825608356753915930) (lf 10939531292) (lf 14161330214))) (node (node (node (lf 2885787659) (lf 720654015100207116) (lf 2885787659) (lf 2885787659)) (lf 12416622745) (lf 15638249672) (lf 116553870163996)) (node (node (lf 10134659219) (lf 828759099197292592) (lf 10134659219) (lf 10134659219)) (lf 8560262138234951729288) (lf 16376496348) (lf 927853678659469376)) (node (node (lf 1351843) (lf 7674728336952530599984) (lf 1351843) (lf 1351843)) (lf 102762089264516544363790356) (lf 3490127) (lf 1062965520469164052)) (node (lf 1368207) (lf 6510321749) (lf 918813493921284112) (lf 1098994319367241776)))) (node (node (node (node (lf 1409359877) (lf 1098994319904112696) (lf 1409359877) (lf 1409359877)) (lf 3557187621) (lf 942187) (lf 918817891967795224)) (node (node (lf 112711552835717) (lf 936836692953399310) (lf 112711552835717) (lf 112711552835717)) (lf 97926681115941660810297348) (lf 1957999) (lf 8456503324)) (node (node (lf 954846693886673028) (lf 127557308776528) (lf 954846693886673028) (lf 954846693886673028)) (lf 130306155323533) (lf 3277077) (lf 950356287525617672)) (node (node (lf 3825524745) (lf 15570960464) (lf 3825524745) (lf 3825524745)) (lf 2023641) (lf 3457393) (lf 130856044986478))) (node (node (node (lf 13221666949) (lf 15973736558) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 7315693637) (lf 98959536406556)) (node (node (lf 44533509398543) (lf 107762072190996) (lf 44533509398543) (lf 44533509398543)) (lf 15503794375) (lf 9224480056519836713138) (lf 11543511104)) (node (node (lf 88520954912905) (lf 96768029491236) (lf 88520954912905) (lf 88520954912905)) (lf 6510223439) (lf 3522857) (lf 127557509939212)) (node (lf 97318390292621) (lf 794713) (lf 3408255) (lf 1004399485067329574))) (node (node (node (lf 110511187370119) (lf 1071944681372106760) (lf 110511187370119) (lf 110511187370119)) (lf 1466519) (lf 7449927719) (lf 11543756828)) (node (node (lf 114909770817677) (lf 828753601639153702) (lf 114909770817677) (lf 114909770817677)) (lf 128107132035269) (lf 1693418338862694456) (lf 8456241210)) (node (node (lf 1946329101) (lf 114360350015526) (lf 1946329101) (lf 1946329101)) (lf 114912791199944) (lf 3547567) (lf 950349691261059092)) (node (lf 11879669903) (lf 2056413) (lf 13086752798) (lf 14161362986))) (node (node (node (lf 11476770955) (lf 792721504743063564) (lf 11476770955) (lf 11476770955)) (lf 4362559517) (lf 7449960491) (lf 112155286831132)) (node (node (lf 7748434236364146507923) (lf 1062946279820984368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302231115) (lf 1720444884563640414) (lf 113256140750912)) (node (node (lf 1351717) (lf 1071984266475061296) (lf 1351717) (lf 1351717)) (lf 9003002018649834406084) (lf 3490139) (lf 122606553661476)) (node (lf 1450033) (lf 6241820701) (lf 79169132412944) (lf 950360688390766642))))) (node (node (node (node (node (lf 1106053) (lf 1062965522482430002) (lf 1106053) (lf 1106053)) (lf 11879678096) (lf 794719) (lf 954842291477413904)) (node (node (lf 13624500363) (lf 127554087387148) (lf 13624500363) (lf 13624500363)) (lf 173726729928732) (lf 16040943787) (lf 918844280247222300)) (node (node (lf 83417800140907063963435012) (lf 127555295510578) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8634004080183119200394) (lf 3514795) (lf 918844281589432392)) (node (node (lf 1026915284114751620) (lf 7674728341350577111096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 729159) (lf 3473761) (lf 122607358967856))) (node (node (node (lf 2483200005) (lf 14966882372) (lf 2483200005) (lf 2483200005)) (lf 3825639445) (lf 1876163) (lf 810731500105793560)) (node (node (lf 113809185431691) (lf 801728704534691860) (lf 113809185431691) (lf 113809185431691)) (lf 117111478853765) (lf 7449976913) (lf 6442926110)) (node (node (lf 10268893331) (lf 129757942644844) (lf 10268893331) (lf 10268893331)) (lf 8707854107422429315212) (lf 3440925) (lf 127558315212808)) (node (lf 1333096278577676296) (lf 1827015) (lf 3375481) (lf 950357388916310052))) (node (node (node (lf 11208302727) (lf 6493893499862860808200) (lf 11208302727) (lf 11208302727)) (lf 1098979476296319124) (lf 15906709733) (lf 113254932398108)) (node (node (lf 10035389090457605734408) (lf 801730904363253796) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1646665) (lf 16443662517) (lf 98962489425972)) (node (node (lf 119307817394313) (lf 7674728330355460833316) (lf 119307817394313) (lf 119307817394313)) (lf 6510223437) (lf 3326251) (lf 950340894765252622)) (node (lf 97318390243469) (lf 14564368537) (lf 13086474268) (lf 1004410480183771174))) (node (node (node (lf 7379382255801213173892) (lf 91268592222216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4362543157) (lf 16040911015) (lf 954862082686615580)) (node (node (lf 114910844690577) (lf 1071947981517602854) (lf 114910844690577) (lf 114910844690577)) (lf 128107668971721) (lf 2056435) (lf 112158642372666)) (node (node (lf 1319064) (lf 7674647272159237783600) (lf 1319064) (lf 1319064)) (lf 1745107) (lf 3342661) (lf 950357387842568212)) (node (lf 1450127) (lf 1728715) (lf 116561319460928) (lf 950367285326413872)))) (node (node (node (node (lf 1597573) (lf 950367285863284792) (lf 1597573) (lf 1597573)) (lf 12148170899) (lf 1827023) (lf 7600959357463881646096)) (node (node (lf 9887580933094851559428) (lf 1044936278015410188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 565315) (lf 1639370194860933196) (lf 927853678659469340)) (node (node (lf 117108257235091) (lf 936849888300892216) (lf 117108257235091) (lf 117108257235091)) (lf 59928820162573) (lf 3260685) (lf 1004379691844468744)) (node (node (lf 1368199) (lf 8781587028970692018232) (lf 1368199) (lf 1368199)) (lf 778263) (lf 3228003) (lf 122607895838776))) (node (node (node (lf 10000343173) (lf 1098994321514725456) (lf 10000343173) (lf 10000343173)) (lf 7852171285) (lf 1892547) (lf 83571339903000)) (node (node (lf 13892706439) (lf 1098966279941685268) (lf 13892706439) (lf 13892706439)) (lf 7822338331541218279556) (lf 202317522370640) (lf 116553870213150)) (node (node (lf 1237127) (lf 1071986464424575084) (lf 1237127) (lf 1237127)) (lf 8191291231262545068174) (lf 3178789) (lf 950340894631034892)) (node (lf 1342130966965346338) (lf 1630359) (lf 3473785) (lf 950373881590972452))) (node (node (node (lf 1122313) (lf 765699906710355976) (lf 1122313) (lf 1122313)) (lf 12416606359) (lf 16443613413) (lf 98967589650460)) (node (node (lf 88520417992841) (lf 1062939682751217700) (lf 88520417992841) (lf 88520417992841)) (lf 12101460473106039095304) (lf 1103514964915290292) (lf 98962489475124)) (node (node (lf 7969822186296669536392) (lf 114360215797796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 53331750363153) (lf 3178813) (lf 950357387439915022)) (node (lf 792728653582860428) (lf 761883) (lf 10939269148) (lf 1071972720931880998))) (node (node (node (lf 900803498022609028) (lf 1044949471886704648) (lf 900803498022609028) (lf 900803498022609028)) (lf 532537) (lf 128108541542600) (lf 109955995090972)) (node (node (lf 7674638256168252850316) (lf 127554758639658) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560262142083443769540) (lf 16779215068) (lf 918844280247222336)) (node (node (lf 319523) (lf 8707691961886615994416) (lf 319523) (lf 319523)) (lf 1744981) (lf 3391821) (lf 950373880517230612)) (node (lf 16040419495) (lf 1663131) (lf 94567663894544) (lf 1062965522348212272)))) (node (node (node (node (lf 1204363) (lf 127558315606072) (lf 1204363) (lf 1204363)) (lf 1482805) (lf 1585320401457315920) (lf 83566776254488)) (node (node (lf 112711552835723) (lf 792721504877281294) (lf 112711552835723) (lf 112711552835723)) (lf 1613893) (lf 15906676909) (lf 954876376337989660)) (node (node (lf 117110136316053) (lf 12349341752) (lf 117110136316053) (lf 117110136316053)) (lf 114912724082885) (lf 3522833) (lf 1004392885984198664)) (node (node (lf 2617548809) (lf 8707800059272789360708) (lf 2617548809) (lf 2617548809)) (lf 1777875) (lf 3309933) (lf 15570985120))) (node (node (node (lf 11074117765) (lf 1900755) (lf 11074117765) (lf 11074117765)) (lf 99517816152213) (lf 1990819) (lf 83571339952152)) (node (node (lf 44531361898509) (lf 90169885884436) (lf 44531361898509) (lf 44531361898509)) (lf 1630279) (lf 16846332147) (lf 11543248954)) (node (node (lf 10330573028832560988180) (lf 91270471270436) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 5436465229) (lf 3326245) (lf 950357387305697292)) (node (lf 11611234443) (lf 729173) (lf 3416479) (lf 1071972720797663268))) (node (node (node (lf 79791760533807327459983364) (lf 936836692550746120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12416508055) (lf 16443547813) (lf 113261241024540)) (node (node (lf 97316510998665) (lf 765703206855852070) (lf 97316510998665) (lf 97316510998665)) (lf 128107132035271) (lf 2023655) (lf 113254932676666)) (node (node (lf 3959660571) (lf 96768163708966) (lf 3959660571) (lf 3959660571)) (lf 114912858316945) (lf 3440961) (lf 1071972719321268238)) (node (lf 1062946280693858444) (lf 1827037) (lf 13087014940) (lf 14966636582))) (node (node (node (lf 2885804043) (lf 6493893502061884063756) (lf 2885804043) (lf 2885804043)) (lf 12416614552) (lf 15638233288) (lf 6442926108)) (node (node (lf 12013707411) (lf 882802294725836848) (lf 12013707411) (lf 12013707411)) (lf 8560262142083443769480) (lf 14093884496544902529118) (lf 954875276826345536)) (node (node (lf 1368227) (lf 1044949474571059248) (lf 1368227) (lf 1368227)) (lf 102762974726248130400632852) (lf 3391829) (lf 1071972719723921428)) (node (lf 1958055) (lf 6510321741) (lf 954842291477118992) (lf 1099000916437008432)))) (node (node (node (node (lf 2483101701) (lf 1099000916973879352) (lf 2483101701) (lf 2483101701)) (lf 3557187605) (lf 106994141370981130044981282) (lf 954846689523630104)) (node (node (lf 918813498284261508) (lf 7674638246268285353998) (lf 918813498284261508) (lf 918813498284261508)) (lf 97926681115943859833552900) (lf 8523735119) (lf 11543248926)) (node (node (lf 954862087250813074) (lf 1062963872007028816) (lf 954862087250813074) (lf 954862087250813074)) (lf 8707854109071898132676) (lf 3326229) (lf 1004399483054063624)) (node (node (lf 3825606693) (lf 1071986469256413292) (lf 3825606693) (lf 3825606693)) (lf 1777815) (lf 3482023) (lf 130856850292846))) (node (node (node (lf 13221798021) (lf 5239505895649074839560) (lf 13221798021) (lf 13221798021)) (lf 134702591025317) (lf 7315693605) (lf 3892559900)) (node (node (lf 26939175837705) (lf 15570468884) (lf 26939175837705) (lf 26939175837705)) (lf 13490512007) (lf 2007157) (lf 11543756864)) (node (node (lf 101715631349909) (lf 97867541135396) (lf 101715631349909) (lf 101715631349909)) (lf 5436465169) (lf 3162411) (lf 1062965519932293132)) (node (lf 130304007577771) (lf 6510288921) (lf 3441023) (lf 950357389050527782))) (node (node (node (lf 84122371432581) (lf 10738532360) (lf 84122371432581) (lf 84122371432581)) (lf 2023603) (lf 16040927463) (lf 98959939239964)) (node (node (lf 114910844559501) (lf 882796797167697958) (lf 114910844559501) (lf 114910844559501)) (lf 114912455598217) (lf 206716105588792) (lf 109957605818426)) (node (node (lf 10478164980977407000588) (lf 15570616358) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 114912791199888) (lf 3178821) (lf 950350790772703252)) (node (lf 16040468651) (lf 1810587) (lf 98966985769012) (lf 950357389721616432))) (node (node (node (lf 13624254603) (lf 801728703997820940) (lf 13624254603) (lf 13624254603)) (lf 3959857181) (lf 16040960235) (lf 113254932676636)) (node (node (lf 1220629) (lf 1071953479075741744) (lf 1220629) (lf 1220629)) (lf 13893214411) (lf 3187075) (lf 116554675683392)) (node (node (lf 10773348927598900822020) (lf 1099005864239333424) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8117540287063797563540) (lf 3318163) (lf 116009618112550)) (node (lf 4362477585) (lf 6241755165) (lf 79169132642320) (lf 950367285460631602))))))
set_option maxRecDepth 524288 in
private def p15221 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x159e2db856e8aa7154c2b3451d8b3214721eac57d07a915ee2bd83d494ef134c4dcc4e502b2054a208c4070821058e20681628827101c209459f878a10042cf44fd881613f2152c40305490a7e014829e8aff05c42bf460f88ae183a25ec17b137106260ba8188855b0a4415642b385220aca1c2c36b097903f61b680fc87070d9c1c2437f86ce0dfa183c36707050a5614a8306855f0a4415742b185220ac2197c40f065d0cb6207832c8663103c1984333881e0cca10ac17b0429289e093814a868b0d145134a7580660192539c2bd076129c615d835905ed28560928a1494df06442364a6d81c6001a152c36709920a92535c2b7069a0b3a534c3710fe912c610184b094cf113423949fd880e27f2179c2f305e211242318470882b101c20a4a6584ea045c51c4a41881a04940b14a0f867229024f4c34d09611a7e4f4828c8b131a7c13e85888d730e2c29445898d721a7c13785888d7713a427384388b131a7c20383bd145216242c585b104fa283c35d45698b5a15a250ec3df143916ee26f85a70b7316ec20585b909f1152e2d2854a93e70fe427281570d7f27cc35ec38b0712054a35bc08d11091a7e35e869f0d6e055c1fc86bf14c30ef427289f2947b12342784a2780aa0a6416849eb878e289a1bac36506e9155e20689ea8a53103414685550aae16ec2d685290b56058c1ca84de90c31034100886107160e2451e85bb0aaa2982531c20114c309bc1464861840209bc4304a4185720b3a1ffc3ff1481297e14c82c8830f09140c3824694bb0fe40aa852d881a14b2513c4cd144d04de092813694b7064c47a438186ce100c1c04a5980a204e252bc36501fe0dda0c3c03b030d2956095814a94a70ebc0a54a5186a225da527c4751259145e2ae85168ae316ec2b84a0f89a6137a4f3c365076e041426083fd06ed167e1b38a0e8b3b0d9c4f3437d8b3e1672152c2a506f916d61b38403099a16d2513c3670806289a526c38b10c1292e2c4858b0b62137a524c26909bd291e20284f282a7102c0a94a458b52137208cc11902220062521c40309e52906046815e947f043c00c49ef877a269c26089ee947b14a42dc816307a613e251dca2309b1054e0a98162947304ac51bc3c7029927ae0b189eb051928d61e38a129363018c4d845a98aee16a2519c05f00b200624fdc36507ea269c26089fa9463280c1464381878e0e02517c21d1191156e2ae855a945b17042b9c59f0ae528ae266840309dd28a61de83f90829289e08b8380944b0f0426f441187760d342084a2387220b3a510c299123127f61fc89fc940f15542ac85bb0b1614a42c48a0702c5287e1ef83f109e514b64fe81250b1a058c2ae852c943b0fc42774a1b87f20efc4fe813714331614291c5ad0a45285e2aa85590b76162c294858902c60f3c20a49e993d216e2502ca050a5128561df840702b201bc0b14a1386ce10041c04a1186ce0e02507c2a106f928361b3837c9417162c2c4406f935604da036c12513f1001e036800700dd28262238472940f0e2c20a49f3881627ca502c5bb0b0127ce20a85810b7614a42dc89f2940716242c58558940316044ffc5bb0b7127f61df841493f715e41bb49f9881a05640b149f786ca0ecc1bb89f58af2269a4f9c163072a13e24f8c12b029914962db852493df13744f6c5890b1616c24f5c52913d316ec2aa49e788020a841bf446b84e20f0c09c446988d611a41d849e5837210e24f1c5490a5d0b4e22582d293c3112423849df82f6277a2bfc47d0afd15462cc855093bf03dc11d89b88aff01dc0d845658afe15924eec47b091d276e216842508e1276614783710539275e22389ca80e701cc05a808e93ab111c23842d385a611ca242c03d0909274e0b7820a853f0a3c2208371053d16d61e283808a9316d42a449d189e60fb419244f58a9616942a044ed89da0f7427a42b585220ad24e7c405064927364e3828493971194238459182ea00fc22c81888a73117c23845018a0214e2282c547083f107c2828590939301d40d645a38a9216d42d1454d81e60822281c5030a99270e0ba89c28507057403a8283035a271e194854e938b05d40c349c3806e061a4e0c3290a1526fe148803f08b20ac24dec291007e1164159453f885611c2194c5b50a7d06160ba818486470ca41ed83228a23165c27fc57f0a2106ce010815d052201d40b8827901e606cc29f84ff0a161464049810906120dbc15a49bb8a1a15862d28560937312e410a49b782ba024a4dac5950a6316942984027887e009c0bf458f8a02163c20f49ad8b7614a2308c45f08dd183e25c8239099d1836307835106861832307c6110c1a0cdc307461186960cfc382460d8c220cec30648b5845a08bc45a486189a6137c14685ab0b5a155a2b5c5af08ef167c2b5447588ee108423a448383262182170c40f13590b4e17082d307610be624184a485e70be41cd82f2890b0a441bd84550569120e242848307e526ce1e4814e93630f240a845798b0615de2db85768a4f15e42d68526935f0fe40af84130aeb14942db85828a0f141c2ba438f872a0e3c27c49ad85760cc24d5c5290b761482295c40d02b213940b2815389f214ac2c585c28293054c1cf81488923124424a84389353124c24b8438934f101c1d983f5082901fe2038353077e105a03dc07b00fe0fca4d2c035013d) (q (ReplayFast.packedGroup 6 0x11c0324727806e2b021ebc0d502d10eae25a820c830f061c1eb87a0830f1e841d48aed02d203841d5872702ea090411b8187089a20e2393caeb10411c7e226871a87570eac1cc8ad88e3700c44e24707861e1952215c42b0935179e22187d287531e8457383a88bb70bac03444f5898e10e21f2c2e508e90ea61f283a90e0e1e940c881ed13aa07421d4c3a90bb607b40fb825b09ea09043de44f5842e1d6c3c587830f3e03cc13c847d09ea06ba2edc3a90e4e0f963de823f07520f94128878103261df21f2c3a90f0d0f86550817e87530ea41ebc27502cd0ea60b38aed074e0eac1cc83a90bb617741eb814f02d204341f0818f015201321ebc5dd0bb60f9409e89f70f550ea610b871b0e9a1c7c1d483ab073209840bb818f07ae053c08683e10ba2178c2f689f30bd50f5e1d583a904c2063c0bb83e507ae0e6409e89f707c2178c2f685eb076a0a441fa837f0bcd1c7e1d5839902f6096c10787a315e208e411b871f029e1d841ff8755102206643e3474d842e1c6c1d583990e9a05ec12d820f0f4a2bc411c82370fee053c3b283ff0fd21d561b885e70f551d361d483ab04c22ba40f681f70e9a1f643c787f28e371fb438d813d0f9a07d40f681f704b620d440287db0ee61d54079857f04f213d627a82088f9b205c0cc87cc8f571eac0b447278e4e1e1a3e1c047008607ea3dec3e307ae13ba1f0c3e507c20eac1cc816702d21eac0a78113003206dc052809501111eae1f283e101aa28ca3d2c7a30fca1e940ca87bc8f471eac3d1819f0f851eae0cc81930f551dae23d81b08ec31dac0cc87608fa7008c0bf478f8afe150c2a8828504f2096c3f047278f0206643c7471f903e06643e9471b8e4e069440b47178e2e1ef438f81970f491c5e38d819303361c5a38dc71b03421e8a575c72d03461eea4e6c02102ba2baa3d9c7ed0f9a064c3d9416d939a05b2578c3d7073208dc11c8a1095df0b1c1ae4aa19542023a576c82105161fea575c4ff011d28ce0678a33036e0222574c3a9075607d41304ae7840a05a2572c07703612b8e23e81b095c302c404f4adf808e0062252c45f081e11fc2524add84ea054256dc15507f2057a56cc14f02cd2a4e1de841694ff0ecc5494a61848213ca502c23f09e51c1e40b87ed033e1eca382c24506f6090a2e1c2df137d16b61a385ac8b830cdc19d87068b5b0cf41a687048a4f101453043ff85ca112c01982b286ef0ddc29383fe8ae70eec20b4393870e0e4c2098a0502c513de1e085ac86570cf424f857309ee0e241c8841314fe0caa2b9c5c10b8615cc505832b070e104a4e9c4b513a52b5e019844b05ca0ac256ac48108a6070c24d40a1838200dc0504ad3920a087c4554ad18806101415a4acf858e11ba566c14302352b2e4bb895b03262522564c9551276065c4344ac788a211542764ac588ae08fc2674ac390b2238c0cb88cc9583114c4e24abf87f22af22aec55d09bd2af61de8a4b0829048601a812095770ef420a4ab9899213b255bc4bf0b3d2ad603e809e956700ec01f837e8b6f0ef41a685b709bd0f461e8832a956326a4278459d878a1672557c03500720dfa556c3bf08292aae479827911d52aa61f6831e954f1014552c49909e12a8e016809e954314c42864a9f885a133a173c3bd05cd01be092806f148118e61e6841485cf0edc1e1863885af0b9c16b83b0953b118c23083b0953713b42738a9588ae133a522c4491529211626083f51489203626083fb148915764f68412880f01dc0d643498f760874406412390ea211405f889682030404203411f8246002c08f408d869202342ae4a998206101a54bc4e5081616fc2bd84d8947b28f41bb40838106006254ac44709d929661398a5895270fd42094a9185fe0c9a26ec4d309b92a3e23f843892e706844b9453782fe154c29b4a8d88a20ac251ec5a909b1138e2718a3c8aeb15d420a4a8b8af61372544c12b02a12a1e15d832c8b5b15ec2b485ac87df0fbc192450787ea0ecc1a082990a0d2a1653c84f29477015451d43af87360ebc0a74a8385fe0cca540c459056929fe2b9858694fb0a5c25f8a0c94f70fb42794a45948a0dda516c32b145a13da53cc3ed064d298635d83f294af12fc52b421189aa08441c24a2987a6102a4fbc12d13ed286e2728a1789a6102a2ccc033055d04be09785988af315e41b94a01940210521bac3750aee160c20a49af87ea13044d7450786ea15dc2c1841287ab0f542e144af865612bc28385a0940f0efc20b49f7841e03f24e4c455056126be209857906ed194622582b08b5b16b426c45b793da105a2d6c391059116ae2c486508b4b00bc019837e809304bc02483b08b3304b400c41b3843e06ca203c4071435162e2038a168afb101c503428382e20a0a2aec407135d0ed60ac8a60868b0ed41a2454d87ea27da27cc4071451120e0cd848282e705cc2a6416d82e22722013c16d004d05962068164882f101c20b420b82e6082a106c173041908260b98208831b05bc0c641b182e206c20d6c171035906be0b881ae836b05c40da429b851e0a6a14ec28f053905fe0b6817e86ef0d941bb437386ca0dca205c40b09f10586206816089f7102c27d44f7881613da195c409065514f62ae853c87ab162c1ea456d8b1615b228dc5a50a3514262d285088a7716b429d457b8b5a16aa2b7c5b70af5) (ReplayFast.packedGroup 6 0x14fc037806d0d6a1be437887030d9e1a0c03183c909a612bc37f83b7020a20341318a88895f01bc03686b50de2100c15283670e06134c1e480630df204ac26c83870d921bf419b849f05fa12bc2718a2c89b301b435a87030a7e1b3c26c86da8d93103c53886c7953a11c235ac53f0d8e1b2c03783c900c60ef429f806d025626c40a5826301fe1ad437d86cd0dee134c42246b580de04ac4d882630d96018c1de853f00da0fdc35a84150d92160c2bb89e7149a1c02365c06f00da04ac4d882630d961bec33e84d3157d1b2e037812b1362098c152853f080601040c483bd00da0fdc20a88d50b0a15ec364822d09b51b2652686d08d8f01b437984d300da1bbc1fb86cb15791b161de89fa8d6b14fc1a3806f0792295407f806d0d6a1df433046b580da1a022dcc9ed148114fe2dd806f0b7214fc03686f10ccf1bcc4f986d28cc7049c086814a8c6f127c33f453f80da19ec2dc806e878712fc520406f80de01b429f8635020318dc4f9862880df16ec29f806d0786049413981010cc6270c03780ff020616d4333406f82aa01ba080c12504d6040413f86da8d3f28441c183c5137d199e3808a770db1198e3798a770da518be1a683470ddd18b622882b48a7f01b430c83c30c561a1429f866c8c4f09cc13486268c5709cc30c4625807a1cb2310c34d082d09c62d382710b61155e1bf89c9142114a61a08a2080db01b41e0826f0aae0554294455784de155c30fc26f135e19e230ac4050136126434f4529840214a22ddc2c7149d16e61e480630f1501061e4811500810a062698a5884e327fc50589f082c7099c26989ee80db01b413885b905020f24031878b02c50a061e480630cee1e2c14086c68b7301b413885b90792018c095878b1362098c13e85bb07ea0fdc13d866b0cce199455b89aa8b770ed413d866a8b730ef42dc8267050219e42698a4d079a16ea2dcc063079204ac0a580ff1362098c3c5865f02aa0fe427c85810b0626b429286b515b6022c55e839502c208143f64557840216e2138c2710aae09f413d86628aaf1b14140866e84e309bc0368275122d054e255890e80db01b40a9416384f609f4334415382a618b413e862082a7049413882010f8e155c0aa867680db01b4315815302c609f413d861482c71894140861682a7058c2c085850af6054c1ca826f077a137a0b1c3bd09f2269c20a861f07ee13342cf861c82a727fc4d689f90c5e285c1e9816280db01b43154137958e0ad2036c271024a04dc0a9827b00da09f44fc87c7009e193c4d681fd0dc216043ec866482a704dc0a98271024a1b240808678826f09c4092813700da09f44fc87c7142a013c4d681fd01fe16042da87d9134e1a443708658826f054c1388125077a290c2c28523026e03fc2da867915321baa521c7d909f2269c3388675099a167a370c35b14f91b7e2668a428c5718ac345c68b0dbd18ae370862b04fa186a370c1530dc209f434646e182a61b82345c27d0d152a8623b85868b53018c1e4878b0d9e279c2d48a40806b00d408e4a8b82ba04d2539c043003127c631c8a168d3f0bfc1ab83248a5b09d44f842a7888a05fa04fcaaf013d010615385a5155e2acc0204153877a134c092869f0a5a160453981529503164419142f38b3e0a84031835b05e529f604d80f094e70f3c20a44e1878215ec2708391144929661378abc94a709bc146c1ff051929362698abc948309a426d46cb84d21b2a1fdc299076e0fec1b94a3390261f8c05e8750944f135c53946b9881e0aec1b584d5076113d6100826f0d71132e26584f494430f0452f49e38116073a26cc4d309ca14fc50b85bf0af608a426c49ab89a6286c4dc85bf07162a2a244c9bf13560ac214ac489052926ae22881d086271234189456f8d7626aa270c57b0ad2138453e82c8871b0e342b749c38d8629dc36849af84021ae24d5c4f109de13144d4499b806e1fca4ccc3e7066511be54e846e885310a42188470932b00fc540453f89a613942dd4423884614fa4c7c23d12df00ec0c4486585d611d241ac0f70429208626b84d51351126e26985ba886710a4219849a879712a44c7431582ea05e40e7431386260f2c18a481f93fe285a40bc39d073e0982328c2dd0ca120464b7899509562632402c45303111fde021806484bf115c0e389c284bb097c12e83b08fe7115c0c447ed814603a2161c2c306651fa605780188fcb0ef41fb84c10af11f860c081d6814f0aec053457986820a642bc84128fb70d0451047d987ee2ab23e9c5a502951f3609289b88b7329342dc46b982b21ae43e3469f935a27fc34f47c782b2155a2dcc4d3051a155c2aa83d30b711a7e50b83d3148111ae34f8a1a80db049403689ab08d51ef64d689ff02ca0f4c50b47ab878609c426f47a3812a026400c47a1878e043c513479f825201323c7c17b02ee09821cdc39b14a51e2e0958adc89b7136c1c484e08f07134c272849f14591e061e18a588efb0ef44d745c1867a17023b9c4490a711cb622a872c8ecb117c4ea40a180fa0282152c3c505491d86208834d0b0e0df4259432b89ca0caa213c42f084e11c23adc99912ee12a44cd44839592120c49a81a110c9102e2058305872a058a053c0a7060a0cba396c37b056514b61e683d30a590ea63dd872d03421fea0c3c187075216aa245c48b08711d564f1820c8e9b))) (q (ReplayFast.packedGroup 6 0x3cc28185430359015e0488297011611341f3836707b207f402b8327023a1ca418884fb138a1b0401d83710e21047604581fd03a6022c1ec829707ce0c9c1b389c5007606943b489591031015e0ba89430fba02442208025051e01d410b844d02e20d9c1b6816f03621c8c3b4881b017e00ec11b847d15c61ff42a08279096a152c284858f041a116c0018473058e015c08e41b1812211340d2819913961c620b7c4bf01fe01d4123816f0e46206c05f8ae313821e7a0b7c1a50332096c38c40918fba01d410b817500621c7c50781c9128602440b781b1061a14161b880250fba01d40ae85050aa61c9c163851f0f3e1434285851b0652042c5718131105a29b43ce451f81621f0c034450580ea144c28f854700e6042c571879d0eae04c43fb41b1804a01d414f85530a2626da0b7c02502ba05bc4a5829e82df0c3443287ea812305d450789430e3e0724220828f0fba01d40b88091061a05bc3f887630fd611f411b82eb0fbe282413c84b508b614140da416f836200c40ba816f046e21943b7416f8fba01d404583eb07ce0da41b6816f008e0064196c1f5011105be57185410a8e11f40b8816f096a1ff40cc87be82df163c0b7845b0f920bac50441b182ea250c432882c812305d450789430e3e07240188441004a0a5c3ee80750116085c1f383d9036208dc196832105d6282423280910a1a142c2a5832915c620243e7827913a5024604880b1000e01a409e80430f0a02d43a441b1804a01d43bb876308fa06c42a085450ac213fc14d8091058e02c405a806900861d1a196c175141e250c22080250fba01d411b832d04f2202423e81b10a8215142b084ff0536024416380b1000e04f43c4432d8882009403a83e7074211d416382eb05360cb42af85530dc60ca428981b5012211f419f882c941f12fc4e147d980621f62502c3e907b22812506c309132928060e684f28fef033c3fb462d806618b24fdc2c7000d270e1f483d909e5250e22f894292b30dc418886c092ab0dac1b3893a92870dac1b48447151d2246016836906da01e453946fb8ec604cc38e46958d2a1bea446c30f1049222e44688910616222a49dc449099d0f8601183e082130084084493581c21f622bcc43f13b9088e1fb857881e7088c07949338456009a393c44113850a56018877c839b07343934087810e0a52313c3b7147918861dd86208b2b09bc313459388f610062b28597091d00062c98595065214c43b5800102fd0aa620082a8898f24cc2638943033224ea499c93512b2067c4aa44c78326131a213c91f06222462204c92911f612a44934293926624942538930835f11f413c81ae82cb05540b2429187920a44149842705dd0e3620484e5071927e619e8a7f0b0a15a41dd82b914bd27c61e3840306fd15e61d9857893df0fa41f183b0917b0eec5074895880628323c1c8bd02ba225227dc08b03a5127e05a884088bb213c13c8852883f045c51b416f82de117420f43d180921694032433b85720cec24f83d109f5131e0ca896c8423131c10845bd944629221c6c49f09f61e0c1c685bc93db28bc48149d98342230a328c31b0ca1096612c83b080af04c402b49c9878e28324e1c02913b10eae022813b00c903ce07983aa903f050c13b46e780662a32033c2c700cd1a5634a827d0dcd0ee61e280068423139c108406f82ce01ba1bbc81f0b01040e08183b906ed26ee2028499150926c622686c68fd3115c3f449af84de134c2ae49ab868229fa4cbc1cf0b5525be1b5821492af21f40598850929726ec04943e1887e0f824a3c4d3152d181e01585370535180e301894b087a251a301c445087e265a2fbc6070bee09f4301457d877a280450d438f8aaa0e3c2be89ff071228a220bc4170ab216024a7c097013a00623aac27d0b5510660d681af0002001420c841d0eaa05fa245c36906d60f9c1f4848a927f24fc4548229115d24fe113822f1229245e23d8ae4849f11d4224824f046a12e42388a9d078a133a16bc2d708e922e623d81b4913f070c38f4879816e21f2008c01100120192083c0f3020d21be0cb81a112ad211642288b7043e24fa422c22b043a22e22aec3bd0ab918e631c88cc901b00c43f6c44d03111f4e1e381150fa51fa6120896e8fb30514032410982ba04223e3c9791322067c4a7479f80420574047477d847e1fca35ec15d0ca918e647d819f122110561fc8414815f02bc377441782b2139435e841686e70ecc1b9437787fa0dda2c5c3c1147515660ac89ff135a139420544fd893e0c121e9c4a306650c164d689ff09f613f41e98304871f15542ac858b13fe282c31c838e8e5b074c40281ce826b286409a46f390f202fc44f46ef85fe0b0a138c3bd04e11b8613787e2814f0d6405346d386060222365c26f09b51b261a984168d6b0dac26745bb893213ca1b9c3f506e50aa6154837e8b7302b43f445a984e62af22bac20300aa21a229fc2ff06aa2a1a151c2a3063d138e34084af898216e453f42f390de25240cb895a831f0fe42ba8ada82c3063c3cf406d8a7e293c179806f00da058436786ff098216a4341416180de293c03183c90256052c07f89b104c614fc257835b05e601b41de84e302aa0fe420a85810b0626b42928adb011603ac0518161072a2af2271c6610d8a1a02179c06f078e12bc1798a4e89b30b041d844af8b76) (q (ReplayFast.packedGroup 6 0xb6417482588a6300b406c85da8a4f114c0e4871a8a3f00944a5829a8a370344034450f88be299a286c6370d0914262e0870906861c2a282c19b126d0e3619b838c8a0706e40ea450189a61eaa13ec27d09f211fe2c6855b14c509f623f886104fa1bb227dca8d03ad139e25f86ca89b30bfc25085268843108454f43e1880a0f82147c311051d0aa61e382a8893f00e432841238246255c05c849e804f04ac01342cd87820b32250c40f09ae1362154c11505510f461b383d0827301441368138848b128412244dd88be07ea250ca57048512560ae80c6886f074421b81d2892307444cd81d2890326d42bc447f84fa1a9a239c47308fe09f4352447f88e613d443086ea850311cc140847e85470bfc29f84a109461ae421c8491054511ce37f84730db111fe13e86e888fb2ad40e8438d85fa0e321c5c3db07da13ba140c443050211f41c5428d877a0a321c5c69b0c920e2c2fb8417067a11fa1c5c5590b021b241c58389137111fe34b86150cb111f6140827d08e71abc4f98700850319d437586d907f20a02233c09d0fc1116e113822f09b90e563c083950b51113e18d81d6851b1b24501828c88871a4437b827d0dc910de01b87ec88570d042b9430f861e222a0d1c1a3128a24f40d288628347068c436819f10d5068e0d18972884f100c27384c509dd09c613884dc870b10dc26a801904260e120c2c3c7080606121c1c4030705046e09e802f805e046a20dc1fd018a02e4379421f850a271c45c42198432087c21389df0855087e20d8219843e086422182250452231c3f4890a843f240c4f6821f044222a43f489148887240c11388a688670fc41ef8aa4885710ac464822b115110ae11282271141109e213822d04522322213c915044a234a212c4050b75106e20d893f097a002c14f441b807620d42128188830b2acc0c24401887a100414743ff894e12ac47e43e1892a0c9a1b4c5890c9d0a7e11c87f2851f10f4012829a817f23e442b80bf11090a26210842a8507094c1d84235889a11c20d6c42711090636306892480e7002c034405786da25ba013c275029d008e16f85988007008c00187dd07420e8c02b818d033606b40138073038611b438f872a804f0634013819303361c5401187b710ca12ac3d741ad831a066c0c981fd01160f9c1b383d9035a1d7401387150f6a0ffc19387ad0622075c35e41ad831a06640118a05103612a440c418d80ae1f520b7c3e706ce0f644ca89bd05ba0c92039c17906d60da424084530871015e00181ed0fb9009e0c987b08047000c0f887dc8007008c013808b0046000c0bd816f035607f41b5836900ae060c0e9847f128610e423381990f95015e22d8022804f022c0d581fd0516265a011c00302f605bc0d581fd0116008c0e781d30462250c40a40238006008c013805702de0d9c12587a902ba08e432c81f908361d444ca89bd016a0d6c2f740278eba08c43b44023800605bc03a821700460a0c0138769046a080c3bc844302fe14bc29a832909fe06b40474027804605ec03a821700e608d441b894304061e7c2868531004e05fc221883a80e7008c03a821702ba07e43a880b500e60f84287818d10310a0e0be81ab03fa278a0d6c0750eaa06b202bc00302f605bc02b828312861dc2141c76f095a1dd202bc15d01160f640d581fd0506074c1f383250caa000c10b8367051208c411c8995051e20a4417805710450a3e186888c851301d41b38289061a0c3c3da882510660ffc0d0872885130d9c414882b0f5e0f8418880bf10460ffc3924283800605ec0b789431052000c0b7815d00ea0084061808f0a1e06362a8817b128606343d8819303ee1f2a0c6c21704620a0c40a400382de000c0d581fd01161d9c0ae818d05120a7c0e78175051d0a7e2e4828e8513200404583e707b2201c0e983250e0d0636001876702de057403a808b05121e7c286850b06520a7c403891703190a7e2b0876708e610cc1ad830906321ffc14f880b089e18444014433835607f4401894302ea073c21944738b8a0a3e4a18802851302d40c6c1f90e9d05be147818d000601d410b816f10121d9c3df8ae3004205742a2854309fe15440cd879f00e61c843c480b10e9e010c3ec87fd05070a2c144416f851e063403a81ab03fa085c1b38231047211cc0c0816f0506206c3e0881d00420574571854509fe066c3cf80930e46030c1848505132a203a0b7c18d02de06643e7416f831a0a3c11c823100ea06ac1b38ae30a8a13fc0cc875f0fa21f2c010815d00ae05bc0494473851e08e4118818d08e60a0c0cc875e88e711cc22d881a88e70d9c0ae8659004201d4571854509fe024c18489950836116e14585aa883720741b8880e851f1ee40fe808b03560634001841b039e0d9c1478263046a0a0c0c981a10fa21f2c38c815d07fe19641b887c488371efc0c987a6851f067c0c987c08507000c03a82170ece1ddc3b48ae3046208d42a0875d0ef214c42f341b1888605fa0c6c003031a0574010807504b62024571854509fe01cc0fa874e831b000c12d8766800706c413c818d000607dc3af41b184f2063400181b10ebd0836163847483631ddc254877113ae1dd20c6c21700ea06b4141854503fe2732001c21704f201d40d685410a961404104820b0006106c0c641718a36041a0b7ca0d0f89047619481ac8123) (ReplayFast.packedGroup 6 0xe3e0e9864e8307074c0c1437b83a616e21b4c1d3129d0d8e0e985e486bf074c2a3435d83a613621a4c1d309950c560e9882085e7074c3d1412f83a604ba166c1d30d7504660e98118858b074c4d442ab83a610e200cc1d30031076e22581da84530894114894c85531aac13e8644852711a413042918fce29a43b1420786a61c2a007c00f040d09c61de8270801f003c144c27d0b99003e13d800e842b10cc03742078b9e177c13f85e0840b0c5403741d183a201ba0edc3dd1551020e0e98179010507564ef8835097613ca0e9c1d303aa09f42ee41d58b8e074e0ea81d310c217420e9c1d504fa074c2d941d58bda09f42ec41d393e6178a0c6c20500dd04fe0e9806e81b70754037c5890cb604fc06d85c90c7601bc19e8347069a195c32a82910ca506161fb8aba827f16ac23f8a9281b7197432d85ef0c7616ac043c38f14a501060fe8040810b1be413e869280e709f4347400f8bbe09f42e5400d86ce0f1c095800d144e0f8c20184ef00e60d9c1e3812b001a289c163800f085a27ac201836f010a20d41bd88270aba1eec1a4802b088a14dc14e408586ce0f1c0958a270b3a1dec2ae82890f76072c115874502ba199431e866b0cd2197c1a3841680e70d9c1e3812b001a19e4513400d885a27ac042800d042a01cc06d400d810a003c103808704a2021400783c706ce04ac25084d7086210bc00681e903b611d423682c500d2036c1b0813f093205a40c6413f93d6100c2ae83c703aa253c2ab813f0525036e0b487a0810f135c0958086810b0f1c26b812b06ce11d40428839076102160068403078e061409584d7001e155c4f580db010a12642ae82ab01c20aa451c42ab875e0aa61258696810b13c44f780850b51036e06d80d714a9061620189eb0aba135c216819108ea04ac41a8261103e257c4a8819710e5021607280e70735003e09583c706ce003c0c2808503220aa454e84c6855306443d240858322003c0c283c70806021415487170f66050c172837e8553061423a87b2810b003c0c284d702560f1c4f5840306ce289c54e83b1056e021425f85890906013c0a1837f052e0da43298a410ad60b32042c1850702050c241400f801e100c04283e309e1021e0c88260810b00341b383c70256289c26b83b1058a11a454e800f086210bc201808503ae074403e8019021e155c04d8069090502164f584030ab901ee4bb897b094e25f2020c75b095612b44cf400f93d6100c2ae8499001a04ac1e3840306ce003c0e28041139202142444041801e126426b8431085e003409583c708060d9c275804100f6289c1d88557058a043c3d189a480831eec3fd8041010e11940c987d6810f0e9c26b8a6e8083129441c400f8932003420181cf010e13ac007804103de12943d940418806003424c81cf010e13ac00783c706ce04ac250804106be0d7403183a8810f126409583c708060d9c1c089c9086a021651383e309dd0106006840309d6003c3fd883d095620c2007c3c706ce04ac250808709ae10c42178a2707620fcc2ab82c5010a28fa006c367078e04ac006800f08062abc559811505560e0426286590d36140c020846f0b4a1f4c154850909060bcc07383628a0711a421c89a90a0514261e3812b001a003c1548403022a0aac1c084c50d36010420183670a121284327469b822a0e0420183c71566002c4f584bd0d2f21141b44691868226ba32cc40300820aa420786588cf30f8c20184f08cb30d7428488308c9b134c326451f887a147a2b7c4030add19461f483e3153a1aea327c6bb156115761e3859115661fcc4e4439584d20e521e6c4d3077a0f342ae464d84d22af224dc3f70af90f361e6849a872b0ef452586c880ff0e5403f464b93b624ea0d0c1a1119910d601e84348a0b08f434f444f8c96113c43785048c97113c431819310cd113e435886f12790a8e18c844e834323ec0d08858826b0efc092813515590a461aa829102560a8a0c1c1d703a6060c4f242a387920a8a039c01300e509160bd817504890a8e20282a28bd70414283458780aa0b4223ec47d03ad10462c384108baf11d41e489b089f70d342ae4435937e13ea1cac5850a460e52000c43f00010aae26482aa830b27ac0c242a386aa0a8a1c2c4350709100618884008433085c10c40c79516031a2c3c58706fa27a2155c2ab070516ce2eb827d0bd51556326827d0d65102e13e8678879f1ac413e864a871f15541c789ad13fe0f3c1e6840a8a7b14f42d946498332238a321c70d00061c72099c01d026518fe0ac866c8bcb1e3c56f85468ba7179413e85d28c6f1abc13e86488c2b09f431f45f18bfe09f42f846118d5209f4321415582aa1a8a141c855110202cc44d425584aa0a0a2f3c59b0965175605e80c3107d0966060887684af095c12c4111822216d22d6c5e70ba914262d685088c1b00c40c445e784fa17a229fc77d007e08fc3f4853e8bb7035455145c5858e0d8a28dc0310fe5143e018850f05d60d84034851b0ddd17061f784f08b771644266899487df0f7453c43df87be0fba2d4c3ed139d08d623282348a3f0c4428f4599889a14e22c7c0310e99151e09782608a8700dc01f83268a7f2b144f8827685b3011c01680d905b10ac616382b0826704cc083453180ea024a28dc0430a35143e175850e8757011c29842e985ba26fa16cc3ab00d2)))) (q (q (ReplayFast.packedGroup 6 0xe9401b8241136605ac3cb403786ce001422c86b4806b0d9c1b58ac4805307040e1816e803b00141b3899507d2105a002c121000a08dc120823d042e0fa41ec84f3038607343ee801d0ffa1ce413c8075050a04742a7401d8242001412083e907b213cc0e187dd005208dc10b801d0fbe09e414282090a9d00761f48121000a08dc12083d909e6070c3ee81cd003a00dc0d281990e321ccc3df87c50f960bac1458034806f0fa4090800504820f6427981c3039a05d41b582c500760e841cb846505ea0bbc235858f027a1e5a01ac7c904f20c3436a40298242001412084968037072427940058242001411f83a5005226cc00d8239042e00d4050825f0fba1f8c3b187df0e3a1bec13c862904fa01e409940358242001411f83a5005226cc00d801d006a06ec0e187e30ec61f9c3f787350df60c440ae861c806b0484002823f074a00a44d9839707420bc400d82390fba00d40e4803701ce05aa01ac7e30ec61f7c39a86fb04f2057430b402980360484002823f0472085c01a85270fc61d8c3f387df0052070c0e687dd0e6a09e40ae807a806b006c0908005047e08e410b801d058e00d43ee81bb01421f8c3b187e70fbe1fbc39a815d00420c44147867d0ac609b428e8106806b0484002801b006208fc11c84bf042e00740ba803504be22443b187df0fde1d2c13c8077017222e201ac1ab042e0b1c09f80bd0e6e1ce4397873b0e7e09e4014807b04fa056c36a803500e203842f8407186ce09f436c836d020618a402e801900e2087a05ec21700ea02f43b68825101e1ffc0ae802108f609e40da866d0a8209b40b840bd842e009402584990eea2064403827900f719b4136810700f3082428c404b887a0c442c9828e803704840028239042e05d41b6804b00f21f7403d8891039a006c06682eb02421f7411f8239003a042413c87ff100e1d3c40087fd061602f41458604821304840fe823f003a0424145880f102628cc40c830b0c01042610185fe819b1dc40ba889110061d4c13c8407017315042a5817280f70fac0908005047201e40258031047e0f9c1b683a3074a0d8c196826080f3012c0908003000a115c050807903861cfa03cc36b07420e5c03c82ef06ba12a43a0407985d61cf2025c1210006001411f83eb07d20f9c1ec804b014201e2025c3e907d60484002823f00060f9c1ec804b00f31ce40d2847c809704840c08005047208fc0ba836d074601ec03c804b06bd01ee0908005072e0e8417a82f1047e0e944d9823900f605ac3ee87490e261e2405c82790be101ee0ba836d07420e9417980cd046a0132002c07b0009028600e80a080f70fa41ec8a008037016c179400582420074163817507420e5c03d82f50522125c3218321000a1cbc39d873513861c9c4a18ad50abe1d043ee8329033606bc399825b0e6d001619082170006006c3b187e70e4e05742b185530a3a144c084810b000a01443cf43218e86000c3fa429182420c8414884978392270a190c1fd092d01ee09089c30a4e0c8403d8291092f125c001874280f7149c1b386810cea070c3ee827900f61f7c11886e0864304844e185270642125c1b38472892f0a44001849689331cfc0ae8774892f1cbc1b8873a88d70fac1f3836d00b60344044801882430dac1b38a95024200c440289c286431de40ae874282430e5c1d082f507d20f644aa84ee80f708043404037858e00d6398879b0f221d6403a815d0a3d00761f383d908d605d41f4836d074a0f6401b81cd06d2007402e803513661df42794035839a0fa41b3836d07b22984090401d83821f740e6832106b60c24163836706da05ac01a84970f361e443ac8713087a007414d85650b2e01ea24bc16b0a1e1e5a190c3e707b20c7c0e6832089270d1c1a985f4892301240324489874e198220dc62d03ad0e9e13e866b10c218f2122c3510b0d086e122800e8267086c09942a7801e0b320bbc02b054d012e0bb804a86bb05e41d3417b82f612e41554259881e0d72041c4730ce9010e02180828187122412c88750186225a12cc0bd10f102ee47c88fd061623da05bc0bb10e202dc20d8846817702ec12c441d909a21440c9884a84170f74191420986521524104820b000a10740da404b80f2012c00c447d8e1a1c3c1f9441b883617521d3c45f074d01ae163806a816f02f405b8842817702ec23e42598de6031412c448f86da0062244c8f9110a02d444e4487868e0d2c3044073868e0cf40398347067a1bd223fc10f00310a1e32f827d0d850a16143827d050911f620d86f301662222237c6db04fa19da236c511091d11ae1ee832680f710f44ee4041808201ea1b9c9f506e50e6e55780da80df0e6c037436986d201ba233c46700dd11a623e806e85470a8c0374437886e01ba21cc49100dd10d6553806e886726ec037442f8e5a01ba18ac31500dd0bce179806e858b0b14037442d892601ba0e4c1c900dd06060c0806e8383070403741c7838e01ba0e5c1cb00dd07160e2806e813b027403741c3838601ba0ddc1bb00dd06fe0df806e837b06f403741b9837201ba0dbc1b700dd025e04b806e83af075c0374425892e01ba0e7c1cf00dd025604a806e813302640374417884a01ba1eec49900dd0e3e1c7806e8137026c0374183830601ba1d7c26f08d50ea60868018874f121c15541d383a619421cdc1d30add) (q (ReplayFast.packedGroup 6 0x2ae05580b88193032405c40a9815202e204ac0950171026604c80b881ab035405c405980b202e202fc05f0171029605280b8819f033c05c4029881a00a215ec3b3066d0ad61ee8320856710142e042af87ba273a156c44d131d01a61638068854f0b1c1b042a5858e0ab2150c2c705650a3e16382ae84830bdc120428985de0902130c2f1048109761aa824084b30b74120425785be0902113c2a10481088e1ad8240840f0d6412041af85b609020c1c2ed048105ee172824082e30bac120416d85c6090202dc05b0481017602e824080c301841204159878a090209bc2bf0481048e15e8240823f1b5413e8670823318a413e86168223185435140ed88161b7206bc2890bc103060f88258817b03340c140b785820f4a053c3a11331027e2d385b1141613e433685590d09018e0318995007e116456883130b21018e2dd806280e712b4253897080c726fc04f82e900c60e2c11a8599150e01cc4bc89910332257204fc063000e264c0918980810b02dc036c0ed0171018e0e482cc808f05ec03182251165001e0038033008e115415a89eb001e0982031c17b1175011e0038ad709da1b9c03182df010a267200ac489074e0a1c36780118da227cc350400795ae00cc05380bd002a001c15a802308aa047c0238011036e035a023c04700da176c07081d680db063404f404781722a8c0b5828f09120e9c042806c800f005405e80a715ae001c06b804701aa06f404fc2770c71011e05380bd000e06340eb40078806005405e80a715ae00cc05c801108d2001c0b88a75013e0b7c02380db04ee088c10380c080db1adc3664015817a029c00a8007031a01b200ac033002a04da060c1af1291005605e86df0b6a0a941b382e3030e029c00a805b01ae05e416140158066005406040bd814e2b5c01984250c5a1b9c56882df05aa02f4088816c802b005453a41118b6a0f14088818706ce095c12e805b054e0bcc08c822700b624d40ac891c854f174c0c68acb068e16b212ec3d100ca005418a416d8c5a1b9c1e280bd030e0b541b380a704ba1c120acc159010902f656b82770b2a264a053c033000a26544df83c5059a07240e681c3014e10bc0ba8187062a1242053c2cd038607340e489bf132a00cc22c8ad10b8605d456b805b0b7610bc34f8217062608dc08c80a7054e02f4447896312da260c100827902d902f6139826f01790a9e4b2898b130a09cc13782a6859b16ec27642c3836e0462060c2cd09ae124205fc851017e030443e415982b2029c039422383ba077c1704207867e0d2c103408581720b0c1a5827d092602120acc24102b20d0c042421383720daa00bc4d50062004c00b821306be0a54306898f070a0fc44fb41b586820a6428389ab036a088a1bac3c904810dae21681d086c7118c22f83308217188c13e861280db075c04d81d100fa176c06c810b00da0d7648f8921095223e2085c1d7013603640e8807d0bb601b446588f903de064c470406d83a2075c03e809b0bb601b4085433787ea0dd2149c4d705250bd617a824080e701cc0428337065b1bf413e869886430b345234313847e1412061c0ef018602e2091c1a510e503a6074812301710c3e08682750a5a083c40b41b1845a06c2185ca31140d0aee15d8240817302e418583a704f617c2185c5f1017209f42fc830b0bee0fd42be85fa861702e413e85fb0bf20c2c24d85f4861702e4266827d0bf613942cf824106ee02e413e86210bf10b0e24386f906a61812155c6ad04fa191a08bc117004d0a9e13c8628835f262c0ca895a824304840d740d783a2035c06d4291931e002c4fb8188800b0d9c00289bc851f0a3c469822f11410a3e116822b115d0a2e031824084e319cc13e86d684d70f6c1f684f084c30034037425f85fe2a1c120425b954222f2120c25b048209f4346425b84b60906120867b0cce184212dc25b04fa0904337827d0afa09ec1fa83a713d61a2212dc25b04fa19ba12dc27d0c36286c2df857b0a01090634586f0847b12fc138421f867e19fa10ec21f043908ee25e8844844f06dc0e7421f845a08ac460421d92a608bc45b4211824e04340a741598c5e0d1c1a681588413218413e861e83e305d40bc8000836b160c0ae84bf0ace0c4c27641af930e2634188888a835701045438474830b09bc315400187ba000406d809b061205a447888b111aa24c4240893282f708ac113894080030f7427683dd01b6026c0bd840506120754000417b84760f7406d809b061200020b9c3dd09d900060b488f111aa24c44868579043a00020b8c3c7077105be163862482b711240bd415984fa1a1a0aac22b12a104ce4d189a109522602090c88b061a0c3c4c4411d823a055c0aa411d8c7e190208ac11508fd042e1e7834705510426133826b0c31041e26484c5001a0aaa081c43507ba0fba066c17502f2074205ec633066e18c205cc6090c1617cc1fc85ff076a17f2050c37b0586006203dc211058901e625b82a7001a133a038c371088500ee0f881d0806f258413c8966806b16040c2402982b213941ea8a1a803b11ec21e8025062211b42984005803a00dc0028367006a265422c817507460e9401483dd0c1e1dcc245846504c100de00e8035000a00fc1b3899507ce0db41d083a3074a0e5c01b82f707ba273c04b829f06c500de00e8367000a26541ad82df006a) (ReplayFast.packedGroup 6 0x1644068187089a021c54e80170179023608681270299022654e8ace80071e140018730806b01644328059101a08c415680310efa227c0e080c3008604b401a408780b208d40384083805a04ac0978065012901c602c81ed13ae074202cc8fb00e2020c47181ed00e2073c0d088fb0106238c02c87990f2e0b6448e81f7095624a2041c193119900be07b8143046600ba038c05904a2016447d80710106021c14a84ec8107021c14a892b039a114c4c788ad0386221c477890700ea09e4048407191f60164118824d010e0a54018892b100a016447d8083049a12fc1188591010e00c4493888712360c442198089115a0e0c038408981ee2b32041c05911f6020c126808791c6066c42c408391f6080c06c891d095a249a02cc8fb010618e448881a510b200c440281cd110e070c4778089010e0234456823700b20032046c0750f3e142c19481f715c624a2044c8fb0c922442043c20311f5020e488819911c607dc204405983ea064413c805880df09e4006405984a207dc4848903120e23cc44c81a5033e214c463844d00b221fc05a80ef159e05c202cc3ab0956241201aca1f01f9001e14480070481003601a800d08de016413680ed09a616da01ac00d08de044401a8271067a281c2c084fd01d900d6237800d006a01641df8111024a1b242c28523027100d615d811108de02ac1038023065e127417f80ed023e0c1401a405f85fe02c202cc00d08de19b452e8110808f026c105400d88de046400680ed0222021c006804702d219b4076885f07f201541ba878b0c9a0a1a023c00d01da134c0238275072a0a1a023c00d02d20ef409580d704320a1c5328083134e16342ad804706ea01740a680ff021a016408f8a530cda0474046405986d20af2023c083134e16142b4857b001a0d3c2c58345097e05cc08f40238576081c198400d801a19b41048110801b008c0c6804700b211bc03683351526160c2bb80d704fa017c14389e70db20034213806f058a2ae202fc023031a011c02c8089023e017c1e381168113008c0c6804700b211bc0368335152616044ff8571057e088c138833b01d9017e23780d7061209f436c827501d2068c1638181013205043f4805f036e28741c580888133009c3c1829906e9016623783bd0046022c04d811f01da02643368059022203fc04f845b050e009c1e38375036a1b6204cc0ed08de008c04d811f012a0264023818d01ae09f4052828704ce058c33a80a9022a058409b8341079902a620183810aba084c08340a584fa0fdc06b89eb0cea017c348837480bf09d4095814f042203fc00c8507026e058202cc18f0221011e237811101520294051802301ae016402380ff022a19d4362828702260ea202cc46f09f216044d68164808f11bc09580470cea0f1c0a78263070208f4076404788de269c2c087bd01d9008e02c811f008e0cd401182870516013c23783bb085616142bd85690b790166023828b009e0afc237827104b61882023c05904fa038401182870516013c23780470432050c02f8271067222f425784770cea16bc072405f85fe026c15740478516017c06a8145027a011c4028a80808f0d34023405981c20a2c027866d01c6033c237805907762a8420a40e381c2008c143866d08de08640a1828b07760c2420a85850af6038c14080e5878628d2071c10505990386237811f00460a1c145834101c609f4132810f01ca017c0708145027a10bc02381c30b220482072c11f01ca0a1a087c0e304fa0a2c08f8023050e0354072c2190fca050c00389f10ce9038e14583bb023e0d04011828700be19b408880e301160f5c0c780ff045608bc56988cb053e248a071c11f00460a1c145866d0bd61b641e383bb07ee0d0420985850af6017c00380e3100a039425f83070452043c08d8143121d0396520828681c70f1c0d680e1027a075c28d830680470a2c02f804f01ca19b401180cf01c6035423783bb082a16142b48059023e27ac1a086d9051e141c14c815d112501661dd88bd04e20bfc535832e80470394336828b009e11bc1dd84150b0a15a453286d900b2036401182bf117a1b5a011c11f0046141c14c815d1105016614580e508de299402f8059028e1b6202cc46f01ca19b406b828b069a016402f818d013603bc44280a502ba006408688aa828f047c14787da81cb09f402c805f009e035c237827501ca0064107810d048605f40a38a65061e19d40c589a704de161429d81a6828f035c02f805901ca00640868275041e090c123845706da04ac2378187051603840718147052608041a68acf12ed0396237828b01ca03840718201069a08344bb40e584020a2c23780a504fa299433a89a70b0a15a41fa83bb009e0b6c072834d08220b3c45e849d056e0cc413842db84ea09bc47a42d588aa0a82166c09b057b153415e84bf052e10ca163c9950836068a161c159044e0dfa058c2bb065d019e058806680d302c403442c181621712153c0b1054d0196058806482d702c44fd4169816205a2078c0b102d502e607880b881d703ac05c40ef81de02e2111c2230171081e10380b880b7016c05c428b851602e204dc09b017106360c680b8857f0d5c05c40d381a602e206ec0dd0171039e07380b88197032c05c40df81be02e2070c0e10171034606880b881c7038c05c40e581ca02e206cc0d90171))) (q (ReplayFast.packedGroup 6 0x22fa029c011086a12240b984bd01f2002c2748013001e115415081d3020e042413b899280a316440eb4013802605ca026c0f10005012e153818c802712e41ee84bd0026002c0258449158e115c1598001013606f409981ef0099012e0088489001a10d41ee84cf00f20de4159809b00ce03c4025885e809b01a4241404b80a609ec30c40438c1e000201acab30735007e030801e805b26043fc8a450d8d00ae2eb8240805306f40e38000804f06340eb4025826e013200fc05d003100460088029134e16142b485830aee0ecc0128187003e0ff413e800d023a00ac0168347025609d4013821b097e13b403d83150afa15541c9852906ea048c4f783b107b213ba013c9a70b0615dc2a683fb01fe0dd4296802702d20a2a015c27d00520474008802b01fe10141ee8029004a007c00884ed04d612fc1b98297064e0c7c04d816904ea0524432892c80630f6c53d402984fa1c0c012801107fa0d941db800d02ae0f3c26985e90a5600a44a380a305f612fc27683dd00f61be405b838d0df9009600883fd04fa009438186cf09a604142608626804b00441fe827d134e160c2bb89e70d420094368402f831a000a012c3b500190046008801f84fa007c31a81010c45004613e80110dfe27ac13e80250d9d00b615489f30d290046006847313d609f401280108057269c2c1852507f2057c04582bc803f04c400f816700060fe403f818c804b09fc006401f803e0f3a010c1670005007e098816704fa000c010801f031a0cd41a8834b067e07ac37c825f0df9007e13e81fd031a007c010833506a20d2c19f86f900be1bf2010c00d031a01440fe801f04fa1c0c09285590f9a14542908389018d007e4fe858d0a2e0fe41a98051092a04d200ec3190561005e00e8017121d0076016852f0652000c010801d119623b40ca88e103ca24840f1857f1139005e01685350aca14cc2a88025003a232c00f891900422474106802b124608b43938285115600bc00b402b803a232c00f8919005600b429a8565088a083414e836f0a5e0ca401088ed0f261e54127864b002e241410b8418805b009400e88cb003e24640bb821704560894455881f121d0096001801d1196007c48c802b10ae24740cb88e108ca27544f0891f124600c40d8401f80420074000891d004200744658ad7005a215c00f802503a2247c21f817f006314bc194802111da1dac03b81e71139009648e8ad710ae0074465800303962214012889d03c6065c470402d803a232c116822b12461214455401d8006008447681c70392221448f801d123a0f9448c820d0095007600181c7110a215c012889d003a243c00181e3033a238200ec0030392247c0e38885004223b40168919123a0ab4455815d003900b6001802111da072448f847b038e221401f84590b22263c11888ab03662412010c021110a000c0ee81bf03be063444e891f124202cc23c8857123a08340bd84011231009605180b301d500860de8002802f23b413c89048007021c001804f0086008400b819b11c2031405c81cd006900860128017801a005c010824b1555009602c800300860084156804f002e021c0cd88d71146009447281cd01d221ec10180750f3e142c1948ae303f2239a012c08700b2000c0218021055a228c00b88d7091a10dc09f8217047e08c424f88e911b6237c21d837104f212d426185a301e5008600180870042066c0d288dc8043000c04388d9033a23d2001c0170006074401080590b3221941ae83ff11fe12b4497400380b20834001802504060254010802d010e016402d8429091e080c14580d9088e1d94238807d00d6061c13b4025800607340188021005a016422387870f0a23d443288f9004a060c2388461153a01ac024813b00c901ae02d81830862020c54e4025800601642238021002e021c1a88acf01921372001c0590042000c106801711d621f403a8059039e05ec0b888f711f20c340128ae30eca23fa012c025002e23ac03a85410a8a158427f829b012611040ae89010fd22292001c05900061d94043820300d601f603e819911ce12ac470407d82a6244a035c021002e021c06881fa800701640108017039e20341568003101a061c1068183035e0952010c017010e0164427806b10a22134101819910aa0ab4424807d039a03a4420807500420574047850b06522b8c0fc885c80fb2144043805900d6113442d84a90a72217200bc087002e01ac0e080e900fa21440e1885b03e612a442e407d802e021c03581c101d201f446c81c311ca07cc25488e680fb066c00b8059010e01ac0e080e900fa07cc47f887d038623f423c820d04b2100447b407d817e02e2035c41d0087010c0cb819b1189010e04389d911b1005e00b8059008601ac432807d118a23e4044820d02f623dc015844502ee14d42b2829b01760c340e2887c8113085c11582770286229203ec059002e010c4328193119612ac25688d10eca233a035c03114b62322022c07d15c1010e043805900862194470404380b2021c46c80430eca12ac4734043810e236401ac4ad11c900c6043803111b2067c4614031833206544624017810e00d401880170efe1e140cc878c806301641068182802f01640e08031101a00d42268187002e0114046804310ca030a022c05900d60114044401780b200c40e081710186010c44f8179025a) (q (ReplayFast.packedGroup 6 0xf1c4f580150012003c1a1826709c1000600080070319000600e82bb000a001c0108375004e000c000844b01960062002c007002202ac00480ef00da001401783430f8d00460088009000e006c00b800501710076106801c8037001c0b3801b0576009a00dc01b003b00240078343040225da00dc007089a006c0678363159d006e003801a803314e40114007800e003a00bc343002d003e0238009001a139402883f7001e047435f400b80120fdc17e832a801300240054007800e09bc146401389ce00c2003c00d03fe0ebc02140018002001a005c00100950026000820905510016145802080030f74004801307ba0024202800104d60c7a000c3dd001200640208001000a002a00cc1f10002006422f801d08460d2200ec3dd080a07c400484f303b60ad200cc00907ba007c04b800108ce10140f88025003a0c7c180803105fe0d2423084650032083410180530002085c1ee80090612180c49c860712e900663be829f06bd00260198029006a00241068035001200cc18e809d09da278423280190efa113a00cc03500660c740668025009a0dd41018001030e08441b481290059002600080250066013418e80cd013a025c004857506ea0bd409b801902d2198a01ac03307ae000a019c0090205009601283dd080a026c00485c0805f05140b3402587ba0092013c37505160982012c09b031a007e191801103ad00761068009003a11c40bd801108ca113a00ec45108960102005c1e900750026004825904ae004400e800b02d22b0a00ec1e10012096400582031301002e00e800904ae09640058011158500760c6800b002201c2005c0110012095c12c80dd01ce073c0f6848280130044004801f01ce0a8c06e80e703ae007401e800b08a20a9410280d315de100c213838f016e0fb45158034803f05a4004c009003a00bc2764009866a0a5c004831909da12fc27b85850ae601441e083350d9616bc23b824505920afc15c832c801300e400882c1004e00240df803280130f040048025066a004414b80370072036c0e7848d03fa007c25f84b3041a16842cd88b50ada15ec00a82c904920e441318a24806f00740e880db01be0c6c5704033806600e400882a301d20b040558aee806b005411d821c80130044004801d006a002400e8011007e0b02012c025002200f400e8037007f0c6c0db80da806f009401e801d00220b0401ac095004d009601e801d002200d401282c106360c5c06d817903b207740ef82a7081e028405780b7014e2a0c07a8069075a0b4c561402580220a8c0124035806a037c0014035807a00740088026803b114400e402f88aa0b5415884cd000100960eb81d10072011200fc4f70bcd006e05580848023164403180058036059c017800d006a06ec00d801f000a03c4008803f08b200dc0f3817505061b4c118829108ba0944129801900aa009201bc01f03ce004407881c905061df450f40358036013200fc1c70099001600d816b030e00140b6803f00ca012411382e7009e05f4268804d002207f401b401b8036015c145801f038e00d201bc1a90a7a137a00fc4050036015c145825702d2007c01a81c913a100d60b48002803f006c02b828b080a080c12b800d052a08e400f8303064a070c0e48059006d00ae165838705a1006e00d83ed00ae116401f803502ea05cc11f87e9042205240a7812906d205a411182ae8037116401f803502ea006c04d81c70636016c108802b06d1006e02b840508b200fc01a800500b6006c094814f0fd2105a02dc77d082d006e0c381750422006418183f30102016c0b4814901d21fa400d405b844601b40e483de80af116401f805680b30d4c19f832d015a017a00fc459007e00d4046801e80af27ac150402b8252116401f8035030e001402c81370055007e22c803f006a05d400c812900b6007c1508057083d016e0a5898f02a101661018055041a21a202bc77d131e284a029c353067e0cb2008c0110309014600886828097004433e404780221a12021c0110d39003e008864080030f74000800f002700a413582ae801f0f7427680110086122400083dd001e10e410182690372003402580510892192c29c8013008d0146008897704f6087a025c2ff0356128c0f989e114a2017a023c81100e60f2c4b5404380020f7404d8047031a0142009c10704ed000600080130382164408140138026012c008848904d205cc25f8001066a0f7426d85af06fa12c424e805704ba010c106805280af0044006848904f61432025c3dd0136009a009c013002221142444043880a0f74153816f152100d61ba83c705410006008840507ba000402180310a8600d4009833503121fb42c883e10136071c2448011009607fc2718682809725fc11089688087010c000840507ba266c2c88439064e0bfc025403586ce00d41cc839d073e0b5c0088035078e05cc2448109098a0004009853f12c601bc4c14035800200d42c88894806b0f74202803500ad010e00084050086056411382c30fd2225202bc7f30001010e00083dd153610d2009c40507ba05cc00981d50586010c0b980570026097425c843507c60f741358215080a133c2108449158e0f8417c8053837a04ca009c173002603ec25e40138022004c0b9840507ba10d41f484e903aa12f407c848900a60acc04d82a7094203040ad845702aa) (ReplayFast.packedGroup 3 0x1a00741e78001000a0054139802280030004010810a80030084006800100160f3c3108585000e000c31b40078c4216142b480170022006400d80ff001200ac1c8804f0292098c27d400180160f3c3108585000e000c31b801f0556000406986210b0a15a42bd8017002a10443b08009093a123415b800f0665002e0038013079e155400582aa8027081c000400f8026003a011c30b001d0086104800e801314a4004401f93f2002200ec4f5001d006e283800880330a64004401787ee002200ac201001d00461a18008800b0d1c00440038806)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15221 : (runProg 6 (evenMask 217) (s15221,get4 s15221 0) p15221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h30 h56 h60 h64 h78 h84 h87 h91 h95 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u96 := (R u95 (R u91 (R u87 Z1603 87) 91) 95)
  have u93 := (R u95 (R u91 (R u87 Z1609 87) 91) 95)
  have u79 := (R u95 (R u91 (R u87 Z1615 87) 91) 95)
  have u127 := (R u95 (R u91 (R u87 Z1616 87) 91) 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) u127 127)
  have good : Claims4 f s15221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6510,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u56 (R u20 Z1219 20) 56),(R u109 Z2360 109),(R Z4851 u93 93)⟩,⟨⟨(R u65 Z231 65),(R Z6922 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u30 Z1531 30),(R u113 Z2714 113),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z471,(R Z7341 u16 16),Z471,Z471⟩,(R u109 Z1924 109),Z3322,(R (R Z5778 u96 96) u127 127)⟩,⟨⟨Z926,(R (R (R Z7681 u52 52) u64 64) u128 128),Z926,Z926⟩,Z2204,Z3758,(R Z6240 u16 16)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6568 u64 64) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u30 Z1314 30),(R u113 Z2506 113),(R (R Z4916 u78 78) u112 112)⟩,⟨⟨(R Z298 u78 78),(R Z7173 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1768,(R u87 Z2829 87),(R (R Z5237 u79 79) u96 96)⟩,⟨⟨(R Z510 u78 78),(R Z7385 u16 16),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1991,Z3432,Z5986⟩,⟨⟨(R u20 Z1001 20),(R (R (R Z7845 u52 52) u64 64) u128 128),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u107 Z2232 107),Z3831,(R (R (R Z6292 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨Z87,(R Z6715 u16 16),Z87,Z87⟩,Z1353,(R u49 Z2530 49),(R (R (R Z5063 u78 78) u79 79) u96 96)⟩,⟨⟨Z366,(R (R Z7292 u64 64) u128 128),Z366,Z366⟩,(R u107 Z1827 107),(R u60 Z2962 60),(R Z5482 u22 22)⟩,⟨⟨Z604,Z7447,Z604,Z604⟩,Z2060,Z3521,Z6090⟩,⟨Z1127,(R u60 (R u43 Z2250 43) 60),Z3884,Z6362⟩⟩,⟨⟨⟨Z182,(R Z6788 u52 52),Z182,Z182⟩,(R u91 Z1410 91),(R u113 Z2603 113),(R (R Z5117 u78 78) u96 96)⟩,⟨⟨Z396,(R Z7314 u16 16),Z396,Z396⟩,Z1877,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z5724 u93 93) u127 127)⟩,⟨⟨(R Z746 u16 16),Z7572,(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R Z2100 u112 112) u120 120),Z3635,Z6180⟩,⟨(R u95 (R u87 Z1179 87) 95),(R u109 Z2319 109),(R (R Z4514 u93 93) u96 96),Z6452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6522,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1275 u27 27),(R u45 (R u43 Z2393 43) 45),(R (R Z4863 u96 96) u112 112)⟩,⟨⟨Z244,Z6976,Z244,Z244⟩,(R (R u30 (R Z1545 u22 22) 30) u62 62),(R u113 Z2726 113),(R Z5159 u78 78)⟩,⟨⟨Z484,(R Z7350 u16 16),Z484,Z484⟩,Z1943,Z3353,(R Z5797 u112 112)⟩,⟨⟨(R Z933 u84 84),Z7750,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u43 Z2213 43),Z3762,(R Z6250 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6654 u52 52),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 Z1320 30),(R u113 Z2510 113),(R (R Z5002 u93 93) u96 96)⟩,⟨⟨(R u87 Z332 87),(R Z7178 u16 16),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1775,(R u56 Z2844 56),(R (R Z5268 u79 79) u96 96)⟩,⟨⟨(R u107 Z547 107),(R (R Z7389 u16 16) u52 52),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1995,Z3460,Z6014⟩,⟨(R (R u20 Z1015 20) u52 52),(R u107 Z2236 107),Z3859,Z6310⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6748 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1359 u94 94),(R u113 Z2550 113),(R (R Z5067 u78 78) u79 79)⟩,⟨⟨Z380,(R Z7297 u16 16),Z380,Z380⟩,(R Z1858 u52 52),(R u126 Z2989 126),(R (R Z5607 u93 93) u127 127)⟩,⟨⟨Z612,(R Z7474 u52 52),Z612,Z612⟩,Z2064,Z3553,(R Z6106 u16 16)⟩,⟨Z1134,(R u107 Z2277 107),(R (R Z4130 u22 22) u78 78),Z6378⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6824 u52 52),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u60 (R u20 Z1428 20) 60),(R u113 Z2616 113),(R (R Z5122 u78 78) u112 112)⟩,⟨⟨Z400,(R Z7318 u16 16),Z400,Z400⟩,Z1881,(R u126 (R u109 Z3139 109) 126),(R (R Z5738 u93 93) u112 112)⟩,⟨⟨(R (R (R (R Z827 u78 78) u79 79) u96 96) u112 112),(R Z7638 u52 52),(R (R (R (R Z827 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z827 u78 78) u79 79) u96 96) u112 112)⟩,(R u109 (R u107 Z2139 107) 109),Z3654,Z6194⟩,⟨(R u95 (R u87 Z1183 87) 95),(R u109 Z2323 109),(R (R Z4570 u96 96) u112 112),Z6468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6544,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z1284 91),(R Z2456 u64 64),Z4876⟩,⟨⟨(R Z270 u22 22),Z6997,(R Z270 u22 22),(R Z270 u22 22)⟩,(R u113 (R u65 Z1714 65) 113),(R u126 Z2768 126),(R Z5166 u78 78)⟩,⟨⟨Z495,(R (R Z7357 u16 16) u52 52),Z495,Z495⟩,Z1962,Z3378,Z5962⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z7758 u64 64) u128 128),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u43 Z2222 43),Z3774,(R Z6266 u16 16)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6672 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1335,(R u113 Z2514 113),(R Z5013 u96 96)⟩,⟨⟨Z353,(R (R (R Z7187 u16 16) u64 64) u128 128),Z353,Z353⟩,Z1780,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R (R Z5272 u79 79) u96 96) u112 112)⟩,⟨⟨Z565,(R (R (R Z7394 u16 16) u64 64) u128 128),Z565,Z565⟩,Z2047,Z3491,(R Z6038 u16 16)⟩,⟨(R (R Z1065 u22 22) u23 23),(R u107 Z2241 107),Z3863,(R Z6330 u52 52)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z6767 u16 16),(R u20 Z158 20),(R u20 Z158 20)⟩,(R u95 (R u91 Z1391 91) 95),(R u113 Z2554 113),(R (R (R Z5092 u22 22) u78 78) u96 96)⟩,⟨⟨Z386,(R Z7304 u16 16),Z386,Z386⟩,(R Z1863 u52 52),Z2999,(R (R Z5616 u96 96) u127 127)⟩,⟨⟨Z616,(R (R (R Z7482 u52 52) u64 64) u128 128),Z616,Z616⟩,(R u56 Z2068 56),Z3602,Z6130⟩,⟨(R Z1143 u94 94),(R u45 Z2309 45),(R (R Z4152 u78 78) u96 96),Z6394⟩⟩,⟨⟨⟨Z194,(R (R Z6873 u64 64) u128 128),Z194,Z194⟩,(R u60 Z1432 60),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5140 u78 78) u93 93)⟩,⟨⟨Z405,(R (R (R Z7331 u16 16) u64 64) u128 128),Z405,Z405⟩,Z1885,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z5756 u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7649,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2175,Z3680,(R Z6214 u52 52)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R u109 Z2327 109),(R (R Z4757 u78 78) u93 93),Z6482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6554,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u30 Z1308 30),(R u49 Z2491 49),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z285,(R Z7057 u16 16),Z285,Z285⟩,Z1742,(R u126 Z2780 126),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨Z505,(R Z7377 u16 16),Z505,Z505⟩,Z1981,Z3412,Z5974⟩,⟨⟨(R u20 Z994 20),(R Z7833 u52 52),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u107 Z2227 107),Z3823,(R (R Z6276 u16 16) u52 52)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z6688 u52 52) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1342,(R u113 Z2521 113),(R Z5042 u112 112)⟩,⟨⟨Z359,(R (R Z7247 u64 64) u128 128),Z359,Z359⟩,(R u43 Z1789 43),(R u113 Z2928 113),(R (R (R Z5459 u22 22) u93 93) u112 112)⟩,⟨⟨(R Z590 u16 16),Z7428,(R Z590 u16 16),(R Z590 u16 16)⟩,Z2054,Z3501,Z6062⟩,⟨(R u87 Z1072 87),(R u43 Z2246 43),Z3880,(R (R Z6346 u64 64) u128 128)⟩⟩,⟨⟨⟨Z172,(R (R Z6774 u16 16) u52 52),Z172,Z172⟩,(R u91 Z1395 91),(R u113 Z2558 113),(R (R Z5096 u22 22) u78 78)⟩,⟨⟨Z392,(R Z7308 u16 16),Z392,Z392⟩,Z1870,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R Z5711 u93 93) u96 96)⟩,⟨⟨(R u45 Z634 45),(R Z7526 u52 52),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2082,Z3618,(R Z6170 u16 16)⟩,⟨(R u87 Z1175 87),(R u109 Z2314 109),(R (R Z4188 u78 78) u127 127),Z6404⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6895,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u30 Z1471 30),(R u49 Z2682 49),(R (R (R Z5147 u78 78) u93 93) u127 127)⟩,⟨⟨(R u65 Z446 65),(R Z7337 u16 16),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1889,(R (R Z3234 u31 31) u64 64),(R (R Z5763 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7677 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2195,Z3710,Z6226⟩,⟨(R u95 (R u87 Z1194 87) 95),(R u45 Z2333 45),(R (R Z4763 u78 78) u112 112),(R (R Z6490 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6514 u52 52),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u56 (R u20 Z1220 20) 56),(R u126 (R u109 Z2361 109) 126),(R Z4853 u93 93)⟩,⟨⟨(R u65 Z232 65),(R Z6925 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u30 (R Z1540 u22 22) 30),(R u113 Z2718 113),(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨Z472,(R Z7343 u16 16),Z472,Z472⟩,(R u109 Z1925 109),Z3324,(R (R (R Z5782 u96 96) u112 112) u127 127)⟩,⟨⟨Z927,(R Z7692 u52 52),Z927,Z927⟩,Z2205,Z3759,(R Z6244 u16 16)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6630,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1317,(R u113 Z2507 113),(R (R Z4927 u79 79) u96 96)⟩,⟨⟨Z300,(R Z7174 u16 16),Z300,Z300⟩,Z1769,(R u87 Z2832 87),(R (R (R Z5258 u79 79) u93 93) u96 96)⟩,⟨⟨(R Z511 u78 78),(R Z7386 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1992,Z3434,Z5990⟩,⟨⟨(R u20 Z1003 20),(R (R (R Z7847 u52 52) u64 64) u128 128),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u107 Z2233 107),Z3842,Z6296⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6719,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1354 u94 94),(R u49 Z2531 49),(R (R Z5064 u78 78) u79 79)⟩,⟨⟨Z369,(R Z7293 u16 16),Z369,Z369⟩,(R u107 Z1828 107),(R Z2971 u62 62),(R (R Z5598 u93 93) u96 96)⟩,⟨⟨Z605,(R Z7448 u52 52),Z605,Z605⟩,(R u56 Z2061 56),Z3522,Z6094⟩,⟨Z1128,(R u60 (R u43 Z2252 43) 60),Z3885,Z6364⟩⟩,⟨⟨⟨Z185,(R (R Z6792 u64 64) u128 128),Z185,Z185⟩,Z1413,(R u113 Z2604 113),(R Z5118 u78 78)⟩,⟨⟨Z397,(R (R Z7315 u16 16) u52 52),Z397,Z397⟩,Z1878,Z3105,(R Z5725 u93 93)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z7592 u52 52),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R (R Z2101 u112 112) u120 120),Z3637,Z6186⟩,⟨(R u87 Z1180 87),(R u109 Z2320 109),(R (R Z4516 u93 93) u96 96),Z6454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6526,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1276 u27 27),(R u45 (R u43 Z2394 43) 45),(R (R Z4867 u96 96) u127 127)⟩,⟨⟨Z247,Z6994,Z247,Z247⟩,(R u30 Z1636 30),Z2731,(R (R Z5160 u78 78) u112 112)⟩,⟨⟨Z485,(R Z7351 u16 16),Z485,Z485⟩,Z1955,Z3372,(R Z5818 u112 112)⟩,⟨⟨Z936,(R Z7754 u52 52),Z936,Z936⟩,(R u43 Z2214 43),Z3763,(R Z6252 u16 16)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6658,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1324 30),(R u113 Z2511 113),(R Z5003 u93 93)⟩,⟨⟨(R u87 Z336 87),(R Z7182 u16 16),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1777,(R u56 Z2850 56),(R (R Z5269 u79 79) u96 96)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z7390 u16 16) u52 52),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z2017,Z3465,(R (R Z6026 u64 64) u128 128)⟩,⟨Z1042,(R u107 Z2237 107),Z3860,Z6312⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6764 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u95 (R u91 Z1387 91) 95),(R u113 Z2551 113),(R (R (R Z5068 u78 78) u79 79) u112 112)⟩,⟨⟨Z381,(R Z7301 u16 16),Z381,Z381⟩,(R Z1860 u52 52),(R u126 Z2990 126),(R Z5608 u96 96)⟩,⟨⟨Z613,Z7475,Z613,Z613⟩,(R u56 Z2065 56),Z3557,Z6122⟩,⟨Z1137,(R u45 Z2299 45),(R Z4138 u78 78),(R Z6382 u52 52)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z6828 u64 64) u128 128),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u60 Z1429 60),(R u113 Z2617 113),(R (R Z5126 u78 78) u127 127)⟩,⟨⟨Z401,(R Z7320 u16 16),Z401,Z401⟩,Z1882,(R u126 Z3189 126),(R (R Z5742 u93 93) u127 127)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z7646,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,(R u109 (R u107 Z2140 107) 109),Z3656,Z6196⟩,⟨(R u87 Z1184 87),(R u109 Z2324 109),(R (R Z4572 u96 96) u112 112),Z6470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6546,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1296 91),(R Z2457 u16 16),(R (R Z4904 u78 78) u79 79)⟩,⟨⟨(R Z272 u22 22),Z7016,(R Z272 u22 22),(R Z272 u22 22)⟩,(R u113 (R u65 Z1720 65) 113),(R u126 Z2769 126),(R (R Z5167 u78 78) u112 112)⟩,⟨⟨Z499,(R Z7359 u16 16),Z499,Z499⟩,Z1966,Z3380,(R Z5966 u16 16)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z7762 u52 52) u64 64) u128 128),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u43 Z2223 43),Z3810,(R Z6270 u16 16)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6674 u52 52),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1336,(R u113 Z2517 113),(R Z5014 u96 96)⟩,⟨⟨Z354,Z7196,Z354,Z354⟩,Z1781,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R (R Z5276 u79 79) u96 96) u127 127)⟩,⟨⟨Z579,(R (R (R Z7396 u16 16) u64 64) u128 128),Z579,Z579⟩,Z2048,Z3493,Z6046⟩,⟨(R Z1067 u22 22),(R u43 Z2243 43),Z3864,(R Z6332 u52 52)⟩⟩,⟨⟨⟨Z159,(R Z6768 u16 16),Z159,Z159⟩,(R u95 (R u91 Z1392 91) 95),(R u113 Z2555 113),(R (R Z5093 u22 22) u78 78)⟩,⟨⟨Z388,(R Z7305 u16 16),Z388,Z388⟩,Z1866,(R u60 (R u43 Z3005 43) 60),(R (R Z5708 u93 93) u96 96)⟩,⟨⟨Z617,(R (R Z7488 u64 64) u128 128),Z617,Z617⟩,(R u56 Z2069 56),Z3613,(R Z6150 u52 52)⟩,⟨(R Z1145 u94 94),(R u45 Z2311 45),(R Z4158 u78 78),Z6396⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6877 u52 52) u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u60 (R u20 Z1433 20) 60),(R (R Z2677 u84 84) u120 120),(R (R Z5141 u78 78) u93 93)⟩,⟨⟨(R u1 Z414 1),(R Z7332 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1886,(R u126 (R Z3209 u94 94) 126),(R (R Z5760 u96 96) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7651 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2176,Z3684,(R Z6216 u52 52)⟩,⟨(R u87 Z1190 87),(R u109 Z2328 109),(R (R Z4758 u78 78) u96 96),Z6484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6558,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1310,(R u49 Z2496 49),(R Z4912 u78 78)⟩,⟨⟨Z289,(R Z7058 u16 16),Z289,Z289⟩,Z1754,(R Z2783 u120 120),(R (R Z5182 u78 78) u127 127)⟩,⟨⟨(R Z506 u78 78),(R (R Z7378 u16 16) u52 52),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1982,Z3415,Z5976⟩,⟨⟨(R u20 Z995 20),(R Z7834 u52 52),(R u20 Z995 20),(R u20 Z995 20)⟩,(R u107 Z2228 107),Z3828,(R Z6278 u16 16)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6694,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1343,(R u49 Z2527 49),(R (R (R Z5058 u22 22) u78 78) u79 79)⟩,⟨⟨Z360,Z7251,Z360,Z360⟩,(R u107 Z1815 107),(R u113 Z2937 113),(R (R (R Z5463 u22 22) u93 93) u127 127)⟩,⟨⟨Z599,(R Z7429 u52 52),Z599,Z599⟩,(R u56 Z2055 56),Z3510,Z6074⟩,⟨Z1122,(R u43 Z2247 43),Z3881,(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨⟨Z174,(R Z6775 u16 16),Z174,Z174⟩,(R u95 (R u91 Z1397 91) 95),Z2575,(R (R (R Z5097 u22 22) u78 78) u112 112)⟩,⟨⟨Z393,(R Z7309 u16 16),Z393,Z393⟩,Z1873,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R (R Z5712 u93 93) u96 96) u112 112)⟩,⟨⟨(R u30 Z677 30),(R Z7552 u52 52),(R u30 Z677 30),(R u30 Z677 30)⟩,Z2088,Z3619,(R Z6172 u16 16)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R u109 Z2315 109),(R (R Z4214 u79 79) u96 96),(R Z6432 u52 52)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6918 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u30 Z1520 30),(R u49 Z2688 49),(R (R Z5148 u78 78) u96 96)⟩,⟨⟨(R u65 Z449 65),(R (R Z7338 u16 16) u52 52),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1890,(R (R Z3235 u31 31) u64 64),(R (R Z5767 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7678 u52 52),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2201,Z3735,(R (R Z6232 u64 64) u128 128)⟩,⟨(R u87 Z1197 87),(R u45 Z2334 45),(R (R Z4767 u78 78) u127 127),(R (R Z6492 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6516 u52 52),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u87 Z1230 87),(R u126 (R u109 Z2363 109) 126),(R Z4860 u96 96)⟩,⟨⟨(R u65 Z237 65),(R Z6926 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R u113 Z2719 113),(R (R (R Z5156 u78 78) u96 96) u127 127)⟩,⟨⟨Z478,(R Z7347 u16 16),Z478,Z478⟩,(R u109 Z1931 109),Z3328,Z5789⟩,⟨⟨(R Z930 u84 84),(R Z7718 u52 52),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2206,Z3760,(R Z6246 u16 16)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6638,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u30 Z1318 30),(R u113 Z2508 113),(R Z4980 u93 93)⟩,⟨⟨(R u87 Z329 87),(R Z7176 u16 16),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1771,(R (R Z2834 u120 120) u127 127),(R (R Z5262 u79 79) u93 93)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1993,Z3452,Z6006⟩,⟨(R u20 Z1006 20),(R u107 Z2234 107),Z3854,Z6304⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6732 u16 16),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1355 u94 94),(R u49 Z2532 49),(R (R Z5065 u78 78) u79 79)⟩,⟨⟨Z372,(R Z7295 u16 16),Z372,Z372⟩,(R u107 Z1830 107),(R u126 Z2978 126),(R Z5599 u93 93)⟩,⟨⟨Z608,(R (R Z7452 u64 64) u128 128),Z608,Z608⟩,Z2062,Z3524,(R (R Z6100 u64 64) u128 128)⟩,⟨Z1131,(R u107 Z2270 107),(R Z3978 u78 78),Z6374⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z6801 u52 52),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u20 Z1424 20),(R u113 Z2605 113),(R Z5119 u78 78)⟩,⟨⟨Z398,(R Z7316 u16 16),Z398,Z398⟩,Z1879,(R u45 Z3121 45),(R Z5726 u93 93)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z7618 u52 52),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u45 (R u43 Z2103 43) 45),Z3639,Z6188⟩,⟨(R u87 Z1181 87),(R u109 Z2321 109),(R Z4558 u96 96),Z6456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6532 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1279,(R u45 (R u43 Z2395 43) 45),Z4868⟩,⟨⟨Z262,Z6995,Z262,Z262⟩,(R (R (R Z1650 u16 16) u31 31) u64 64),Z2734,(R (R Z5164 u78 78) u127 127)⟩,⟨⟨Z488,(R (R (R Z7352 u16 16) u64 64) u128 128),Z488,Z488⟩,Z1956,Z3375,Z5954⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z7755,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u43 Z2216 43),Z3764,(R Z6254 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6662,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u30 Z1325 30),(R u113 Z2512 113),(R (R Z5007 u93 93) u112 112)⟩,⟨⟨(R u87 Z342 87),(R (R Z7183 u16 16) u52 52),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1778,(R u56 Z2856 56),(R (R Z5270 u79 79) u96 96)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R (R Z7391 u16 16) u52 52) u64 64) u128 128),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,Z2043,Z3467,(R (R Z6028 u64 64) u128 128)⟩,⟨(R (R Z1063 u22 22) u23 23),(R u107 Z2238 107),Z3861,Z6322⟩⟩,⟨⟨⟨Z139,(R Z6765 u16 16),Z139,Z139⟩,(R u91 Z1388 91),(R u113 Z2552 113),(R (R (R Z5072 u78 78) u79 79) u127 127)⟩,⟨⟨Z383,(R (R Z7302 u16 16) u52 52),Z383,Z383⟩,(R Z1861 u52 52),(R u126 Z2991 126),(R Z5609 u96 96)⟩,⟨⟨Z614,Z7477,Z614,Z614⟩,(R u56 Z2066 56),Z3559,Z6124⟩,⟨Z1140,(R u45 Z2300 45),(R (R Z4146 u78 78) u93 93),(R Z6384 u52 52)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z6847 u64 64) u128 128),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u20 Z1430 20),Z2626,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨⟨Z402,(R Z7326 u16 16),Z402,Z402⟩,Z1883,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R (R Z5746 u93 93) u112 112) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7647 u52 52),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u107 Z2141 107) 109),Z3658,Z6206⟩,⟨(R u95 (R u87 Z1185 87) 95),(R u109 Z2325 109),(R (R Z4588 u96 96) u127 127),(R Z6476 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6550 u52 52),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1305 u93 93),(R (R Z2458 u16 16) u64 64),(R Z4908 u78 78)⟩,⟨⟨Z276,(R (R Z7021 u64 64) u128 128),Z276,Z276⟩,(R u113 (R u65 Z1723 65) 113),(R u126 Z2777 126),(R (R Z5171 u78 78) u127 127)⟩,⟨⟨Z500,(R Z7360 u16 16),Z500,Z500⟩,Z1969,Z3392,Z5970⟩,⟨⟨(R u20 Z991 20),Z7763,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u43 Z2224 43),Z3813,(R Z6272 u16 16)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6680 u52 52),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1337,(R u113 Z2518 113),(R (R Z5016 u96 96) u112 112)⟩,⟨⟨Z356,(R Z7197 u52 52),Z356,Z356⟩,Z1782,(R u49 Z2902 49),(R (R Z5432 u22 22) u93 93)⟩,⟨⟨(R Z587 u16 16),(R Z7406 u52 52),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2049,Z3495,Z6054⟩,⟨(R Z1068 u23 23),(R u43 Z2244 43),Z3866,Z6334⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6769 u16 16),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u95 (R u91 Z1393 91) 95),(R u113 Z2556 113),(R (R Z5094 u22 22) u78 78)⟩,⟨⟨Z390,(R (R (R Z7306 u16 16) u64 64) u128 128),Z390,Z390⟩,Z1867,(R u107 (R u91 Z3041 91) 107),(R (R Z5709 u93 93) u96 96)⟩,⟨⟨(R u45 Z622 45),(R Z7507 u52 52),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2076,Z3614,(R Z6152 u52 52)⟩,⟨(R Z1146 u94 94),(R u45 Z2312 45),(R (R Z4170 u78 78) u112 112),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6885 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u91 Z1442 91),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5142 u78 78) u93 93)⟩,⟨⟨(R u65 Z434 65),(R Z7333 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1887,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5761 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7667,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2177,Z3686,Z6218⟩,⟨(R u95 (R u87 Z1191 87) 95),(R u45 Z2330 45),(R Z4760 u78 78),Z6486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6562,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1312 30),(R u49 Z2499 49),(R Z4913 u78 78)⟩,⟨⟨Z292,(R Z7062 u16 16),Z292,Z292⟩,Z1755,Z2787,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩,⟨⟨(R Z507 u78 78),(R (R Z7383 u16 16) u52 52),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1985,Z3417,Z5982⟩,⟨⟨(R u20 Z997 20),(R (R (R Z7836 u52 52) u64 64) u128 128),(R u20 Z997 20),(R u20 Z997 20)⟩,(R u107 Z2229 107),Z3829,(R Z6282 u16 16)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6708 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1347,(R u49 Z2528 49),(R (R Z5060 u78 78) u79 79)⟩,⟨⟨Z363,(R (R Z7277 u64 64) u128 128),Z363,Z363⟩,(R u107 Z1818 107),Z2942,(R (R (R Z5468 u22 22) u96 96) u112 112)⟩,⟨⟨Z602,(R (R Z7433 u64 64) u128 128),Z602,Z602⟩,(R u56 Z2057 56),Z3515,(R Z6082 u52 52)⟩,⟨Z1124,(R u60 (R u43 Z2248 43) 60),Z3882,Z6356⟩⟩,⟨⟨⟨Z176,(R Z6776 u16 16),Z176,Z176⟩,(R u95 (R u91 Z1398 91) 95),(R u49 Z2588 49),(R (R (R Z5101 u22 22) u78 78) u127 127)⟩,⟨⟨Z394,(R Z7310 u16 16),Z394,Z394⟩,Z1875,(R (R u60 Z3075 60) u64 64),(R (R (R Z5716 u93 93) u96 96) u127 127)⟩,⟨⟨(R u30 Z688 30),(R (R Z7556 u64 64) u128 128),(R u30 Z688 30),(R u30 Z688 30)⟩,(R (R Z2096 u112 112) u120 120),Z3620,Z6174⟩,⟨(R u87 Z1177 87),(R u109 Z2316 109),(R (R Z4216 u79 79) u96 96),(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6920 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1522 30),(R u49 Z2694 49),(R (R Z5149 u78 78) u96 96)⟩,⟨⟨Z455,(R Z7339 u16 16),Z455,Z455⟩,(R u45 Z1892 45),(R (R Z3236 u31 31) u64 64),(R (R Z5769 u96 96) u112 112)⟩,⟨⟨Z883,(R Z7679 u52 52),Z883,Z883⟩,Z2202,Z3739,(R Z6236 u16 16)⟩,⟨Z1201,(R u45 Z2336 45),(R (R Z4774 u79 79) u96 96),Z6494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6518,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1253 u84 84) u96 96) u120 120),(R u45 (R u43 Z2383 43) 45),(R Z4862 u96 96)⟩,⟨⟨(R u65 Z239 65),(R (R Z6927 u16 16) u52 52),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R u30 (R Z1544 u22 22) 30) u62 62),(R u113 Z2720 113),(R Z5157 u78 78)⟩,⟨⟨Z480,(R (R Z7348 u16 16) u52 52),Z480,Z480⟩,Z1939,Z3337,(R Z5791 u112 112)⟩,⟨⟨(R Z932 u84 84),Z7748,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u43 Z2212 43),Z3761,(R Z6248 u16 16)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6652 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 Z1319 30),(R u113 Z2509 113),(R Z4981 u96 96)⟩,⟨⟨Z330,(R Z7177 u16 16),Z330,Z330⟩,Z1772,(R u56 Z2843 56),(R (R (R Z5263 u79 79) u93 93) u112 112)⟩,⟨⟨(R u107 Z542 107),(R (R Z7388 u16 16) u52 52),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1994,Z3454,(R Z6012 u52 52)⟩,⟨(R (R u20 Z1013 20) u52 52),(R u107 Z2235 107),Z3858,Z6306⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6736,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1356 u94 94),(R u113 Z2549 113),(R (R Z5066 u78 78) u79 79)⟩,⟨⟨(R Z379 u16 16),(R Z7296 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1837,(R u126 Z2979 126),(R (R Z5603 u93 93) u112 112)⟩,⟨⟨Z609,Z7468,Z609,Z609⟩,(R u56 Z2063 56),Z3525,Z6102⟩,⟨Z1133,(R u107 Z2272 107),(R (R Z4124 u78 78) u79 79),Z6376⟩⟩,⟨⟨⟨Z189,(R (R Z6805 u64 64) u128 128),Z189,Z189⟩,(R u60 Z1426 60),(R u113 Z2614 113),(R Z5121 u78 78)⟩,⟨⟨Z399,(R Z7317 u16 16),Z399,Z399⟩,Z1880,(R u126 (R u109 Z3137 109) 126),(R (R Z5731 u93 93) u127 127)⟩,⟨⟨(R (R (R (R Z826 u78 78) u79 79) u96 96) u112 112),Z7637,(R (R (R (R Z826 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z826 u78 78) u79 79) u96 96) u112 112)⟩,(R u109 (R u107 Z2129 107) 109),Z3641,Z6190⟩,⟨(R u95 (R u87 Z1182 87) 95),(R u109 Z2322 109),(R Z4568 u96 96),Z6466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6542,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1283 91),(R u109 (R u107 Z2419 107) 109),Z4869⟩,⟨⟨(R Z268 u22 22),(R Z6996 u52 52),(R Z268 u22 22),(R Z268 u22 22)⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2759 u22 22) u62 62),(R Z5165 u78 78)⟩,⟨⟨Z489,(R Z7356 u16 16),Z489,Z489⟩,Z1959,Z3376,Z5956⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z7756,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,(R u43 Z2221 43),Z3769,(R Z6256 u16 16)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6666,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1326 30),(R u113 Z2513 113),(R (R Z5011 u93 93) u127 127)⟩,⟨⟨(R u87 Z345 87),(R Z7186 u16 16),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1779,(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z5271 u79 79) u96 96)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z7392 u16 16),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z2044,Z3488,Z6034⟩,⟨(R (R Z1064 u22 22) u23 23),(R u107 Z2239 107),Z3862,Z6326⟩⟩,⟨⟨⟨Z141,(R Z6766 u16 16),Z141,Z141⟩,(R u91 Z1389 91),(R u113 Z2553 113),(R (R Z5089 u22 22) u78 78)⟩,⟨⟨Z384,(R Z7303 u16 16),Z384,Z384⟩,(R Z1862 u52 52),(R Z2996 u124 124),(R (R Z5612 u96 96) u112 112)⟩,⟨⟨Z615,(R (R Z7478 u64 64) u128 128),Z615,Z615⟩,Z2067,Z3598,Z6126⟩,⟨(R Z1142 u94 94),(R u45 Z2301 45),(R (R Z4150 u78 78) u96 96),Z6390⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z6869 u52 52),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u60 (R u20 Z1431 20) 60),(R (R Z2675 u120 120) u124 124),(R (R Z5139 u78 78) u93 93)⟩,⟨⟨Z403,(R (R Z7327 u16 16) u52 52),Z403,Z403⟩,Z1884,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z5753 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2155,Z3672,Z6210⟩,⟨(R u87 Z1187 87),(R u109 Z2326 109),(R (R Z4753 u22 22) u78 78),Z6478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6552 u52 52),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1307,(R (R Z2460 u16 16) u64 64),(R (R Z4910 u78 78) u93 93)⟩,⟨⟨Z283,(R Z7056 u16 16),Z283,Z283⟩,Z1731,(R u126 Z2778 126),(R Z5172 u78 78)⟩,⟨⟨Z501,(R (R (R Z7361 u16 16) u64 64) u128 128),Z501,Z501⟩,Z1970,Z3399,Z5972⟩,⟨⟨(R u20 Z992 20),Z7819,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u107 Z2226 107),Z3816,(R (R Z6274 u16 16) u52 52)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z6686 u52 52) u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1341,(R u113 Z2519 113),(R (R Z5020 u96 96) u127 127)⟩,⟨⟨Z357,(R (R Z7201 u64 64) u128 128),Z357,Z357⟩,Z1784,(R u113 Z2924 113),(R (R (R Z5454 u22 22) u93 93) u96 96)⟩,⟨⟨(R Z588 u16 16),(R (R Z7410 u64 64) u128 128),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u56 Z2052 56),Z3496,Z6058⟩,⟨(R u87 Z1071 87),(R u60 (R u43 Z2245 43) 60),Z3875,Z6338⟩⟩,⟨⟨⟨Z163,(R Z6773 u16 16),Z163,Z163⟩,(R u91 Z1394 91),(R u113 Z2557 113),(R (R Z5095 u22 22) u78 78)⟩,⟨⟨Z391,(R Z7307 u16 16),Z391,Z391⟩,Z1869,(R u107 (R u91 Z3045 91) 107),(R (R Z5710 u93 93) u96 96)⟩,⟨⟨(R u45 Z628 45),(R (R Z7511 u64 64) u128 128),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2079,Z3616,Z6158⟩,⟨(R Z1147 u94 94),(R u109 Z2313 109),(R (R Z4172 u78 78) u112 112),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6889,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z5143 u78 78) u93 93) u112 112)⟩,⟨⟨(R u65 Z440 65),(R Z7336 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1888,(R Z3232 u64 64),(R Z5762 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7673 u52 52),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2178,Z3708,Z6222⟩,⟨(R u95 (R u87 Z1192 87) 95),(R u45 Z2331 45),(R Z4762 u78 78),Z6488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6564,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1313 30),(R u49 Z2505 49),(R Z4915 u78 78)⟩,⟨⟨(R Z295 u78 78),Z7112,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1756,(R u56 Z2795 56),(R (R (R Z5212 u22 22) u79 79) u96 96)⟩,⟨⟨(R Z508 u78 78),(R Z7384 u16 16),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1990,Z3420,Z5984⟩,⟨⟨(R u20 Z1000 20),(R Z7843 u52 52),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u107 Z2230 107),Z3830,(R Z6284 u16 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6713,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1348,(R u49 Z2529 49),(R (R (R Z5062 u78 78) u79 79) u93 93)⟩,⟨⟨Z365,(R (R (R Z7286 u52 52) u64 64) u128 128),Z365,Z365⟩,(R u107 Z1819 107),Z2946,(R (R (R Z5472 u22 22) u96 96) u127 127)⟩,⟨⟨Z603,(R (R Z7443 u64 64) u128 128),Z603,Z603⟩,(R u56 Z2059 56),Z3517,Z6086⟩,⟨Z1125,(R u43 Z2249 43),Z3883,Z6358⟩⟩,⟨⟨⟨Z178,(R (R (R Z6778 u16 16) u64 64) u128 128),Z178,Z178⟩,(R u95 (R u91 Z1399 91) 95),(R u113 Z2602 113),(R (R Z5116 u78 78) u93 93)⟩,⟨⟨Z395,(R Z7313 u16 16),Z395,Z395⟩,Z1876,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z5720 u93 93) u112 112)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z7560 u52 52) u64 64) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,(R (R Z2099 u112 112) u120 120),Z3632,Z6178⟩,⟨(R u87 Z1178 87),(R u109 Z2317 109),(R Z4430 u96 96),Z6450⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6921 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 Z1525 30),(R u113 Z2708 113),(R (R Z5150 u78 78) u96 96)⟩,⟨⟨Z459,(R Z7340 u16 16),Z459,Z459⟩,(R u109 Z1918 109),Z3318,(R (R Z5774 u96 96) u112 112)⟩,⟨⟨(R Z908 u22 22),(R Z7680 u52 52),(R Z908 u22 22),(R Z908 u22 22)⟩,Z2203,Z3756,(R Z6238 u16 16)⟩,⟨(R u20 Z1218 20),(R u45 Z2338 45),(R (R Z4849 u93 93) u96 96),Z6506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15221 ok15221)
