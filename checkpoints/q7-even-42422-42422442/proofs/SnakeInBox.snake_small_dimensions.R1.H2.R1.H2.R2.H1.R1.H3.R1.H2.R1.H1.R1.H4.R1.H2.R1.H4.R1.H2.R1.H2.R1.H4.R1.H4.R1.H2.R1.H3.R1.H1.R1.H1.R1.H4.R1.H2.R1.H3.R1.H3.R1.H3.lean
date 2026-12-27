import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s35578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 88521357615255) (lf 83569326391320) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 6863008549512073887796) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 104463134605326) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 94568939094044) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 819741997224149020) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 918836585008037946) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 93469494558756) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301854223) (lf 918841538581725238) (lf 5301854223) (lf 5301854223)) (node (lf 4228210727) (lf 112156629106716) (lf 4228210727) (lf 4228210727)) (node (lf 44535523156041) (lf 1044951123167608870) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056315) (lf 127556100358206) (lf 2056315) (lf 2056315))) (node (node (lf 117110136283283) (lf 918813493921284112) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 774711503206318120) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973385289) (lf 6051171644292049518604) (lf 5973385289) (lf 5973385289)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 10805821584) (lf 6862945483724127797272) (lf 10805821584) (lf 10805821584)) (node (lf 7822338331541218279556) (lf 927840484519837748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 97866467393556) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454313395251101828) (lf 10939760668) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 954855485616750620) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 112158508154944) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 8781695104366632828964) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898509) (lf 954870335869190202) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477585) (lf 6862963501421172195358) (lf 4362477585) (lf 4362477585)) (node (lf 14027432137) (lf 1099008065611399276) (lf 14027432137) (lf 14027432137)) (node (lf 2056431) (lf 134156391448686) (lf 2056431) (lf 2056431))) (node (node (lf 3691175943) (lf 756683908678221840) (lf 3691175943) (lf 3691175943)) (node (lf 532533) (lf 7527109343968265453608) (lf 532533) (lf 532533)) (node (lf 680011) (lf 90169349013516) (lf 680011) (lf 680011)) (lf 3375425))) (node (node (node (lf 10000375941) (lf 89619861864464) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 810731502253277208) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 837769590544482358) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1310768) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 878301994170105896) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 927840484519739420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510062301325) (lf 116007603929096) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846348531) (lf 8781713119864653971494) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417992841) (lf 13087244352) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 7600878300367170224158) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134705007206597) (lf 1071944681372106760) (lf 134705007206597) (lf 134705007206597)) (lf 3293449)) (node (node (lf 88520954929289) (lf 819734301314039824) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 954855488301465640) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 114358605185036) (lf 2056347) (lf 2056347)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 89620398735384) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 927825091357048856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 918834387863830582) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 16375873652) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 107213927219244) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 954865381221548060) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 14161182740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706416484532) (lf 15972810800) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 12013707411) (lf 6198790635077291409424) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 900806793335734302) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 581655) (lf 882780298319101960) (lf 581655) (lf 581655)) (lf 3375389)) (node (node (lf 12550660251) (lf 79173159223312) (lf 12550660251) (lf 12550660251)) (node (lf 4228341815) (lf 7600896322462261133356) (lf 4228341815) (lf 4228341815)) (node (lf 778319) (lf 1098966279539032078) (lf 778319) (lf 778319)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1106053) (lf 1106053)) (node (lf 105014166282391) (lf 6641539518842936737816) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 7600878312461798129716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 129751902421006) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111943) (lf 100066497314844) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241161) (lf 918821190502694940) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 927843786141843514) (lf 7181295691) (lf 7181295691)) (node (lf 15906676941) (lf 1044925280483147812) (lf 15906676941) (lf 15906676941))) (node (node (lf 113809185431687) (lf 954870335600754742) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600043) (lf 116554675683356) (lf 7449600043) (lf 7449600043)) (node (lf 44535523123217) (lf 134154579509296) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255332411) (lf 114362363281476) (lf 8255332411) (lf 8255332411))) (node (node (lf 117110136283269) (lf 79173158928400) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 810740298346299432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 7674485122781442850828) (lf 794713) (lf 794713)) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 756688308603781144) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 7600959377255090946100) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 90170691289124) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 878301993499017246) (lf 2885787659) (lf 2885787659)) (node (lf 127554691580068) (lf 819749693805658140) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344237589254090412032012) (lf 116554675683392) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927441) (lf 936839987327270950) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175837705) (lf 107214866972730) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 774706005648179230) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 76974940848136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1958079) (lf 9002947961154144174142) (lf 1958079) (lf 1958079))) (node (node (lf 12282175639) (lf 774698305040252944) (lf 12282175639) (lf 12282175639)) (node (lf 532521) (lf 837761897989619752) (lf 532521) (lf 532521)) (node (lf 614427) (lf 8781397853597086302220) (lf 614427) (lf 614427)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 107212048171024) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 7527091320773662916632) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 837769592691966006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 127554087092272) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 92369916002344) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 837769590141796380) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 950340894631034892) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 109964250021960) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 837756396404949022) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260685)) (node (node (lf 720660063086346376) (lf 819734305340571664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855786745484361882) (lf 7822230229749414133804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 134149814779916) (lf 6510321741) (lf 6510321741)) (lf 3457359))) (node (node (node (lf 1122313) (lf 927848735823216664) (lf 1122313) (lf 1122313)) (node (lf 127005875298439) (lf 7822320290746845429784) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 954863184882860086) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1062957274937262148) (lf 16040960235) (lf 16040960235))) (node (node (lf 774698310208405636) (lf 107213927448620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 112155286831132) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912858300559) (lf 10738098224) (lf 114912858300559) (lf 114912858300559)) (node (lf 974963) (lf 1071964470836232240) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 6862873421732043227152) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 927828391100006430) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777863) (lf 104462731952136) (lf 1777863) (lf 1777863)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 79173159485456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309471) (lf 900814488306450476) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348688) (lf 7231862345302922264590) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (node (lf 720663361889681550) (lf 7379409281792660979736) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 112713432342661) (lf 837768491032854580) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 8560172033800502018062) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 10939269148) (lf 92919001325701) (lf 92919001325701)) (node (lf 2751766537) (lf 86869740339228) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 918844280247222336) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 97867541135396) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 711647915559436422) (lf 107214598307894) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449403407) (lf 6641584558137745408030) (lf 7449403407) (lf 7449403407)) (node (lf 53331750395921) (lf 14161576004) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315707) (lf 127557308317776) (lf 16846315707) (lf 16846315707))) (node (node (lf 954862087049461892) (lf 711647910256951312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362526761) (lf 7379517376979811090472) (lf 4362526761) (lf 4362526761)) (node (lf 729113) (lf 747685508469276684) (lf 729113) (lf 729113)) (lf 3309875))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 774702703086764056) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 918833286473154612) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 91270202916902) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 107212987432990) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 954857684640038940) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 954873080487510088) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941713) (lf 104464745218086) (lf 1941713) (lf 1941713))) (node (node (lf 10035244958226898321416) (lf 112163272884288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 100617462112403) (lf 7379508364282998194206) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728707) (lf 7674485120582419595272) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 12282224791) (lf 6862999522521609830416) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 954855485616947240) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 9395634188) (lf 1810635) (lf 1810635)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 89620398440472) (lf 1006706695) (lf 1006706695)) (node (lf 125905692565637) (lf 837753097870065688) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 927841584031465526) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 11946688562) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000833945388945089052676) (lf 92367298560035) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964941) (lf 927841584031383580) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 1098994316951322636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566517) (lf 130853293113386) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674566190327676371080) (lf 112163273277516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171315) (lf 837756398552432670) (lf 7852171315) (lf 7852171315)) (node (lf 9003002017000365523092) (lf 91268592222216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3457297)) (node (node (lf 972865490711134344) (lf 7822257235954015617040) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126002723126591642) (lf 819749694476828716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 747685508603494414) (lf 8389369941) (lf 8389369941)) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 89620398997528) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 918817895189413912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 927843783054721082) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1071984265401319528) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891447050372) (lf 107214463828020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686607) (lf 8322023452) (lf 3288686607) (lf 3288686607)) (node (lf 131405532717199) (lf 114359947386960) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023655) (lf 1062977062656868400) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 711647907975233552) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 6641602578033813061672) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023635) (lf 129751499767816) (lf 2023635) (lf 2023635)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 810731499300290584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015844192414) (lf 94564442964012) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925349) (lf 91268994875406) (lf 1925349) (lf 1925349)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 855771350710796430) (lf 711652312329994264) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747289221) (lf 837768493180338228) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 10738630676) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 116559171977244) (lf 110512261177481) (lf 110512261177481)) (node (lf 7046832169) (lf 837761893560287260) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 109959484866624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 127554355527716) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 900827140340645946) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 756691605259616286) (lf 4362477613) (lf 4362477613)) (node (lf 114912858316945) (lf 15839420524) (lf 114912858316945) (lf 114912858316945)) (node (lf 1711436586065756252) (lf 129757942218856) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 3691192343) (lf 6346436645261274316816) (lf 3691192343) (lf 3691192343)) (node (lf 450601) (lf 819747497601056808) (lf 450601) (lf 450601)) (node (lf 119311240331416) (lf 1044923083876270092) (lf 119311240331416) (lf 119311240331416)) (lf 3440955))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 6715425574329711493144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 927840487606960180) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 93469226172458) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 89620801880094) (lf 13624270987) (lf 13624270987)) (node (lf 129204227498123) (lf 837768490630152220) (lf 129204227498123) (lf 129204227498123)) (node (lf 121510062301381) (lf 112158508318796) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395719213236274) (lf 129753513033766) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035389090457605734408) (lf 116561319460928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602810945683) (lf 810734802667208734) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327135043605) (lf 10738532360) (lf 64327135043605) (lf 64327135043605)) (lf 3350935)) (node (node (lf 1677910025) (lf 7822230214356251344912) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751532957843482) (lf 7822338313941447966760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056403) (lf 1062926485121531916) (lf 2056403) (lf 2056403)) (lf 3408201))) (node (node (node (lf 11208302727) (lf 774708756306296856) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 837753100017549336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 7600959378354602573878) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241449) (lf 13959954512) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017453136398098436) (lf 94562295316515) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 102258876825628) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 14161133582) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 13153894448) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936836693155217544) (lf 116561319559252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3557072917) (lf 927828389891932190) (lf 3557072917) (lf 3557072917)) (node (lf 679959) (lf 93467615510536) (lf 679959) (lf 679959)) (lf 3293461)) (node (node (lf 3959660571) (lf 918813493921579024) (lf 3959660571) (lf 3959660571)) (node (lf 35738356244511) (lf 7822239236948668891180) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 882793497424855054) (lf 8389369885) (lf 8389369885)) (lf 3408215))) (node (node (node (lf 79791760605869319544422404) (lf 83571205759000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 83571205996568) (lf 2751782949) (lf 2751782949)) (node (lf 8560226109437932765320) (lf 7822320309438543102010) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 91270471270436) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 878304194132918326) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485351) (lf 109957605818396) (lf 7449485351) (lf 7449485351)) (node (lf 1071971074416656526) (lf 1044951123033391140) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974953) (lf 129754318340146) (lf 974953) (lf 974953))) (node (node (lf 46732801187861) (lf 819734300642738192) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405351) (lf 7527046293573482151976) (lf 3691405351) (lf 3691405351)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (lf 3178789)) (node (node (lf 10551960982613777399830) (lf 900803493189877784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 927836089560449068) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9529851918) (lf 1925351) (lf 1925351)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 83571205439512) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 819754092523339828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 107761669537806) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499207) (lf 107213926793244) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 837756396002066460) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 918836586887086138) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 8707628904894762926116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 927848737836482614) (lf 87420906365067) (lf 87420906365067)) (node (lf 2886000655) (lf 112158508154908) (lf 2886000655) (lf 2886000655)) (node (lf 53331750412365) (lf 14161362986) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389615731) (lf 129755123646526) (lf 8389615731) (lf 8389615731))) (node (node (lf 99516071190661) (lf 927820693310242832) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 6715425583125804515368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729173) (lf 6124958620587021942796) (lf 729173) (lf 729173)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 10805772432) (lf 756688304577249304) (lf 10805772432) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 954862082686713908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 13087244316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 92365419511836) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 954876376337989696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 765703199339659302) (lf 1958125) (lf 1958125))) (node (node (lf 26939175854089) (lf 102261024309283) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 774706001621647390) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724066449) (lf 5239505895649074839560) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056383) (lf 7674728344649111994430) (lf 2056383) (lf 2056383))) (node (node (lf 10268893331) (lf 756683910557270032) (lf 10268893331) (lf 10268893331)) (node (lf 434217) (lf 7600896320263237877800) (lf 434217) (lf 434217)) (node (lf 1007699) (lf 8707601870102859120652) (lf 1007699) (lf 1007699)) (lf 3408193))) (node (node (node (lf 11074117765) (lf 79169334018064) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 810731504132325400) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 7379535399074901999670) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 104464342564912) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 837761900606865448) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 954862082686615580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323533) (lf 14161084424) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 11408900138) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 918844288233209928) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273753084066) (lf 7822239229252087496734) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510330671253) (lf 1098966279136378888) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 88520954912905) (lf 7527091316375616405520) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 92367299018792) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 127552744914956) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 107212584779800) (lf 11208417415) (lf 11208417415)) (node (lf 100616656707719) (lf 954846689523925016) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 7822347328837284118582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 936853186835775550) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 94566321848355) (lf 112709673787525) (lf 112709673787525)) (node (lf 95119165653132) (lf 102261024309276) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644900102929465358) (lf 1062965520469164052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1103514964915290292) (lf 16375513136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013723795) (lf 6346364587667236257808) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 900806795214782494) (lf 99517816152213) (lf 99517816152213)) (node (lf 974871) (lf 936823494652854280) (lf 974871) (lf 974871)) (lf 3391773)) (node (node (lf 12550627475) (lf 918813495263854608) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 7822257251347178405932) (lf 34638576148511) (lf 34638576148511)) (node (lf 778271) (lf 6125057700878335901710) (lf 778271) (lf 778271)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 105014166282383) (lf 6715326495137909162008) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943859833552900) (lf 7822239241346715402292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 130851414065166) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 107214597963804) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670245) (lf 927828389891653660) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 954865382027067450) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 1062939679261065252) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 100062001020963) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449436175) (lf 116556554731548) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 14161428530) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056435) (lf 127556503011396) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 6641539514444890226704) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362526773) (lf 810740300225347624) (lf 4362526773) (lf 4362526773)) (node (lf 6510288921) (lf 8559928838321111941132) (lf 6510288921) (lf 6510288921)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 6641602569237720039448) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 900818889842688052) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 11007164452) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033271307) (lf 837759151492251678) (lf 5033271307) (lf 5033271307)) (node (lf 1044928033423917192) (lf 837764092583575580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 116556554731584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958097) (lf 1044926379994775590) (lf 1958097) (lf 1958097))) (node (node (lf 44531361882121) (lf 109962102112320) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 6715425577628246376478) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 720654014831771656) (lf 696403) (lf 696403)) (node (lf 137455464202430) (lf 8781695121958818873412) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10671546515) (lf 774698307187736592) (lf 10671546515) (lf 10671546515)) (node (lf 532505) (lf 900812289283194920) (lf 532505) (lf 532505)) (node (lf 1007643) (lf 765688905688498188) (lf 1007643) (lf 1007643)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 79173158985744) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 7822239225953552613400) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120437257) (lf 837769594571014198) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 129753110380592) (lf 7047274569) (lf 7047274569))) (node (node (lf 42334217707533) (lf 92363473551400) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 100059853537308) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629901) (lf 950350790235832332) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679253) (lf 114360618450986) (lf 7852679253) (lf 7852679253))) (node (node (lf 114909770817677) (lf 927853686511222860) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3293453)) (node (node (lf 7969714099905612644488) (lf 837748699823554576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 810742497369554988) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389402717) (lf 8781532961585907662860) (lf 8389402717) (lf 8389402717)) (lf 3539279))) (node (node (node (lf 13745036271621) (lf 954852741401444376) (lf 13745036271621) (lf 13745036271621)) (node (lf 819747502366670982) (lf 900803496679899160) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119310502109321) (lf 100063880413238) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 1044949473497514064) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 819754099167117364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129753983254668) (lf 113254932676636) (lf 129753983254668) (lf 129753983254668)) (node (lf 131405666967751) (lf 14161281072) (lf 131405666967751) (lf 131405666967751)) (node (lf 974903) (lf 1044949469739221040) (lf 974903) (lf 974903))) (node (node (lf 46731190509587) (lf 684626312492679184) (lf 46731190509587) (lf 46731190509587)) (node (lf 99517749035156) (lf 954849988864278558) (lf 99517749035156) (lf 99517749035156)) (node (lf 2023641) (lf 107761266884616) (lf 2023641) (lf 2023641)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 711652306021744664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325111) (lf 918828887084367916) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 7674584203072756809742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 855771900802187414) (lf 7600770210677578252312) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125908377215173) (lf 7527109350565335220276) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 9002947934765865107470) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370117) (lf 13086752796) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046766629) (lf 774711497837576220) (lf 7046766629) (lf 7046766629)) (node (lf 15772278987) (lf 927851479636181056) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 104464611000356) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 107214598537270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600015) (lf 6715371534432717832222) (lf 7449600015) (lf 7449600015)) (node (lf 53331750363153) (lf 13959323728) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250171) (lf 129756331606096) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087250813060) (lf 7822131135164449013776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362526745) (lf 7527091329569755938856) (lf 4362526745) (lf 4362526745)) (node (lf 14564368585) (lf 87970325856268) (lf 14564368585) (lf 14564368585)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 918833288352202804) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 11141382182) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 900827138461597726) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 94564442800156) (lf 3959791659) (lf 3959791659)) (node (lf 130305886871749) (lf 109959485063240) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908945) (lf 107763280150566) (lf 1908945) (lf 1908945))) (node (node (lf 10035389073414974177288) (lf 113260637044800) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602945179827) (lf 7600869293167915466782) (lf 133602945179827) (lf 133602945179827)) (node (lf 1990867) (lf 738678308946083848) (lf 1990867) (lf 1990867)) (lf 3260675)) (node (node (lf 12282159239) (lf 810727102059282448) (lf 12282159239) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 92365419708456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056413) (lf 855760899175481356) (lf 2056413) (lf 2056413)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 107212584484888) (lf 2617319431) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 7527109335172172431384) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 954863182198341686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257833) (lf 1098976176351641650) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017446539126980612) (lf 92367298781224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 954863182198259740) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 116009215311886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564565) (lf 134151828045866) (lf 7852564565) (lf 7852564565))) (node (node (lf 936828446616682632) (lf 954876383787122766) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 837756400431480862) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 7010510420318724866056) (lf 729159) (lf 729159)) (lf 3522833)) (node (node (lf 972865490711117960) (lf 837748701971038224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9224227823600260169882) (lf 7379517379178834346028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 87970460073998) (lf 6241820701) (lf 6241820701)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 83569326710808) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 7822347312344609701912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906121) (lf 954865381221597242) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 1099008062188847212) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891648401540) (lf 927848737702264884) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485355) (lf 918844280247222300) (lf 7449485355) (lf 7449485355)) (node (lf 131405532684431) (lf 127554087092307) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023607) (lf 1071984262045827120) (lf 2023607) (lf 2023607))) (node (node (lf 46732801155093) (lf 756683904920027152) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 6715389554328785485864) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728663) (lf 130851011411976) (lf 1728663) (lf 1728663)) (lf 3473695)) (node (node (lf 1279072873654419468) (lf 819738698689249304) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362592305) (lf 94566322012204) (lf 4362592305) (lf 4362592305)) (node (lf 1990885) (lf 8707610878401625505806) (lf 1990885) (lf 1990885)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 6346436649659320827928) (lf 88521357598865) (lf 88521357598865)) (node (lf 125907840311429) (lf 837768495059386420) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 936836693356052500) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 116561319460892) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 92363272028188) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 927853678659469376) (lf 1679437) (lf 1679437)) (node (lf 1958119) (lf 129753378816036) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 918841538850160698) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 756691607138664478) (lf 3288702993) (lf 3288702993)) (node (lf 14027448521) (lf 15973638254) (lf 14027448521) (lf 14027448521)) (node (lf 1711436586065690716) (lf 130857453863016) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 2080563219) (lf 6715371526736136437776) (lf 2080563219) (lf 2080563219)) (node (lf 450585) (lf 819747499480105000) (lf 450585) (lf 450585)) (node (lf 761931) (lf 1071944681640542220) (lf 761931) (lf 761931)) (lf 3506491))) (node (node (node (lf 10000343173) (lf 837748699420712976) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 6862999526919656341528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777927) (lf 954862083492184116) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 11409817642) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 107212987924510) (lf 11476885643) (lf 11476885643)) (node (lf 837764100167843978) (lf 98960341893148) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 954876377143345230) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 10939531328) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 6863008537417445982238) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632900) (lf 936836692550746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3178761)) (node (node (lf 1677893641) (lf 810727104206766096) (lf 1677893641) (lf 1677893641)) (node (lf 11585104749883086422042) (lf 927833888658145320) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728667) (lf 1071933684510490636) (lf 1728667) (lf 1728667)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 810737553325326360) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 837753101896597528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 7822320307239519846454) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 15570567272) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95117487743115) (lf 94568939257900) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 900822184887795740) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 950363984509779982) (lf 61028331806735) (lf 61028331806735)) (node (lf 134705544077493) (lf 13959299120) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 13087244384) (lf 1543675923) (lf 1543675923)) (node (lf 7852171301) (lf 954849988058808350) (lf 7852171301) (lf 7852171301)) (node (lf 778311) (lf 7010528434717234380808) (lf 778311) (lf 778311)) (lf 3326229)) (node (node (lf 3959676955) (lf 927820693310537744) (lf 3959676955) (lf 3959676955)) (node (lf 4362592311) (lf 819749696624312364) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 936836692953399310) (lf 14832804045) (lf 14832804045)) (lf 3424599))) (node (node (node (lf 79791760605869320014209030) (lf 107212585271320) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 756691601501437980) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 900822186498523194) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 7674593222366639472676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 100066497396790) (lf 5301739535) (lf 5301739535)) (node (lf 4228259855) (lf 109959484866588) (lf 4228259855) (lf 4228259855)) (node (lf 1071971074416623758) (lf 1062965521542905892) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958569) (lf 134152364916786) (lf 958569) (lf 958569))) (node (node (lf 83418980840614172431630340) (lf 837748699420655632) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 7600833269868454576168) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004269683425430) (lf 8560145008904202862600) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195173)) (node (node (lf 10551960982613777399822) (lf 918817891967795224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 954857685445673004) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 936826793187737614) (lf 1990887) (lf 1990887)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 6198817661073102192664) (lf 105014166282395) (lf 105014166282395)) (node (lf 55531042054213) (lf 7379517383576880857140) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 114358739402766) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325703) (lf 98966985670684) (lf 92919001325703) (lf 92919001325703)) (node (lf 2751782921) (lf 86865713807388) (lf 2751782921) (lf 2751782921)) (node (lf 7181279307) (lf 7822347331036307374138) (lf 7181279307) (lf 7181279307)) (node (lf 15906726093) (lf 11006246948) (lf 15906726093) (lf 15906726093))) (node (node (lf 113809185431691) (lf 954863182198259747) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436199) (lf 113256140750876) (lf 7449436199) (lf 7449436199)) (node (lf 44535523155985) (lf 1728560) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389615723) (lf 130854635290686) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108257235077) (lf 954842291477118992) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 6862999535715749363752) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385241) (lf 639588116121894924) (lf 5973385241) (lf 5973385241)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 98962489475124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 810737553727979550) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 92367298560028) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 113256140750912) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960209) (lf 93469628776486) (lf 16040960209) (lf 16040960209))) (node (node (lf 44531361898505) (lf 102261024383034) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 7822194193255813709854) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 720652915320127496) (lf 14027432081) (lf 14027432081)) (node (lf 2023663) (lf 8560172060188781084734) (lf 2023663) (lf 2023663))) (node (node (lf 10671562903) (lf 6715389541134645952528) (lf 10671562903) (lf 10671562903)) (node (lf 434201) (lf 7822257249148155150376) (lf 434201) (lf 434201)) (node (lf 679963) (lf 747674507178983436) (lf 679963) (lf 679963)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 107212047908880) (lf 13221601413) (lf 13221601413)) (node (lf 125905692598437) (lf 6863008534118911098904) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 7527109351664846848054) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 107762877497392) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 878304193193394216) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 98962489376796) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1044951121154342920) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 1062942977795948586) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817679) (lf 927851487487967304) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929043885775664726162) (lf 819742000042917918) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206549) (lf 6125057697579801018376) (lf 134705007206549) (lf 134705007206549)) (lf 3195149)) (node (node (lf 119307817394325) (lf 7822239221555506102288) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816351084699) (lf 6862999537914772619308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 918817891967852568) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 83569326686232) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 927841587118587958) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 1062953976402378814) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552868493) (lf 94568939749420) (lf 112711552868493) (lf 112711552868493)) (node (lf 129753983303844) (lf 102262903357468) (lf 129753983303844) (lf 129753983303844)) (node (lf 100949364644900102929432590) (lf 90170691575844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134705476960436) (lf 936856480001851440) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 12013756563) (lf 6641512492847125954576) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 7822338308443889827870) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 1044909887320358920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3440925)) (node (node (lf 12550627467) (lf 954842292282884112) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 837764095133827116) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738600517712) (lf 90169483231246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 105014032031895) (lf 6862900447727854010392) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747322053) (lf 819754094670823476) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 134149948997646) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 102265520603164) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 954849988058529820) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 954865383906115642) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 1071946878650023972) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124955787) (lf 100066497658934) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228177935) (lf 8322285596) (lf 4228177935) (lf 4228177935)) (node (lf 53331750395977) (lf 14161526846) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056427) (lf 129755526299716) (lf 2056427) (lf 2056427))) (node (node (lf 954846693886673028) (lf 6715326490739862650896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421721) (lf 6863008542915004121128) (lf 3691421721) (lf 3691421721)) (node (lf 729161) (lf 8781289767206029213708) (lf 729161) (lf 729161)) (lf 3244337))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 4899528711) (lf 7600977391653600460852) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 936838893184614436) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 878304192522305566) (lf 9597722763) (lf 9597722763)) (node (lf 127554691580040) (lf 94562295316508) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114897932) (lf 8322285632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941737) (lf 1062940778772693030) (lf 1941737) (lf 1941737))) (node (node (lf 44533509398541) (lf 109964249595968) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031301390908245950482) (lf 6862999530218191224862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942163) (lf 639585917098639368) (lf 942163) (lf 942163)) (node (lf 3162371) (lf 9003056057440805912656) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 774698309066784784) (lf 12282159251) (lf 12282159251)) (node (lf 335897) (lf 918826688061112360) (lf 335897) (lf 335897)) (node (lf 104576584825608356753915930) (lf 93467883945996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 79173159247888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 819738701508034584) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 900819985864589366) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047028777) (lf 130852622024752) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217805837) (lf 107213658521640) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 900819985864507420) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 116007872364556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566565) (lf 127554758180906) (lf 8389566565) (lf 8389566565))) (node (node (lf 114909770817673) (lf 954875284275494988) (lf 114909770817673) (lf 114909770817673)) (node (lf 3557187621) (lf 7527109338470707314718) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834406036) (lf 6272640657369000624136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326221)) (node (node (lf 972865490711134356) (lf 7379535378184181071888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078618) (lf 810742499248603180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321693) (lf 8781587004781436207116) (lf 6510321693) (lf 6510321693)) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 954870333587488792) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981128999074) (lf 7822338305145354944536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595131529) (lf 900822184887844922) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1098992669026058320) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046280383705464964) (lf 878301994975412276) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686631) (lf 116553870213148) (lf 3288686631) (lf 3288686631)) (node (lf 114912858267791) (lf 1310803) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023667) (lf 1071971067906097200) (lf 2023667) (lf 2023667))) (node (node (lf 15944596496389) (lf 684626314640162832) (lf 15944596496389) (lf 15944596496389)) (node (lf 134152566751396) (lf 954849990743326750) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777815) (lf 114358336749576) (lf 1777815) (lf 1777815)) (lf 3359007)) (node (node (lf 1279072873654468628) (lf 756688302966538264) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819325087) (lf 927836086473326636) (lf 12819325087) (lf 12819325087)) (node (lf 106994141370981130044981282) (lf 8560027918612425900046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 855771900802187406) (lf 7822131139562495524888) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111478853765) (lf 7600896326860307644468) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 8707908115977032499214) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 109964249595932) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112224777) (lf 810740295393411100) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 954873077803057216) (lf 13893197963) (lf 13893197963)) (node (lf 1648378493627318350) (lf 107763145932836) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 927828394321764490) (lf 102265520652346) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11142328850567661928462) (lf 6862945487022662680606) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 114912858317001) (lf 14161674320) (lf 114912858317001) (lf 114912858317001)) (node (lf 14020088513050675347548) (lf 130855843250256) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 711647912404434960) (lf 1237015) (lf 1237015)) (node (lf 532535) (lf 7600878305864728363048) (lf 532535) (lf 532535)) (node (lf 14564368537) (lf 10738565132) (lf 14564368537) (lf 14564368537)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 878285499884830736) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 774702705234247704) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512007) (lf 7822347327737772490804) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 936839992696242214) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 954870333990141982) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 94566321848348) (lf 102815948431499) (lf 102815948431499)) (node (lf 112713566560397) (lf 954875277631717452) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723298000) (lf 114360350015526) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035389090457605750796) (lf 113262784528448) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816485367955) (lf 7822230222052832739358) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 747685508200841224) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 1253401) (lf 7379508356586416799760) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909034) (lf 92367298756648) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810587) (lf 936825693676109836) (lf 1810587) (lf 1810587)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 878288798956634136) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 7600896311467144855576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527523827993837576) (lf 100062001102902) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108608430249) (lf 12751994942) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017453136398098442) (lf 810742501865848876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416805) (lf 100062001020956) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 950349690858405902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 11945787440) (lf 7852433461) (lf 7852433461))) (node (node (lf 936836693155233932) (lf 113262784675918) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412517) (lf 900806791725056030) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 8560036922513145774088) (lf 729111) (lf 729111)) (lf 3178773)) (node (node (lf 1269787) (lf 837748703850086416) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7527091331768779194412) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 10738581518) (lf 8389369933) (lf 8389369933)) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 107212585041944) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 954846690329395224) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 102261024358458) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 1099009161700474990) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 107214464090164) (lf 1171471) (lf 1171471)) (node (lf 4228259879) (lf 927851479636181020) (lf 4228259879) (lf 4228259879)) (node (lf 1071971074416656582) (lf 134154579869812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577781943) (lf 1071986461069115440) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 774698303697944592) (lf 29139004465157) (lf 29139004465157)) (node (lf 134152566636692) (lf 6862963506918730334248) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023623) (lf 134149546344456) (lf 2023623) (lf 2023623)) (lf 3490079)) (node (node (lf 1302559) (lf 837753097467166744) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 900814491796176940) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 765690005200125966) (lf 1876163) (lf 1876163)) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 88521290481808) (lf 6641584554839210524696) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377182341) (lf 900818886352961588) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645))) (node (node (lf 6198790635083801870468) (lf 10939531292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766601) (lf 900812289282998300) (lf 7046766601) (lf 7046766601)) (node (lf 59928551710789) (lf 954875276826345536) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 130852890460196) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477609) (lf 6641602572536254922782) (lf 4362477609) (lf 4362477609)) (node (lf 114912858284177) (lf 16376291444) (lf 114912858284177) (lf 114912858284177)) (node (lf 1711436585663037532) (lf 130857722298476) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 2080563207) (lf 6862945479326081286160) (lf 2080563207) (lf 2080563207)) (node (lf 4362510377) (lf 837761893963087912) (lf 4362510377) (lf 4362510377)) (node (lf 1007709) (lf 6272631652368769122316) (lf 1007709) (lf 1007709)) (lf 3522875))) (node (node (node (lf 11074084997) (lf 878304191582781456) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 810731500105793560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 954862085371232308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1062942981286101034) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578930204834) (lf 900818886352863260) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724033677) (lf 113258019946574) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 134151559610406) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417992845) (lf 13087014976) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213631667) (lf 819741997895434270) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762089264516544363790356) (lf 1044923083607834632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211529)) (node (node (lf 10330573011789929414664) (lf 810727106085814288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 927833890537193512) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 104463000387596) (lf 2056395) (lf 2056395)) (lf 3457353))) (node (node (node (lf 10134610055) (lf 878301993096364056) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 900803493190172696) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 900819989354315830) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 15839002732) (lf 15638012073) (lf 15638012073))) (node (node (lf 112709673787531) (lf 94562496806956) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 918836583665713180) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 950349691261059092) (lf 61028197556295) (lf 61028197556295)) (node (lf 134706416615636) (lf 15570108464) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3422724115) (lf 684626310076760080) (lf 3422724115) (lf 3422724115)) (node (lf 7852171285) (lf 86867861569566) (lf 7852171285) (lf 7852171285)) (node (lf 974943) (lf 9127198728) (lf 974943) (lf 974943)) (lf 3375385)) (node (node (lf 10671579283) (lf 954842291477413904) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 819749698503360556) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832795852) (lf 1044923084010487822) (lf 14832795852) (lf 14832795852)) (lf 3539287))) (node (node (node (lf 79791760605869320014209028) (lf 107212987154460) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 774706000279355420) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 900822188377571386) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 8560036937906308562980) (lf 1941613) (lf 1941613))) (node (node (lf 2080497675) (lf 107214598045750) (lf 2080497675) (lf 2080497675)) (node (lf 7449600049) (lf 927853678659469340) (lf 7449600049) (lf 7449600049)) (node (lf 1071970524325265550) (lf 1071972720797663268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958553) (lf 107764890763326) (lf 958553) (lf 958553))) (node (node (lf 99516071190675) (lf 79169132396560) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 7822194198753371848744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 9002893888271801679880) (lf 1777753) (lf 1777753)) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 927825091356753944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 954857687324721196) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1044913185855242254) (lf 1892547) (lf 1892547)) (lf 3228009))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 6346391613663047041048) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 7527091336166825705524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 107214463729692) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766631) (lf 900806791724777500) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 927843784262795322) (lf 5167996939) (lf 5167996939)) (node (lf 15906726061) (lf 936838887815643172) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 954863182198366262) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228210703) (lf 113258019799068) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412361) (lf 116012436029488) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 134153170223166) (lf 8389615675) (lf 8389615675))) (node (node (lf 117110136316053) (lf 79171279880208) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 810740296198815784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288969) (lf 78074720927756) (lf 6510288969) (lf 6510288969)) (lf 3227943))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 756688306724732952) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 98964368523316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 747687708834709540) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 819744752982736926) (lf 1006739467) (lf 1006739467)) (node (lf 92919873962120) (lf 810742494416699420) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 113258019799104) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958121) (lf 11140464678) (lf 1958121) (lf 1958121))) (node (node (lf 44533509398543) (lf 107214866743354) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 774706003769131038) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 630578717843881992) (lf 14027399313) (lf 14027399313)) (node (lf 2023615) (lf 8560226103384309628990) (lf 2023615) (lf 2023615))) (node (node (lf 10268893319) (lf 6862963493724590800912) (lf 10268893319) (lf 10268893319)) (node (lf 4362412057) (lf 837761896110571560) (lf 4362412057) (lf 4362412057)) (node (lf 1007691) (lf 91268860657676) (lf 1007691) (lf 1007691)) (lf 3473729))) (node (node (node (lf 11074183301) (lf 918841536031588368) (lf 11074183301) (lf 11074183301)) (node (lf 99517145063557) (lf 819738699360550936) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259986953) (lf 7822257256844736544822) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 114359947362352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 92363272028195) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 98964368424988) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 950337596096102412) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 104465013653546) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 109964249792584) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061900174174208146) (lf 819742001921966110) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134704470204565) (lf 738665108900970504) (lf 134704470204565) (lf 134704470204565)) (lf 3244301)) (node (node (lf 119307817394313) (lf 819734303461523472) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001260109995) (lf 810742495222071340) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 130851279847436) (lf 6510321749) (lf 6510321749)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 918841536568459288) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127004935774343) (lf 83571205734424) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455598217) (lf 954863183003811894) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 1098982773421408318) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835717) (lf 94566322036780) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 109955995140124) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 116009618112550) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 1044942872669356080) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 6715299469142098378768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 918821193724297246) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777875) (lf 1071931485487235080) (lf 1777875) (lf 1777875)) (lf 3473693)) (node (node (lf 837756402512576650) (lf 954842294161932304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228309023) (lf 837764097012875308) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 7010501416418004992014) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 105014032031887) (lf 711652308303462424) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 819754096549871668) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 7674728318260832927758) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 107214866432028) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128485) (lf 86867861291036) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 102262903668794) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 1098968476816900132) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124955783) (lf 100062001127478) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600039) (lf 6346436652957855711262) (lf 7449600039) (lf 7449600039)) (node (lf 44535388905489) (lf 13154017348) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056379) (lf 130855037943876) (lf 2056379) (lf 2056379))) (node (node (lf 954862087250813074) (lf 6862900443329807499280) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 450613) (lf 819747495453573160) (lf 450613) (lf 450613)) (node (lf 5973286937) (lf 81373255860236) (lf 5973286937) (lf 5973286937)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 6862963498122637312024) (lf 1400995) (lf 1400995)) (node (lf 6912794631) (lf 7822338320538517733428) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 765703206855852070) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 89620801388574) (lf 10403029131) (lf 10403029131)) (node (lf 127554691563656) (lf 927836086473162780) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724082885) (lf 954873078608461896) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 1071947978161651750) (lf 15906709713) (lf 15906709713))) (node (node (lf 44533509398537) (lf 112161125400640) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816619602099) (lf 810734798640676894) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745107) (lf 78074452492296) (lf 1745107) (lf 1745107)) (node (lf 3227907) (lf 8781713156148537688168) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 6715425569931664982032) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 927833887450071080) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 8707628891700623392780) (lf 1810643) (lf 1810643)) (lf 3178821))) (node (node (node (lf 1105927) (lf 107212048400400) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 819738703387082776) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 918834384642506806) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 134151156957232) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 80999653353768227677749252) (lf 107213658783784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 918834384642424860) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 14161117196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566549) (lf 129753781469226) (lf 8389566549) (lf 8389566549))) (node (node (lf 720655664502898824) (lf 112163273048140) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3557187605) (lf 7822257243650597011486) (lf 3557187605) (lf 3557187605)) (node (lf 9002984002601856041108) (lf 747672308155727880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375377)) (node (node (lf 972861642219094152) (lf 7527109330774125920272) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 6863008545114027376684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 8781695091172493295628) (lf 6241820749) (lf 6241820749)) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 83569326448664) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 918817893310365720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668971721) (lf 918836583665762362) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1062977066146562152) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891648401546) (lf 98966985769012) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228259883) (lf 6442975260) (lf 4228259883) (lf 4228259883)) (node (lf 113813078204559) (lf 1728672) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 1098992666072973360) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 684626316519211024) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751380) (lf 86869740879902) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728711) (lf 127552476479496) (lf 1728711) (lf 1728711)) (lf 3408159)) (node (node (lf 1279072873654468620) (lf 774702701744455704) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12819292319) (lf 954857684640202796) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 747675606690611214) (lf 1892581) (lf 1892581)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 855771900802154638) (lf 711652310450946072) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125908377247941) (lf 7822257255745224917044) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 8781713106670514438158) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 112163272884252) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670217) (lf 819747494782369820) (lf 3288670217) (lf 3288670217)) (node (lf 15772246155) (lf 109957605818432) (lf 15772246155) (lf 15772246155)) (node (lf 1958123) (lf 114360215797796) (lf 1958123) (lf 1958123))) (node (node (lf 927828394321764486) (lf 107214866481210) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288703017) (lf 756691603112132638) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 15570985064) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065756268) (lf 134154378182736) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2080579607) (lf 711647914283483152) (lf 2080579607) (lf 2080579607)) (node (lf 3691323417) (lf 7822239234749645635624) (lf 3691323417) (lf 3691323417)) (node (lf 14564270233) (lf 936836692819181580) (lf 14564270233) (lf 14564270233)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 107212047613968) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 774702707113295896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 927840485727911988) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1071947981517602854) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 107212987695134) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 819754091852234780) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 954875279510765644) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 127554489745446) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750792) (lf 116559171977280) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213615283) (lf 810734800788160542) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 87970057420808) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 1677910037) (lf 7600869285471334072336) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909018) (lf 900812290893873192) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728715) (lf 1044912086343614476) (lf 1728715) (lf 1728715)) (lf 3375433))) (node (node (node (lf 10134560903) (lf 878294296514854936) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 7822257240352062128152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 100063880151094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 13154648132) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136196747268) (lf 878304193461829676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416781) (lf 100063880069148) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 9530138638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 12751192112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233928) (lf 113262784905294) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 918821190502973470) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 765686706665242632) (lf 680007) (lf 680007)) (lf 3277077)) (node (node (lf 2080612379) (lf 900799095143661584) (lf 2080612379) (lf 2080612379)) (node (lf 4362592315) (lf 7600878308063751618604) (lf 4362592315) (lf 4362592315)) (node (lf 6241755165) (lf 855771899660582926) (lf 6241755165) (lf 6241755165)) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 83571205496856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 954846692208443416) (lf 26940786663461) (lf 26940786663461)) (node (lf 7969930299079227113608) (lf 102262903406650) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 747687701318516772) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080514063) (lf 837769597188259894) (lf 2080514063) (lf 2080514063)) (node (lf 3288653839) (lf 954873077803057180) (lf 3288653839) (lf 3288653839)) (node (lf 936862535504150670) (lf 14161313828) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974965) (lf 114361155321906) (lf 974965) (lf 974965))) (node (node (lf 46731190509573) (lf 810727101253779472) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 774711499179786280) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 7231979435594699227144) (lf 1630359) (lf 1630359)) (lf 3522847)) (node (node (lf 10551960965571011592206) (lf 83567178907672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 918828890305691692) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 93468018163726) (lf 1876131) (lf 1876131)) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 10805821592) (lf 6715371531134182948888) (lf 10805821592) (lf 10805821592)) (node (lf 8412670172896167502018) (lf 918833285130879028) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9932505108) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379382255801213173892) (lf 13087014940) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 927833887449874460) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 112156629106752) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958095) (lf 134151425392676) (lf 1958095) (lf 1958095))) (node (node (lf 26939175854093) (lf 954865386523361338) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 6715389548831227346974) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 950373883738456132) (lf 14027448465) (lf 14027448465)) (node (lf 2056439) (lf 134156257230956) (lf 2056439) (lf 2056439))) (node (node (lf 3691241495) (lf 756683906530738192) (lf 3691241495) (lf 3691241495)) (node (lf 4362510361) (lf 7379535391378320605224) (lf 4362510361) (lf 4362510361)) (node (lf 761883) (lf 738667307924226060) (lf 761883) (lf 761883)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 79169132453904) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 7822230218754297856024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 98964368785460) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1071950180540858410) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 878296496611885096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 918833285130780700) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960662733) (lf 116556554829908) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443662515) (lf 8781587019075087368230) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 10939760704) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213598867) (lf 7527091324072197799966) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1062937482117349384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227913)) (node (node (lf 88520954929301) (lf 6863008529720864587792) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276699) (lf 954855486422417448) (lf 105015911276699) (lf 105015911276699)) (node (lf 1663131) (lf 107761535320076) (lf 1663131) (lf 1663131)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 878304192119652376) (lf 11208351879) (lf 11208351879)) (node (lf 3691323431) (lf 918817891968090136) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035271) (lf 7822338321638029361206) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 15973220462) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 107213926957100) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 927843783054671900) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 116008409235476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615604) (lf 15838576688) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10403094675) (lf 5829855753602429288464) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 86869740617758) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 855758700152225800) (lf 974919) (lf 974919)) (lf 3424537)) (node (node (lf 10671579275) (lf 79171280175120) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 837764092986343468) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1071944681774759950) (lf 794719) (lf 794719)) (lf 3359067))) (node (node (node (lf 84122371432583) (lf 107213658325020) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670247) (lf 810734797835190300) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443753096) (lf 7822338323837052616762) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 765702099828031524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080497671) (lf 900827140072210486) (lf 2080497671) (lf 2080497671)) (node (lf 7449485327) (lf 954875276826345500) (lf 7449485327) (lf 7449485327)) (node (lf 1712209) (lf 14161330214) (lf 1712209) (lf 1712209)) (node (lf 1693418338862825560) (lf 114361960628286) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 117108257235091) (lf 900799095143366672) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 774711501327269928) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 720654015100207116) (lf 6510288981) (lf 6510288981)) (lf 3260709)) (node (node (lf 86441664369572064459407374) (lf 954846689523630104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 94566322274348) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1062927584633159694) (lf 1990891) (lf 1990891)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p35578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc58781db07aa2dfc5bb85df117e22f454982210b9a418c3f787e707ea20cc3b681fb01ea040417882ff16f61a7c28f84f91f0e3b421c0c1790ba61b547fc437f86fe15e41c050898ed21fc441750878e0e1b4438c5057a0ae1bfa842c1a9210716540e650818a5641f6367853ea09b17642c886cf204122fe5bb88bf14370eac50d4fe1823e0fd245fca9316fe22fc58781d716e606a42ef90630fd220ac41487630b9a2e040f68169039a16545be86cf02f2407c5b88b7516f30cbc1f58fe6933305a40f648bf96e606a454985df20c61fa441588290ec617348268b7503b240c40f7816920fa084c10b8fe103ba22fc4cc80c916f22e0480f86c90d9e2df483fc595208122fe45e88bf020e009404581c8a0fb0fbc5b9507b819207ba81cc0f5207141e61f59010a0ef025c7b150759ebe2062839c08b00fe00927fbc5df0b12172c7fb479790561e5a838c52b080614ea3ebc8330fae1592837c6ed0de2182a3d5c7ad0f551f2640887c8a0db16a40f74b7396e60e545bb506b83ae41a62f185890b9a179c3f388330eda3cde1f38f36a0cf1a7c2189065891a13d2831c5890b9a179a7c2cf85079d41861f68f3e8a9b061c2a6505f865e0dba82ec5330b85416e0598024a0b3147c27d50578abe115a82ac16f03d9414e3108254a0a3077401250258b0e144c2f2500d8b9a40323f7c7a10f5220cc3f8876d0fde40940fc504fa01a065c3f981f90eef1eb43bb504d87d23cfa3afc81d0ebd412e34f84f4a033177c0ed85e50fce20cc0cb83e52031406e80d876ca0931c34385860aa02714cc38586c68eeb1dd480983f4a08f0c2c77050458e1e0fb43955043821613da820c52f0bb6153281fc52f0a9915262068548a07b393471c83051c613fc63d48ff103f540ee06081eea07303040a750378a5e152281ac7f10fdd40ce0b08340a06307640f6502f832e4012816c1af205710d42bd502986420fd2813c5e301ee07f2812c5550bcd408e19783cd079207946af502182e23fe62958ff8a03f1c1c38c501d8d2e1a6c305501b90661f9a80cc76d03f1405e0ef8103042140563f790138fe21ea2808c32f07053ffe0bc8ffea01f0fa40d88f3ea01b162c2f3500b886211f2804cf570e31401e4158828a00b178c1ec81db03f1400e41687d10a7d40063f48f388f731f3c41587b88fa320743e84fff8ba63ff6295857f0a7e3fee7b08f389ff314fc3e8881d0eca07b27fbc7190bce3d5e7ab88289feb06a40e64ff38b561c627f8c7f10ee93fbe1ea81f89fdb3d640f64feb90561d8a7f4c7ef0fe220827f3c1a91fcb1bcc1c14fe38eda20cc3b04fe183be084a11dc03704751e162ed840d0a951cee0588d5e8c8b01dc3c288230e75190e32286430af53efe11686451f7d3f7e30185f900b209ba7eec04101e13f6e05880e89fb318a42a386e49ef3187c7bc865e8f171e2c3bd4fbb8c763eea079c0bb0b8503be077800b01e5135e320867509ae09ca7ebc66f05793f5631486de9fa701742bd43bf877e083c1f84fd1816e0afa205c3f7094e102a7e7c5c3016612d40784fa79f4e1de27e6c43308f93f2e26385c29f9310d40124fc7846217e42ff8273002a0d227e2c2310026006c13985fb06913f0e2c9857a9f831a1c3054fbf80ca09c27b4c0491ed11ff640a87fc9f7b07940f180249f77017c1394745904a1d12396c72d000d3ee602f82bf0bf209ca7dbc1e307993ed633b85c29f672054402442787f613242134fb1898a12cc2e14faf8b7a134a7d6c3fb084d3eae032857a9f53017c137478b904a1e2a404c26b04da004c2fc82c28e731ce44044fa790461e123c3c22b009618b412c47318e621e1a279c3fd00c213cc31f843c9f4b19ac33685c284d3182c01282690c16009437a8fa383660e1a7d0c6bf0dbd3e7e004800b04de17e415f4f9d8cde0afa7cdc3fb009618b4211475987f6012c31684248e6f05ec39b87589f33176c26644d780260afa268c4d70b6213427cbc49109a53e562cb847c9f27082c10e4f91900e1d2e3f2874a9f1f1d1c7c6c8150f65200e40186829f1708ac025862d04ad3e26402877d902a1df27c3c679017a0b023fbc7310fee17b27c2c0b71abf19d415f4d5b8e9e045e419876c822b045400981169aaf0ea41ca83ab143d354e1cc83ad148d35366a98d4d1aae0bd46ad4d539abe354c1778d4e9abf0c041768d5e9f0702f42e14f818d7e3dfe30e86dc9efb02e42e14f7b816e19bc16147bd90221ef26a5c28304ee352a7bcc46908b615ea7bbc3bd069217fc1614f758cee0afa7b9c57b0b861b04386860a9ee30f447b7c7130e22182a7b6cf4104323dae0ef802488ff10cc21a827288f311fc2b484789ed30fec2a38629084d3d9e33986710b853d962cb81ce9ec7165c0e84f618fd23d7e41587ce9ebb077c05f4f5b8b9a07ac2f28f598ec63d5e41587e89eab120c2544f53892a13f27a8c57b0e3e170a7a7c65d08f93d360c381ce9e9710c4246851509ed3d2621884fa9e8f12342664f459aba354417a8d689e87353c1438d648ebb19d416143cb8eda20cc3ae41d383b20eda0e4c1d30ada07221e4c3cb0b820f227a0c1ab03ba086279dc5e303ae3cea79fc1e104253cf604d847a9e770f7479b4f398bbe15fc2e385e69e6f067c0fc4f358b92144425440b3815e02cc2e14f33844a08ea798c04101d5) (ReplayFast.packedGroup 6 0x11e2881c5d9203d3f96518839b17a23f947dc88db11be087c0d883ef0de63e8c6b690fd828202347b64fa384c63e8a862d0c50dfd43de0eb85d91fd93f9651883a5178e0e6c5e881bb17e62ab45f8821f204a06c43f48feb21c62f7c1f4832f1fc93f5e293851f17d23f5c5f650e7809618b412d50c58abe1142859c1170fce0cb284ac5910659418e24184dea04b173487e4ffd9ffa034a810c48d09ed406612482471f593ff639787469faf10ac08088329f731f3c5564f9f886211d27bbc03b007e152a7adc05b0af5354e33e87149a9706b401248338bc243da415c59521cd20962e990b29047174c81047ef8bbe1fba40ec5df1eb5206e2c090c4902b162c80c48138b8e3ff2408c2311eed203e28d90949017177c812423b8c3208ea404c5df20c5200611788088ff308bc7dc47f5845e3f5a205c6150815135e11784d68fe30ea46a947e58502352a3d6c22f1f3d17ae2ca8f4c83f7178c0fd432d8bbe17aa114c2290659101e1fb840688130fdc2044239844a08e211fc225047d13862f084e08a7f14ac29f453b8a5614ea2f4c5df0bd107fe2f181fe83ef178c0fb41fd8bc607f2273c5e109cd13962f084e489bf178426f44e38bc2138a11ec225047908de11282368f3b1eb43ce45ad8fe216b23b4c7f10ed11cbe40a872e8e7f205439f47b1904a1ec23bdc8250ef51f0640887c08ea320443a847d9903a1f623f1c81d10351ae641586b88fb720ac3ed47bf90561efa3c9c82b0f251f7641987dc8f2b20cc3ca479f8f3e20023dac79f0f691d063f287408eaf203c3ab45ed904617b2396c8230e591f86411880a8d73204c35c45ed8fea17b23efc7f90bd916b63f185ac8fbb1f7c2d647db8fc216b22b2c7dd0ac91f663ed85648e671f642b240078e66001a397c72f000d09863188227844e0982880c61d0dbd43fe0cf81f98bc607e287ec58b0bcb177c2f245498b26176c2a45033846240ca7ddc22d1f753f461178fd09f5308b47d4473b845e1cea7bdc22f1ef511fe116847e9eeb08bc7ba475d845e1d7212dc22b04b509661158258883f0fec20f442587f61092363c5330d8d059e29a816684ab08ac12a42578456095a129c22b04a509c6116827084e708b413942bb845e0aea137c22d04dd09b6116826c84d708b413545518a5e15422a5c52f0a95153e297854e89330ffc24c442187f61082211c3fb084510f61fe843c858708bc16142bd845e0af2160c22f05810afe11782be868f08c41a3434984620d221a2c23106890d061188340868708c41a14b7b87d22dea809c6ed20253e1e1178f86a1f7068c0e550c58a1e431287cc4330af543de0fb85a909c143d6218851d08f943ce24684d2a1e3405c012509789fe148428d909717d543be2918476a1db18dc32f50eb886215ea874c7970edd439e0e681d102fe41ca872c3e903620e0a801c67d09a13ece36b90028f673ecc3d950e38bb240c2587c6d7161d400e29585d9200543863e9882ea0071c640bc9002a01b177c806509f8206041c01247cf8f9e28c41d688bc970316442ec8b808edb20cc3b68f36961f17648594829834a41823e7c7cf17e1179e2ef85e68f9f22f45f987cf17de16242ef85d90bce1fa44158829213e2f7c86d90870d922c3c5e350df964643760eb8f36a12f3d545f647cf8b12177c2ec86cf0bce1fa441587cf212e2f1c86d8bdf16f20e645e850db8e0e3fda3b1c82b0ec607ca86cc82b10521c6286bc8190dfd43560c39084a1a7178c0cb81f8a1a3174c0b89030a16f141c85b50538456414a867c3d707e943360b4903ea19705a40e647bb903a1eea3b5c7ad0ed5429685289a8a19314d42bd50c783ba3daa821c4310a3a410a862c64d00e2100c22c50c3818212aa860c7c30f6d42fe09a8297026542f607180248a7b14ac29e50bb81922faa85ccfeb0f4542de2158456a12f174c84b4ff98ba63fe285ac22b06d942ce0bc8ff8a1370db484d836ea1630d5c0f64735800e1f9439a50af8b9a075c827c5e3209d42b61e481e51abf08bc6af4fef8bc63fba855c1e50922170a7f7c6e70ac63fbc1c150a98182054a853c52b02d214fa852cbeb01de03242888d96a0cf13fc285851117da419c5f550a38fd24286415876303dd427e1d18399178e42765bc8bd0a137011c12b5099818207aa79bc5e31e6d425e29581790daa14fa84ac43120951f4e3f887d28ea71eb43a9439d874e0e7451547c390661f0a849c03901d13e761178f9ca12316ac2ce81eca11f142c2e685df0906422c3a78751106620443e187ed09c2154c2f2508d8a56160c0bc86d50ba614fa2a4c52f0a91422e064850502691e162978784a0fb19342c680710856142422b4eaf881e13426f7cea31bde0c2c7574f858de63e148224f439d560a747a147898f5a1e227a4c51b1e9141560b881ec8a9b14bc2a64ff18bc60c8407b8ff107e9408e80387a29f0b1c3c1f581e11f0a2dea587c187161d2e06295817120f92dfe36c86db0c152df60c4818100492dee0d88b7783c208625bac6d11fed2dce0ec905496e315dc2ba8382952712342e14a1b8b7e135245ec8bd16ea2dfc5bb85df1526173483187e910561d8c414903102d22e04843901f0d9e2dc43648b7d14362c3e297859506ea3e2c2a748bf85ea37c245ecb730de622fc387872b16ee22f481183a116e122fe5b983eb16ea)) (q (ReplayFast.packedGroup 6 0x15e40e651458b7e134a8a1c6290849427621590629e8f0254157475f8b8e15fc28684030ebd39ae735853e97df109431284d291bb017c13948d981f613823b1c5171e8d17b65f8876317d22fbc79c87eb0fc61fa48038f5f0b8e15fc46e88d917e61b3c8219095080a2ab48469103178e2f7c84e86ff0c9617b2401c3ed1ed917b67fb871d0e061c142f688028ccb19943ee505780e2193482b502181ea408284ec06b0dd642728a0d01b0bc944fe04a81c8a27b15d42b790a4a2730cf436350a58e5608142e14fd78ad215dc0e747cf832a07da3b1cbf117de171c2bf8aad0f9e19743b1913902d23f5c5f590a509fe149c2f289a901de1fa40648d991ebe1bec29f50a5955a0f2c852513980d643de04d81c88ec72ab43e7865d00d6026c5f88bef0b8e15fc85d90f702d23f5c5f591391352032428885e50ec61fa289cc65d0a4e11e41578049225b18b47d64fd78cba01ac04d85c70afe148423c84011fad43de03590df81363d9285dc5970aee069423e852704413e061b58f8106e9425e3e487eca0cf06940e84d9b8ac21382591c50320c528c6200847a8b1f06a40d290df17a10f8e1f181db21fd06de32486fe82db16a40fb406b94622fc455690f717e6419c81281b714622fcc5f88aad02da26a483390250fd601ac5f4806f07362f443dd87e91fd61f9c08b913917de17340b48b2317be436c0ec858f03de176c85d4b23946205b44d48aad21ee403c591406b97e22fcc5188aad02da26a483390250fe61d4c3f487bf2272173487b8fb904ea10fc32e912d17d6429407780c90a36425c6cc8bed0c221aac6cd862f0c9e1fec3d8840901f601ac099512d94622ab45f8902522722fbc87b85930f0a05a40db4b239646065c0eb912ca2770fbc1095139955a28c40b88bf10b162fcc8339110a26f0114211506782da26a4289906717d144d63dd8452a26706c437983ef0705163e2c786c90aa2100437d8458a26316f426a512f8de60fbc395512d81ee07da895c7c90ee540ae02e902aa253130c07650a78d92429a893c03f00721342892c04101d1448e37783330d8d4486249869909e9447e1978b7b079a0f243898fd0a23b110c37f43c7878e170a399c52b08fa11e421484010e663d7c29d511b8bf61b723dcc7b90a7544660d69118a22f02dc6af510d8ee21f1c41950f782da088a866c6c9219913c67b384f10931410e20190949fcb12442674d4b885613825bfc48f0b850f2e04c865d02b2055c23c8045037b02b407841b38366352a0b6c16d09fe3ee45f881bd17d614342818be917da026432e90f508f2164c1e58159008a3eb4312869f0d690f2e0b68bf1037a2fac2868be909fe3ee404c865d08f2140c5f6821f2086042c24a8153008a03c20decbf102da13fc51890f717d2141c5f68fe5155a0f2c03485cd091a162c46d88df037a179c0b4817102de1f9c5f78bc7022e443427b84f90ad210dc34c8b7f2081443607a810b1646441e0cb81d703ed0f2e2e6858b02ae03d40858b23032e0f2a7f2c16d17e243dc5f4850717da123427f821f02163f9287bcfb917e205b427f8a310132197423c8401081a2fbc2e3858b1e721fa47af91170a7942562e386cf1e7241467b0853aa07317341e5c5e703ae1f9c08b81f6837b162c7f280f502162c8c0cb81d7037a0f2c0fb4fe58d3e13e27ebc53d1cd73d7c3f485e69c6b17043954e1b81ea138a3afc53d1ebe11163f485e482db3f945188bf10b1642543f387eb0f861d7c0b68e1b037a01a42224e1b832a15840cc819717a22c8c1f786f3042e084c07a810b0b822fb42d1c1b90e5511160b68a3117e242543f48feb0fce045c2c58fe507362f4455685cd088a2c8c8079106888b075c40e842da07207da0dbca3107362f443f48feb21c62f7c80790f7164505b60b68fe51f7228c446d88df036e01a4040808d0132050c2168bf10b1642543f587bb17d21f9c2ef8bf30a3e2fb421584570df21bec3eb85a31fed06de51881b7146205b47f28e1b164611141cd910d201e2f42716c1ab0049386e5188bf102da42543f387c3022e3f5a222c1bb146110b60ca81971646405c828821084c3424438c41b98d2613920c4c82d0e3105b60b681b917de28c45f8858b1fca3ee470d839b074a2f445e38aad204a1f9c3f581170ebe06245918197223601a40de41898312236c46f844482db28c45f8858b0bbe3f947dc81bb036e34ec04c8be907360e94556902502da1f9c130878d023609d41938e4684c333c413a877d0e6208dc71682a5053e39ac71a86f904c210b43eb51198662059a882c629084506e6518911917e2171c2c58fb90bca1fa43f58f5f0f761d7c0dc81bd0ac2441288dc1d7103a07dc06080f502a11b9621584e48dc31b942f986e0a23328c488bc17115591e2e799878b064d445624184e0a22716a427051118b8e1b3c2f28f610a7d443e0d58166a21719041394fe594620e6c5e8910b1fca05340a2821f16f644365ef8bf117e6436c37d86b31add442e518839b17a206ec7f28145155a2fc410f85cd204a2dec3f48bdf1fd640c2884c3d504311f7e39a87dea20f40c45ef51058a7e1bec22b8be9013235b237bc61f084511160d883ef0de63e8c7b6810316f906e65188aad17e240943f48f5f0fce17342ef80690b223ee429581710a7a14fc20081b90dee1f5c2228be90cba) (q (ReplayFast.packedGroup 6 0x18ec13747478b0e3252067c747019d4a2613780190c154a1e08081faa50b0164941c64104dd4a060298226a4ff046c08a527d80aa04628edc6130c5e476c11c527b8c5e193a93cc11b01d549de05b875ca4eb075c2e681eaa4e717a4196859b0aa61382938c589065945b62bf916ca4df19047d4526d816e49ae02f8118a1670f940ed90b2a4d30d6474f526780523cca931c61724c649967c48682a4c700bc799526188ce3e6a3dac7b50e8542ce07c850b216607ea92fc42b0a0e138292ec6bf0689483601c813b2419496e34e843709e949662ed848d0a2e1a2420b84cca4af11b430f803f084949562c385070bc9494e0af80b50049494617f83111d51493e2c39200a49b161c196524b8a3e1ad2924ca5d0a92297a923c05f240d49162a985610bca406c0fc52438b2a022c0c281caa48336c474282d91dbd48fe15e82c301620baa912c03f0c3e11b42114d4f85b6010c0784d47828e05342674d459a8e0a3c141829b1a89351e6a3829504fa353a6a3d2251a8d48f674c8dc305a63b7291dc37502c20d2291cc8f711f241ba90dc6272436095a91bced71d260b5478152358c4e095a919c7530fe548c60648138a45f3a5c6e082d31db548b60218252a14342843b7522ba28207da222cfeb088948a633a82bca44f02140125225851239da911d17916e5488605991e701d10e062c1838080430084011906ea43f189c12a521d8082064290dc00f002241ba46ec64111b907ce5f280c713a507a60f4859f03e548660248024a42f138c90ac59b0bc9484e32e918ea42317242f2520f821e0434012520d815a03aa905c0b101d54826023804b0a95481e13986f10c821caa902c40d2351480e2e585c9186548062e585e4a3ff1dcc3e487710bc603e421587d90b4213828fdd03723f640fa8fec12309c147ee024818a9e9f149c7a751f98a4e3e6a8fbc00901d547d63218272a3e73d048f882191eda16fc21c84f6a3e315dc0d784f723df125401251ed89f613e42bb85bf04311e162c987848cdb19b424c51eb9a6e113472251e985ee38da8f3c041008a152a84fd1c9213e3dae8e48217042a06bc7b551e5811a0204012519b8086466a8f1c2b31da547860568112a3bf162c2f351dd8132055a8edc64f0f3e1e0a8ecc1d70eda3ce28ebc5bd099947560f08214a3a7045c86e51d18ada15dc23d51cf8a4611e28e6c439021213da8e5c5ff0dc546a604c91a8a1d343a41db51c983ba06ac10951c78dae204a735c5c71cd52fce5f98406a38b149c0ac510f83ba443a8e1c64f00ee47063a087fea37f149c1e551bd8fd240328ddc1dd0b8546e601c80eaa36f140c8dac48309c51b1636283449c5b06bc71651b38da2436a6f0c1231bc146c6386872a8e8f1df43a351af8fa220b480f51ad8cfe1c6a8d5c2e31ef60baa8d4c65d0a4e11e28d3c6d10d9e30ea8d0d1a12352469c76151a9858e0b4c6d651a7859a36c28d0ce8523423a028d2c2c705aa3b3a8d1c2cf1dbd46861648da0a33f18ac12d446f8b12160c2c88a7488bf11bc22f857aa33b18e431b857aa337189c170825a8a7b100c29e5199879a3dd41e4519785be3e728cac2b70c15464e0ec85d903dd46466bf8d2b0252374a8c7c4310a3611f240ec58910392f1e2c48bc6a31b17344048f592299462e04d81a91ec5409e34f9064a003067c8134f619ec242320c9cfeb2001063e0c9800d031d462628880c91039461e84b84e4a30b18ec13951838d9e1c628c0c52502a545fe88190070edd45f602180e8a2f702dc01247f9816e1fe23b6c76d0fcd45e67ac900ca2ef1afc37151758a2e13e28b9c3ff0b8545c631586dc9fd33fa479c516f80e204da8b6c5c70bc945ae07b8136a2d315e410c51678c6a1874305502787ce409a8b2c679017a0afa8b1c1db22c30f940fd515f8c4e4576021825a8cb7195432d860aa2b7188c8aac6690c1542ee19790758e1e0f32836cf8f080d05b607c816d09c53ee607c81f69b37076c1f290d297e71ed43c14bf18c4a108a5f6c1d703f12fae21e857a97d314ec5efd0750dfd2ab638387dc93531eec3ec8457032a4552401c761022e1f0c3cecd9b03ed17b607b81fa8b1f17ec36f4133876e1e74418406b826601ac2f6859517e22fcc2e589a917d2161c55685e70fce1fa408b8feb0b1e200c0e64bd1a29a2f1e7ac85e693533ee4099806b0bda026c0e48f63030e06a45e3838f17a1237e81a85e68d7b1af436f48db815a03a2099c5ed17e201ac5f985cb21762fa42c385e70fce1fa408b8feb155a163c099880382d2061c5e3909116e9163e2c7806a89531c3c395413397e63ee485d8be917e2161c2e585e70fd62ab43f987530f761fa480387bf1fd601ac2f68595039e01a404a8091010a26a411085130952440c5ef81e1100603d409980c917d6176c5f684170a95200e46d88df10052fb65f8858700d617b42ca852f11b6237c2ed854b0802114c214842b0af62fb428b848d09ea170c31e8f6e895301ac2ca86c92082153c5f58401019241b425450bb9f722fc42e5806b0bda165432e809b0b12179c3f48feb155a42ec2f58bc716ea42448acc169039d455e2ba847ca2ab01a40e85153886213d2415d0171055454604281a7039509867f5900704c143162ed90410a961b2420090c4a29f169c255514d83ae07b28a5c4830fb945260228420a28f) (ReplayFast.packedGroup 6 0x4fa62818e62a7cf0fac1ef8e66a22b140c88a4e738d9e425473684a11ce61bcc1f593e58d4612a29f1c3a907422e2a9f0c69f27854f7e1d48395172d4f761ec83dd18014f6e60e83a317554f4620193d0a7b331341cc8baaa7af26cc9eac38f13814e9624193a4a7a7090417553d18b06173c29d53cf84820aba9e6c1a726dd4f2e04d9212a7674ecc8d38c3ea1f31bd487c53c987520e545cc53c785b603b29e2c6ab27871bcc1f584a8a78306a43798fc308ba3d929dfc625083d4ef60d481cea777040427053b988aa4ede03481c8a60310c428e9300a76b06a486f51ad8baa46b29d9c34b234e1b5465f53b18b1a173c201853b0df611425f4c58317d1430e17282e30cfa430a24cc67909314ebe2828f54a75b3dbc2e145478c92151a9d5c5590fb54ea615883b8a74f3e6c17553a58a0a13827e4c3fd1f914e8e1d293a18736300a9cfc1171b354e763a2873ca737356c09a539981ea04d29cbc65d0d694db6120936ca667175499941098212009298fc2ff263d4e561908e42821306cc131808102124e4e21c8066a7230ac4171538f89061f0c3ee855720c54e3634f9342a71717dc9c4c6070dbd4e1e53283d914b14e161ef83e518e94e0e2f8868b05860b9a2c7c5ef0b1d4e0661283ab148104ce099901ea6ff19041564fbb854e3eec157537d89fa1aac27b537b815a4de224ec5e303b61c1c24e537980aa04428e2c097238944b6025912c807f108420f8f9b007e187c1575377808e09629bac24106e948ee91d836ca6e702b4088426b84d609b40318642a6e302f4161536f886a3f0a9b6c08104c60a9a9b5c22b045e0b8a134c231067609a237bc4650ded4da62c19080a6cf189c12c53658cde0b0a9b1c56b0ada0e0a99dc56d0ad60e14981933aa6c310d4044847aa6bf17c42ff86dea6bb03e4270409d80aa02729adc5f10bfe1b72994c2a926520aba9acc1971f714d5e35f932aa6ab15ac3954aad8bc62ab2657c5830b1a32ba9a9d30320e54d4621a847ca69f140c908534d9ebe42029a5c62704b503b605880ec9aa71c046a95349856a0f3a9a3c67d05d1463e0888055231d08d611a83171d094d163158258a687147c27c5341822e400299fc6230db94cf62188fc2a677098c01249b58a1a14444da53399eae407a99bc55709c14cd636786d118154cce38391aca6630934175532f85320a7409b44ab8cfe032c255532d8862208a97dc059014112768038f5f0baa160c367853b093a4bea828c50d080641442f2532b8c561b7a38ac70f1f060f3a24ec49d0e294ca602c8272a64f193422c53258d7a1b7c19e83cca39717c48e5532384560daa990c2b307714c7e2d581faa63b076c7f85023a0460fd298dc0090016044298cd12b09c1453e2ce914ea62f194c32c9048a62b4c5436886cf18454c5661386d519554c4e12082a6a6230ff4298857aa61f036c0708024a1f716540bf90faa0334064157530d8a0214345824ef18d661ac4778530b866a4c1a984c5f10bf2197a983c1a302cd451e2b59146a60b1ab48cd82aea60708c41168384a5c33b6477185391c3d4b4e04b92d325c14c0623e84770c3e3eb297fc0550072028297ec59703994bee29585cf0fb54be644c889b00491ee64458889004901f62c685d508061b3c3dc845080f7061c89f400180f6000403e4aad83b62ab297bc1a9012a0742454c8a711520092944c6f30dda0d128eec52723b949a61169288a3b70a3c8ed526385b2498a91cc6f3247141ee2eb907aa087161c8214ff187be3fc28d1c35d24d1453616391a2a12b15fc84a50bb87d642ea35cc5cd229914b629686b8876b18a41da4d4f8162353a89dc0b7057508ee0d8913a844b089411d440b8062102a97ac33720254bce19483bb05620ba2978c5831f654bbe3ba81faa3df13ec27c843923dd3f0e2978fc289bf141c21584dea5db045c2f18707200a076c2ac87dc89e3170c05c84f0a0f31bcc83c52eb8aee15b432e86ab08f94b6e0d4809b0bd54b2e02d845d087945b69658374895b144425692db22d93ece58785ab1f654ba60f08210a5cf120c92f52e587e63bfa971cf1f06b63a6a969c5fd0bea197c6a2c52725b11f966a292d30fca39f41468d54a5c30fec1fe859708f50f061e085c2a5bf48fc1724f3d8b2e0fec1fe865d1e794b7629883fd25a31bcc968494b9db2380c1788ec8928b252c281850d1289252e4a5850712854b6e3e087eca5b30fec1fe80970b2e11da96bc51f25ab0ffc1fe904aa5a735146b28e8904f63aaa968c1a90af54b3e0d883869f3f09041b64823820a125427b45478a363e7a1dac54708490ece1da85ab07651c762c288228e2f1c5c2ce871ca223162488852cd8bd2406c0fd52cb86d61afc36e4427808a1894213450f93be327c2878c96a59312ec7cd52c797621b3c5da52c58012002c08c52c386c60f32960c231045e0f428cbc0b1232d4afe33d860aa57b016404e52bb863222f295cc00f01e14ade0219234a56b17c412b52b381620aea958c621255f010c12b52ad828e0882955c63b04d908fe017823ea553187432f50d383b6434a952c62125494a9e3a280d2a54b0a94951c03d04ad4a8604a821ea53f1e043a08074a53b01dc94dc7410f0108fe067823ea5330dec1b852978c8209b294ac17d22314a4e02f826aa5230164137528f80b209aa946c0592517)))) (q (q (ReplayFast.packedGroup 6 0x16244da87e91fd607bc06087e7022e294c064896907be07ec07a810102aa147c52a40c38bb2075c2e7834b0bc629649c3870727f207bc61c802d02b605ec3ab877f0e92030c1d48873146a0c647204873944e126c060834b058a1a3411b824119ca38a417383210562034c1dc80ab10df16b43cd40c386964fe461c85d903ae07bc016870702b605ec3ab877f0eaa21bc43985e314de03340618a350752289c120872d033a08dc8028ce50ede401c73287da82b7056c0ae8e42a823120426f5405940216244da87e70fe6045c3ca87ab27fa27d27eac7e70fd2401c7ea53f99fd61e8c3b08795022e075c9f953ed9876271239bc7370f214f7619183f49fc3075c2ec81ef1fc207ea432d0071fd6178c0eb85d903de30e40fc81fb0e36029c0168559033606743ed817b07f2127c3aa88650e594c7e3e681171fdd400e7f5900703de1c5c0609002a413031c0f751cf8d264f0a8d3c09902b143a602f8110809b10547bb91e72412013284ec7072206209c41881170f2a1eac9f647758eea07e2817c0c102a939d6280909c9c8743a48024c3d8b1226d261cc1d7205d30ce0b48c318ba24da2615c40d012e473a5e2c40d0b263f240418476971714942ed868d01ca134c0aa81590922123493e46fd8ba2407a2e7c3a10dfa173c1ca8c0e8b9f173c1d086fd186630fc5e28c1b03b60f645c58c3d1e721f9c08b81fb01ea03dc0808c2b13792e2e37e83a10b9e30cc5e28c1b07b2076c0fa85db1fe226f45c592ef01ea0404615cc39091a4e325c5c525063a0c645c58c3117992f1661f86f307d64f14254869f27f20f7c61c8e430a16141c18e8319137a30ac5c58bcd013226ee07281588dfb0e8437e89bb1cea2f143838395181a4cd47fb4e75a7ba504a5e2c395180126ee4dd8bc503b60f643838e672702469a733c6e11cc12f164dd86e107421bf460c8c170d9e0f7c73387291cea16244da87f30f561f9c08b8ff7263e0fd24ddc3a1178a076c1ec8707263a26ec9c0c5892407172ca0889b493774e04a0289ba982705a48c64bc58b9e0e8437e8c130bb607d460c8589136a1fcc3d583df07ea0c8418c831d13622f145c2852518631a3407284d302b20554248848d01020462609cc311826162490189b503b60f6438394118fce1fbc08b879527d928e638390230e311bf61d083df281e505c367839507561bf49fa8c0d282228e2a0bd41307520e541d593f51706303451c85830ba23ce43f487f31ebe1d4c29f8169039244fc034809b135e3014a0ac51322d70c848b55413872a0eac6068a390b1250462e589b50b2a1f9c3f481171fd62adc865c1d703f207b40ca90caa02b40544da540f87d60f7c72a540d9f7a170a89ad1350fd5502e1ca8ad6a8130e546355407815a05629dbc6e10b7a16cc35e8417276d50062de85b30a92103435e93b78c461332817c5d903d926d62e585e68b9f26d41d0902f1836076c2e78ff1137940be1d085d5205e2b142c485e70fce1fcc08b87950f564ff41d0940b205f17542e783a10bc6075c9db8ced0e0e502498e89ba8b9f0e844da85cf280e306c61f85890b92179c3f38117205e0f8c2ca8c0f25ee5002a03c3a10baa501c56285890bce1f9c3f981170f2a1eac9fe83a1280e502e4da8ab8a80f17542f181d719da4edc3839407281316242f387e70fd23fac8038fd503dd501e1d085cf27024feca02c59525ee2e2418e8e40a76f0e544da83a10b9e3064600918d02d20f7c857908514753f562ea87dd1ccb127c38d49b78a963f5481f49b5874226d44db8395156d375e1908e40936f0fac37984a90d3e1aac1ef8e63158a140c56049b587424edc2ea81f503ae0e5473285890bce1f9c3f481170f863fac0f780c1019226d4a0289af07d61bcc254869f022a26dc1ef81011bad5016293940502aa471407a8a39032e07da4dad407136a4fe44d75407a80a3014a038c090a3e500aa03c10125cd50169e2940382aa03d4850c3df03f539960eb8c0d07d61bcc254869f0d461aac61b83df0202398c73281fb094a42829f5d08903dd200e07c8483100607ba518c42914614ede9f385890b92179c3f3811707424fac79d8ac6a5fb13cc2bd4c3b83ae3fc22e7d2fd0b9e4edc2ea8c3b0b12179c3f387f3022e1e543d583a1182e4ff60ed93f387b21c1c9f6c1fb07ea4fa617883b898774edc2e786e118761b4473053b7a7da173e37093e90b9e160c9fe85e70fd61eec3f3811725fa4fcc1d08c1b200a0f8c2b08c0f276e30ac8c5940187522e2a9dbc5830a1a1d7c201845302d24eda9fec6e127ce4fa63678e60a7cf0e8461f52fda7ce4bf49f492fd27db0e8461e52fda7ce17242c485e70fd23d7c3f381170dc24ff49b490431ce605a49f683a1072a301497e8ab7032a075c9ffc3df03f14ff69f385c90b12179c3f3811727fa4fdc79d93eba7d6303a9fec3a1158d4fe61f593c507be398a9fbc5830daa4fda9f3d3e7074230ea9f3d3f90dc20e849f393fb872a30329f3c6cf27cd4fe69d98c3f0b062c349fbc1d710494fce1d0902f948640bc60d53eda7da4fcc9f4d3e927eb0e541d08c0aa7d31b849f386d10de60fac9e284a90d3e0f7c9f48c34a7e70eac53b53ed8dc24fb473993f1872a0e841d58a389ce74f1473953ed8dc24fb49f7c3950756293a9f6d3e70daa4fae37983eb278a12a434f83df1872) (ReplayFast.packedGroup 6 0x65c0fb80f50fd23fac2e585e30a4e42741d68099173a1c1c5294fd581860f2c0eb8589136a1f9c08b819703ee42bc3f485e321ee33ce38390db1faa294c37d86b319e543de636850d02020bec638851f1c8d406635993ce8797030c4fb83a5018627dc55d901915b243dc1e58ae6a317149c23e43cb8186149c1d68a9b013219749e783caa1ef030c2e589f723be1f9c3e18ae921ee45e61cd8acaa1ef143406193c50e1e0fac3798e470e56398c17e869f1cea2baa865c589136a1f9c3e183eb0de612a4349869f14c242e6281810123694276293903b02a1413e1f28c6ea05f1b242a74fd58fd23fac0eb85e30e0e3f548c94e658de60fac73250198b96030c4fb91df273e1f9a7f8caed20862b9a7f0c1f701ea05527e9cf37148d399680e84a89ab745e48c94cb1812a0562647d06f0af532360d481c9228e4d4a644c50d1929320e20c84ce98cb1b3c86d4c398a4610342674bef8132197480c91a8977b01847e94a798db2448a538c5cb209d29ae02a802494b70ea41ca8a9690f314940ac487787ea42e40f7484d823e07ba3b2d02f03dd1cd60f1930a8b9f0ea41ca8b9a8a7b2fbc2674519855e0a9c0d39184821302440c181c8819b175c06681ee8187042428c80c32811146606181090b9e146464781db07b20ea41d58bc314f2462c86a8cb3195e32fc58685d31fe227a489f809502d207b43b08765022e1f440fd853d01ea040465c8cbd0a2e055a28cc0c30b9e2de41d58a788213042439a80c30b9e21340eb88090fce1fa408b8feb1e760f7c0fc81fb032a03d41d48b9b020203dc63289c900f6025489f907718d205a462e92750ebe0304630851902a12136061940a9097010c05882db256a0afa39ac0c327dd1c2618e8aa4821321dc1bb80c30b9e0d2c43c81d70b9a20243f387e90fe6045c3ca8feb0f5604241ec9005206207ec1fa81ef0752066c0ce8169018200b408f80a714b644fc425884d05e20ece39a83b907661e44384822894b703d44d1810102aa147c5de410990f220243f48f5f0fce045c2e681d70b9e06a4379930316f243542c480c3125232341ef81fb07522ea48c58c7d020203dc64489d5227e4bdc0b4818302fa15a429e81091906146441148798b9e06a4379930321aa162406183a910f2076c1ec8a5b02d2060c0be88a316162a942e38f3923161f9c3f48afb022e3d7c29e81fb160603d408080f7160e262408480950a3203740a84a5b8b9e030c1d4887907b2076c86a8ff50392165c0348aa5227e296c79c87e7022e07ec07b898894b70f640ed8cb113ce03dc190851303f6356c09b487996f22b9243bcc3910121fcc3d587eb0f761fa47af8feb0fce045c2e681d70186173c1d5887714b641e40ca93fe90ef030c1d5887910ee0ea451481d70b9e0d2c1ec9005206207ec1fa81ef0ac2066c0ce80f5018200b408f80a712de1cb40aa814f0eaa13fc04c817b14d64ec42928a709c874e6c0fd4c39818627361d58a0287ef17440adc6cf203d030e1fb815b0186173c4e681d7072a30e40b4818718ce160c3678ff8987327341ca83f702b6030c1d481c91732025461c4cf18a4a134261ccc3b138d27361fb815b10770e5456a43f78186173c86a815b16f220ec2ec83f702d230e43b293f90fa24da464543f783ae2de41d483f70d9e4e144e6913f213a30ec4e949cda70a075c84e8ba69077030c2e78b7921aa056c41d816916122b8c2e886cf235e4da241dc5cf01862de40ad83a9154644fc571931d130d0fde5bc90d519162efc89f931d13c9056e061815b072a16244da87f30f561fa48038feb0fce045c2e583f703ae46340f78169005a20ec4e686cf212a1c6438b87050c2a129c1ef8c3b03f60fd4053831901a63e4434149cda7be44fc9f6483b8b2a0f7c865473782ba1cda1fbc5cf072a16244da87e91ebe172c1fb8169030e4da456943f78b1226d43f98753075207240348a9721ee44fc566941512f1056e06185cf16f2030c67885cf231a05a47fa85970b96075c2c489b50fd23fac0f7802d02b643543f987ab0fd61f8c80387e7022e0ea472186cf02d6425438c871707ee100425387050e061854732913f07be3f840fc81fb107627342b1819d01fa1bfc9c3c64b0fbd39962c489b50fd2401c38b867d0b96075c7f581ef01822e8461d84d10a4a2672721cba5187644fc4e84cf18186173c0ad90d50b1226d43f987530fd23d7c2e583a915c22a649b4918b02d22b6c0e4913f00d250544bd4a49864204da061c0c3072a2924672c3ab1499292667285d9072a075c06185cf0b1226d48c6815b0fce1fa40b481171fd607bc0608cf1148a355c5248a2d04823904171836b07e60ef472a4a498182075c06680c71492259c292940299e30f7c8574ce58756030c537c39513e5030e1d580c294a717647f5900703de1c6c24f84a519e21f6a439c6db082e15423a4c6d90d8d030ea0780c32809056e2c489b50fe61eac3f38795022e4ff2061c1d70bb2030c2c186cf0e9226d484a90db0fd210040ad8feb200e07bc38b80c10cfa30ec268852512d11d2636781d714b24e1c84e40c383ae173c0618589136a1f9c3f981170f2a1eac3a493f30bb2075c2c489b50fd23fac0f780c10fce045c1ef8c3b03f625a4432c0f50eff14940aa47498b1226d43f381170fd20d2c0ad83d90e0e21920adc5d903ae)) (q (ReplayFast.packedGroup 6 0x30c9ed4e738b2a4bdc86a80c3215a2aea6bec48d24b2496c7b785c3239a3ef2679c5950bb614bc3c2840d012e50040bf84771f9202cc2488c38888f0f2c0618a6301860f2c4fb81d714ca111c52e858d136a1f9c08b8fd3007e149406183cb13ee075c53285cb088e29742c689b50fd23fac81d90070fce045c2ed8cf31afa436c52883eb1ce61ae438b81690cfa40fc2a584d30c5216fc9924e7383ae055407a81f71cdb065483c4d7d94ca1b249b4904099e7030c1e58a65088e29742c689b50fce1f0c2b5856d19e6436c52883eb202228f45ba85a70e021cac349869f09be2982679c03f01860f2c4fb81d714ca172c2238a5d0b1a26d43f48feb20761fac3dd87e7022e1b243688a3d1afa1bec2b685250796030c52e858d19e610042928a5d00d211542b08fe09afb176c9b4855099e70f2c061815101ea07ec1f2907914a1111e01f83cb01861e140b48a6513ee16244da87e91fd61ae20e5c42b0a02114a01fd0d3018633cc65485830d9e14ac37c85d9193e0f2c53285e3039631540cf86eb007e149c04b85970e66192437f8be9102e10043eb842908ed00fe3758ca90b061b3c2958c9f192e100c29d8be9071e0e643e68649184a2ecc3eb913f012a111c157803f06d235f20e5c5830df217640eb80c3079629940d48e6d192e025c2cb81cb02d242043ea91c50ed64262736c5830d9e1be42ec81d701860f2c53284030a761f543e8876b105a440c63a8b79184a05e41d181f11766030404a93c502b133ce2c490d30186178c8658cf31cda2ba46278c9d033e1bac29586cf212a26d43f387eb1fe21f5c3f1911d192139b62c48e6d136a39cc7f8c7e91ebe3fac3f3811703ae172c2c480970b2e42743e780f502d207dc840819f18a539ce2c489b50fd23d7c2e58e730d9e41448408c4d02d20e6489f8baa9ce716244da87e7022e075c79b8c529cdb172c2c485e315da3fc456586cf0a4e025c2cb8cf5833e1bac399865d07322a6a679d0cb0b96162486980c3035233cc5748c9d03ae1b3c7d989b521b6307c3f387e90fd631bc08b8f5f0fc60cbc83b90811fde32440b486ff227e19345d64cf38352172c2c480c319e61b8498a89b519ea436c3f48f5f0de639cc29380970b2e39b40e590eb0a0605a48408ca29ce746bc9e28e73191239b29cfc169227d33ce06181a920ee3fc467990db16f246be639904318d933ce06186cf19e62de463950cb8b12434c1e580c314be27dc53186cf20863ecc86d8a5d147a29445f78a2321960e6452351278c4a188c81b50d3a1a6030c89391af085a4e6e62a9353871e3092216c1d70796030c2c489b50fce1fa408b8feb23ba4d4c2ca8095227e07440b48195085a49d28d7d1270796030c8d78a65184a16541d192f7176546be86983cb0b1226d43f48feb235e4e16842936982d21ae28d7c0c314be432c8d75353a56a4c2e1c783a3171d4ad65c3839918054776523838f1479449e86983cb0186449c8ee91df94ca315403d8399176547761e590d3224e075c0618589136a1f9c08b87c323ba477c2ca807b030e07348a387cf032a4f640fc83d509521a4c34f8f37189e39d462851dfa1a60f2c8938589136a1f9c08b81d701863f4a8eec589136a1f9c08b83cb018646bc03d91dd07c60e645ce51dd989e33cc62051af94be33cc52851278186435452f8a6519e6449c5284cf38b1226d43f481d70bc633ca3e7c7e91fd61f9c08b85d903ae025c84e81cb01ea1f3a893c0c321aa297c8658a64a1a70f2c06189f70b2a3f5455d838f15964bdc856c3a315353f5603d90d50ecb2a6c1cc8aca8797030c3b283cb195933a61f590bb065e42b425447658eca0f2c0618a53873631523b8c5d914a51d963b88ce90796030c7ea83a5075a30945d985d903ae065c0fa870f0de60fac83c872b1f4615cc34f8ca5020207dc3b78feb1ebe1d945c08119195212440f2904f8bb6170a7eac7710a4a33a42ec81d70796030c0fa8c750e0e413465485db075a2ecc7ea876f1fd6401c81d871b02aa056433e808109a6124424681188ee333a40eb83cb032e030c64f8771074a0eb46128bb30e1e1bcc1f590790e561a4c34f8ca5020207dc3b987c91cea325c04c92ea94a719fc06690890e351dc62ec81d70b22178c63a87071faa1dbc3b88feb200e294c3dd919321c6440c38d84ff0a4e129c0dd86fb08b2325a7ead38521a533a61e586f981862bba1e5c0c30df20f2c0eb900d0fce045c43280c30df20f2c8578ce907ca31da432cf3718ad1be61e586f903ae173480687e91fd640ec0cb87e7022e21940fb46f9836a030c37c8fd50736313a7eac1b51fa933a61e581d7032e40343f3811703ee03d43f48feb0b9a1d921e5c0c315e233a42c889b50fce045c0618893112206d41e581970a4a0e6c1d283ad15962aec54d83eb0de612a47d1904f0d46449c7de90baa09f14941f5870f0de612a434b815902ae039407a8fd103ee07541e74ce98b2226d43f381170186366c56c46f987963f540eb8589136a1f9c08b819703ee03d485780c30bc60eb41cd8b8f0df2477462646f98b1226d43f3850d05f633a4723851f0d663144724842b0df21f5a7eacfd50796065c82750f785f6391a827c1d70b1226d43f3811703ee03d43f48feb0b961d969e287649fab0f2c85780c3209e3f541e580c303ae16244da87e7022e) (q (ReplayFast.packedGroup 6 0x7ec2b09112a3a3026c8e851dda7464772a05c117210150162bb8386a807026c32e91d0a65b147499653fd8cae4ff29e3c043278d47462cb91d1039d50067c082aea7ff0c7c09b53fd8ca2182a9fcc491017d4fce34684d3091e4dc417451738a6245ca9f7c31907e94fb634f9150a7bf070c1565171a2e20daa9edc9d7279f142c64953b99e3e3b4c1658ee2a75b144c28389daa73f0cec98347df976a1934038907d08ae1f7c653539b8f761f8c2ca90c48fbf10a484e452d8a5a1f7a991c23126454e260438f64a70b123427c534d875629129a0c7070b9626d4993cf570e354c962e3853aa42b123428b84d2a3bf0c8c19288bca3b3427463151c580d2073a8bac5210d6945462469174a1a714bc246851724b6434a3cec7c3022e16ac2d3879c883310642a54763891a145c92d87630d121a1482e416da2a205b28d7c64f080e1ec43fd416d8a1605b28b0c0f902da45462b084e4a103076c8404515891a14548a9513580de04da88ec773022e1f243f3921509c144169a087e6a1b31f0c92f50d3a4b24eb282ec60b1ede4172865c59f0bc942b63b981170f921f9c90b509d891a145c825508181ee458282dc48d101d409e28f904aa04310dc82c4bd18b9a2f420b3c33b02cd4046283913524a92f7e5ef853ea00715cc0d3905a9ec33d8479c4ff1a02640727f7c1710a7d3fa61f28c408df3030437c4fd587ca42ba059c0b301e13f4e0b8875e82a302640a84fb3a07e15442c98f9a9e5b17cc1a34e7387362e3a731c59522a2152c20c80249aeb058467ac047032108e630b823899cb0e5467243b580920ed2679c395075627ca674c6f319d132363f783f4971705a481849bb8a96441481f49998a1a4ec246fc42b249a1f9c3e18b229033237c3d4473582fa1cd23e7c39507422ada026c597030a01323b6c999207d1cce118822d07111be60a7815901ea13fc27044479e76406c404444187e63902216c7291cc50f2e118822f0791054629189ba807f030c01f8cad018600fc1e58c5702a232ac8ec8af08797030c01f83cb14ce05446558cad15e23ce43f587bb0fd23d7c8468c27035241dc64c842d19421f8c7f587e7022e075c2e3858312821494220853f02d244fc7fa81c9176a15a4034864d0dfe157c7f784570662141c6468823194d110629281a920ee32640eb85830d7205a4220913f0c9a2ed2220c1690a723fd40e4856900d2116422a85070ac2329c81081f6885b160c3af850d080605a489f81c9176a01a4993423582d2030493a4151818600fc6568af10b9a16242f387e7022e075c432803f01860f2c533859521aa4bdc61383a3176900fe220803f085a05442c185d10a56030c29286f9088e08d43998c550dd61db43e6839921024e7c5d9476d833e178c6794733818600fc0a88441046a14940eb842d0ba21ccc6128179211a1f543b581f1074603046588bb28e6710b45bc842d007e030c0a88441046a24f429285830d9e174429b852b18ea440c413882f155a1f4c24090810a7605a4200913f0392022c39984d10d1a1a2412b916c8e670724045913f01ca03746469119066216d41b7836b099a188c12b42358a4a075c36785d1046a3ce237cc03f0a4a110421681510b061b3c2e880c30bc6025c2cb86f90eda31540cf86eb0e66192437f81c9103205a49a6476d8a6e3fc479c46f98f9e10b2223c441085a05442c186cf01861db464b8fb321b630745bc8c6c888300fc21686f902a21b3c29b80c3088e2b9c22086e115760e3c5658b8b0c9a2a6c04a913f02d244442278d74971714942c186cf17162b6467a86e70e1e0fac395869f0d4e2bac2838f2c8883149444988910d9e17442f18e731596067c37584410c92193454d8095227e05640ab82ad021205f406e805f004911062c1852b0dfe2fa440b88210fae40d422085e49ce739cc5c58b7915b133d67f486fe9717160c36785d117161dbc40c87e90dfe4954575848d19e939ce29288930c92193454d8095021244fc97b8159055e05f406e8363267533d62b1938d03b603d41f281fe97171c1c2e890d8888f00fc292842d0186054404b844715961f3e0d49076888f165c2c186cf0ba2178c67a442d82a200fc1e580c313ee075c29285830d9e174453289b5046b42543f4840120050546061803f088e08d457681d71952172c2c489b50fd23fac81d87e7022e14942168c53033e0e640fb8bb101ea02540a8442d888e08d40618ca915da16244da87e91fd610b461183a30d724e7c5d8442d888e08d4061803f19522bb42c489b503ae10b45bc8c95195216244da87e9200e3fac5768c7321c605a489f8bb10c9a14945768ca90b9640ec639870721c61c6c0b4867d0392134492b8e5a885b1fa47f5859726d21f3a11ac0c3046a2e2c216939a99e71f5c214842b204e3292216cb8b046a10b46794b8b818600fc11a8525171633cc3b685db0b2a0f2c03d8187207e152c20091df0d9216340eb80c3136a1f9c3f581171ce6193479b8b8e9ce71eec3f1858d0dfe157c9dc476d83ae313464b85890eda26d2679c23501862b2c7ea838f15752e2e3c28185030e33ca11ac03f0b2a030c0fa90d503524bdc9218e73184a2ecc5c5806b04a608d2739c03f0a4a43540d4924319e63f4c2c68e73136a1fa47f593849fc31a341754cf38a9230ac679861d27113f4e2ca92f721aa) (ReplayFast.packedGroup 6 0x1e2734ce6f089a39a2a6bd4cf29a7534c72054d592ee1b444c454d39b2a0b2471d54d1858a189c34854cf858a03baa66c43f013d38f671e82d705a238e271ece3d0592392aa65c1a50436405c084913f02d205f40f6802503aa5162a64c1d70bd9531e0eb85cd191953163a580d2a9873e2c2a75089a112438a18ac1d90629530611d85c1225d52fe1118221034a2ddaa5ece2d0af51be621584830df23d52a5dc42b0a121392255c48309550c969198324868717fc1a15015a02a0fd261cc31b187152e62e680c706465292a5bc21f007d52d63678e6aa96703342d591ac878f0f141e34fef8ba63fba0c4c7d10b560622a58c01301d552be2848d4aa95b175c06493aea95703ec5244bed822e2fb2a54c1e1034a086c10952e9834a086c97454a78122073aa52d4490bd11bf68e281368b5b1c1c29586cf0b5a20bc37e480383ae03242828802a9471b2486d4ffd83ae20243f3811703f603f45f6819d033615842f687eb0f761fa47af8feb0b9a1fbc8c683f503de05dc4cc83191ff930e60638138978b02540e745ed87be17b2538c55513691f6e0ed8a7082bf528c2df85b50a461e1461c804d02be1f6c06e8bc516f9528e2df85b50a46104407184cea6ef18ac9bb437f846208b41bf54a183c21c3c1f683ce9a6334c42268e0ea93f176c20684cc84bf0c7c12f549d87ae4fbaa4ac0af01d54696a4a91a4a93708c411783d2a93306941085497818626328d2d1a5167102e605c8112a92b1b4436a8b6ca927364c08e8d36a9231754255548f87be0f6c1eb8b3a81af3e3c06b51a58d9e2cd273fc2d11cfd1186230805b087945360d481a507e1400e0d190029d033a048d2914d1d853a067428e9b05963a02870c6cf22064384618548d83be0842a44c35106b63a429a4c0251f7a4d22a43c69922a552160d481cf070e01fc04b8beaa803086c4144fa780524a047d38f3293bb02440c18247280126164c289dca8f70ad4012539182d23fb27abc1d923260ee4060939093cf161c28693331eae48424f2c191039d27460ec932093731c1c99041d38e0e074a40cc81907e9264e3f3811703b60f64802819506292616a42899313ce2614a43822313ca27441ca89c516f226e24f2c1a513ca2024a3d870703b25222a43c9e5130a20244f394851326521c4e8947b0e0e0764a45c1b129131bcc1f783d70629521e807947a93730e844dc548583ea520e11080c2a903440c0b483290d920dc2a3fc1170f2a4fa48b74b7f96fe182aa3ec06504dd51ee1ca89c482671c1c0994f63834e021c7b15169a2d21caaa3cd03510114046344860a9eef161c215901093773ddc4dd547781be039c01254758a06484489a87e6a8e70f2c38786f3079e3e8c7de547188823952a37c63b1f514afe29885330b6e16e495f4e199c320d74730546d8c3e1092a35c4a10896101a1d8ce55076238ea8f4c68d09a13bee77d8e4d23d2377a77dcefb05fe0c447184efb9ba6374617c8dd086bf325c2848ca486ab38ac72082771c650d4e1a98e1d1d3e0d5c748435386a638841aa8e2486a70d7c1a98efaa8d304846c9546782ba05ea35bc6b7045151960d8942b0b820862a31c10128c3067c0fe545f8b2e3f24012808708ed517607a938ca8b701548f0531983ba0842922c10107be07ec9229318a8b3069c10d81070421013604b85970bb610343c28523009a11dc0bf8fc901ba3f92a2bc49309f9515600a801b0225514e171936505d551462eb85d9197149d62e692751fd61fa42f4544f8f0e0964310847aa457075c2c485cd245551362c49038a59b075c966544ba29651269198134a5770c7495d54478c22113400087b5080d51169b382e904a5510e7ac90e2a88300f4a1fc62104b111162ea80c9088a464a9bbc36926ed50f60288027023a01da0b9c6190ef61ec40b9823ca87702dc16153718a164dc2920c2f505fa3afa6d0d2411b4150e60f0870f208a445c1e75207a40e491c0d782188a9b16542a654378cee0b0277bcefb069a3a7a195c32b1ded50d61bc8ef8862b1f9c3ca83b706520e0a12fc25f062950ce27a84f908720442a18c059053e028a920d43124820b4c6e2543185b20b546d84da19d363684920542f9ce20bfc6ee4beb8c862faaa16c6770579452e2e485110bd144d62f085c922951f6e0af818a8aaf144c89a44dd8aae13743ed542b8de61caaa14c5770421509e30d865e82e705cc204482583b22092a12c3dd033e508e0eb8774a84319bc7e8541b87c6406c61e5171a2e20dba9cfc5cd0bcd45be0ed83d903f5432e0fe81fb0aaa432a8b0c7c3022e4582192c32522dd42b63b990ad0f92154c27253718b9617a2889c50b0b37444c3f3859aa64b078c9cf52ff8afe4c9289cc6ef227132be2c48cae9f8f04ec97f46798cf24dc27e2c37b077a3f147e382c2935316344d450c58b1a4312910c52f2441415e2c69056a3ff14248ff51f1835647c29aec5cb10154ce6247867aa257172c99c89b48b3703e4285941b065a167c2cd855303f644ac9ae541f816e43a20b6c0f90a16506c2f483d50fce1cac08b87c30d2605b2a0ec5132499506e28585e922261f9aa0cc6b30d5a1342a0bc68d0a42134aa0ac2e926ce0b8a6d0c2d71b4109a619e8268a827040492f4d899b1204a46fd4eaf8a463abaa07d09709c14e8e0808baea2271f0c08b80f903fa))))) (q (q (q (ReplayFast.packedGroup 6 0x86c49a4ea38bae3a8c280848308560ebc73a84e10c02007c1618e3986160bfc71c4ea38f8a3fac8188169227e24d61d58874925b09cc40ac501090610ac73a8ea309c101ce290868d293d01b649e858910d201cc422850b102a233482885e50fe61d4c496806d10c524b60398845102a2334434893d0b12142c82885e50fd61eec83e892d0a620ff42cb92d1073223f2039c93d102a21a41fd85fd0bea24d47e0892d0cbe141c03989410b96493c3f49007210e436c63290a311e101ce466892d0c9a004400c88630146087c0398d3c9f8324d445892d3296d24d64668935125a4b4c1d68862926b2334283864d1282172c92787e90fd6401c3dd908707323f0447888fd00e6218c449821b21aa440c3678938902b21a440a8845126a218ca20893c9d470c4417f830b1d4551061fd91a9125a141c2c4944120a21792a20c3fb235224b428394411162069404a87e9200e25042e58893210e440c47886cf0bd624e2a20c589065a1f9c08b92d98202458a49ac93525b224f29ffc17121c14b664a092758df6436a49ac815108a21a41fd91a9125a24f42c889350a0e10ac1fd924d0fd21fac7f590070f76114444989410b9a440c38390e323261c6c3648169094e15442ed8930926b24b449a893ca23b0fbca3250d78e32401c86b4815927a21a42859051102a3cf44968941249e1fa4803908711e2224c1fd910318ca428e36491851271205640a90518b9a224a40ac86310d2142c08d839b11fa218c00f80190226205445883ef204b06c4111821680db01b407d93fe9fdb044c10c4ef7818e428a4abc57f20a125562158507223924d628389351125254e3f3934e926b24e42e381d902e23fb4812491da9123bda479c1db03b221f23b4d0350ed2434479c889e90d323cc43483ab1269240e10f80c291e7255449a853107fa23cc48e839512064b442ca895318ca255a479c935072a240c5bc83a111e548ce2ca854aa46307848b951ff8b1205a4a5a51f78b1252d28c2c59529e143061529440a16f06c4988509b89fe4b644a250838b7215ea7f2c5af23393f062c390b69f13198c30b86811f12499a5ffd4490bc92ff63458fc097f3188c3054bf784164de25fac1870f092f9e08f8d2497bb02b48fb91e0839710ac2018483039643042704bcd830e420a594d0b521352ad66a482811cf128de1539185055d26b692a842b230d23a623e847908223f2222cc5bf099905d60ba8a3687c749bc1c3417580d605d41ca8bdc82eb05d45ff8f390fd23d7c22c8b29156a42345e681a520f205d45ff83e3135a01ac79c87f30f5647fa472c321219d11660ba8bff07c626b479c87e7022e53bc22c8bdd156a05d45ff8b791ec22f3222cc17517fe0f8c4d691051e7105d65ff83e3135a11645fb914b0fd23fac0ba907b156905d60ba8b2903ae2ad23b1c43125a111660ba8b2917fa11645fa8785156a05a43b1923117cd1d8e0ba8b2917fa11645fa8ab517fe1e140bf818502d2176c20688e911ca1d8c7f292748ec70f8c4d68bff11d2239427f850b28be2fe40f28762a4632ffc1f189ad0d72502c3b051dfa9ce452a0bacbff07c626b45fe8ab508b22fd447488e502ea05a40c2817f0f662fdc20685db23be1fa47f581e91fcb03042908fe528bd477e4048bfe8f6703248a58f5903d105d65fe806b0f6605d45e647b397fe0f8c4d68ab5034a11645fa81870f0a3d9486f8bf700d2477c288914b246648c20bacbff07c626b455a8bfd08b22fd43c28bf701de1444064914b1b82363c3f4851b0d621aac35981750f7e2fe46e28dc71b8652b4331860d0d021ecc204445987c626b45ff941d08b22f741ca806aa3ff0c848678be688b3116445e91ff16522ffc1f189ad0fe61d4c28994f500d20244042806b165206941f189ad11d22394a6e8f6d01ea2922a7ac1a50bd62f34a79c3a100d511665ff83e3135a1fac3dd87e30a26161c2ca80710c9a1164200905707461b245e694f1830e153a8ffc3e3156a07d411091fea9df42045f351ff8fce045ca7783e3135a16548ff81cca9df2ffc3f48feb26d153b60b48bd087c701ac1f18ab4946f28dca65c3ab00d53ff607b903887c70f8c5ff48e3a8722dda1f1c8e304362ca41ca8bdd07c60e845bc8bcc91c700fc594940110121fa47f585cd17ce40c40b483a9227e22f21f1cbe707c6238c5ee43e397ce0f8c08b87e710122ad2471cab50b9a238c1d488bc91c7238c5fe859529da4bdc3b08feb0436045c3f48b2911cf179c2aa900491c7239c47488e311ca3ce43f48feb29da165c5fa83d707422f3455a8ffd29962ca2a76c095277a05a48188ab4a3ff06a40d28bdd20022ca27dcd1ff0fb216947dc54eb841604525f5cfab17d53f8e0eb86b91fc607e2a74c5352375539e7ac907a9d0f16cc33d4e7ba9ce3a1c13f8e7aa9cf09e41458ea8a43302b47984f63812e41dc7b181c903464862721c0c91c85539634b867aa9c70254110546387ce518aa2ec48128b953860fb87e70aaa1792a6fcea71bf20c0c7614e27851a389a869c5db21a5485e28d91528fdb17ec32f474f8b1601b418f850b01f604dc3a787510f861fb490b48038bae200aa6ec3ef1651536ea1981149f9f01147e754d98c3e44da81bc3af069139be2ca90368fff38ec1658e40844f014c3188289044d1fee00980e882e71fec3ff81730e82) (ReplayFast.packedGroup 6 0x1b62e980c502ee07aa011c02310d20b0442e88090fce045c0eb859b033e01b444d88fc80db21a4160802303ae217440487e7022e225c3f48f5f1fd6173403681f5003e006408c885491370404850485583ae07d429883fd25a24f1442a80c30442071c85481ee8b3721a416080230b36217244bc1f5043e00fc061886326b2211242ec2c110ba07d4481893c90bb0b04011806d127a0e5442e8910910f067c2cd487f84823e023dcc3fb0d921b443678887230a226a011c89f00da0b040fa80110c021814298802307fa007c2fe85f5003221fc449839501861ee410f81a927861bcc1f592d116f21a9c1c381c704b60abc934487f80da0b040fa886907f60044011801f0032224c1ca80c30f72088410f84571a8a426c44b91cf10fd21765bc8fc111ea4fdc4ac485596f23f04478908d1271166e080944c80db0b0403688690b3600fc48b81f5124e087c44788090fce045c79d88f90a620ff4968859710a9166e0368917058221a441e89270a16166a42ac9190a0e173408083df25990b06160885510ea0eac49e485590aa2384160806d124d066637581990fad1da60b88e6a85832154036885d122e0b041d5885e858321540d2806d10ba245c30085f5058224642cb9311072a48e2160c06d10ba223c48b88b711ae180400f82c110121fa480387e70f8601b41ca88f91f821da4490821b0ffe22cc49448b790ba01b44348917111e20243f587bb0fd23d7c3f387c307f614c41fe839511f24b447e085971242246421589991236115c3b4c06d10d2007c00c883d022603ec3b4911c915352fc8ea488b91260e54445485d8e1e48c42e285890bce1f9c3e1885d03622dec89786f3116e03d434993110bba164c454485d90ba0e6c1d588fc916f0fec304801f00322dec7c28457022521761f681e1003e006442e88b710c52176470839510b923861f681e1003e006445bc1a528023fb2459c6cf0e2d22a64348945236a1394215894290ab008c0088019003e22a4434806d115a22dc42a88e1003e00649e283eb25ba2de47e081190b2e469445985071e52384c17d8eee91c318142fa8fc10db9215642a83ab116122a645483951161237e0eb81fa91831ffc72548b5812e3d9243fc8df1129215e2c38e750f86254a2cdc3df0b3520d60b491c48ed31a4ca5d40f98b9a075c28580f9215a4584a7045c78b9a41521c8c1690d92213a03dc507228101b603d806d0b8e215c45a839103b220242e687e91fd607b41ca816910fe1da44848d45106921fe1fd854f0d92436c48943918022008c00f80190f720e441c9885287233cf41c8887e9107174444148b58b8e428a441c5830e0e1b3c86b48578b2e164c67287698022008c00f80190ed2214c1c987b88ed320243f48feb072a217486889088b8f0fec4418935116a164c2e383ab10da20d48d483a910ad171e0088023003e006442992f90b8e1da4417815b114522d645a83ab10a522d640487e7022e0eac3799311216e06548028854910714c41fe81b890cf086c0d29076909f42248814847865a261241ac53107fa20243f48feb21a20e541968835037220e2196c809062b1fcc3d588e48373165c968407b80da21a403d8895128e076440487e7022e06e445983d9250d06e64a38809072a23fc37981b107de252403ec70707ae0c5203dc06d10d201f40dc832d0b0e4d3c28387e70f864b9c07a8e750d261fa47f581d920f60e543f587bb1ebe10ac423911d10720e849d883a9075623b448488c110ba086c03d4847908e17240ec84830a0e4912423c587269e141c3f483950fd61eec7af842b0022008c00f801911524ec41d588b51f822152229c21b227d0cb603e81b910d201b42e484830a0e0cb4479924510f90cb62c3934f0fce1f0c73a869325ce03d41d78601003e17f400c911d058624b20dcc86900fa01b422981b9108e50743f987ab00da239442341b990d201b403e84530a0e06e42e68587065a1fa47f5903102d21fcc3d587eb11ca213c86d8c6507561bec4c2939b106906e6434806d00fa114c283858708560044011801f0032044c41b90b301f60cb41ca887d0fce1ee43e181b92239114e283845312a218041d7801f05860fec29284570f8e05d2229c601075e007c16183fb0e0e172c92787e91fd6401c38c871b0cfa114c44b852508ae220c3e3c2b31d95114e1fd9193018233c43678395120225347e083ab10cd01f603683fb00fa253c229852512b6227c38381d908ae23843e3882710931e541eb93208f8f176438383fb07fe440c38d86cf0cfa3e644ac44578a4a03948f4445390d201b442480fb08a61e843e194bb0d2621241d78601003e17f400c82c302260c8498e88b7223a09cc6fa83051bdd114e472884880fb21a4036849b0a0201f4424852908ae114c22680fb07f6007c00c81131c1d114e434849b0a52140422b884907f6004400f801908a6027c08980fb1a61114e280842b0f6e16343e387bb08a6100c4ac8fc121451ede28084830856236222bc8490a02120c2c6842b1d46115c3db87c311b13a8e280842b1092120c24d8011003e227c07581d9019241ec3b087c323fa36d2467c1d920f501f675188cf0a0210ac03e895920a2428e1ca8910a0a324d47e0c53107fa1654968407d8c9a01f44ad4ea38a02120c2158ea3116e4eec3e58777020245ba751c89f1d46)) (q (ReplayFast.packedGroup 6 0x185c2978d1b1a2e33643318cdb23b6498c688843f0936107c2f88fd08f5b0ebc7bd474b800a33da232c2d3000a02a46818e63058a06ec67e942119a9001600281bb0152340c2b785710f5a1d2c1628465100d1d2e4b087ad117a093c3a5480785ae34623d6c2490e9714cc29786dd000a345c37d8d1c88cb189c66282570f5a191a205c3ab01a70e545164005818216bc66e85b708ca13544b081bb0a5e001415292a5058a34646708d1b1a22185466d802d094e20145dc8f8d0a72101c68e843f255218ec17c8cfe800b030466e846512c206ec00240758d66347a002cd191986338468d8d1105ae04a40138615094e336c40288071f1a1cfc3a5840b01a60364002817100e9337631080a91a0603042db85af0cde331416e86530d5e3e2c267869092c309fc4b08cfe99b7198c253868292c306ec4b08cdb051609d4a378cfd19ab0bfc66a4cdb92c20a2c14c8cf892c325847a18297198511962db852f0b5e44b43ac846509a5331611785330a6219bc313860a92c30a5c31d8961053233124b0c0a91a0600f42988535045e016401280b719b206ec31ac2ff1a35135e00582c2837702a4681867519ba08cc0dd82c505ae445c26b9229057e0ef40098d1919b233ec7cc44d78152340c66e81bb058a16ec2dc84d706ca0f3491444d78152340c0dd82c5222e336c1b78cff24520cbc26b41bb99ba02a46818675045e14cc29881bb0c82182c124824f0c564a5c82f9228837733740548d030cea08bc29985310376182c124824f0c42340445e41bb99fe3f8431a8cdd0152340c0dd91171e9d06ee68080a91a0608bc298853505ba090412682b5004a3d3c02a85670ae6073c06085b70a5e16bc68b8d19198606ec67781291d462584688814509a644b27f0c0a91fc2340a7a7c2f719b1336e17a82f719b5340613f82991a0133760548d03045e030466e837505d63d3c3208fed06d602a468183bd19fe0bd46864fed8152340c117837519ba03041758f4f0c823f8693b8cd91f330bdc67f4cdd8152340c33a822f06d60dd4914832f09ae3e6466e82d319ed3e66299853122cd02a675686ab01513376154827911791d36017802d19b902a66708ead059202a40168f991a2a34640968667094a034c3a686a70e72345c30686829f4f0dec8854f998d463ab27bfccff060a346a7a7c5330a62456a67dc67d0cd233ea7a1c29f25213cf6105821e99f714cc298822d0c8209bc305824906e2188c67d4ef58a6614bc7bf4ec185da33fa756c2f31a353aae0e18cee9d47129c6c64e898a4211f2741c6a70c764afa4f2c52f0a6a15cc2b389e499eb14bc2b7856708f611f425e912c8c9f14bc29a8cf484fb184c13e864e9cfb18d473e464f8c62193a73ec5330a62186c8aa4e7780a2048c03b4e7597fa0b9a735c533220136be2978535007636ba210c5b70a5e16bc29e842094d700e42988535015a29aa6d7c1c3031906ee67081bb1985368e2ed84d285a33b7c6d882d11d8536766ce82d305ae0b247414d9d9b3a368c1638dae9b3b0b2c16a8d9c9cc70b4c16b8cfa96270ea41ca8b129c9702b48744e3f8032007c0884e378b0241c2717d01b2101385e0eb92ee9c2715bc27785c286b7468c70e835b1c49383e64c8403195537fe8d98ca09beb005400d81109be700a411b8079a53601e21e1c6331f4d0f061e183c09bdf078483a455b8d9e4f422abc0f50aad13762ad84dc9b530fb4a1c4d8d8056511a222c5110889241601b89048ed315fc3b444ab8baa12aa5fbc0b717ed360e0fa821e9aab1c34a724d458c2a51aa4abc5c912ad34c609d937a8b0b16147f74c8d8926521a631c03d28612fce35d910097bf1734a2849c585c24ada24cc0bd0931256696a802292a74b5c011495186420c6c035494f8bb6398a4a6c58317bd25262f0938e895b17242564947830e4f0238ac1e50e2925160728fe0928702647a7493584e6018c7d5492d8bf209ca494c51128950c96192880a924f075c904491b83b6172c6464919834a490c84f49098072236a388c7112271241e01c80b1029203a2482c61917e6089220cc5db08310a4e1498f4305320a5c6aa429384fe0a1c1428d6484f30a4c13c827f050e3a22149c90505160a4c75549059cee0a6473e4901845e002c00f80b71ed5085689d821491ff185c93344ab8a0a12aa47ac54f0bb9085610a81df057523ce4798ec105fe37ca479c2f905ee385a470c2d711c20be417b8d8c91c336a417f8d8291af3ab477a83111bfd22de45b8e3705e638ba45bc2f905da38fa44bc43f087921a67198e4105f2397a42ecb6b0d9e2dba42acb5f0d9e2d6a426c5cd2599166e8308579208915f61ef8b42858317340ec83ab058227142be8b4307b21fbc40483f50fce1fa408b8feb109a45ba2bec3ab0582271452581d90b9a0f5c47283210f5221dc81a80c10192202c2be8c5f18b6416c63142c1949607642e68905120e0b045a188090fce1fa408b8feb200a45bc81881ef03360674053802d000e1d5c1d0817a858307642e681a504360f5c83b8c5b0b0e179c3f487f31fd61eac0f783f501820b022bec1a50b9a0b0486787a30f523fac81a90310bce17a492a81690afa142c62d81cf012e2712160c32106320c744e28bd9172e086c04a814f27ea041c1208a3683d7140c241933728e90316072868d0a4a115c35a925702a5) (q (ReplayFast.packedGroup 6 0x4c0a1d3c10b04e20e7482f851f045a47949828152871709c40858993073a434482f838b045a479415786a120b210e4139438b854e4794475839b10b509c61ce90d104e2235434f810b20b23efc35683a707162e0c1c98a1c8317062c01d804102a5235646a839c93271a7481048d582161a8c88e4271a1a20e7408586ad0d46416421c843704e22dec13783a7170e288c54d8bb313262e72138c271074e0e2c5c343a784f20a4c01e9366873b1fb486890f111aa0e74085905f0a3e054c85986a722a213e47a490590b6215a421c8437255247ec0c7835b1fa60e9c117930f22c90e9e74082e5117a0e9c51550b3808650fa1cec1472182368417588bd073a01aa46ad0f10fda4344085905f2166051c8f290c11b420bac46a8859073e01aa859d0b3045643d2859c10b0a3e054c878865920be43d415090b322b943d6085869f20b2447421c8a3691ab051c8f28da105d62352879c23104560d4a878c69f24953f4e55d8a3d183e309460e8fd31845435e286924ca1a3086c3f6c69f0fd9433682f91e502ad0e2e866839f0716287a866cb8f071a288a859c10b02a6038498791f1272542b694b8fbf20b11fb6085851f09f241642df94288be717cc3f650a38012004c078463180a618c48e150a19da20bfc6fb505f87fe417a84dc2c91d9942261fe83ff09ea008a7dbc3351f6d41d60589074a10f194c305505f87fa417c0114dad803a4ae2168c2d11b5a421c1648dc4a10f3b3c6d6c2d7059636b283ac03901e141c617b8ea4a0bf147c27b4191802a00240c84d9d82164d0a166cd9d05993cb615d913b1cff02ec1084d9fa2ba41547964bc78b9a2f1a166c2cd1b3e0b6473f4d9f9b3e0b3c6d55055803600340744bc7978e07ba01dc1c30076062a828c03d04a5413609781231b11406e2f7911a9fdf1bcc0d883871fdb530493782169fd3061c0e44fe18c864a427ccc10d1ea51b161e486c5079d09662f9825882670764099475b834e4e2239cc6830e721d6a7c6c4230a9d3d3e2cb90f49b471a3422b80e50a4a251417487590cf2368a751c5cd24124f74a5c81d51d453b163f587e30fd23d7c2c392ff089a1bfa332c7050cca1c6a751c0f522113a2e09b83f501ea0f547b64e73839e07240d282209b731fa48a542cd9b3a3a2c76282cd1b71398e15f9165057a07942e14715a91e1c541f083e716911c567f48b3c8b470af438a82be8abf1b9c2af85a284c317641304def87da37ba728c365268938fe30a8031080d389605b81129a3f347c093812f1a55347e69b81251ba5346e7238d3b0252365a67dccfb1aae288a67dcd571ce533e630982951e65337619c86c69527176c5494c3f8bb643ca5b9c6db207d25860ec85d927d6440a478c3b11ca120c646d800923c1209634680e509a51146132838682df5164878415b96e6258461f81d902b605bc22888250b2a2ee43f48cdc904b1c0441244518e1607642ec87010b6620944db8169106105be5b98961187e07642ec815b0e0211440b78831906207b2228c15b16e6258461f81d9147a413461188ef11e216f438085b3184a33747fb87e90fd61b247f58bb90f76438c2b4859302d230742a883ad08022e1c98b845104461bec72d44518b22409c6108507085649d4228416f82de2dd45324825a62a209486d8c24904b33e42c1882499f32dd465448318ed620c48434cdd987a309261fc96102b61c3c3808c1116ea31d260dc3fd0046254c71f937c96e72dcc0ad8aee96e725840ad870f15b246cc55d4a4381f62c1a4b0c96102b62bc24b0cb7312c2056c385870f0b6632b42e68c7703b2290c9c8880896e7306c4b0815b195a1c3c2e691bd1fd62dcc63b4c1b82b6299a521c9b7195605e437093151c49264e2e6922292c3056c613480b9c5e1ade2e6880a82b71c8c1d0815b158e30fc35b8b390e1e306c61f87010e3e0e544048993181d1ade3878c1b03b21c0440483952916303a298c3ab1485056e1d0815b0e1e1adc390870d0e4614c235bc3d707b630020adc5c102b606c41f782190e1e1c34a1d870d0e1e1c8429886b71d861cde1848ee08d6f0bbc17e8ed082b70e8466e815b12c21ea481a8c3d1589056e67c85d919ba0ddc1d0870119f63fac3cb900703a6056c38c8d1b036a40c48c9815d82ba00b439b86b69a37240c67ec3ab141133ee66e87a312c325841fa4cf98e1e0e8438587010b6633e266ec70f0742337267ccab9165a3064061918d1fee087c0b486cf136e305a66ec3df07ae2cb249ac643126914c62988ed68c7f18fc21e4cdb95c20f6454649b78b2a26da66ac1a90de60f541c14bf980be47d25dcc5d90e0216cc7f5900703da433438c49618e1a1c3c1f987210e4614c678282f305fe14c2496c30b077121be75383111dc11d36313862306b51d2e17f8e408c6b1e543d045319c0250ec763446585123b7211bc3d9147106ee009892c81531c1c0ec886f077101d610581450441001600281bb0152340c11785330a6215bc2b880750cde08dc23286351f8a191c5fc83748c6b14cc297933f06e5119668681bb05fa346a20fc5330a5e1b7211bc6ad00eb258400284650e9606ec06082eb046e346420f8635094a129c03a441f917a14bc30f86350936197420f4635a4c6198c68d42379a322584232800501820bac1a5874d0e9608dc3c18739037602a468186350696) (ReplayFast.packedGroup 6 0x1c1c901432d8772274419681a5071a0e74366873907de1bcc39988470f37254c53647398b9a24dc49c806b19560fbc5368985187a3d6462f46cd871a1b341ce83af13a20cb41b888468d9b0e741c689d107721a346558c3d0fd23fac8c980c1196d199e3948e5e87730e3416083b9072a07641608cab00d60f844dc84d7a8f21e6a1dcc38d05820e541c689d1058a0b040da81d90b9a32ac383838f1012436c3f387e90d9a1e547f5900721c607bc38d802d07c20ee41db86670e72519a1b8c68d034a149422b80e5043631e2196c39d071a274464a81a9065a0dc426b88e7164a20243f987ab2939239e1bb81b511cd2bfe2d985bd099d239e0ec85cd07b21fbc47388090fce1fa43ca900702ba52740ba44d783b21734655806b0e0e436c40486c90fd23fac8038c5f03de07b438d8985018205a433e88b506ea1d64678437183b217341b883d7166a2bfc3f7949c86e3308c8d98caa865b32541d78c9d06e2261419684d691cf1d847f581170fd2239a26bcc7f16b50dc63468377036a07640728cb706e232d45b6437183520dc460988b486e3115c292868d01ca1d6417383af0cf2134c2d984d706e202541538153055e49dca36942b03064a621b8c1d9101246341d487e702d22f043ca83710e0e4bca26bd35b09ae450a63cd077190a31e265bc377036a07646558cb58e0e20243f387e90f2a3fac80392f319aa057264ec6e1193a26141108e61262a30ec57f4c9d8d1a14940728a2b1b460ba404a842124ee054a64ac2c1072a2d6ca0d8caa990b05640aa925724ee1ad263fce2f101131e63ac82e698bf07649044c1787ca2b0e3f387e90f2a3fac803815c93a327441c68ac3075640343f381171b361fa48038feb0f2a1bcc0ec85cd16b606c41f78cab03de1c1c38d80c10cfa0e0c19483bb05664bcc0354ac386ee173453183d708de179c53bc7e70fd21e547f5900702ba29da4e8c38d05820e6c48fc39514c518d64dc86352939111e1f089d085830b04629438d871a111c48f8ae09243086c807491f89c62bb45bc83a11585138e576839515a5111e223838d09c60e72436c3ef0de63e8c0d282191eda16ec04881831fae4b42271cc7309c62d3c0d28921123e20243f487f31fd61eac3a98395188e0fbc536898507520e845d28c171fce0ccc4368c5f1d4629245f1806904820abc634c659262e4074a154c5f8a26142c63c905b190921b607a80fb10d929b610d8525213e022c071815889c731cc1ef81d70b9a20243f387e90752045c7f58a6d1749111e1c6844709c5316e1238b64985f1a148084b9781ce4cc25b2c091054d138e5b284e316f22bfc807821b130a4f0c9e2869f0d4e0c8437083a1186a142c77786fb1dd5138e5ad900f16f6086c07a898516f217342c485e70fce1f0c6558c2316ea169c9e186930d3e328c28584e296cb2d94617870f072a2d0c63481e1034a20a4a0083ed187a52fc4c292070fd203d47f583a9172e2f245ec80c7297207a4289816921be316a617cb650b9a314c5ad81e1034a1c3c414940107da261490388a9101203d43f48feb18162f240358951018e52940f4851302d2437c64a4c0b87322ec25e4c24126260aa40e1887e96cb4fd451f4b3587422f2257fc3a1166929a6042809128f528ce2d384e6888f0e341ce844714662de45344a6d8bda237c4c280f5012a075c81d918094d34f0c34f88090fce045c0eb889b074230d2519c1d70b9a24dc49c88090fce1fa43e18feb27861a4c5bc8c230dc232ac9e281ef0e222dd434f86a3018239942d38ca309a2137c2078c94888f28cc0eb81f5088e20241d480c30fce2e5c8c68221022e02540b4889b1fae476251fcc53071e308a519d06b18a528ae22b8787128913f627e802293ff031ca52486b9fd6401c0f7871b01824d1a210c521272d0e361c6841b93fe0eac576438d90d60e341d58c72871b21ac1c6839d145606c40f0900f16f60fa4111810b028a04f483c80230dc21c4438786f32786526c351901d19e2103c20d859909e610842bd4a31874a308a515c21f075623562c58b5b032e40e401f80f7130921b69f68c8490d70e341ce8a5711aa07848078223217628fc9e18b7b021629cc807813d01ea29dc436886b0b9a1a8c23786e10bce2dd438887e70b4e40743e1925f1d5e29a246aca63043e030c50a438d873a0e3446a839b0756314a512c0dd2179287625e82ea91ab27fc5258a6307b623541fa94790f51235618c831d064228cc5128985048225121c6c8d5071a0e94605438d871a0e4c6114993a3a61f9a46aca3f071e292a42dc0c703d10e7642d8b65073a327242dccb7196a327457f88090fd2401c7f587e70f2a216c63f839511aa23ae1eb815c91ab0eac64e485b90b629b464e839518be2de41d08c2e90b732741ca8c5f03c20e9485d8c2e8e9b1c1c7ab43a7812e3d3a1ceccb5196e30f43f490071fd61f9c3ca8aff075629b41ca8c5f03520f7c1d0815d185e41e463f415d83b2074c2ec910321c6464c858815c87174e945188f5484e34acc6d040b980c215bc2e18e130171062e28f810b20be43443f6839d04e2062c1c583a723ca1a8c085851f02a6417c8a884f923de124c070874d0d210e9e9c590f28717147c085905f073a09c41c5822b233647940a9438b84e20e74085905f071606c41d382a9054e1a848f290590aea)))) (q (q (ReplayFast.packedGroup 6 0x29641f781b107ae28ec1d490b1144d106e7d181b108360abc87e901694831e843d187951fd6401c475c3f711d528ee111939512d914c61bb8a410a6220243f490071fd61f9c3ca8a3b149f31944754a3b874228ea520c3a1148128264af8ce5141220243f490071fd61f9c3ca839512ca293c632815ca2cf28242c48819072a259a504c3d7072a29124afca0912be0fac642821f28e1257e504895f231a1c3c0f083ed240e421c6ab4a0992be4fc4504870f07d650ac35386f312a6087c0d88b7b02820f8c872c70f07d60784a4d86f321ca4586157833d048a39924afc22322c20d2c8b38dd712bd459e11191911caa459c72051a3937241842cd81af0d3e38928c8c3ed231b0e545055161844645828b3c3db12cd45869f88a09a01e0e845044965872a4d3211bc3f7046e51fc413495f92ca32144af515b892214f289cc89b020244e43b95155a32a0f3a48cc21b1231246e1ec891a864b144c19249af935e4f5a844d08923dd43d606e90f49f7f086c7df4fef87de3fba71fc13d11b50f4e38783d299f300a467c4909894e38fa311c13b1211107e311841e9ec70d949ab4bf782822fda6a2c02b1a8910662ca8418991b146c64646f98d361a5c34f80230c15164628086f882e70faca394033806605ca1fdc3fb1ec506662c88198924f176449351418186257a5f3d1912926048c5f34cfd874233f24dbc6bf136d259e19089668a630e8429851398f92352a595c39507422caa4c6c3df131926be1ca83a1135d446e0bf9324a2172dcc30551098a163b6a880c52121e2527a87ac5251f2d25562c38954a1e7046c26c80fb022a374a49cc699056e24e2276c4ed0af543c62488785081a14840bf945e9f1b0fb42ca8def294236a4944911722ca02dc15f800d02fe40bc2f8935f242e3e32868c42921a1352e2418d4aa1a31a4c2734519830e165428c50bd8b0e26d2647c52f01722dcc6474c698de606c41f7873318d1421e1f6870f03c2526c4a994a11bde0ad415b8335066e4794843486d9c823a9c186830f1bf23b840a0886ca10f526c1568659210d42c6120936d07060cc485890fd202e4792858c2af0d4e4c5c897486d8d4e0ab227ec3fd07fe13f236dc6f303520fbc399852f0b2a4b4496e8187039e1dd404d84f310d914665e28241012a146220ec6db083a4612099c5d9026541ee7dd81529fc726148ef832c904b14944124d4b8a02352a35cc6b91fd61fa49cf83df0aaa3f8a20cc185083140bea2a8f409fe73fac8038ff320f51ece8a587b323be429c3f481690b561004803902f0e31429e064914b23be1fa42d487bf1e69423e190907787ae28e2823c58b103140ee364904096ff3dbc5bf502181f6423a804c503201246da5dcc52f0b5212045dc85c2a03b4dc42859186882b10542a7501186421b323b6c5b503aa1db2411c40108a9062e411818aa013425c2f44fd382fe4c1a27bc4f70045104e209854e87231e141c885488b030cb465f41cb8b0214040e54835906a04c27dfc09520cd3d6698c818a91b3142c46c471d8e3a0db27abc597279538dea7193bc969b0adc1724b4b969638dc5a64f55812a4ef2435c585070d1fde0ec8797275221aa397c0c119e110be39787f7034210bc3ec4f4f896203ba7a4c10b25d13bbe0458095028e41cc15a94149d5f16141c2485b82d2216a38ed0a706d516162bd864328f906262e9871d03121612709c1791c2539fe1ed90289c8708b411582a69c5f100422b4e138dae0982536c1a90de64c0c1f78c790436085c7f6810b004629b26cdc69f1e912ab608b8aad28ba45ba3b8cfeb0f2e1dc266dc56b0af22f121eec1d706320f7266acc950049334e7968e3a996f17bc32c9328996b1c1c2234c9d9b6636ec1878da4992b060ca534c85836241e220dc7330706106c1574c7f9e820d1263cc6f307de4b3a60dcc1b2089311e6fc90471d8521be4378df898370fb42bc8b7687a70fb40f083d298271d7493b8e7e9783339c67582f719a52cd625884c10b8525560808955113529de1ff8c1a94eb40244da4a73845a08ac154445f88be2faa3bac1a50eea0e1a52bc3d7137d1dc680387708eeb1dd4897911d0b72190c7d4477587de0694320926f04de086403285bb25a10f761ee819f0ee9292e0bc91c6942b259c79d895e923f209c08b879527d2237a3b8c1d32902438a1c6c91f0ee22cd450a83df03ae087c53a803f071a261407b83210a22390a2bec3db0af9247e48f8771166a29d41c688090fce1f0c52b83951495295e5bd93c301ea1a4c34f91b714e5247e3b88b3514ae0f5c53a891f14ee202259ac3ab0ee128c634f88d58a3e042c8f6477194c61dc4654821f11a91dc6654838d0ee207845318a3121760e6c629477194c631cc0ec85cd195630f438387710fce1fa403587951fd6401c8c9871b018219f4979839b2266314a592c68d0d6929b610d92f70ad244fc04a81a9202e04240be909f267600941bd810700cd27460ec81ee93730fb445442c1988e0b046334939892619ea377c6ef070524a62cb80972601239e90582e49133069c0e84847a80e055a39cc00929611b36064892889c7401c7f594b288370cc48f240cd83b2033210ac2150ffd0ee61589346871b0e741c6832d11322bb4271841b0b120ee41f78b0b0f36261418ac31513690ee62c48aed16162a340ed83af19b6) (ReplayFast.packedGroup 6 0x1fa47f585cd00fa1dd48188169072a1c1480387e70f2a23ac4e484530b9d1dd6382877510f629b44d383a90b02267243dc3ef28e2086c1d089b08eeb1c1440487e91fd6173443d8775043623b489f810902d205f404a81a50436405c4a98e43004a516408381d52132053a476c39507522e323bac395137d1c1640487f30f56239419088ed0e0a0fbc7f38333034a1bcc1c38733023620243f490070b9a1dd4132858102ea23dc38085fd23062f8a47bd12f0d3e1aac8848be08b0309041f781a50de60e1c1328fa31fce0ccc39985808eeb0fbc37988090fd2401c7f585cd0eea16542cb83a917522e945cf9095230622cc82184010b561c0433e8ba103de44bc06086ab09a11c161ca8bcf072a0c8447688090fe61d4c3d587e9200e3fac2e68c4b07522e3412088f7058242543679183116610047f985ab0e0a31140f780c124c63a3ca0c901b265123de47b88f9034a16540c385eb192a437c03480851886144c74548ed90121fcc3d588e50642056c43d912f07421a7c3559109182921ee1ca83a118011bf603e88710df91cde35982ac8dfb034c03e87370dfa1c3c1f681e1240e1cd40f0870f07da526ca0083a9072a266c41c89a5262629a4a5046fd8e6e0694a0089b901ea0e541d48321202221ec0ba88bd17aa1bf436486cf17b2176c2a646fd90121fcc3a987e70f861fa47fb82610b4e05a486f8bd30a26497c37e8bd70ad2427243dc8090752078438783ed2936481ca0089b910521fa48038feb034a528415b8def10f62e6c4898c6126262f240e181c70bb6323a43dc87b0d921b3c1968595030e461482081cf06ea2e4c04d8f9a90f717347fb87170b561c140f792631d0a0d94771487984820aa239bd401137203d40f0870f07da526c4d781e1072a0c8440487e90fce1f0c1d08c0f2022301c39b93350dc23b8a39bc8ed0a5e165486984190bb630242e18bb921e252bc602425987520e845c140d380fa1cdc438825900fa29b41bb887907de3f9c199837f18f21bcc53681a501a609047d182650b0321ec353869f055e008c0488f6d24ee160243dcc7904ca0fbc3798fa304823f9c199833106fe29b489794c1223a16f4386943b0b02043443d8569038e13d4460c6b3055d21ee0d290b719a917f638685b31f8216540c3910a8b03008c8f08e7481a70fbc7f3833306620ca41bf8c790de629b40d280d30eea15a42ca859711821e8c7f585fd0d361be4937826f049e0864004801327060754060949503de126c2e985d90b0117f63d387510f463fac069912f223a16cc38085bd0e1a03d4a1d8fa900be17bc2fe890309fe1ac443d909d1f322f7c012824d05ce03044e8813513a521ee07a811323c221ec005842509a9240e07a84f50226478443d800b22b523061fa83a907ae2e9a43dc7a10f4e1e543a8887b03b20f5c1db487b93a6321c8458c8084b301f439b8871034a056c1f786f3225e1ccc34f802304b2086c48c93b31ccd09660ad912f0d461a7c34b869b06ee01f412c887997ca26ac0ba8a4111c909661f7902f00460694379873325be09641218fa3004a3db48f080b705d109660d286f307de31e41c1826f068e002412c487187d20784387949b1f0a0fa44908b7b27c21bcc9e180230d4e1a8c42c8c7921ca3e8c14f8e2523c20b9a42cd3c316f649bc63c473780fa216410d8737034a0e54624886d18d601f49e4913f179a05a48708c6690b31cdc1ca885890db0e849fd48599892271c4728a4118d51cde0f0807d034a0fb45bb83a1072a4f246068bdb12222434a5082410e6a1c3c90382b516ca489c7dd43dda0823e6a069c321063a268203ec0d307ba087c39b803f00fa281c1d48a0510121fcc3d58319072a4fbca4e8a0b07aa283467e832f278a2dc49b193e11286391c509850714211cde069821f07ba00fc50b40d381a60c641ee807d01a62164436887110f244ec2e6858910323904761813d05a21a8c39b487987de20243f48feb0b9a06c488e8219245207540f780c10d460b42438c07d10b20fa40d886f30e663e12436c87107de3e1452c831907ae3b5a42cc0d310b2339440487f30f560e54a4e8a4490b3034c67288090fe61eac1d483dd072a287c18c93ef07da0784387920710d9034e069837700fa28d440487e9200e3fac3f3879510b23e140ba8a4f145d034e03e80d287bb21e443d83dd10121fcc3d5807d118225a4a4e8962918320243f48feb0fce045c2e688c118be30ec50643dd90f2088c8a0887b10121fa47f587e7022e173443c83dd04462304191920903ae4f848798a12918301f4a648a0690f721e443a8a1690f30f74111807d201e21e42e688090fd23fac43d896912c653044e892290d4638f243dc223298208ec35581d51cb207bc0968e4090f3088c51a896d064639021eec87b07ba21ec40487e7022e0e5443c8a0a87bb01f451a8a4d07ba285a43dcce50b9a459c111807d1372166c88b839512ce28b435188c080fb21d403e487983ae07d42f68a1490eb07d4481485f8d56054a298c0e510f101f64af8a0906ee14c443a88090fce1fa43ca8feb200e01f450c8a4f141901f61f786f303621ccc40487f30f56217c03e887b11ca0ea44b790b1145101f603e880890bf0fbc37981b10e66217c51383a921622882513c22312d2530419086ab0d3e391c2858a5490eb1bcc4388875142e)) (q (ReplayFast.packedGroup 6 0x38dc842417b83520e1c9488fa90392054c1104177815602cc03e83a1114a0fac9e193c507524f843538b1116663f9c19e86f902ee05ec04a82af0c5a46a476c8edb1aba112c598417b844243cc4c5417786320c8458e898b048a3d1a055c00701561ae40b488090fce045c79d81d702ee02cc03e83a101860f7c44d822111be302404a80f50c6905de055800710121f9c08b8f3b04b103fe1109496815702cc59540a985421ad2003c32303e602cc03e800706ee06a45bc86f3260603fc05581d7290602a44ad8319063a05d45e1824126da025415382af0bd6099432493170cb2197465f8cb3195e174c35386ad28560dec0bb817b0d924a64891818302fa182c0128497057235520bdc53b263e2fa20bbc4010806115c65c40a980fa2de40d48177012a17ac1ef831903ae05ec38380a9123e0fda054c3190bb2075c2f18bfb04821dc43b781f911be226c2ac80f505e202a465d417b8bb2322c5f285830d9e090415786490cba31ec0bd853b17d21f342b18bec82f710042018457190105de2ec807d16f20f7c0eb831d174e05dc5df852b07ee209c08b8aad11362eea0bbcb79174e1bcc0d4852f0b2a061c9688eaf116a4ef42148329176e01a40e981330b1a1e6436486fb0f76208c8c240ab869602cc03e899516de2d442ec8319063a07641eb8b271632090404a82af0bd6192432e8b6b10ba220c5b083f721c204cc2ae86e9105e05ac0bb82290b5a1f4c4b0879101564f44a6240ff80fa06a45bc8377069602cc07f948307be05ec1d48bc3012a17ac65f85d300fa2f0c04a81d725de0fd407a81010f4632f47f581ed02d218d67eb869f20b105ee1ef81d700fa1764a11887725de0fd40cd819d01ea029c3d087a30f2a3fac7af900703da05a401688b50aaa248c4928c7b0e5a04043aa8c8702f6156c9f68c808aab0fdc0ae40ff81662dbc5a883d707ea0ddc5204007864607cc059807d000e1554a41940903ae0e5418c831d17b62e6412080950a320abc63385830d9e03fc7fc4555816601f44ca8b6f168a176418c831d0dd62c9c58c8241012a14641578b6b10ba19244a680ff82d23e02003c323069618d42f181d707be5094485890f18d6176470b942310ee0fd407e80ff0aaa15642b1819b0f421e8c3d28feb1ebe401c3f181ed0cca00b4003872d0eae1ebc0bd86cf230622cc37f853b0e0618349c389088c6b02cc31a45cf812e462a191c0b310da0c8ca4185cf016601f453b93e703ae178c2ec86db07be0e8460c83190e0e2f2c3fb876f03f2237c44d855901ea0bc461b80a9815212049c646dba7861a9c37981a907d61ccc1d08319063a2f2c5c4809522c23f9a2e7d3e706ee0f7c1d083f51c2e29040808c1927c230da0f9cc3b0b9e07cc0598b510c6a02cc1eb832100fa046c11090d516d6174c5b7885d147118d61ca8b44864702cc19145cf8166046c11080c306470e8459b41f38166046c110832106460e540f943238236088461d811b27861a7c08a8b6901f6374a0f9c0c3168904c66ae811d1bf1034e3469174816701f406981f30646086c09881a50c6a29b40d281310646086c31a88090fe61eac1d480b3072a52745c643238b9e04c440487f30f561fa41d482c506461c141f78fe718f20dfc1998319293a4fbc41e899d13aa099427189cf185e1b6c89d8ec310f60b4236dc6f307de3e8c1bf81a5223a3db436d89dc8e0b04c42e782c5034a056c1f7912f24521a7c3518e8105a245f441886fd83be0862191c8090fe61d4c3d587e9200e3fac2e681a51d460c8c9ee8c5f2412144428983d503aa16ac10c80f50dfa16542cb832d230631f22e7c13110121fcc3d587050b9e4fba382c8090fe61eac3f48feb075217340d280c71d46317c0f4851302d20e545c690df1885173e1ed8a56826320243f987ab026252a41ea93ee826304c40f088090fd23d7c16281a50b9e1cd443883ed0e1e26e4a4d80f50e0a0e5441c89c909c6270ca50911722ca02dc15f90450be217e42b585710aea3dcc64a85db004a261402a915918611c1640487f30ea61eac3f48feb034a3a8c19186fd0a16144c2b58597072a411434f8c588dfb031c41a81e88b9f0b142e7413190120ea41ca87e91fd621c44dc80f51336216c40487f30ea61eac3f48feb075206944cd80c71d460c8c098851300d23d945c841f381a601f40f981a52802086c31a80b304360b1495d8e408c6b0b1479687ff19a63974163ce41058a0b1c1648e2b22be36520f9c0d30dfa0b1438281f3018e076431a89e88e0b0b1438283ef06323b5c6d892b310f63b0a476c6fb1db921ee18383091bf23b8434f88308e0b0e5462481d918d618d61eb86348dfb0fb437e8c850e1e078490389b901a60c64162870510f6031c4768db31b4a327418091171b5523b631180ad22fa0a9a43dc395138d1dd66e3830f1b4d1c1664293c88dfb034c03e815b058a173c43683ef225e3f9c91486a305a2367c74040ef81de176c91045cf82b606940f083ed13720f3c6d48def22ca15ac2b8857525123d44817909d1f1a1772059d13f02fa3efc2b380950212069480b89531c860094a2c81070b6a17040a781570a4a4064059458197e20baa069c0d30dfa173c40487e91fd6173403e8775206205a41ca8705200e1f9c3ca83a911d60e8443d89bd02ea16044d1487b8436114c7f745cf9012) (q (ReplayFast.packedGroup 6 0xd64785844f1ad50c06180830286b311242258d6e86030d646f883011bed0d6618683071d490d361a68e91069e38721a6c34d06b23882181ce011d620c0c76348839f8e146ca2d42d99e263a5c16c8dc0859f3b2c1678e9690f709ec6ae4131826236c243bc1251bf121c60e381c10af521b6009800b014521767cd8c3f0eb120be42e8321063a25ca3fbc7f7105d217654d831f12f9216e2208af0857b0b1415e483d9c5a086241cc8391bee0bb46f8483985e241c23fbc12f02523702360c6c121051dae3b58d6d024e34ba06cc7f71ba9035601e92bc8007035400180d8906b0014667482f9a5204b46b6482d905a34a408f8d2e905b048c0948d86904f0a0c6a848239a3a344429c8ce08fef048c69c47d585320a5c6b747d3a1420bcc1788e0a8fa30b5478c47cd8f9a352414d8e988f9b0a3c1468d6e8f5f2ad414682771aa11e965fb8e5c8f3318bc3198eb68f23136434a47838c2e499447f477fa2763f4487481e11f691dc621f84228e0b1134382476b825e048c7024757829639723aac2db0e751cbe1058d3081a3009c053943d273a0342396c05f1c491c1601586111cee470493d47038f061e7c93d46e989422412203c031025a128c83680d881af00c406b84068db700c416b84a712123e3c06c46b98c4a44da332c27528dd18d6308927a8bdb00e404e45ad81f62baa2bec57d15b20f84565457d87ae0f6c564455d8cee50ea2aac55501ee04044ed4555932203ec5ac451981ee04044c144518cde19e407982c288831b3c57643b9807e2d7a0f8c5d318621f543e8876b105a07c42d5918287671b3c531437f98e61b3c63b43238ffe3972160c2d31c55096674d834d1df108d60b0921c8453307c2018c1c833b106488041898b2a06220cdc3011d8506264db903e82f703943bf41779ede45520b9c0c1077103fe367818881fb1bd422840b38ae615c447140ab83664cf203ec241055500b61228cb6800f0eac07e80ab00fa00b400388090fce045c0b983df11be03d40eb81f9032a1fcc3d593ef11363cec3f490071fd61e542e680b301fe05d4061855503de0884060809502a6147c83c8be081ff03f4055807d005a001c40487e7022e05cc1ef88df01ea075c0fc85630fd61f8c3f48feb0b12090407f809520be390c98982af0c921bfc36481770de64c5c891837e82ef4da494c40ff845205ca07ec02d000e20243f3811702e60f7c46f80f503ae07e43f987ab27de17b444d8f3b0fd23fac2e680b300fa03fc04a905f01fa2f5c0f7851f215103f603e8195015602542f58e430ac6158400388090fce045c0b98f3b0fd61eec3f187e91ebe16241209313146e32dc157800904ce192432e946d0dfe115c36480fd05821b3c62e899918c103f61208f9f066e2ff45a6860a805b05cc0bb800710121f9c08b83df11be03f40eb81f9033a066c3f987ab07523cec055834b0fd2401c7f587950b9a05ec4e89031219e23ac01682f111a2234c1d9417b846a01f4055800710120f7c1d487e7022e237c07a81d70bda226c3f48feb133a23145d188c3271a1a7c2df849502f64a5483942358156001c40483df0fce045c0eb8e6d03f105de003880902e60f7c1d487e7022e237c07a81d70bda226c79d899b172a42b4003880907521f9c08b81d711363cec5ca83df11be531c17f82f70d3e3aea0b9c17307ae001c40487f30f5605cc1ca87e91fd6401c3f387950aaa01f405582350b9a40c40b48f5f01662394a4e817703e64ed445d88b902ea265c5b18b6d0de6090404a9313055e4c5c12c86c922464a641bf4259a5fe255c200845716cd08d60038173072a20243f383af0fd2401c7f587950166523c2aa8b4682e705cc0598235115a22ac12c86f306460f54055807d1fce0ccc1bf844116420c64a388edd04421bec04a8ee31ec60aba220c241055e0254110844086ff4c5c32c86f90e550c8e03e81a90166001c40487f30f564fbc59080ab048201f43f48f5f0b9a2d4c814898f012a17ac1578b4f0cba1b3c84a8e2f169509660598173046a0e5459d4235815601f45bc823507aa02ac00388090fd2401c7af8feb0b9a02cc03e839507e6229c5a38259163e52cc59f832306fe15f48c188b3212a125e2d5867d08021cbc0f7437f8b2a061c2ed904119b62dcc36c86f909510c8e0598b1f015601f4110898d021243cc0638b411b26236c9f6425987aa0904a388cb7044214642be824b986645b211ac0ab00fa001c40487f30f561fa47af80b3072a2d1c9f79029163e03fc1208519196e45b46198b4282e702cc0b983a9162905de1d48b1a82e702ac03e8b7901662c4a055c07d016602ac11a800702e61ae40b481f3276a20243f48feb0b9a075c0f780c107421fac3dd8f5f0fce045c1ef889b03f2237c2b080f5290602540a991810a3e05da0b9c3a102e602ac1bb800710121fa48038feb0fce1e540598b2d11d62ce211ac17301560ddc00388090fd2401c7f587e70f2a08d41d083a9170a0f642aa93e2846b02cc1d083a9162105ee28f905902a608d47eb4177985230b44cc8c3482e702ac059807d02f60fac9e193c514ee3f9c1bf869b0d2e1a9c19e860b02ee02541578245049605cc39d911702a505de0bb82298166520a0bdc17703ae01f4055800710121fa47f585cd01660fac9e186f3278a1a6c35c81ef02d203040bd41f38b2a) (ReplayFast.packedGroup 6 0x1fa47af85db17020e32066c00700d6111c24b852f201a1fa47f587e70f2a0e0c06685db165a290411184e3140e286410a857f285a3e1c49144e38b561c1c548897a819b3fac0038969019a001c2718cb518dd2906003806b092e176c2928b2d14823e1c95987f509a52cb60038a558736315a520c00700d640343f48feb09ae1da61cd8c408707001c0358447146a0e0c1118a54870728d4003806b201a1fa47f583830ed203360668c768ed33fac003806b09c6135c637438392a628d41f786f30362001c03587690706290252ad4c10d460c8a51ad42d245244ba3b4c953000e01ac1f786f3036240343f48feb09ae28d41c1c73301fa0e0c3778fa3185e0cc451282d089af464c38380c1140e19f41684497a01a1fa47f5800714aa0dfc3b44447800e01ac2e68589088e07841f6870f29421f74059822314ce179c8b287e90b86138c52f85db092d111e003806b14a2299c5968a470e0e135c2234b2d800e299c003806b14a2076415987070b1217342f387e70f2a0eec194913292d3001c4b48c5696570fa459540b387da02ca066c0cd19412cae0f0911e8ddf0ccc3774b278be2093c590c68b25bd234e3f4900712c5200640088d2963f16242e690db14ea05cc58ec6c902d22c6e194836e82e707648c987070e3605cc1dd4b198aba0ba258ac60b16274124a1586750cd20b924cdc6c902d20dd23eec59b133652822ecc5d90fb9281e2e58a06937716544dd4b1199ca0d02441c1491105034608e80d095ab0ffc56a44f789ee47ca556d3f123b923e609f88f88e0b0a6c38249398c1a49ea389c7131271173e2cb85ce8d730fbc55640d5853e03522f6c13b0bd9141626486b8871714141c54b07810243f256ac41921e118c61448630956b17248044aad83623fb21e1c27b07852a462ec920894b7001c52d4a058b2e281252ac0cd14a924f634680e50a4a229244fc89f000e24f2547cc55000e2b52546c24d01c20b9a53bc50b19351bf689d86fd0575085616282148aff0b1453b41718afe05c2543c18703e52a0e5ae8007151d286e2da8a1a94ef3cb43ff417182e229d6a2189b49453162452c86c914520dfa2cfc5890e0e296463286c90b3d1d1e2bf874687a708c411783d3122929a6117917b1ed929662e58a7494af32241964769a01a1da43f48cab09c60cb252ac32d0b8f07642e34a53800e20ea03ec5930132250c32e847f00f9293e39486b4949b1bcc0d28597276a1d6c2c2826f0b7219048974a4587322ed2520c3ad176928ee1108a39818625c2275c26507de3f9c19986f3034a14bc2ca85fd25a22fac64a912f09e613ac8f94a35875a2e72517c39902d244fc5ce4a2d834a2f32514c1870b2a46148208401214e31ba424d28b0d691db62e081df0eda1d749aa459f959627046298445030e16548208c4e8b3b167c2ce8848944f0ee44f04a218a2614446484a1f95de030c5474a198b961ffc5034a17a0b631b2065cc3d0fd21efc2e5867f019614448a78a06942b138c6dc4873830e21ca24bc8090fd2401c7f585d9000e0e341d99183212a125c38b4a11941a001c10f89b1942226c2509c007141e28461cd8b3c941b07d4a5b4a0b8bb23bdc61e44158b261052504cc3d18ca305a503d3271879104e2c9841290e7176c43949d38202274a502c1a90306024c0e747dd8e0e07643ee49e996f631fa4ddc1c3137527560ed8ad893a710ac2c685e3033e1bac7dc910c93a32c1c0038ca6939f2d7c0038a90839732ac64c8ca7039632824e4d2cb10e1271e5ad80071519270e0038a8292f7272c003897a92e326440038970937f2d540038a86937b275c003897e935726ac4b549b7944a13423f8c1b50fe126c601f8a0e93570e944d949a7983e0e3c62749a583ae2d224d1cd07198204ac666499d930a1b544d9499ba22e4752055d32d015526669e18b7b0d26386a4cbc18721891f3e00387ce932b46b418c9022931f34dc722844d1c9126360ca85ea9317049c0968d2292df04ac6c2496d8fe233ea4b4c4e3189d259e1c68aec92c717448c147038c261c0c67c495f889e4a7467c465f887e197a4adc1970b1640e24a6ceff1e2a0c2476549138606244a492c2dd284123ae475850d0a06324a487c5050a22329244ec90f1139248e10685c2923f04eca2d434194a629920b1c1630681244e7888d6d089a3c22485c2ed05ea3b1a484c909120b2414485491185923702487c007127524360d5931889ef0ff41ff84f6921324246c3490b9bf2048476d49099b62049c6e04905825a047c702490399ee34141698cce91f30b840569128906b20d468248f79b1e36fc29c8dc88fef1fdc6ae8db102563b6a475cc970a02329243dc3af068d1ebe43d87af1d4d1f5609e87d48d771aec99548e385b64aca469d293252e1f4e3e98c468fab017c10593728f9b1f5476e829d1ab90a563e68e851aba0a5476e48778416507a3b5c76b10ee3572416c21f1cb91fee00487fa857f0b1415f4131905a04c2468ce09059637da462c1472371230e05882db22f901be0378d388dd33b6422586e890ef21dc76d40d981b2390245dc029253e23fa45cc0571eb520e641c94de9167051c72e40e9858a03a222cc5b508b121ee3d7887b1d0922b6953873c915716cc7d748a78b6644c2452c5b52289226e0d2821886b312d47e543059d6a3b2c1828f148607)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc0668595030e16242e6800710e6176c820854b0d921b6437c842f1012436c3f487eb18ae3fac3f186eb18be1bfc1cc806b0c922ed43468241143a1ad2217c00721b627820b9c5950a5e06943798fc118f213ac2c2406d819a001c3a38173090a0fe42178445195611142e685e70fd23fac62f81d9231217342f387e91fd6001c64c8c570dd601b2242c173000e1d1c06683af016606942e683f90bce1fa43f58feb0f76317c035842f088a32ac64c894110360cac5da442f800e0cb46328ca087f3001c4de898513b2410c4f0406d819205a4003806b0b9a179c3f587bb0fd21efc2ef852b00da100c4ab881b02d63cd425686c90d961b4c1fc8485090e1a049ba8805171e231c2174173800e1d1c06681d9075e173424d832d0bce1fa47f5857f18ca32644f08c570a26317c1cc806b176a1a34120817305d6030440e816910fe4ca22bfc5cd0bce1fac3dd87e91fd603341d780b3034a001c6328941193227842898c5f00d61f7c195c3ef0dde090407e8b27162908a69d693da83971d641da836c819b02cc43380b30b12086c0038229019a072c2bf822d045e24ac4978933269e1f9c3e18814839702cc10d8229019a072c2ca80070a4a15fc11888ef125624cc28383a311924bdc19588fa8aff02cc10d8229019a008c0e58371834a20aa114c0b3043628b40e5c0b310ce0dc4059821b0396069400385ab147e02cc10d80cd0b12173400385810b8e4d3c3f387e90afe1f0c3df8f5f012a423460e82290b21171e00389a68b570ebc00383ef29824c543708f0718263b8c1778ed286e302cc10d81cb075e0694003837100d63cb498a86e123c5072e19985890166069410d901703b2173400385d912a61fb40e58169030605f484f802507aa041c2d58a57065a328c65585e50e0e1f9ca3a89490f2a24b466b45ab800e43842d541cb8166086c3f685d90b8e1624003913f0d8a23ac90887e70f2a072c30346dd9816314a0e5c21b0fda254c0d29017000e01a40459073213e077488783d504220ca407a81d303951b1662783991759181e059821b03911766059821b075e0694003849b0a4a0dc4196806b1e5a254c3f685d902d2438464c8ca70a0e1f1a2ecc00700d602cc10d913f0392022c0d2821b202e41cc0ee82110276468491a82d08b8f29b405945ab99421d7c64c4581800e30841c78c508aff001c3f48f5f211a4ad226bc2312169127e47382ea832717340f681931fc5125e45b903c87630a6476d4333846217dc11586070dba0db20b9c5fb203648ea059c0b3155a05cc0b88223201e0e94003833314a105ce0598aad0166056c0038a3d201a1fa48038feb0fce1e540b889b3044617340d883ef225e403c10b92771822317c0358c27076205ca1f1c2b50d890e0e2978a9282e302cc55681710166056c0d883ef0de644bc349838303c22dec07a810b07c60e940038a6110122ad43f387e914be1f0c7af908d14c614bc2ed85c30902137c9028a5c870705c41d2800714a2001c0b88333a366299a0b8c0b3000e28f49d0817107da078400380b3147a40343f48f5f0fce1f0c0ad81b10de644bc5bd869301ea042c1f18c21156a307c6138b81184614bc2ed92050b86504460e417181662ab400380b302b644bc0b8818b8d3e30820b8c0b302b644bc34980071822076451e900d0fd23d7c7f587e70b9a309c5c08707184605c460f8503129105c6003857f00d628d426b40cd8a3e03342bb81ab0315033608590171eb102ce06694a10166088c8d140b3819a02cc3878c8503c20fb49038171210e1fc467d417182e2088c06681eba34652820b8c007019a078405983ed190a1c3c9038a47210e0e6451140cd800e03340b8876914a105c606681710166001c52a900d0fd2401c3f387950b1607642e687071ab629d488180c10e3605a4364867d25e60dba0b8c00714ce02cc61e87e70fd21e547f59007163d0336066900d0fd23d7c003817118ee2e041c68915122e401c05985cd03d6088c4e594c10d261a5c34f86a318e24b7c3a78241173907ae24b849f164e1b2436c86f9225e354c2c0417183b2033480687e70f861fa42c581b10166001c1f786f30e6605c41c181eb044653046098b2711e20ccc37c41eb92821bcc0d883ef0e662c9c2bf8ca1093e1b6437c912f223a1c0407a810b03d6329a24fc4970de606c41f78733164e127c2c0872122461be22c0d12f223a04f458c449f8afe125c37981b107de1ccc351911d0206041c09e8b7d093d15fe22b840d1b45127e34386a3225e44742d9943b1f660b8a24bc6f303620fbc39994c10d4615fa1c1cfeb0b8e0e320b8c3ef201a1fa48038feb0fce1e542c580b30b9a1c1c6ad817114ea440c060871b071a05a4364867d0706088c11d876d05d10e0e37983ef03b206c44a982eb05d24bcc126876d221e0e2410c805f14d103360038a6714a20e0c06694a3092d03360038a5114be202405987070b9a177c3f387e91fd6401c38d9193094e127c0668d0f0bb115fe1f781b1202e530484f875d1519125e0598007093615249248da3044625aca608513088f1aac72c43b38282088a1c1c0070766436a10acf9b0b01033633e80c10bbe129424f85d919da344c1118527274d02ce0038447019a321452a80cd03c21c3c05994a1000e45942e18c85088e40343f4806b042a0e6c4b44215a01a) (ReplayFast.packedGroup 6 0x2dc07a81a51bde1c3c5bc873503c201b400383d3004605ac40487e70f8605e40b98193036e06841b38e24836f14bc5d594af1a96120482786c4832702cc0669401137203d440487e70f861c3c1f6816b02e6142c2af87f30ea61fac3dd87e30b122de483e819303421b2499786fe834302cc01a80cd280201b400383d3137203d40d283ed02d605cc2858735294202dc0118def066e07840c38415082600949b786f102ee13aa0c9c007073231320b9c0b3034a00d4036800707a6033439a94011372528405b802302f205cc5d741798b2a17ac64a922682e7001c05980cd16f20e64628416b806a02cc0669401137203d40d2870f16f2078400381871382276c40487e70f8616444eb90df090d03360368007006a02cc1e981870b2a14bc0d28c770b12033461e87eb0fe61f8c3a9816b18e217640b98c410dd60e645ce85eb00d2021461c91f500d64dd436481b710f105ce2ca852f0ec605ca0b5c06d000e00d40598c770b9a033461e87e70f86061c2ca81a502d631041cc8b9d0bd6437c0348c6d1eee10042a585db0f6e31ba0b5c3d3030e12140b940cd922e0f4c0d289cb043620aa01ac0b3000e05e40f083ed280226e438780f5034200d498a86e1019a1a7c9f09045240e15c42ba909d0bba269c2e185110d9a13a49208f28819b05e405988090fce1f0c0038035262a0684a0089b901ea1c3c1f680cd065a308c651851109060e3c4cc8c52819b20243f987530fd61f8c3f48f5f0fce1f0c2c480b3000e204c84692ff019a05a461384010a16157c37f8649265e2e1c8e88193183900d60bc80b3280226e40d2870f00da001c1e981e10e6a2de401a869f208a15ac2ba909d0bba45cc9078c950dba05ac0bc80b3034a50044dc80f5034200d434f90450aea42742b5806d000e0f4c39a870f03c217748b9920f192a20243f587e30fd23d7c2c486e716f207c45da92c7175a425437f855b0802151c9ec41f190121fcc3a980070d8a032485f416b82f202cc0d294011372068401a869f208a15d484e856b00da001c1e987350e1e07842ee9173241e32545bc85110a2628841968ca101260dfa01ac17901665004a5089b90e5a2de40d080071c4a015401a832d18a6328c2bf839926262ec201ac179016650044dc94a11c4a0154114872d034203d401a931309d500d60bc80b3280226e402a804f0452069440487eb0fc61f9c3e187e90b1237bc1948b79034203d438783ed000e0cac2af83f9176a4b1c46588c7212a47dc1bf86ff006a10140b5864b03e10fe640487eb0f76001c05981a520fa0dfc1cc8c5686ff47dc0b48f6527b10cae6288399175d08a60bc80b316f20684a0080070a22142c114832d18a2329c84a91f7073210040b49403175d06860bc80b3280226e407a85df000e20fc4218985095a27842c488090a562de4367909523ee1f9c3f487eb1bde2704200803502d205ac3e187e306521bac1cc86ff133e1844a0189d707f2110c32587d7034207c44ed869f213a15d482241f1a4be169c244848b0a5905e603680b3000e31cc63b8179139630f452591f70fd21fac60881691fd61f8c3dd81f10bb20cac03584e314510cae1bf85c7122e24540d28c79065629342d545d98a22144c50b8c6e83e301b40038c7100da001c0bc89cb0a1631dc61e87eb0f7631cc8fb81691496304405980fb09d607c42e3cc4107322e741208b2722d9064ea5785a7032516ae6369057173907c648b8915034a31e41958a4d173a41f4636417980da001c63b8c730166086c3f68c710b5630440bc838f222231040f884ff0a06530411d80c118de1a8c45245ab8436219c5368c6d1882141c51791108b3f3e8c712436786ce1d6a2c8c52f24be352c240904f13b1033600380cc8b030e0c21c90c68aff2544810454987d20f2a275c5cd000e01ac4a889fe895b001c4c289b3133a3ffa0b7c1a5043605ba217c1a507d20cbc37791708327173446985e680e72fd403940ef8b9a1eca066cc211496329a036c1d90b9a001c066806d032603bc420880923be1fa44978feb17161e12077c4ad032601b406680b300e603bc0ec800723be37fc21740ef819a001c4f08007019a12b48d989b280e7165c29085db081a152456a84cf276e01cc07744ad832601b405981870f0a069486f81d909d612b48ef80070d8913ae0c9806d0166061c0d290df019a001c4cf84ad07322702256c19301660694036818721be14bc2cb90f90eb609bc63c4193895a01b406681d90166069400381931fc605a463290df148a315a256c0b300da03340ec819302d212165268c78885f001c6138391183d01b603680b309d61214217859510121fa47f581d90b9a001c0f68169095a46cc1c78c5689d701b40ec80b30b9a10bc2978595090a20243f48feb02b64b4489786ab09e624140f744ad83b2001c61391df21b640ec60f448580da033400389b323662782217c06d019a001c2178c2318ca309a217c8090fd23d7c0ec908d1fc501b606680b30b9a001c03682310456210449585870d6e1fa47af93230e3a061c49b406d83b2001c242842f00da477c650406d800e10bc2e680cd00da02cc0c388090fd23fac62f806b090a05cc2c4844521b6167c364839926ea2eb2217c485016601b40b980cd030e001c4de89c113b2278421789e70d9201ac9ba84878732267a242c0b300da)) (q (ReplayFast.packedGroup 6 0xb5476d423da53a08f20b7ce5d1c560b547204011802205ba2a3c0110a8d09a600882688b2300442c8437180220dc2202c0110809079600881e48b0300442c04841802251da41fc011241d05e60088178836f00440db483d802229a2055c011015520de00894bc9057004441e441b8022106a0bbc01102ed0676008819c903b00445bf481b802231a240ac0111ddd204e0088a24900b00447f847ff802230ba3f8c011160d1fb600889188fbf00445fe47d7802247920afc01102bd1f460088e2c8f8f004480147b980224ff23d9c01120b91ea6008894e8edb00448694769802239923b1c011262d1d7e008930e836700440d9475b8022494a3a7c0111f791d1e008909e8e6700447b5465b8022196a38ec01120e51b760088b7c8da7004483746cd80224122365c0111edd1b160088f6c8d6f00447b8460b8022182a012c01100491a0600885250bb614bc6be46099d321f4476e4607802226da302d2830d6917d62bb856d21dd16ae5ab800715110176008857300ba3ef47be802489fb15142ee4445888a23bc27e83a510c113f622288ef071e181c47d4445874216aa201c00711190e26379822d04620fbc0d8838887ff001c44443fd845e08ac9b591a100d50b961728e8100d506863d087a9022e40d453881fc80df16cc8eb4023802208bc8bd4019984a001c562401180221adc4a0401192a6008c00883ff0032100c44f858903420ff4003888f22561ee44078681044601ba1fec1a1113e16244a9840307fa24c44498445122d068644f89530046181430485f50df24f8427e80f50d96088436288b11126068447e46cb80464f8444f803511151b1600380c310f91ade00388a287fb008c1fe909c8d03218c0038852881711246bd4403906e001c422406f813e01bc44a42d185a20ba6174806a86a30d4473043f798e631b42018c6e858f1ffc72e82c71c7505d600383df14fd01ae3628ab302ea2aac03586b707ee29f41ca8a0d07422aa45bc8aa687ef1adc44094011f0a102a0bac06b0d9a01aca6589ef03521adc1d083a9154e22f404a85eb0d023ce43f4900707ee05d235bcab30d6e1b4c55482210d961a0479c87e9200e22040ba83f71f0a2aaa369c6b704422acc35b86cb0d023ce43f987ab12ea39fc03546b780d61adc34f80c314fa530436646b7955e25d455986b714fa444c1ef806a8d6f2acc55789750a1603ec35b888100d60e545548f8511ca2aaa0b7c21b02de083c84f46cb8d8a2acc365822302ea172c61e87e9200e1b4c0b986c9203e2cac5554173830e16548c2904106ea05cc96d8f9a8da71b1403586cd872a2aa2365c6c529e62a9a362c00700d51ade3d087a90f8640d4939468180d6001c558464b85963b3437d8ed288d71174235857a8173381c37d8e0c80c302e405a80610221181e37981a92605180664f8007160117960038afc8bb331d41f28b5c8b8f24ec01a88908b5723bc00388848b2308bc8ca457f9ec6153a2afc0b722ca3dd42e145478a5e176c071940c8a5b36847ed8e80832f0d940cb427184e23a02275ceff05f63812271c525164901f6120894500fa2fba256c535035a0cc4757448b8e1629e2244c0f701f62a2a243c981006a278a134c245048609a2221d20d1f7505ae300816a883b4f444cd875e882b2474819835a882702249a841e583ca10167b78fbd004a0f3419f817687f3021444c43e386ea05841b643dda78649bc5bd43d3891a4df21bfc5f1048a2c821b3c00b049a0384a2943458b7e16d426782e109990cae25d8a1c83cb079400d83e2803f007c009800b003606da114c345123905ce1ba817306dd07c60cb8374836f0f2c9a441a1833e51320cbc36307ba153a0c9c6d925e905ce1b194c282d717c42fc8b1281df162c0cb8ffc819b0b5c76d40b3a1061caa036cf4b125100d600380cd02d601b49f081a102d601b405980cd02b607849f080350706001c0b9859501dd05ce7a489b327c24f52036c16b019a173400381730326142c2f487e70f8606dc4cc806d0343315c1c78c2680db02cc01a85950b9a05cc0c9850b0bd21f9c3e1816b023626e407a81b700da001c1e980cd034201cc4cc80ef81de269a0dbc19302d600d4066815b03c214bc00385a70902120c2e185db183e2dd465041a19332497c60e838f1899064e0b58173023626e401a806d000e0f4c06680b30b2a14bc6108ca7071e03bc6288c9b27864b4403984f282e705ac06680b3006a16542978007280226e44f089b313b603d461e838f16ea1f9c4e085a70f864f0c86892d082d7033403680071822056c0b98c710d3e44bc0b54173819a01b40038c11122a02cc01a859502e6046c0c98c6d00e631bc0778c76832701b400380b3006a0334608817310121f9c3e1842b18ee01b40038c1116ea169c46c4173922e24544e5891907de05ae1c78c40819b02cc01a859500da001c0c383d3019a07841f6940113721c3c6f794a101ea0cdc05b816b0d3e0e0c82286f102e60684510819309d606dc0088959119a03ac35893d2836f1cd40f0920f083a05da0d0c51b191a203c4ac906f0b622dca0c9c0350166033440487f30ea605cc0f0870f02d60e0ca0089b901ea001c510831f026e1b340388c9082e700d406680b3280226e4a5080b7034a2de439a806d000e0f4c42289c102f2121a0b5c03501660334a0089b92942) (q (ReplayFast.packedGroup 6 0x1d640128171048210840a8821b031e443c11586f90d2e0cfca1d82d082e3040c083822b08ae012c01280ff0bb61d6407285c50b661e1c43382d10aa20394168846f08ae100433a912f1aae259c1098f5f0a760d040b8885a84271fa42f38bb307322a3a07fc0ff0426003419c84b3104a115c07285bd091e1e1c1688551a8760fb47db44b381fe084c00683390a4a08ac445825709a2188409e86b50e521d1a19cc62704ae1a32109c52501fe08ac083881302060094025803d08ae13443518a2f091e28f40ac820b116e1caa07fc103020e149411580ff042600940258606842708ac07f852506721ad4329862109660a940818107001a096c07285310416084a259c107020603fc1208247045600940ee85350abe0904168813d06450ce607f8103020e149411584b30aa209041248247118e009416886230ce2182c36986cd06721b0436346718ca64dfa2a8c69b01fe15442df81ab048a090c11585250206041c07287290427101447541ab820e1494115892909a2181c09e81ab0e52084a2a8c525104a24a426644b38206041c3398671146903fe259856b0d1a149407f919b11b600f451e815904160606351872a81ff1ab408181070456091c01286c1096603fc264813d235214f40c085510b3106060c085988a7b05f489f40ff8a4a03fc10d8cb081ff040c083822b048e00943468975096607742b386270a4a14f42c98099235205641568fb1041652843668265148a001c01a838d195a03fc532453d896608ac0818107048e009436081dd0d1a25d431385250a7a0a7c0ac820b0b321b74a50911911d229162be8a3f9dae36f41648ec691d3001c01a83408d830da47b1910e8a7b040c08380250ad615a4342853d0dba443c19c860b0d36191a29ec56b0ad2149429e85bd0d46191c66e87fe8967040c34286270216041c292822b0d8228d42db84b32352081c01e829f02821b4c31fc8370c7e21a2103c1070d5a08ac360810311d2042c2928a3f146a16dc25b8206947f08ac360810311d2042c29285af0996081e0ac8207147e190c1564a3f8ffe10f4376857a946b53a4517c22b004a204c51a48e98a4a46a432e894311d21314259856f23751b06313822b0d82250c21986cc8d83149451e85bd0d1a08ac51786a1119a194c6ce86c10fa203740818152945f149451e8fbf0b7a08ac51785770af21f4406e810302a63d746318a3f14831a8c3234a3f8d1a189c2e085bd0b661a1411587b3057928be34686270b7a08ac51786c10d463672517c525147a17042dc8643145e040c3918218947b16f42d98043146b012c2674a2f8b8216f42d9822b04b600941568a2f0eb214f46a38623042128be11586dd032e443a360c7ff087a1b02515c611089218bc8d74a298c2211343184a25a24e1a4250ec1552542054a340cffb25fd151e2ed92590a3e12348e6925b0d961a042a38c8294330fb40db46fd850a3a9a0d0c3df01ee068481442c5858a48b22afc2c50abd09c616286fc82e70b140b94269858a09c2035c26900d516462c8806a89c7138c035407d80fa01aa296c2c50a59285ea0b806a880b101403541e583ca01aa1bfc37f00d500b6016806a868b0d14035436786ce01aa503d1ab00d505ae0b5806a9083210403549ff972e01aa412c82500d5127e24f806a86570cac035401f803e01aa0dbc1b700d5085610a806a93df0b1459549e7964e01aa3eec2c50fb924f649e806a93c70b1484949db858a41d23fdc2c50ff5276616292a2936f0b14957477f858a1dfa4d3c2c51e9d267616291248e271c4c035417b82f601aa43cc87900d505de0bb806a8a6314c403540d381a601aa4cdd37500d52666843806a902b20540354975858a3e720dec2c5037925a6162905092b30b146d64953945601aa4a8c2c52145253e162917c92930b147314945858a3cb2311c2c50c4525066d1806a926f0b1482a45a3858a168a499c2c5256524c61628e3e90630b144184907858a241a062c0c500d51f7e3ef806a925f0b14829492d858a508222bc45700d524ae1628fce92530b148734923a18601aa48cc2c522b91d363a6806a922f0b146d44905858a50da47ec2c5285923de162916491e3251403548ef858a467a476c2c5233123ae9f9806a82a3054403548e7858a33a246dc2c526951fd616287f481db0b1407648d9a62601aa3afc75f00d5234e979806a919b0b1495248cb858a4ac2464c2c52451231e1629116917b0b146af48b7858a486a458c2c511b5228e162921e913f0b1489d4899858a46fa44ac2c51651224e1628f848ff30b143fc488f858a3f7239dc2c50e75222e1628f8a910b0b147c34881858a3dd2170c2e100d5090e121806a849b0934035425b858a096a16dc2db00d50b7e16f806a81cf039c03542dd85ba01aa15bc2b700d50ae615c806a81bf037c0354241848201aa12ac2c504a9095e162825684a70b1412942bb858a0aea343c68700d51a36346806a8d230b1434840f1858a03c2175c2eb00d50b9e173806a8d1f1a3c0354245848a01aa345c68b00d50946128806a849f093c03542e385c601aa06dc0db00d50386070806a856b0ad403540e581ca01aa43fc7291c0121f6a46802490e71bec78c486391da4ee2430c5690aee15d4757485381c61d1a422c9a1006a25ca29cd2e111ee0b5c7118f0d0a723c7a421cf131d2e) (ReplayFast.packedGroup 6 0x40485c944d183e15842728507183a30ac04b8c2308f227fe200909493e701ac4f88b2f141a24624f8c06b157600d461249d383664324012498d80d630940358c1112de2cbc0ed83e5157642bc40487e7022e3cdc613898b98ca2b0a4b7c06b04cd246603589b291f302c415f42378236533a0bac4830a060f7c080855103fa432c2b0940e80d7001c0358175290629fa0bac00700d629fc0ba8abd11f208dc56080190a0e255492685a921b21f9a11bc00700d60e5455b93e1158e08dc10948f9800e05d455e806b14fe056c07a810115824e3434f93ed20b22b142408abf0aea0e542e490d70e562adc56387e707d64bb41094175800e01ac53f817501ea04046cd8ac082eb001c0358a7f11f227c400c8395156e165c04b8175158e30f43f383a9022e2a548b781fb23523d544a1865d157207547ec82af08660fac38889290c5a05da47cc00700d629fc0da8a0c8f9f10a427d406b8f9e0fbc00388f91582056c89786ab0d2e1a9c3518ac7158a24644bb896f06320c7454a806b04261c1c1eb8ff70df71bec780406b836241845bd8def003e04f403582ea92df001c1f788f91582056c89786ab158a24644bb8ed71db60f5c2818ab9157e224c3cd49198a160c8476d48f982b61a7c89747f1811a1fc43a343b396f60ecc8074773845a1dca20ac34b082923b628489d291d7511442948b7a47e0b92451c02b14510dc610d837091270e24449486d827a4862308c22d0c211c4e343871285cf010c47c42cd859a0b9a429d1a105c5135e26b84448d7f4c8c222423184621afc305477f816e1dfa40ac445102917f624585fc82ef0f2c0bb4603a77e44b48a482eb9b420baa2fbc5f70456180c3488e80906f324c0038af4904b340c68282cb1a311fbe07386c08fbb222c19c84d08f93019c01247a188ae1d64478479b804223c2162c787058a228c2684333866611123b9d4550c211c2667b8d1905aa341236ec0550045047e08f86dd1afe04b46e946dd824e51a2303cd1f1c8e376c0918d3a824323dc45e9432823b04746b68607024234b2363c0070e111b0612182ea887b001c679411d823a10f2339cd711aba0b546a442c19c820b046ca42779a6a34dc13b8d3282e3189c0b84671816e23b444f463f806a2a6a308c0ad00be00921e8c74f07a1181e303904d1ad9181e826898a8ba30fb43ee43b78e1e27dc1db912f14dd0ede50083b713e632141d089f0876f1a6c34983b7020e03d43878851071e52846f789f1118e0cdc19a8ab514321f7c4ff89fa876f2dec4f9839513ed08de1d58007046e21d44f5423787420ea438380070c0e030c0ed83d9044208dc54a8aa30b1226d47fb87e70d921b3c3ca8aa1076e061c58d423787b2076c1ca83a10e0e025411b9381003108de3838007046e2a3c2c489b51fee1f9c367811715a62634802423787b2076c38381a90bd618442e886cf046d18461ec81db0e0e001c9c08b088c0f0e541d083a90e0e001c53d8a7f15022a0c7fb86cf150e271a2e2c3a1071e167662a8035159516664ef803512f9154e46381548aa3045c3f387730f924d3c2a9911489971b4c9f241638362058a051c43f014512de0e1822289671b34395446f8892184420341258d4644ba090c1270242349a08ec125023910f66c4812f12dd033e0678f3287c3001c1968ca8823f391c6cb811f1bb50f6e0ed83d9293a1e842ce87ee872f001c564434182fe009219fc527234d099e01a8aba83174f0c0b6818a84272ae40038c10823b41346c4811d1b69081e63a800715c506067818ec705963b5a07fc3db07c231d2062cdf91dae0c1c76140218456149401080ff0d1a24f4072820702a603140c082a510561ca427140c58042149407f80e502a605ec10d8207127a08ac062886d10560fb44a040c581fe039422b80210a4a054c0bd821b081a020c062928318f223a46ab8acb13ee0e5c54d41818a4a08ac009801b01ba43d430381530bb606020a8c52502aa03740a84207808600f40a941718c421ad20a8c90d219903fe01080ff01ba054460d82bb0fa5054607f81510a4a08ac01080e301ba1f4434b82bf29421ca4392879b10561b142da85bf099a222c0b88fa30afa21fc76382f11dad05c601a830104c62c420a8c0e301ba132c25b86a30456189c34286d306721f44010815102e21c8c0108525045628d400a808100ce44f4866417180421494115829f02ae08143918a350b86099c29987fe82a338d441540ff804214940a980ff02a205c4678888b030302643ac41718fea1a8c60d415191ee14bc2ed84d30d0a1fd4387894881ff14940108153007a0b4419c829f1071008607f85b300421a343428151041605c445b818082e3008407f81510282086c26285db2352166410341518206008407f84c509961a1431385db0216041c292822b02a232c48d48159007a0a7c0b841ab8c8e182a0b8c5af0da6166431f415181fe0084265868d0c4e14944ec8158804303fc2ed8525045605440d580211116134442988cb149d008607f85db02a2041c0d581710b6216bc08581030456092412387d1004a418429e889f05a2355431184c7004246a42cc883717d610f47f282ac835704f467882d111161d644638420831f001c01a8cac82e3054407f85b50a4a24a426889190c4206ac35a415181fe176c08181070456115c072804b0c5a)))) (q (q (ReplayFast.packedGroup 6 0x5ec29885db21ea49f24b4c845153e4074552495787ae081a49fc72d055522b609488ad0001191604a8968844f014c3228226921f27dc01a8a648d071a0c0ec89a48d0727545424341830a0d0230ac615094e1a0c7c8800291df0e849ea486d8086188412d411182223bea41ac6d30e5520961d083a513ed1b0607086c0904721545ab8b5516b6255c5ae4807a856481a3e4c2ff1c110b3605b80ad05991bf605d8f828dc7395c72f8d391cb639043828dd48db72ecc0038aa28d530f54a1587148ceb11346f94079805201e49334655845608bc172464f8af215ac4f1899d039d0dae4e0897d0b3226444c9836a8c7f25f44e589df017e16647ea89908c5718ac4e089cb13c21c1c4be81d913be16641108b7518ca3f8c86a89b28c57272c4f089df0b32506c4c8436b92fa20244ef434d869a0dac0c54573921e1802114ca4f0452062a20ac18b26be10522b3c56b0aea11dc876451986be1662287c5b11d0d133e1cc859c86db0db40c544cd87424c2a23dc221080f18fc5d943859442143a1afc35f0a264f3a0b1c21913d2058a1b4c0b101e10d5e37e8d5c868f22dc174c6750cd20b92158c8a1000e24fa06bc555000e146205fc96b000e2572044c0550049020e0428024808f27ec0038a5e800b0014025852f225a020c19c80050112020c445804705b6340c115862d1a0a3a0c7604089800a020c44580470a5e44b411585351082039467a8a6b00b2021c1118bc0808f0014041888b008d020e06b8005009614bc896822b0b6e14d42d780bf0562020c32e82ad08ce022426982e781620092158c0bf01ae0014297912d04560ac432e82ac856316dc29a85af08ce022442084d2817f035c002852f225a16dc2d78427142e00142b78571010602fc5208cc481af14bc002912d0ade159c150829f1d11011e2978046817f001444580830caa3312041c52f1a06209421384ce808f44b42db85af142d0016682800505320a5c13f8d1719fe18ec7a18cc2800b0d1c0418241000a0da4297862b087e13340028083008e001c1f98d1119de343430a80bf06ae333c06b86db080e029c08d8d1519b2146ca7540bf99de0b6c4368a571a05011e041804705d2340a023cd05068e00141b182b10ae215cc17383850106011c115856f0ace3464170864f08f611d405f8eab01a9193e73e8eac85cf020c3278d0305ce0b8468c464f81060ba616e8d1885cf08ac1a3800506d2020c12082e705620ba42b7856725561ac423a42e785ce296c6828d010a5e18ae9638d1c85cf0ac41748e7d1efd020e041800505ce28a41c6c62b199d0b9e2b88567000a0b9c2b7847508f6020c2678d03008e14d49b0829f004628ac315838d198918ae4038d0485cf001402386210cba095a041c005008e1334115856f0ace0b9c41293c70162020c09f81490f9211ec1aec2a111950b9e00284cd0ade159c173847b08ea36bc0a493c729ad0b9e002865d14510016682800505ce340c1ae822b14d6295a173c2e7068d0e363528646800b0d1c00282e7871a20d2002c3470c9e159c2b7847708f600141158ccf0c56209473e82e70fa518ae0028ccf0c5608ac17086a88c9f34141ae88230c9e020c0a58cee810708ac29a856f0ace11dc23a88cd0105193e115852f0ade159c4c2864f08ee3454535812719b1193e2978985071a0c6c6818347045615bc2b382e1049e0bc43548cd914d611ea1c6c4cd1a9d020e041875e86bb20d41a34357999e129c68843478a5e29743278357007a0d1c477825311b6026c1ae8539071a26321aeca6914c633241ae8cd0817f16ec2db85350106050c05f8024868f14cc29783470c561b8a1a3c64f06ae00f4297834726ce026c497882312cd24be1d0806a868f29743278357007a08ac297853505a224bc0438025056a0d1a497c56f0ace0d5c860847519de0534111435786ae159c2b7892f08f50d5e2b3856f08ee11ec35785670ade11ec735864f14ba14bc1688a6f068f347498a85350a660d1c1ab4a6f8a6618843288590925f19744974a6999c60d746904a6385ae337c1ae8d088d531aa432892be86af0d5c0354a5d808615bc2b38a5d08f61974a274a5d8ade159c8608475029213349e38d03045629ac6828a5785e2336252ac4cf1a0528ae6668ccb05ee331a267cccf059234121abcce11a3a0d5c68544cd8a4216dc2b785af0ace1334267847708ea2334170403180621ac435686a314aa24447668a2b1da1295601882c912223b845158edc949f0d6c1f18161123a062a515c4a31455244676589111db526065268af30a262602526c5110a1a25fa522c5d70baa2c3251ec44f0c610dce1b9835303151bd637a94050c8d28d660d892d29410dd60c3923286b70dd41ad818a80c3176c9c2806120c923f639584a911f901862c080608df71bec7834a2f9e7e24043e84905920a170a3e4c5730ade14d43e4429d9e320a746b84a298c4e011c12b4a1991ee0f0407949f38cde5342079c8f711fa03cc15d498d80d62aea4b7c11b01d1066e0cd8ed69233130ca6742678d5e0baa0c5c06b184a01ac4b78c030316099c597418b80d624643798c270b9630f43f3811721023044387818a92df01ac2c4891912de2cbc80081170fce26d4613491980d627c45978abb131a246461289f310121f9c08b87c321ba300c9f093c318421a4c35586a7184e) (ReplayFast.packedGroup 6 0x12c78f8e51286902a61fd8ede806f000c08d82751dbe02a474d82eb01c63c6432c865d0d6644dc7898f0d0c3200dc06e8d710896397409e8e0900a239dc11e873d0f62102429b834b25c645dc12c40dd81520372071c0a905d622cc32480e31c1202a417582e501623b7c0018d71044a257c39d85271e3a1c1478691370be20afa112c0e31c1201440548e9b1dbe09d408d88d71e2606fe17f86ab1e39038e054855f05d502a62118f19064e35c407181bf05a23b7c0018649055a02a470481530a4e3e6c42f82248153231c3fc889f01521ad4807851f24d90c9e07181bf05a23b7c14f82a51d720bdc70488c702861ad2071cedf01c635c414f8eb903970bdc70481411cb9038e120818b048a1b0476f82750006046c0e583270f1a1cfc19f80e28397090449741bf8396090449781be8397072c4598d708397072c2c58f0c8397128c21180031f36149c0e5458b88463c6476f858b027e382435582148b17108c25181cb9dbe1ad439d8ecf05e2072c70444a386323b7a211c6451dbd0fee35382f91e3906fe00181bf1a9e3b3c76f83fb05420bb475c43fb9dbe046c13a83270f1a1cfc0df82410316036c122804300063c641fd8d71067f0cfc21f844d08463c321fdc8c51cb906fe76f865504ea000c08d8e9b05ca0bac05881bf1e32184c1fd878b005235c404a87d702762314486882c87f706fc78c82e505d602c476f800313b603c40e58d71008a382439d82259e1a08563828f1c837f3b7c0e581bf1c11072e76f82750006046c0e583270f1a1df410a8e9b05d608949068f0d1ae233e478c865d29b108560e58edf023609d4193878d0e7e0fec0018d4f0482062c10a8141028a35c478986451e32113c19fc3a50001085676f811b04ea0c9c3c687fd0d82000c19f82151e1a128c35986ab02863c6478e8d71089a18d2251cdc51e26056425182a51922112478c43fb8abe0b420e5c00303960b4417280430379072e76f88c71e3a0b140e588c70ff2227c054900f105902a609e814501520baa0e5c8c71e3a02dc76f82f91d721fe444f805f1242046428f8e5d0d6a04f415082ea8007149400188f103963b7c172895f0d4e0fec2afc13d1cb90fee3e48f1c853b2ebc0038a9e8397000c17541bf8d4e0bfc78e40dd91660baa001c02101ba162c76f800310590376010849b02361d146b880dd11163c3467888cb105a3c640da829d1b1903763a28d710042126c08d82751dbe157c41681b5000603747868d8d01c7191478c40dd8a4a08ac07180dd06c6131c0e587590bd606fc4824363884219749758f9521be05f47e441bf8bd61c3c0df41cb845644fc7f483fb06c6072a2afc7450a4a34641688cf1114a217c8c0804b0d6a1084a3685db0abd1d160108745012a20b23a2c03d0a4a22cc3ee458b804208ac22b893d0482162c3a28f1924ae176c41690f50a9a3d8c0c393070e391d16010858b1dbe039416884570a4a192435a87451c120bdc9428eb88e8b015405b8119105a0e9c42e458b9dbe039429291810b161ad49378eb905ea1ca4781458b8d4e51bc2c5402b85020a6c75c946f1e31000e0da85251e26126c08d802b01ca254c6e28275012a35c43228f19089e000439e87410e8a1e3c0018007064d191635382a10b173c74162c2f91d7100ae0da85250936046c4948645058a3c346788d7104ea3634015425b875e23220f4c2fd1e0507560f481d50442533c3fd800726e64fb412d41e983aa08840f489d484b715546ea41e983aa0884a6981e9016e002c00386b104b6047c46d88e706d507a60ea822112ea27520eac1d5000e16640d283ed2942224c0638b77016e245c3fc88c70c9e1dd46de41d592ba031c00382230ba21c3c50588af1506283c4e7858b0b9a179c50a8cef1b2a1fa45ab8feb1ebe2a440f48b8103aa05a44b38b350eda1e141af8e589417001c4ae81d71472299c5058a64947325740038223147203bc6564a3983ae031c0038a911b2a1d847f594cf022e1fa48839359201a03d49f68ca492bb02fc0f582230ba225c400389df11a30dac4ad93e10aa907ae111897d03d628e23dac0070756257236bc6d71e2d0b1e54e80071755096e11082c083570a7c2b881aa84a723446fc402b90da24a4785919b1e32010c12982751dba0b1c7888a4104b604f40a38e07122635bc0158d450f6a39da520d19b10da3c6476e82cb11863b32163c86d23363c6476e82cb1d9a230c436814b1cb5096e021825b0be223e41634a2b834e22e40e74a2194420b92514c22102dd288617580b1133a0d6a50bd1690d510db648e836c93f7536c246811492bf1cec35a49058b2a479c3e3439d9952328c281839c91e706540e740cfa12e435a044c039015a0222017c02f019d238610f80210445235e014895e910b15ac8ab40ed897a01140764813803623dc079888103c6170a0dfc1a7037e1afc0d188131a9e06a410d914d10df1c540c0485f918e217a205c40b1af23c8c2268f268817102c6bb844f1e49102e225840a8bef08bc2fb4335866a0092431c88512090af615e88e110dd0af647988d683770aec0dd82bc8c97218c9dc864b10e527a66e1909b1db9275672e8e4105ae36524e0c3631ae926ce55280351785269678f8e9f05aa3b8a2a9c5530d69264e1a0859507f125ae161875d236106ae2b78533035514c639292fc82f7)) (q (ReplayFast.packedGroup 6 0xc8423d8e3284b31a7c937891f23c23a9c73c8d51009e1aac45d823d825e3ad2118c2e5001a08f4118825904fb4a4ca0f83dd0aba44ba12ccebb1d4e0bf47588f931c6508f6175800d0bda03a400180eb0c2e08c411e8ee11aba0f0c1bb896c847b0be411e8f931cbd08f617a8f0484630bac17286550d3e0d1c08a91e107da00241118a2e81d73a1417c8e9d0e520bd474940298cb21d8c41a400d85d600341728029068e03ac06b411187da20aa075c6a701d5035e4dc82211c82375435580d71cb2049c4b8402985d60b94058800d005203ac0888c1b223a0b0c2fc9328842b3a1476e87031ab903ae48f893e80531acc17282eb01d219540588659001a044411386610bfe1d8c8978653005203ac24d822904ea000c1a5821503d23a72113c2c30da64112075cf3106b500a617580e90caa003407586530cba19643b182e50162044401482c30cc244bc13a80030d66089c1a582151e2a3a7428c800703d229349868af880530adc0148dee844f4d7c7d08def05850856001866305ca02c413a834b042a07a424d873917ba127c8dc827318b61dac3da836a842b3a1417f8de5123e1cb446c41e98c2e499411c40eb801a0bac074811105ca02c40754111822a08846ea874b1cbd03ae07582c32786306c6f7872d28aa21e492e40eb8bf219dc897932881071cd404140e985ca02c439d8933011228a2006c00d0d3e0bac32a82e501d203ac9f08111095215d437886ed26fa515c30588f700590446175800d01d20b94393869f0222230427d41118d3e02c407593e1183615a42bb856f087224d4110811081d71a7c33c88c109f103a617280b127da46e2006c69f05d602b4074865505ca00349f0871301d64de4822802d0da503ae9f0810f01d60aaa087c70f248e0fb4a0f40eb8e2602b434f86590da61acc822931b13f603aa006c2e505d602b434f8679001a34c472594db0d660aaa006c0e905ca50ec2ff85f90aba1a7c17580ad021e44bc1398231001a0114020803906920aac1b982270caa1a7c13a800309fe07a489082150aee04bc9ad935f02f21ed42cc42318caa20fc24f81dd07064d6c52742278d66089678a8eb505f23b6a10ac6e91d0907a66b98d5105f23572074c2eb01ba227c17240dd815a1a7c044931b01d1022682285d10c9e088a001c0031cb900ae34f81148007037476f802b0112000c0f483190b3107a618c899081bb000c06e402b83d200ac78e86a71dbe0a6478c41e9800608840f48089000608542438599108a001c4c382251302140c2cb809b2426260a112c02b1e3a1aac78942158006088a0f4c21503d20224001822304421664003822505323b7a112c0890006261c0da843f0936211404d8d711b1a0004786873d081a1dec4c28cf91e723a6c3f482411ebe25dc36a92fe842b00ac10a8f1c83d302240158f1d000607a410a864d137907a676f802b1e3a07a410ac6a71e3107a6044800303d23824110859904160fcc78141e981ea1954044802b1e3a000c4de82230442166442280070fde261c3558f13089e141c17b8d7113063ae425b808509ee0a7c7d3834c81bb07d4110408980563c74355808881ab010c07388c705c902260158f1d1dbe3c4c0968dc5024e38240978d711cba1cbc78186550112000c68c84b7126e088c110910f07e61a9c78c8299080e026c279835f10e21a6434e86c30c16091465b837d055102760038af880573b7c162809d1ae23b7c01581231c12397400180d503d100ae015800301523b7c06e8693042a089400189df13c21624439912b06d64f0c4e542159dbe037410a822585420b1210acedf07e63c0c72e809d00060ab43e480d58faa21dc16840a9933e001c4b9409d9dbe02741798ece813b02a404e8eb88153037401e8edf0006346414f805901aa4bec2cb82ff1c12008c0d18fe0813b3b7c17a83111e061e94704402b815209d404e8d7100563b7a04ec0dd013a1a4c00180ad04ea015401e80a1123e14548dc409d81ba000c13a803d013a015405085971a323b7c168802303463f8475c828307f63c6206ec0dd1dbd06fe47b915281c7011445840dd85d602a416282fd1e061f5472e40a99c120bfc76f4077887e0ed201bc8cb05b500a630e82308007000c0548029006e4a2c302400380063c3403b8d710d663c643558edf1e3a1c1470481451cb902a60018f0d00ee35c4014805f1c1202a43598f190d56085476f40a980ee00a402f8edf1e26382403280031ae200dc05486a71e3a416426d8297053902a66b88f0d1e26112c78c847905360b1a001c0dd005200dc00180e30c09000e03b80dd1dbe02a401480030236013c02f806500c638240df8d711e323b7c14d8f1303963a6c172895f11ad072e7cd912d110a3f0a071c75701510376014803725163b7c3538f1d0052017c3e440a980ee00a401b80dd01523c64a37815281bb000c2938f9b05d502a63248029006e02a4704926f0d6902a603b80f502a501de03b814d1cb901de03b802900b200dc42440778052016401b928280533ae40148d7103963b7a014c02905023b7a014c003005201dc21f80a91e1a3e6c06e8f19089e3c4c3ab82ea81bb000c7cd94d905d502a608d88a308963c643598f12805300a40138e9b1b8a353c76782ed1dbd01de0298037023601dc3a1879f01523c64451827d0c62089c7868e9b0c1e) (q (ReplayFast.packedGroup 6 0xbee143800707422a52143c2fb0db62a6c2038b17060e0a1c06883e5176a0c9e4c58808850f2a6c20386db10121f9c3e182fb14460c1c14381a90de62c5c9e18b790d262e1c7b08bb10a5e16542bd8bb50d3e10a45ba8baf274628ca186cb1d03a50c1e54d8407162e075c83486da85f7101c58b8a9b0db606d4506895b01ee267a17acedb1aba112c76c42f1889a370a177cd5d104e35ba176c039007a0baa0c7c18f15e10b3635182c7946a1fd2162d23b04510aee2b9851114ed0a7633c82d0851b2d140618c54850f2a5c0038b8e846b0bac11a82d082430b5c3598edd05d6149c7cd8ed902420a34003828715e50a3609082d70d663b7417585271f363b646488287889a35740a689d482430bac24d84a5024247e4066425d95d200d4300423582b223342a9416392ea0afc2ff91cb14420aec440818b05d61c2414385b504ba04f40b182351239058e4d2818b06a60ef491b8163262a0f7c8d2428791ee204c2e1921d078a0d4a12ec97502dd08f60d38faa8473255c2ec4231834605f40e74215840a419a0f4c22129a5066e10f94d28243129c16b8ed8819b0334789410f85ae000a066c0cd1b8103fe6e182d71db903ae64b803515cd03a600380351949037642984c305c903668e4822d0c221cca06bc3a9075a27da068cb9d000e2a62062c37b0699029e21d857b00c6191a044d3390c15013e0628027013e02dc00181151bea4de426c80891dc23a9c6ae8633009e2034398835725020c3c1bb8ed710220de476a4089804e027c05b9379011235cc17c8d508113009c04f808900020454053829701ae0be40688da681af371c068c12904710316013809f0112096489780a8817313340c540a994b6133c203409f84b2017ca0f912f021e09cc2fc943a8113009c05b8001013e0a940448115014e02a405c8241031623bc9e186b30cf250ca05cc6b3024102260138001013e0a9412c912f0112062c47788c301531acc3fb40a785b60374471408984b2009c32e8001054a02dc1208247113e022448b83ed1bde0784961856b0d663d8c0cb87f728da14e44c2409f84b2009c05b800104561ad4156803d015201549bc851b0a2e13a441f809f225e3e6c29a81dd0b86029c7b18161018a227c12080b8818b41142b588f481730d0ca1d40a79fa6177203cc57d000e00d407f859c804f1a7c03c86a7018a009c39680d6804f000434d869f00f209d435386ab0e5203143aa80d1121213ac01380a7117e21fa053c2f705f63ac2013c0010eaa029c01380d8814f361c17d8dbc804f000c000869b1e8609d416b84a50482062c013887f01720fcc4d78f631fce26aa013c0a705f635a4013844f074a22b2068c0031dba3b6c76b8db1094a03a46fc8909061a3a9c7a18d5d089e0344003819a81d3000c3068db11db61cb40548ea71aba1fdc0138a3c818b1ca434f800105a2010c07580c50ee603a2075c0eb0e5207a417882ef10fd07a66fb82fb1d8d03ae34f82d10d4e0004021877300f2035e05482ac80f31a7c03c80d724de02a407581e90536209a0f4c1e905021a9c75b41e98d4e35ba075cea71aba1a9c23240d780f21a7c34d80010d4e1aac39480eb1dba035c093c2871d4d035e34d869f01d63b5c6fc928300260c1c76180d70eb903ae06c829b050603ac18e8127033716642aa41279be23d0c69740eb85061dac0758f431be103ae09383b081b3381c17d8f0080f31a7c34d80010d561ca403c926f022a02a406c884b1a9a2114074890b047903a60cd8ea681b302a408a87f7108902a602a891f1c4a0b4203cc0a912121dac4258f431071000600080eb001a00040f4807901d237e4697828d046237c410a82390442036211cc99f000e20ba10acc1b223a2002074c00d000207a4001807905d603a410a8d731dc20144146812311760eac4cf42158006003400081e900f2185c17580e90cc608e435a829504ba499c3c1877909361f8417f82151dba10fc31787910a5108e603c86b30ed608e412ec2ff1ab908e6331805105223e243c188bb133e26842ea82ff0626411a03cc0791d0907a611c8001001a07a414e8df104ba3a9a14ed28f1fbe09f69e188b684bb0bfc17d8ebb1e0a4a3c7ef83eb116d08e600081e904620c4417b8ee08463382c17c8df883d30004075c69f01ae0d1a03ccde505fe3a72000c001001a01e434f926f05d6247c3d740798002003417582e5059a0a743d7946f0529014e2de912e809f198c13e400181ea003400182eb01d208c40da800104ba014c349869f068e045448f91e107da03ac02786170db600d47a28969153e10ac03c405385d6014c08a93730872427439c405380020034029859b0db611ec4d988450b9616241908819061e3b82029c2e504b244bc001800d05d603a400082cd01d60b0c33080530d6a4c2420a8c8d03d1014e16682e50586198412c912f0006003417580e900020a740758231036a014c20a81e9869607a424d8bdc80a719842f882eb000613646468517261244dc20a834b04721de43f0805304fb18cc34a40539ae63c6c78780530ce90966387855c800308c40da82cd05d603a4172800d0006096414e827d00010a7632a8883123e4de47e386b5191a195c113400184b23aec3318e791d4e354447f87830ef21e043f08741053a22ec4d08001009e14340898eb509b21acc3cc8694853b) (ReplayFast.packedGroup 6 0x13403940c783c20fa419783cc809f09e40684001809e000404fc3a901a1013e04e859d05be000604e80010b8a27c2008cd2b1bb211346ee400d8886281a000c0fd000200440638303013a013c1d783d5013e37e443f82c71baa1f4c17c800d037637c204fc20b0cce390439482f310d2027c71d40018022031c181809d009e0ebc07a810901ea1ca439187d302a200340dd87f503320002006c241001a1ab41578879265207c40e3841f0c850546a4c89450b6a16ec12084510019042611182868023031c18180fd012a086c2298e43021214f480b8011219a053c0a886b3111e0c1e12082ae8607013c1d7809d229a03aa163c87f1c150a1e3338e4105fe3752124c6b112250666471889f0579031e06381a501fb027407540c7813a031c075c43d01d5031e02783af013a066453980c70492406c03589dd228601e49948f011dfa090422480fd0d623bfa124c04f013a0ebc0cc80790df507c615781c306b5031e035858d0b2a061c1b885eb192a021436280c70d9207c41b740c7875e09240c7859922562bbc4b080c1018e0a1a124c007072a2a3c8958ad68333066444e83330d7e00d40c3889111120e4c42841998d4e1ab40cc80010fe201e47dd8f051dae0bfc7004199848203f603c82710301027602783af03620fbc0cc80fd058e027207ecc790492013c1d780fd261218eca1388b681fb092406880fd1dba0a2c74c424981fa0e243798c790d720924134d3090be618ec310860a8493345c06881b10b0a1f340e38c62833303f4035804f07120fbc0d883af13e2056c89782fb024a1aac3538003068e3b7478880211f363c2c18184a10fe2097430091b30d8d03f6035804f07120fbc0d883af0c921934068809d02b644bc17d81250d561fc40cc8346813b0e240d883ef0dde03f43798fa322660cc404e830704d23d8c124864b0d9a0492134c38903620fbc37780fd0de63e8c8998331013a0c1c8d0826908361ffca67430784821f7c17242cf87de06c412082af058f1bbc40d4137875e0ea4068837f01fa1b32075c59d0736243a027c13701d6001c0278b0c826f03ac09b94a107da01ac003804f058e2624454941d0fe61eac73f8ad727c21cb463c42c781d604dc003804f2802273209bc0eb000e013c57240eb831e013e0758137009e0fb41e594a113720b1c57781d5056e0b3c2b585790ae21bcc3698bf9151e1c9416f8029048a0aa216fc39901a10b1e16382cf804e4112163c0070de620ea09bc04f01d604dc16381b1059d0b3612682ea858f04dc16393c3059d0b1e1f68b771e7e05040a2813d00d61a8c35382eb033300847cd8912826f500409b8b7b162104de1f683cb026e17442cd874701c21aac35182ed02b104de0839401121e52841f681e10e1e04f41d28c25190a3edc9038023075a2ecc4cc8247059a0baa075c207009f172c01a806b0332013c56c897b283a0b7c3f487f306420fbc17d90070ea603ac2d9870102b61c644b186c90a9a2b82027c19900d600d41f694a1137203d405b804f0b324d7409b8abb071e16741d186f327c2167c2034137806a1fcc3a987eb0fc6144c1f683cb03c21c3c2c38c851f6e2b2c90386eb07360e644878407034a05e4576885b0dfe3b143248137063621e2027c199009e009e3518026809f0fb438782fb009d06662e5803500d60b1ca00830724aa0edc3f383ab0f8610ac28385df06161a4c26f86e50b4203d40cc8b7b0b390c2e01a93c322f10c1e1f68a31006a2bac01a940107da28c41d589fc85b30cec3608107036d0b3ea00843c858f00d456c82c707de2b241ca8ad8858f001c163806b11aa2b7c283806b0b1a48043f48f5f0fce1f0c00382c7059e0c1c56e89410a4a00843fa893305b10c1e003888d0ab6352c57080f50fda44744b242cf885625342928add1a96418c189830b1d8d0b1e2e5806b0d261a7c56f8507085649543f387e90f86401c83184df15ba169c4a0852500421c6c46482ce809f0b7ca508c1b058e013a16fc007072a2b22163c22f058e19bc16f868b044e132c35880b7121225ea075d0250aae27d204ec83d001625aa035c0eb060e26fc0038afb013a16240358adb07ae40541d0839507560c840c58acd13f229b44bf4307860e07d4a4180ea860f03ac035800715b603ac04e800707b20c1c57d87db13f10c1e075809d000e2bec383839507420ea47fb8acd0316034436781a9012a17ac57b406b80d603aa143c241140d05b68bf908081d7027457380eb137e05b462690dd022e1f9c61e8c9882db027457380eb137e0ddc0b68c6d07ca3264143832682db027457380eb137e4f0c9f08c9902da1a4c41b8c3d141a04043f38b79289a1f0c60e856114662dd20b6c9d701d626fc573809d0b9a1c3c64c8c3d0fce045c86e8c4d27c21bcc0b68836850f03ac4df8ae7013a3f54636406b850e001c1d0839510ea01ac5bc8acc850f001c183800727c20a1c57d409d813a325a17dd12f024a009a143c007137e0a1c1d589f8850f001c1438af705f60c1e1ca8acc85f7165429781a50de62fac63c4287800e2be441b8537050e2b6ca0089bd23ee0e542858169159a10bc9e2898d0dc21b5a143c6cf000e436c57c40d1850e001c06883ab13d9034636d8287000e162455282fb060e2de4068912b0d921b3c5508595030e46141b7835b128e065a183ca5b050d))))) (q (q (q (ReplayFast.packedGroup 6 0x3443538e5f027600dc9468354827704ec71c8dd485373904068806905360a0472d8e330c761acc7d4815685b3069416c435784fe3ada1a1c36905c9049e14c8126867f113476c43378f5e0342198ce2b051e396a197ce591cae112472d432d9db63b742248ed884931ab412443139ae63c3c2268f1a8617149c03542d9921a21f215fcf9500d509a6218806a83d7008434640bf84d225c415f80bf05b2001c4c381eb12f60f643ed898885b30afc31f897d04d225c44ef82bf11a202fa15fc2bf06d6009c31542bf947609a62cc8007130e0004134897b057e26144c487b50b1244ac0d28599000e1b24a6a9185030e251c86f8a5a857f09a44bd8599000e261c632898884d31664003839512f2009e01393c283ef2d640038a8a80332a0c5068b79007e20541f5870f003e00641e593c30de64f8435581f702a61d7c7d18261874603420fbc1a90232017c1c341ef87d61c3c0d88b771bde224c16c885883b305cc577848327861a4c351807b03ae040401f8a0d16f2062c36892f11952000c297911b0b2a19fc40a92d10852139c3e287cb04c21ddc0b488f303ed05ce9e186930d4e4f142c4934f0a06215c55a87e700d603d43e18b7b164610a42e7821f21ee10b203dc07b27c22bc44e88cad031e17345af81d704d205ca03dc07b15e22744656818f0d3e147c5af81ef04f2126c035850d03b20afc0ad86a9109a3c5417f8eda857f2d7c1dc8d83057e16540c38f9b277a0d6c2a089ba857f360c2ca818706ea4ef42d8814127190766656806b0a1a126c70786031e1101ee0c78af118ee07645af82bf194232b42c485cd02be078c03d806a857f2d7c134caf10bae32b42c4826883df32842928cad13a231dc0af869f22a201ac4a0889f00420acc0e541e3a5b231da0b9c1f527c24f0c65089d10d2604040af80fd00d500c637984d903ae07d461e8a0d0fd23fac01883eb16f2062c7b08b75065a4244297859502d25212018cc3d0fd23fac2e681e300d6141c0b985251282008478481ef018250642688f110fea19340184173987a1fa48038feb0fce1e540da83770b9a162463781ef203e4d04632870723660c9c06086c90cfa0cb40c583d502e6234c7f341e382be165c04b8c6f03c60a968d9818a84f31a7c90b84310b6e06e45064269a69e1f9c3f482358f86140c08090b9222a1e7426e420d830e4ef20afc15f041a22445788c3d141a1fa40d480731ebe2bb46188169116908360af8a0d0b2e025c2c494ed2779082624d8a0d0b2e025c0f18445031601cc7b083e083c74ef40b4818723ee0f820afc8af150a2d7c61e87e91ebe078c50783a51702062c5ad815f072242ec5a441e396be2a14457849b00e621541f090db14962d245bc818a83973b24765844b0892356476688cd0d5a0b920d9c1b3000101f68d480990cba149c03e82ad055e078c010847f0412072a0f4c2b306323b0a0f1c899004246a20eec5930a5e149c442847908fa3f3481685770d9a1b143958103040613c437c80250a8233720d9c86701d5065e1d788b683031ad446382d082f30a8413441638fca0aac06841098cde0afc496800b00364222033c17f0bb60d044208f9680bb1cec172402180ba16ec2da80670042222c0bc82eb05ca12f405781090be21a5c35a9309081a4d6c0798163078a22520bcc0670042222c02e84c90d0a042442940678caa13241fe402180ba17042df85bb0b6a008434286970cf6019c07940bb834e05e2033c0210d0a1a5c210805d0b8216fc33d80bb0bfe17c42dd85b503c20f141e081e30ed21cac2bc806712521d640bc821f13aa230c50694711361019e1758a29008a1f5c212836d0dbe17ac10f816e804301742e085bb0b6a0084344862d12920b92010c05d0212008402284bd099202bc172892900ce1a9c37c87290302065c0d98337079106ce03c8278832f06cc377406780ba042401084c905ca24a405784bd008a1b4c2e086b508421cac15282a10ca61d6430586d90e9229e466e8197004a15a42b683bf00cd04262e085bb0b6a2522010c6d300ba1704168885309761ab4351804b0e560834156802103d2066c50e805f016a1d6c9358fd721390086010800103ba077c1078fc91f2a0422106c5bb046a0004106846a846b07a404a819a80bb0c2c197805d0c4a1a8c35683fd066208d4366870f0e460c4c51f833f053e1bd419d433f947e0ab4132833b80f21c52198c30b00ba0cc418991a0846b0c0c7d8405d86160cec181805d097212bc2e186ab05a21c8c38f88fc80bb0cec4948303009608ac197830b11560cfc010823505a2087c50e8095016e0d8c3ac85db0a9a061c2f588631ec64c1c02e433f86160cfc11089d4867f0cbc013842100010cee18582ea865f0c2c445832f09760baa197c88b06160cbc198c2eb12063ec2197c88b0616214c45583138e1e1fd2185c4c709920c2c18990f5065e222c1984333845a09ac0d98584865f132425e832f0c5a187c4af82e486632204172432f89920c2c25e832f0caa0cca189c313111618b4115830b06620cce32986cc86630c2c26484bd065f1c8435a431389920114296430b89920d6438483038a5e00143ac42f3812e01aa142c285052e3aa2163c913050f11e403542798d6a1ca443741f195be001c63841bb8de606c48754199813601aa0a8cd9b000103f628389ac80e7) (ReplayFast.packedGroup 6 0x420407b8c7712b62de45334137826a001c0c789cf03ae0f540fd80f700f602fa09ac13503ba2b5a09ac09115e204d44e7813727c22c344e8803f07be444c05f4137826a273c1248af080a7014c000413595e202441f794708123024457881e9139e00042cb8b0d043602fc0ee8ad700a6274428592710fce1fcc3e18753026e1a4c5218321149246dc272813500d22c0c21480c10a42268c9684137812207a44e78b0d043602fc0ee8ad715e20004158805313a2142c93887f30f560fbc0d493c3225e2b94a4e813680a71a7c029880e83d32bc412481f504422bc40ee8ad727860fac38783df0de60ac458693e10d461a6c4e881751606086476b83190d8e007c3f78fa3048a10120eec39515e10246048809d843e06cc11140918122087c11183b3000a2dec08589d101ea2c349e18693156a1e6c5814091843e06c41118ae514062bc4158809d07de02440ee813b073e26320eec27103d104ee1f781b113ce1bbc37c40918a4e0f5c1f7942b223a1c2c386825902b604f40a087b903d204ec171809109c60d9c0ee912c8493001c5728b0d049202fc1ca8a0d15ae093c4e883db0202001c57288a122de045c2a887e716063ce43468941033a2c2a127c007161a2b9413c824f00d603d48b7811707b61f9c4a090d71605093e34f938d092a124c16187d28493001c58683d922260eac4e88a0328161f9c1d4941d01a23d5c0354127824e0d5c76e421985d648dc07241cb9a86378472741bf8a2217245ff41bd8b2e01aa0c0c7a10a8e250209dc24f0d160b92092c3cb080903c6157829501a103b654080071679038e090800713d5035689781b2809f0aa402740b585d60b9406a8673016202d44f140d580d2001205ac14702dd02be17288f905d5024620582868107008457f407d8122020a02ecef3089a3ba2021cee5089a3baa019c56f0a66196c23e4005816a00cc021804509921414213852f0b26533c4ac895101e206f4057805d01aa211c2bb8311125615042a1800506b6466c5e2821f024a01f436240d5816a00cc02184c9299e14142138593128604ea02ec6b10065014665280071609010e0218033049201ac2938050808700cc02180518d5a0b1a021c033123202d2019c05100ba02d4019804306ba0ccc071806a80bb035402e80b5097a533a028c05d063602fa021c0b50066010c02e88c3116220e2019c05d017e0c6c17280b503021cec77080d500ba03b476c8e85016219cc3848003299e269c4ce84c10efe387c6fc8051037e0ccc3048295006624e20dfc6b301a906063d782a701a1038e05a80d500ba1484a6740d580ba02fc05a876b01c6533c45880d50a2a20c2071c0b500ba02fc3b580ad00d6038c4a7884281c7017407180bf016a1dac056812f129e19ca071c0bf0ed602d407182f48243243c50740ff80063b6c42182cb1a9e3b2a02ec05d004202d409d91a901fd01760c080b50242017435a865d0275017605a805d0242060405a8043037e44b444589290b2619744a186b50aee17ac2c989430aee22640de80f1043e02bc3948218837f0b1c8d488ca830314942938121816a03fc0228f9b068503fe03580b50276000c07f8525058e0bd435382d50242000c16a806b04aa112c78a884305420be475a40ff80d602d409d800301fe1acc35382f505aa0b2c0e58181037e09567878e9505420be475941bf816a112c6a7884283030b54090cd4905420a4409e8d3881ff02d4163813f02961aac37140b581fe02d40018331030206fc035825519e2048435982f11b7d09560df806b030202d40018331019a0bd422582d71b7d06fe05a82eb03020da4163862101fe0b440a981bf0cba095412b82d1113e4b144f780a8837f231c0df418181fe0a242938289016a0bac44580ff02a619740c04289816a0bac0108f9a816b0a2442980b506d64b241b5806b05120d8c4f4833305361134164436b816a0da629380fe86c71abc05a435f8ca201aa164cd290592356214dcdbf05923b2205ac6ad0512214c313829b058e44b47cd85930622222c494847d0aee17ac52a80ff02a62214815900b04ea05643488669052e02d410f8f3d100d02d605a820302310c462d9866b14490a6e01082c685130a2407f86b105350a2607f892d0d5e054a07fc0bf06c60b4407f80bf02621fdc28b872d051103fe1b482eb05a2000c05f835f02621fdc359828901fe1cb428d836a85130c44001835f0fee1acc14b828901fd0dae0358f9b066611340948dbe86d302fc1b1c6b10fed0d7e3fb83310d62000a19fc52100d50cce6ae833f1db90cc66ae82d71a510c466a88ea70252369a14dc153125a060214bc2ad01a10a466a88d73062234ba08fc155023e02fa0bcc2eb1ef6214a0a7c14f17ce02fa09dc13b027a051c068829106621f32002c2910276051c06887cd006e04f441c82910276051c06887cd21660dbc46580e5006e188414b8655029618ec0bc86a7066600142bc829b0acd0cce09d814701a21f3414882970d4e19540bc863b0c42165c366896d06f650aa002c8cb01b6010c0028332866300dc35387d285370014310912d1ef211a481f850f0da50a4609d80d1028e0a4214bc9c50d5a0a52148c2971aba0a447424297852e0a2c6a4413b81a2390409d89c50d5a0cc209dce4101a20a6c69c814902761ad472d8283250a38ca09dc29b1a72)) (q (ReplayFast.packedGroup 6 0x3e605f80010b2e19744679361040e26e471294a081d3007c0268a83036602fc07d818f0002165c0ce80070d26025c12e85d70192034c04d865d01f2233c10381e10e1e26e41f6920701d103e63b087670f861f041c540e9831e01345418693036602fc003819d012e0974064801f09b22f746d382f91b61034e02681e901a1025e00082df0136197400280d2809b007c2f0818f000e075c08080e9017e01340cf83e703fe1ddc04b86eb0732034404a80f900d610ac2c68565071e14ac0c58ca90bd6069c51b8005048103e606880950b2e19744a1847f052d025e443801e809b03a405f81d7003e063c00388fb151e173440487e70fd208d4627806d007e025c026800518a627fc22b40e9803e04040fa84d90236088408a80e9151e03e488982fd1ba503a600f818f000e0f9c80091130ede3d7c1cc88ed10060344035815f193d007e0c7801f00d603a47ab80d1032a07a61cc819d800e16740764195831e3d5c068880f092a16dc6cd80f5191a165c00381f5073223ec547944d032a43ac37687b9074e463a074c00700a203a4628906b03ed007e2c6843f0002063c003801f16ba2a3c02883e707324374068876f1fd61e5c7af838f031601b40ce8927000a075604a80be833b01b4120819d0e9a081a0cec0071276064c120806d005a092c654401f887e00040c780070bbe17342f3819d0fd623ec62880ed0d3e078c05f82210a2603dc405922b109a31040ca85590ac2158c1ea870f03aa12a400f80270ad626a432680d100fa07420f1c007007d06762e6843f0002063c2f387e70fe6045c3a990dd03ee0e64068838f031606740028069012a02fc2898c38833b01b400388af048200b40ee818713361b240c990db1691064e0c385950a5e00b4120869f0e261b4c0c98a2b0c1628dc21b809500fa06749b98f5283bb01b44e391ff22d90676120807d056a214a0c7c8e91422087405f8007142603dc0c78a4712b60a320c7ca11017e284c07b819f289a2c420c2c0bf273226e20afc49b0136165c0af83e10ba6160c0c2853f0a7605a42008f650bea39ca0c2c6cf00d9057e0038785030e4d4a013c18b03ea01b42e58c3d23660e3c3f48feb004e1a0c56c8c4103da384c0b48c7303e60982013c06d187a1fa43c9818b0da207d40c793c30d4e1a8c05786e1278a4f840368c3d0fd2401c36881f5004e1c5c78b818525e21a04250803f02be2ba20c2c06d15da0e74104803e815f4f0c34b83eb0de6056c297859522363f9c194819d02d206140ee80af036e08f445c816283bb08cc1b0419d8b2a14bc0d481f310d5063e0368c3d0fd2401c7f587e70f86062c368838f0b9607d45658e1303ae2dd46298bc703da1c5c2d38595018205a433e818f033a0774627419d888a06742ed806b242a504c62841dd8b1e19f4060818b00da2b2c7098c5303ae172c06484a5017e0bac35d803f046a4f342938c5104e61a7c112418f8cfa0304730854f2082088462784a505d647e478b411d823a054e0a980be825734dc68d812b1b25010e23c806b031e07740218d6283bb11242278d60831f11e40c7806a837336fc74a82d31db1017602e8d66830308040c0418f9dd635942258ee68303080c10286c4826f179464d413595d2144457741059b7e043c76c40ab9dba043c6e1403f80d601b485e87e7022e1f0c01f806d141a02ac2838104815706d457590dd18a204d40c58b79015504d657585871496328c5e883a30b2a05a47aa80d0820b04042158d4b09ca518c41984e122c61a4c0ca85a903f60f5417e830f020a310462784a90a4a15ac2b88dfb17f23aa2082c03127862b62055ca0903e100fe01f80ab0a3e01b403590bd0fce045c34f8135271a496c81380f5020a04f42ba88df07fa0f54254872b12d61b340b88852826b1a7c01f80ab0a3e01b403590bd0fce045c0fa85b10b6e16f42df8493026a03d409e88df07fa0f5435483cf0952168c37686f10da61f7c0b882ea826b12342de85b70d3e02ac036806b217a1f9c08b90dd0a3e41642b485770aea1cac1ea88df026a4f0c49a8c4f0a1a494477682f71d7d04d633c87d28157147c036806b217a1f9c08b869f007e28340558ae920862bb42978595026a16c409b8acb27c24b4433c84ef0fa504de506859503ea0e3c0cf83e7073226340fe80d106ea061c5b980f5226e287209ac69f271a409c07a857522c62b649e184a915960f54a3040ab91224fb40c08141000901b609a8007195a063c2e689cf03ae02ac03585870bce1f9c08b8f3718ae04dc09a8007031e273c0eb8cad0b9a02ac03585870bce1f9c08b8f3718ae01b40ad942b0d261a7c4e8810101f902ae05583d5026a001c0368c27031e273c0eb8cad10123d843f38cab022e3cdc0fc81fb18ae065408086f3267a2742055c135000e01b40ad8c27031e273c0eb8cad05620e944048f6114ce1f9c65581170f8614bc79b8c570de650ac0d481b90d264cf421489d1164601cc650406d826a001c0c789cf195a01b410f8a6712b603dc513406d826a001c10c8c570de607a40c789cf195a0ac45028b7918ee20243f3811703ba078c8b180bf13a203d4055806c843304d4003818f139e075c8348cac83d304d4003818f139e075c65685cd00d6161c2f387e7022e219409a8007195a173403585870bce1f9c08b818f139e01ec05f81dd800e) (q (ReplayFast.packedGroup 6 0x5420f1c8051e0e3b8c790872705f224d475e41dd812e05aa0ecc1d70185046e08d94cc8143046c05041138236044a0ebc11b0441056608d8222817f056405f415582aa02fa0abc157017d045608a80be821f043c05f408f811e02fa0e9c30b017d026604c80be83770bcc05f40e581ca02fa0dac525017d06ce28f80be827f04fc05f4145828a02fa0a5c14b017d04f609e80be8287050c05f414d829a02fa0a4c149017d023604680be8103020405f4107820e02fa085c10b017d040e08180be81b7036c05f40e181c202fa0a3c147017d01fe03f80be835b086c05f408b811602fa0a0c141017d06761178226832b0f5450b418f853e3f8207fc0ff0199042611781088223078408841858796132a0bdc9f305b905ce2e48a44814310fc050416d887e1092035c47d00d505ae23a806a82cf11dc035415f8a3601aa0aec46700d504ee206806a8267104403541158a4601aa087c51d00d5023e047806a81f3117403540f788b601aa077c65d00d5026604c806a81d3103c03540d58cae01aa069c47300d50326236806a817711c40354087810e01aa049c09300d502be2c9806a813710d40354097886601aa04ac4450c1501ee6278007159d01ce637800715b90186528800713e901361cb8c40807f270c5a4403398a2001c568402d87fe23ea015c4031229007e0d681668033001c015802d00662d2400c81f727c2007a019c06d000e00ac0168033165e46cc5ae4033805a00ac00c81f7003e4f840368007005a00ac5ae803301c640343f48feb0fce1e5410f801903ee2d2434190db21c61c1c364816906de1a7c1948e5f03a60c241dd4033805a001c00f8b7900562d245ae8033138e31940364033803e06a4036802d150e165429781b50056001c5ae83770de62de44358b4907aa0c9a015c02d003e001c0198073035200fc49d86f3009a16540158061179a061c54384ad039e1c740a0849527190186003803f184a00cc00f803f00da00b49f086d1040e08e4427834f026500ae003803f003e01cc026806d006606a4379933d0b2a14bc49d802d017e088403d80f702b63754015931b09da01841c28e58809b001c01f81d7195201341c08c24809b0134036807b817e00fc039801f16f2081c840876f0f2e3fac016823902da0c34871404d800e00fc6548095003e075c0268c25161e01ea026c033009a15bc2db9026809b00fc016800700e6007c5bc8239040e32a4019869f0a3e01ec367804d12c204cc07a80c1065213ec50e8860812b007c003803f0de601cc0d480330b1a160c035933d195100fe00f8073000e01b404a806b0b0e00fc5bc8097013605a453a91f718e5026e04b8073003e00fc5bc81a9012a01ac0368033005a001c0f180bf0442202c0e68c730ad2425484e83f6807f02540168007012e1b8498a803f1cc1025e04a806b0b0e2f440b4801f00e600b40039085007f00fc11040958066007c03981a90b2e1bcc87585b7101d01ce019801f000e283405f8073101203bc3f3811721024f845284073941a02fc07b802d0066007c0038a65074a441c612876f1fd61e5c1d680d100da4f844938207047209043a6403380660064028800714c2283407780be8067007c00c800700a201cc1f2803280e70064028800700da007c1bb90af14c20c9c019c02716f207c2000c1bb000100b601a801f0032014c0284019803202fc07d84d90136006400f802d02b60bea016c01f000e171c0368001006a06c400c8c85040e0bec2dc85c10476088c2cb90f9090a17f40b490e119510066003806d005a00cc5ae81010032081c11c804d8e0e007c1bb8a0d22c606d43b78feb0f2e401c4b1815c8033001c016803316ba040449d801f00da4f0c38786a3141a07640d48b79193e30949788ca90a5e01cc2ca911b0bb614c400c90ab117a094a019c01f0066081c9e186a303dd00ce003893b000201b40198ca927fe219c5324033803e0ebc1f7800103621bcc003852f10ce164c7e1890f21f200cc00282710566026494884631d9a3a94761828301a100ce00f83a50316279c09d86cd01a900c60b588b6805b007c03684d9000e00d4018858910121f9c3f48feb1ebe00cc10f81211702271c026868316921c1c8c993411c8233b433e810f226a05ec016404d80da00d400384d9006604841d2818b10121fa47af8b81138e122c45793c302e64f1485d87690d4600b420b84588067001c036803510121fa43c986f300662d249e18b790d461a9c0c58a4b0da202bc4e34033836a162401a837718ca29d419389c702d20f542978595290900c608081d7003e001c0368031289a202428185590fce1e7489a402d800e09742d5401f803e00cc01a804d031e025c06880c9012a001400388af033a0e3c0c58241005a41ec51b81dd01b602ea00fc033006a01340c7809701a2032404a8005000e22bc2e6819d003e13fc29385250bd216ac3f484830f7e0e3c0c58241055e248c51b882304ce02c405dc015017503260038033006a007c26c85550137088408a8dd4812f01340f440798fbe1ad2019c18f009a2a0c0d2800712760674000859700f2148404b8697071e062c069809b0cba00cc002841323ea236203cc0e9003e013454181b3017e03ec0ce84d9031e001c12e82bb0bae03248da87c50f963fac3df87530f124ebc20080f901a20c7c12f818500f1) (ReplayFast.packedGroup 6 0x41f4a0e83d300a102ee07b862d009607fc120830304560ce40be80bb02da06dc1188841004a1bf416840bb82fa090402583390c5a07fc04f830304560cfc05d86a7020e01ac1688577013603941ac81d10302075a05dc33f02fa0904025833901ee027c3168303045601cc1af81a7114a0b6c3e380bb1ef1069e1818359053a170a0bec04b0c5a07fc115827902fa05b4390807306be1b320bec1870392073c0d281d6822b3f4c012410785b649dc08e40f78482027c25c84c7098a176c07b82d10fee495c35a9277121103de316804b02da03440ff830303760b4408a811d24ee09c40d6807301ee4b441f8833b1d623b5c1408d68818f0b4405b811c815318b402581ff02fa02a204fc1070e6a09040258339013e02a406f82b505a102a6316804b03fe08ac01281a703a2024c5e6816c813f090404f870f03ae031c054427b834a078496181ce820f027c12080d1017b056401b409f848202f404f814101f5027e13d80e50482012c05e833905a20ad40da870f045602fc04f80251e7a3eda04fc27b017a041c04f427b8482039405e804b06720b4415b862d060608ac0ff873500461b4c5de40bd836a02f20dbc04b0c5a07fc0d38f4c817b0394120804b02aa054c19c88a511c20394387804b0c5a0c0c11581bb0e6a01fc0b681b7004a09ec2ed80bd078109ee1e893f9066909e607281b50099095e52d825684ef0fac0004275875e4d6c1614271a4de2494a3786b484cf062c1d081a9004e0882130cd070c7218dc329863b10e203441428d6284bf35a42268efc84bb000c6c38e03047f198c087401d803a044a00cc019047d024600c8090826b006409a402f803200ba12cc0191049095e00c876484ab00642d64253803211ba127c0190911092e00c8a1e8493006422042438032224211dc01915a508e600c8aea846b0064584423380322802114c0191595089e00c8aec844700644fb422180322a1210ec4990cda0b420ecc67903b1086e12282ea842717ec2f7844504261be435a42138bf617e432986a70b1e084c859827d0451084e10984d08433075c72c414f8a12053a109c78705d508260ac8e58840f43ec3d44205803220944c641ff837a16540b641f1847a1cda049c09303e107f62bb81c100d507e60cc830683e7038416641f1810e0092007c01d001e49e41fe4115837604520f7c1d7037507b631389d8822b04540fc414f8a260142094c3af140d034e01b80d302521acc14b412981a61ac4094412d89761dc2094c14f00be00dc068812d054234e406982d113aa02dc12282430226145c0af87710252263a097c6b105d504b617586b101a504a60948d9481a7396409680d3025e02fa0b5c56d0aee05aa0f5c099017d06a600c8aee811b1dc4070808c83070b94264885282570064574408d817e0264046877081f700dc06840bb8caa1b3499c86d280af4f0c0004037830600dc07d86a7092d00de0c180fb04ea015c05d803702561acc096cd251a6e02fc0968d3a8257015c13a80fb030602ec01b812b1c62364409486b3017d04ae140805704ea03ec0c180bb006e1acc069c12b017d02ee13b80bb04f60a0471440bb8306389c71840a3816249e202bc05703060d5202bc1830146015c673827f19d5028e13a80fb006e430401e862101a6197c2fc86b3023e015436e80b701461cd4161405784ea03ec01b803d2182188405d805702fa1b74359811e80af03ec13a80a300ae06a205dc0fb218209d401b803d0176047c36e817d01af006406b417d82fa068c0e641d9a4ee13d20d4d19d0cbd060e07d818303521acc0d041a98cca03ea0d0c60702ad05be356816e830709d494680fa82d31a2c0c240fb81f63902087c0190c2903ee14c8e5a813f03940da821f017d020e0e98a0702a501ce19f86b503d60a1a030c26902be412a026c8ab01061a3201fc269213900d60fa8269021e13d407a85bd0d5207f2015c6f313a5000600083ab03d9001e02c80a08003081c030801915b200ac00081d9007d0006015801915b201b400080071e721fac3dd87e30b960e540268035000a01cc0de85130d9e415c068805303e203ec07e8693225e0b3c0ad407380da0004003801915b20e54026803500da47fc9de400180322b641ca804d006a00ac297859504024b440ad8429034200fc000912f03e21a4c285937101f6461a01ac02b00d2027c039803515b205a4003852f0b2a000403681f1187a142c3f98753295505a679c87f30ea600ac039803515b201a40b481f10a1652aa0b4c07300a6027a039c069005600fc0b48073229614443f98753035105a601f802b03ae16240c1816901862f4456c4183813e1bcc01f802b03ae01a40c180071e721fcc3a98ff5037a144c0d4c01922d62b620c1c1a90a5e16540f985db083203e42a5409f813e013207cc8b90af6028407c410f84d2043c27d400795c2001c639409f872a07b2015c20903de001401583070032027c56c402b80322b6404f82090426060c0be801915b20e5402681ef000a00ac46c824104c607fc1024213803207bc56c8395009a08241008ae1000a081c9de81bd1e721fa47af83a901a209040788205083a0394039420d83a60a1a104c21300320e8456c420583de001450382eb0d5e054a100c595041907fe06d802483f3039405f41ef83d207b600c8ad883d3075404f410b8216)))) (q (q (ReplayFast.packedGroup 6 0x13493f824f0d1a1aac175803701a6374c6ef80d1053e374203ac517002e012403c804d067e1a3450d82eb05a2034c033803d293208440d7811a803b049c0684017809a075c0ac804900f2005c28b801d067e1a3435986ab14360b4460d889b032a19e439384d50b5e176c03a8871026101d60eb8c1b223a0b441fe8159034a15a449a807508c204c203ac06d02b2075c0d285f90bf6029c80d819d0016006c1a4807510f2062c36881e280eb0344050807105dd00762e087231135005e28b804d00ea012403c8017067e1a3435986ab114e0b44a15883501e60adc19d808e802f005c00e4049800a039401e822b009a0c6c03484ff0162075c0ac81a5009204bc060896f0c46004c36283d50a2e37e409c82550ea21e9c1fa412f8d620b42024c04d01ca23340eb8159034a04bc25f81ed0cde189c35281ab009104be02680e502b2241c28b806703ae06940e3838d031e1aac15e40f3809a145c033404991ee03cc50c83c703c219c402440e581ba241c09740b181621ac44ea40b1809a25bc05884c30645023e12f8f00809b06d407283fd009a025401084d10d121a1404786a31069023e07280950042134404783ed07de04ec3fa885303da0754075411d80aa050408191c90049023e04780e5012a00842689419023a00140f681d5043e066c4968154811f039404780958d1a025209dc153041602fa099c0a9043e07ac0684123856e0002047c0e50042134404786ad10a6083435187f5125a06ec60d821f02a9023e07280212832023c10680990fb903960728123028e0012091c12301ca04cc0ab88cd02dd04ce07286230009048e0728021000a051c09980d102460c5c0214133865e0262096c1bd0376059a04ac09509a1048e0a380fa823b48bc0dc84492479045615a8000811f023c0998286820f075c0d040f98da612ca07bc6250c3e1ad2051c59b000101e603c86b10145035e807800081930b941de88b6818f017c0b140af9bbe35040918e4c80f301140e9404987822dda022c0230656008c0248045025d012602480230ee218a41ad4049809201e40518049015e1bdc03c802305d6052405bc02301e102be011832a8147008c1958072812b008c17540798c4a04b2039c2eb05ca01140514067816e016e02a8112809701b40c586ab02b64f148978001043e46cc125402380b6062c01182588053075c0c085c28047016c03c8023095e12e425e84bb0c5a012c3c38303045606d419f82d102da1634036818b0da2056c2e186fd00521d3c1a0802500020624887870703ae29641254029810a034c0eb82030261008e03c805b00da062c316804b03fe1e1c181822b0046031c368807302da176c83f8067010a00a435a8725012a2ef411e80e527be072a014c05b0f0e01e4316804b00e605b411580c7004641fc03380850bb6084c0ff830307f21b34353809505b6039425a83591aaa075c10a8028812b025408e86ed177901ce02d878701de016c3c3819900f204ec0638213004618b402581ff060608ac035809b00e61b3437c90130e52270405793bd06b2079408382d0818f1a3403c402380f21a3402d862d1fb21b8435e86bb1ec6016c03c8213004618b402581ff0f0e0c0c0638bbd023a1dac07240c78456031c07280df1082081c88781d6818f08ac45280c70229008e03c805b0f0e012c181822b03aa008c43889c90b02075a04ac213012a134a057c8a502ca210204ac48f012901e602d818b074201e204fc1a503fa075c0e9407980b601b40c587870c5a012c3b8819903fe08ac0d491b3071e000411493bd1ed21c4403c80ef055901e613182650e9e164435b837b02ed008e02d862d00961e1c200806903aa06643b8806d004601e404f85cb1eee375c28b8238813f375c0d4407983aa066412585131cb1008e316804b00b61e1c0cc877102da02140ff822b034a0b640e6817f1082008c34682d080b7035c02d912d0c5a012c3b8824100f203241008256812f0e641144079848203ec03c80d700b644b4316804b0ee202bc120830303de0804135829301a101e602d912d01ae061c316804b0ee202bc12083030456069403c86d90a82027c0e681cf012606b4912926101f2077c07b86b51f4a1b4a03cc05b225a035c0d281870c5a012c3b880af012e01e406481ce812f035c0d2805b225a061c316804b0ee202bc0e6407980b644b4316804b0ee202bc06b81a5030e01e493081ce80f3035c0d6805b225a06940c3862d00961dc40578241060601e404b86c306dd025e025830301f2073a03cc22b034615ec04b86f900f1068e11586d30e4a1a1c35a417d87da00020aecdef000103de7b3863d0c15035e12080bb81ae0342054c21f006d016e02d88e1048203ea04fd37706ca443a02dc22b0176016c04380c903760574120809f05c22104316804b03fe0c0c0d180f90e4a1ad204fc0bb00b606ec0ae80f70c5a012c0ff8241060608ac19c84d3091e124404981a30da603e202dc0f70c5a012c0b6854d0d9209040c380bb00d2027c000830308020344036864d00b603940be81a70152124419c81b509a5069e326858d00d221c421484550f761fac61e83a9035105f62c686e7228e1bfc0d68817103e208408b87bd206a115461e856103524014541405b81a218b4025864d0b1a07fc18180a11172015402d86e70dfe207c41087bd206a) (q (ReplayFast.packedGroup 6 0x17639486c50265016e02d818b0092024202dc22b003209042fd80d11e86049a026c023029a074c0a581450d621aac189825d05fe0cca017c12902a5006600c814702820b443ef869b0fa500660da86f9000e01340a08147029a06d435a81e302f6002c052805b069600bc02e8613003236c417f8d8680bb3a1400382ff05f20bf46f58de71b02378c7e28253069a0db47b48de8805f06d41a5802f00ba0a64746405d851e184c00c8dba805f001c06880990ee23a74309802f1b9611246e6405b8696016c04c80d100ce0174779828b1d41019e6f6828b1bf9017617f8edc80b7001c3b8805b1dba0bfc78d405b9bda38446c5861900310136026806f000e019c02d81b503e61ad43b8814b028a0bac12080d1000e1ad403b805d1e563cbc6e7831d00e101de03b8ef11b6e08fc7734077800e0bfc18e8e111b163854038c4a70255019e03380d1048201bc35a814b05d501be3d691970d62054a033c64d00b7074c10686b50046465c041404d81e6068406d86ab02a501268d983a10351010e00382eb089204143168770807f10f41118021873608a2008c007122248bc0bd80cc800f0044010800701290046008804900421a3432a803f01be039c026804300b6053c394806f0332024c0688f4100cd01be0ac8733049e3752021c69f007d004601f869f0042010c011868d007e00440b181c70c820ba425a84c70092195400380df01ce01340a7872901d204940ca805f0162041a021c0490022001c0268043050e144c19081a8809300fc3948007009a0864104802101be039c34686550fa200fc34f87210092008406f8011009a066c05880a100b6044c16d80c6809300fc34b869f00421a340088007032e008c1a282c7123e226a01fc00700221ad434680218022001c010803f050e01240cc81bd010e03440ee826f024d0126024804d02b23902024c31b009900fe026831b000e0084008832c802f088c06180e28023013400880d1063e013400880d1075200fc1cc8229017a005c00386a72982447463c82611f5100fe0d4804d0a16144c01f82388023005c02680ef0022144c0a781a9072a014c5474011809a01240ac8017000e00440d48edb072a01bc972401181de163403680110c9201348d9924f03161fac3f987e30f761eac03888e500da092489540718b2a265a024c0ef0092005a037c3ef151d0126003804d1cb21a9c28994c10053294c0d44017800e005c0264011800e013400880178432075c01b80d101de144c12540118d4e004400390650aea04c2008c0b1000e004400b86bf09ae062403b86ad00dd005e01486a7002e0044003804d0d5a01240a7884280930124a0c88cb10da091c0d18931014500a6003809500520b6c0ce40298d4e005c346802905c901260108023030600a60918028802f1a9c00880b1000e17c4310861d0c36196430f836d00de001c02680c9100e053c73d80d08023004435380b10b66062407780d506be001c02487ff002e008426889b701690126058818901aa17fc014c6d30261004635380d506be004409781b9005a0e54121401181aa0d7c05881890021005e0db8088802302c409885710dda06aa003c04d0022034419f8071063e1acc003864d1ac9001e02680170092039c00880d1067e1acc0034011802e012426180df009a145c32a8011015e0214014818b00da07244c981910dc21b4408981ca805302140578011002e130c02486550a2e12c426080e701be01e402681d70fa2046c15782a713ca03740e2802908be2fcc737411b8092005c07384c30caa037c0268085015e004425884c100f227940eb87d101ba07140148e6f06821aec0f84029832200a206ec1cf0ad61aac0ad90a4810b02bc00b80490022130c32a84b10982039c06f804d010a009429a80dd0053056c01440dd815e005c02480df0986039c00884c100f219540428025031601b436880dd24661b8470c40dd9326058437083511ca502be1028011802e130c0248655067e145c07380df00f2013412080dd02361acc35580af004a044c0ac890d049e0042057c2ab02b2263c02f801105fe02ba08dc0170092013406e815901ce0cfc08d805900aa1aac77d40dd809209044608049002e037c07384c30caa090406e84c100f20dd403e8085004a09d41f14079809201e2000c27b000100c61d7803081070ebc04141d9875e07620c9c193000100d61d7803482d305a400041e3875e4d920bcc3af02f1078642c800080fb01f400041df875e0b12006c3af001907461d78c128223044400041cd875e1a0a0e3c3af068d06160c28000803f007c00041b98a9200020dbc591000104960928000836b0ebc4f341af875e0cea0d5c81d0001069e9f080008347306c00041a1875e49da0ced4a10001066e5bb8000832b1ecc000418fa78a00020c4d2c10001061e1d7867883030ebc3fa417f8e6a00020bbd079000105be3a7800082db42ec0004167905200020b2cb79000104ee5bd80008273224c0004131a08a0002097c6cb000103ce1d7875c81cb0ebc0f340d38e1e0002058c1e10001029e1d782c281430f3c000408f867a000203ac3af07e1019e9568036802f013419f8049002e1a3c10d80d100e2145c03a831f05a2019c6ae40758092005c34782eb0092005c12280d104a21884026833f0262001e0038126802f145c03a80170092) (ReplayFast.packedGroup 6 0x4c12580c30b5607a40548017002203441c986b1029203b417589d50482012a009c0070026042c0028003002a1c8c394801907fa006c0bc814300aa040c107803d02e2087401285350b86177400e81bb1fa60d042ca87710afd007600a83ef01d5006e0018005002a0fbc394801907fa055435986b105da006c16c80ea8037020402c801c8033001c906803901f6243404087d3045e0b9a00ac007000a000c00a920d00721ccc06c822f06010056009800500060ff400a803d023a1cca00ac00305d6214c3378901014d004e004800302fa51c2002c0030026001407780fa800b001400980b70419004e0028003002a00dc06880190036008c0098162803700540018e568033000c72b8007008a187c05f80e10ee1004e0038003008a008c046801302ae02fc34588dd0d3e071c056805f01ae046200ac003002a396400c801b0d661aac738401b889a1aac6a040198006005472c8401000a006422691eb0d6234fc331810f1a4a04fc17f8d2a80331a4c00180151cb2100400280190d66263c3588e690cc6043c6cc813f285d00663598d3c802b000c2258d388027001c07b808c802300dc72c80d10a1a0262004c0070256002411c81a90026000c72c81d300221d2c42b4009800e06cc00481a90256000c01b8e5901a214340ea80ef04d20afa004c22300120082008c0cf1a95002e00389d529a605ec1604009800e00240d8800301ae090c09594c107de014c0d486930d561a8c35381d102e6085c009823901fe00c416880f5123e008c07e820c8013000c00481a700ae06a400984468013001c0e68221025606a42e485890bce1f9c3f48117001206cc0154009800e04ac2e485e300063964009850d00da1a7c0308707006a12049d54003802a002c0018009002204f409d821f044205940134011800e002400a8011001604ac2e4824301b6038409e814b0bbe000c114811104420f9c0cf85890dd6179c3f387eb022e43fca3185a504721f6434f87ce8017001c0058019002a002400d815301ea04ac11485c90b12179c3f38117003e08840d680ea803f0f9ca30401b800e000c00a800909fe06cc0e98145249a1f9c3e1812b0472352c42b81010d26068c110400b8032000c008800b003e008c175868b0035007e0038003002a04ac00481a700ae08e434986a710ae083200dc2770309006600880190d16000c005801b043e05f40c2401b802a0ff4008800303aa070403f81c3011603440b78097003e009408a817711d500661fe801100060b4417681150032075403f81c302de009400f817f017100660a080150006087c111813b07361672009c0070035004600385f7003200140a6814702820bb400882eb05a2233435a80ab117a010c00981bb0132222c0b5805c8033001c00a8009000a05340a38141002200a442986a30256042400c4029800e07b4466817b007a189c04c89e90ee211244a54015802a000c01681d3037600a40de83a901a203bc04f828700d615bc04d800523ea008c027402d872a0054004802f035a000c01483a901a2075401680ed02ea00cc1d0818b00da00148218193047500be003801500060e5403d802982ca24ba00ac003043e027409d813d037205740f080570272023c351821b0df1002e091868705a100260148009043e000c0b2892f035100260d68233075606a2001c003000a051c00482eb0302214a004c003000a051c0a68141119a002416886a30fa500260c0825b0d69000e00586b30d4e1ab4004802f035a000c175805b028e0054003803b0256011c1cf87af03162364068403b844a14340778336802b001c3008051044a1ebc280804c8007001c35986a70d5a008c001803b0c0208942508014807701b405d8241054900be003806d00161ab432a86b30d4e002410f802f00b600ec09581a9044230f401387e70fd209041268117093a03448b18227012e03d42ca86f3095a422201dc02300da1ab435986a7000600ec00386ad00061acc3538225002a1284300891b063a03440ea88d904cd016e0cb82eb092604f427c403b800e2a0c2d582250942143400a81bb01de008c19b402f800e00ac0178a830b5607dc2818224805f001c0ed803b0c0204dc48d8955005d013607780d08077076c1ec803b00a2246c18e80d101de1434112403b820244e4977802f81de0c74068402b800e04ac0d48221039a08e41f281010aa207ea00acf0f1d660be476c4009800e002c00a86b30d4e1ab431d826f00ca0024136929100560fbc10f806d0092062c0da82011f5a197c096402b8c7608b4a1580310c421b3200ac00b0d5a001c00582a1007600bc17582e5032e038406d85ff0cee00ac00a806504c6018c81b81df069a13f40cb85ff206e0d340ef800b05d60b9406d803f035a07140728ef5030e3d42015c0ef0c76225c13982a1045a206ca15802b043e0714062402f845a002c0d9802f027a038435686a709f242242498015032e0a84945403b8d42071a017c63b005e3ea49488152805f0a84151802e8017013402d814705d61a8c005401b8256006628182388017016c00c804d028e002c0274019809a016c0a382eb10a6078c00d83fd00321f7c43d818b0076163c1a9400b85d6214c0f180130d161a1c1fe85fb0a6609cc94881d501f2006c00587231f8a031437e836d0a8a063202dc0f1009b0134011805b058d))) (q (ReplayFast.packedGroup 4 0x46cc368860102e6423a005c00302b2375c004c00900da00fc003800f001a00241148005035216240958003026a48441c7818b0fd2401c0b381bd00224ccc0af82690d3e0544030800b03b216dc1358304801f001c0068009045200140d485890256000c09a9211071e062c3f48f5f03ea0e6c2ad8121145a089a006c007001208a40028243035216240958003026a48441c7818b0fd2401c3f387c302b2069400782df0f6e410c11c822702a217ac086807d26660904006400f800e000c0ac8009045206a42c4812b026a48441c7818b0fd21efc0088061090252440074011800e002411481a90b1204ac001813524220e3c0c587e90f7e08e4255800f84ae002e07781f88013001c0958003026a00140d4858924221f9c3e183ef03621bcc0298255047246d46a591150d2610a4a6080b3037a0562002c0070006001400581350012063c10c400b800e000c03681d7049630f43f987ab000a030c2d585111cfe08640c780ec8013001c001812b044206a411491052295001600181d7000a01d40d78e54800b001c001800f03ae00dc068800500da0124125818b0b1209040058031000e000c0eb803701a20014004800b032e0b9415c92790072010406282a6801719f49a0400982520bac358811e800b001c11b800a8007001c0048003000a) (q (ReplayFast.packedGroup 2 0x2c0d2819b01a602c40b6924701ea067400480030a22032c0918169064229240df8069018223640688325037a0004175400d80da0024001800d0b120c52006c007001a062c004806d0e0e002c001860102e60c841eb907707ea265436486cf0f4608d480391850e36008c33e8072801b001c03680090006) (ReplayFast.packedGroup 1 0x4892f000a0034058800902da294c003800d000a02c40b6800900020e5403d400180da16244da87f30ea6172c002800d02fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35578 : (runProg 6 (evenMask 217) (s35578,get4 s35578 0) p35578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s35578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z751,(R (R Z4916 u78 78) u112 112),Z751,Z751⟩,⟨Z1731,Z5587,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z7137 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,(R Z4130 u78 78),Z173,Z173⟩,⟨Z995,(R Z5061 u78 78),Z995,Z995⟩,⟨Z1890,(R Z5727 u112 112),Z1890,Z1890⟩,⟨(R Z2756 u56 56),(R (R Z7414 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u23 Z320 23),Z4484,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1159 23),(R (R Z5167 u78 78) u112 112),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2050,Z6382,Z2050,Z2050⟩,⟨Z3105,(R (R Z7771 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z495,(R Z4760 u78 78),Z495,Z495⟩,⟨(R Z1408 u92 92),(R Z5325 u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2244 43),Z6886,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),Z4941,(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1779,(R Z5610 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z190,(R (R Z4182 u78 78) u126 126),Z190,Z190⟩,⟨Z1019,(R Z5082 u78 78),Z1019,Z1019⟩,⟨Z1955,(R (R Z5766 u96 96) u126 126),Z1955,Z1955⟩,⟨(R u120 Z2867 120),Z7480,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z357,Z4532,Z357,Z357⟩,⟨(R u23 Z1209 23),Z5211,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u120 Z2087 120),Z6694,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u128 (R u127 Z3239 127) 128),(R (R Z7794 u30 30) u94 94),(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4794 u112 112),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5365,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u45 Z2306 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R Z4986 u112 112),Z920,Z920⟩,⟨Z1838,(R Z5653 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4268,Z247,Z247⟩,⟨Z1093,(R Z5120 u78 78),Z1093,Z1093⟩,⟨Z1984,(R Z5982 u88 88),Z1984,Z1984⟩,⟨(R u113 Z2930 113),Z7561,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z384,(R (R Z4584 u96 96) u126 126),Z384,Z384⟩,⟨Z1301,Z5251,Z1301,Z1301⟩,⟨Z2198,(R Z6776 u16 16),Z2198,Z2198⟩,Z3357⟩,⟨⟨Z596,(R Z4839 u96 96),Z596,Z596⟩,⟨Z1506,(R Z5406 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4082 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,(R Z5014 u96 96),Z960,Z960⟩,⟨Z1870,(R Z5685 u126 126),Z1870,Z1870⟩,⟨Z2681,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z285,(R Z4352 u112 112),Z285,Z285⟩,⟨Z1140,(R Z5142 u78 78),Z1140,Z1140⟩,⟨Z2018,(R (R Z6198 u30 30) u94 94),Z2018,Z2018⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7657 u30 30) u88 88) u94 94),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1332 u30 30),(R Z5280 u112 112),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2223 43),(R Z6822 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3451⟩,⟨⟨(R u109 Z660 109),(R (R Z4866 u96 96) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1583 23),Z5457,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7066 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z756,Z4924,Z756,Z756⟩,⟨Z1755,Z5591,Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z177,(R Z4142 u78 78),Z177,Z177⟩,⟨Z999,(R Z5065 u78 78),Z999,Z999⟩,⟨(R u45 Z1904 45),(R Z5736 u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2772 120),(R Z7429 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z333,Z4492,Z333,Z333⟩,⟨(R u23 Z1163 23),(R (R Z5178 u78 78) u112 112),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2056,(R Z6486 u88 88),Z2056,Z2056⟩,⟨(R u45 Z3124 45),(R (R Z7776 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z505,(R (R Z4766 u78 78) u126 126),Z505,Z505⟩,⟨Z1412,(R Z5347 u112 112),Z1412,Z1412⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6895,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4950 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,Z5618,Z1784,Z1784⟩,⟨(R u113 Z2556 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4208,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5090 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1965,(R (R Z5774 u96 96) u112 112),Z1965,Z1965⟩,⟨(R u120 Z2872 120),(R Z7506 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z365,(R Z4548 u126 126),Z365,Z365⟩,⟨Z1254,(R Z5220 u126 126),Z1254,Z1254⟩,⟨(R Z2097 u112 112),(R (R Z6722 u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7806,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4803 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z5371 u126 126),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u45 Z2310 45),Z6956,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z4994,Z924,Z924⟩,⟨Z1849,(R Z5658 u112 112),Z1849,Z1849⟩,⟨Z2628,(R (R Z7338 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z262,(R Z4274 u96 96),Z262,Z262⟩,⟨Z1098,(R Z5127 u78 78),Z1098,Z1098⟩,⟨Z1988,Z6034,Z1988,Z1988⟩,⟨Z2946,(R (R Z7598 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z392,(R Z4616 u126 126),Z392,Z392⟩,⟨Z1306,(R Z5258 u96 96),Z1306,Z1306⟩,⟨Z2202,(R (R Z6784 u30 30) u94 94),Z2202,Z2202⟩,Z3376⟩,⟨⟨(R Z612 u92 92),(R Z4847 u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1513 u94 94),Z5437,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3684⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨Z982,Z5023,Z982,Z982⟩,⟨Z1877,(R Z5696 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R Z7379 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4364 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5149 u78 78) u96 96),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2026,(R (R Z6245 u16 16) u88 88),Z2026,Z2026⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7670 u88 88),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z459,Z4740,Z459,Z459⟩,⟨Z1353,(R Z5293 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2228 107),(R (R Z6848 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3456⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4896 u112 112) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1610,(R Z5464 u96 96),Z1610,Z1610⟩,⟨(R (R Z2459 u16 16) u64 64),Z7075,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z772 u111 111),Z4928,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1770,(R Z5598 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2525 49),Z7153,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,(R (R Z4150 u78 78) u96 96),Z181,Z181⟩,⟨(R u28 Z1003 28),(R (R Z5071 u78 78) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1925 109),(R Z5753 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2785 u126 126),(R (R Z7435 u30 30) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4496 u112 112),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1167 23),Z5195,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2064,(R (R Z6574 u30 30) u94 94),Z2064,Z2064⟩,⟨(R u109 Z3150 109),(R (R Z7782 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4774 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1418 28),Z5354,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6918 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4956 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5627 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4216 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1042,(R Z5096 u78 78),Z1042,Z1042⟩,⟨Z1973,(R Z5805 u126 126),Z1973,Z1973⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7531 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4560 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1283,Z5238,Z1283,Z1283⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3322⟩,⟨⟨(R u107 Z557 107),Z4827,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,(R Z5376 u96 96),Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4050 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z928,(R Z5002 u96 96),Z928,Z928⟩,⟨Z1858,(R Z5665 u96 96),Z1858,Z1858⟩,⟨(R u120 Z2660 120),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z269,(R Z4305 u126 126),Z269,Z269⟩,⟨Z1105,(R Z5131 u78 78),Z1105,Z1105⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨(R u60 Z2959 60),(R (R Z7602 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z401,(R Z4644 u126 126),Z401,Z401⟩,⟨(R u28 Z1311 28),(R Z5263 u112 112),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2206,(R (R Z6797 u30 30) u94 94),Z2206,Z2206⟩,Z3395⟩,⟨⟨(R Z616 u92 92),Z4853,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1517 u94 94),(R Z5444 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2335 45),(R Z7054 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3710⟩⟩,⟨⟨⟨Z160,(R Z4102 u112 112),Z160,Z160⟩,⟨Z986,(R Z5034 u126 126),Z986,Z986⟩,⟨Z1882,(R Z5710 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z7389 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4432 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1151 23),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2038,(R Z6269 u16 16),Z2038,Z2038⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7678 u88 88),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z472,(R Z4751 u78 78),Z472,Z472⟩,⟨(R Z1357 u92 92),Z5314,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z4908 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z5468 u96 96) u112 112),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2507 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z776 u111 111),(R Z4935 u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1775,(R Z5603 u112 112),Z1775,Z1775⟩,⟨(R u49 Z2532 49),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,(R Z4166 u78 78),Z186,Z186⟩,⟨(R u28 Z1007 28),(R Z5077 u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1939,(R (R Z5759 u96 96) u126 126),Z1939,Z1939⟩,⟨(R u120 Z2816 120),(R (R Z7456 u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4520,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1203 23),(R Z5203 u112 112),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2079,(R (R Z6586 u30 30) u94 94),Z2079,Z2079⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7787 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4784,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z5358 u112 112),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6927 u16 16),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z4979,Z905,Z905⟩,⟨(R u107 Z1828 107),(R Z5636 u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4246 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1078,(R Z5116 u78 78),Z1078,Z1078⟩,⟨Z1980,(R (R Z5830 u112 112) u126 126),Z1980,Z1980⟩,⟨Z2916,(R (R Z7535 u30 30) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z379 u16 16),(R Z4568 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1290,(R Z5245 u126 126),Z1290,Z1290⟩,⟨Z2175,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2175,Z2175⟩,Z3328⟩,⟨⟨(R u28 Z573 28),Z4832,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R Z1490 u30 30),Z5391,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6978 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R Z5007 u112 112),Z933,Z933⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨(R u120 Z2667 120),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z273,(R Z4329 u96 96),Z273,Z273⟩,⟨Z1114,(R (R Z5138 u78 78) u96 96),Z1114,Z1114⟩,⟨Z1996,(R (R Z6134 u30 30) u94 94),Z1996,Z1996⟩,⟨Z2982,(R (R (R Z7653 u30 30) u88 88) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z405 u88 88),(R Z4676 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 Z1321 28),(R Z5270 u96 96),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u43 Z2218 43),(R (R Z6809 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3418⟩,⟨⟨(R u45 Z628 45),(R Z4860 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1575,Z5448,Z1575,Z1575⟩,⟨(R u45 Z2339 45),(R Z7061 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3718⟩⟩,⟨⟨⟨Z165,(R Z4115 u126 126),Z165,Z165⟩,⟨(R u28 Z991 28),(R (R Z5049 u112 112) u126 126),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4472,Z309,Z309⟩,⟨(R u23 Z1155 23),(R (R Z5160 u78 78) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2046 u111 111),Z6330,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u60 (R u28 Z3061 28) 60),(R (R Z7701 u30 30) u94 94),(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩,⟨⟨Z478,(R Z4756 u78 78),Z478,Z478⟩,⟨(R u28 Z1362 28),Z5319,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3488⟩,⟨⟨(R Z747 u16 16),(R Z4912 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5492 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R (R Z4919 u78 78) u126 126),Z752,Z752⟩,⟨Z1742,(R Z5588 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R (R Z7138 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z174,(R Z4132 u78 78),Z174,Z174⟩,⟨Z996,(R Z5062 u78 78),Z996,Z996⟩,⟨(R u45 Z1892 45),(R Z5730 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2757 u56 56),Z7419,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4488,Z328,Z328⟩,⟨(R u23 Z1160 23),(R (R Z5170 u78 78) u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2051,(R (R Z6414 u30 30) u94 94),Z2051,Z2051⟩,⟨(R u45 Z3111 45),(R (R Z7772 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z499,(R Z4761 u78 78),Z499,Z499⟩,⟨(R Z1409 u92 92),Z5340,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6887,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R Z4942 u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1780,(R Z5611 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2553 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,(R (R Z4184 u78 78) u126 126),Z191,Z191⟩,⟨Z1025,(R (R Z5083 u78 78) u112 112),Z1025,Z1025⟩,⟨Z1956,(R Z5768 u96 96),Z1956,Z1956⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7489 u88 88),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z359,(R Z4533 u112 112),Z359,Z359⟩,⟨Z1215,(R Z5212 u96 96),Z1215,Z1215⟩,⟨Z2088,Z6713,Z2088,Z2088⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7797,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4797 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5366,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u45 Z2307 45),Z6942,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R Z4989 u126 126),Z921,Z921⟩,⟨Z1840,Z5654,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z4270,Z256,Z256⟩,⟨(R Z1094 u87 87),(R Z5121 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1985,(R (R Z5994 u30 30) u94 94),Z1985,Z1985⟩,⟨(R u113 Z2934 113),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,Z4592,Z386,Z386⟩,⟨Z1302,Z5252,Z1302,Z1302⟩,⟨Z2199,(R Z6777 u16 16),Z2199,Z2199⟩,Z3359⟩,⟨⟨Z602,Z4841,Z602,Z602⟩,⟨Z1507,(R (R Z5410 u112 112) u126 126),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7004 u30 30) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z970,(R Z5015 u96 96),Z970,Z970⟩,⟨Z1873,Z5687,Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z7371 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,(R Z4361 u126 126),Z286,Z286⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5143 u78 78) u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2020,Z6218,Z2020,Z2020⟩,⟨(R Z2996 u124 124),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4736,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R Z5283 u126 126),Z1341,Z1341⟩,⟨(R u43 Z2224 43),(R Z6823 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3452⟩,⟨⟨(R u109 Z663 109),(R Z4878 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,Z5458,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7068,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z4925,Z758,Z758⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,(R Z4144 u78 78),Z178,Z178⟩,⟨(R u28 Z1000 28),(R Z5066 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u45 Z1905 45),(R Z5738 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2773 120),(R Z7430 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z335,(R Z4493 u112 112),Z335,Z335⟩,⟨(R u23 Z1164 23),(R (R Z5181 u78 78) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R (R Z6498 u30 30) u94 94),Z2058,Z2058⟩,⟨(R u127 (R u109 Z3143 109) 127),(R (R Z7777 u30 30) u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4771,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1414 28),(R Z5350 u126 126),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u43 Z2249 43),Z6896,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4953,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z5623 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4210,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1038 u88 88),(R Z5091 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,(R (R Z5777 u96 96) u126 126),Z1967,Z1967⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7507 u88 88),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z366,(R Z4554 u96 96),Z366,Z366⟩,⟨Z1255,Z5235,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7824,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4808 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5373 u96 96),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u45 Z2311 45),(R Z6959 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4041 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z925,Z4996,Z925,Z925⟩,⟨Z1850,(R Z5661 u126 126),Z1850,Z1850⟩,⟨(R u60 Z2636 60),(R (R Z7339 u16 16) u88 88),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z263,(R Z4275 u96 96),Z263,Z263⟩,⟨Z1099,(R (R Z5128 u78 78) u96 96),Z1099,Z1099⟩,⟨Z1989,Z6046,Z1989,Z1989⟩,⟨(R u60 Z2949 60),(R (R Z7599 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z394,Z4624,Z394,Z394⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,Z3378⟩,⟨⟨Z613,(R Z4849 u96 96),Z613,Z613⟩,⟨(R Z1514 u94 94),(R Z5438 u112 112),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2332 45),Z7019,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3688⟩⟩,⟨⟨⟨Z152,Z4098,Z152,Z152⟩,⟨(R Z983 u87 87),(R Z5027 u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1878,(R (R Z5700 u112 112) u126 126),Z1878,Z1878⟩,⟨(R u113 Z2712 113),(R Z7383 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4422,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5150 u78 78) u96 96),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2028,(R (R Z6246 u16 16) u88 88),Z2028,Z2028⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7673 u88 88),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z466,(R Z4741 u96 96),Z466,Z466⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5298 u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2229 107),(R (R Z6849 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3458⟩,⟨⟨(R Z693 u16 16),(R Z4904 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 Z1611 127),(R Z5465 u96 96),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7076,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u111 111),Z4930,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1771,Z5600,Z1771,Z1771⟩,⟨(R u49 Z2526 49),Z7161,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z182,(R (R Z4152 u78 78) u96 96),Z182,Z182⟩,⟨(R u28 Z1004 28),(R Z5073 u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z1930 109),(R Z5754 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,(R (R Z7453 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u87 87),(R Z4508 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1168 23),Z5196,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2067,(R (R Z6577 u30 30) u94 94),Z2067,Z2067⟩,⟨(R u109 Z3151 109),(R (R Z7783 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4778,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1419 28),Z5355,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2270 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4960,Z883,Z883⟩,⟨(R u107 Z1818 107),(R Z5630 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4220,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1044 23),(R (R Z5097 u78 78) u112 112),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1975,(R (R Z5809 u112 112) u126 126),Z1975,Z1975⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z7532 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4562 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1284,Z5240,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3323⟩,⟨⟨(R u107 Z558 107),(R Z4828 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1487 u30 30),(R (R Z5377 u96 96) u112 112),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2316 109),(R Z6974 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z930,Z5004,Z930,Z930⟩,⟨Z1859,(R Z5666 u96 96),Z1859,Z1859⟩,⟨(R u120 Z2661 120),(R Z7351 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z270,(R Z4307 u126 126),Z270,Z270⟩,⟨Z1107,(R Z5132 u78 78),Z1107,Z1107⟩,⟨Z1993,(R Z6106 u16 16),Z1993,Z1993⟩,⟨(R u60 Z2960 60),(R (R Z7603 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4652,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1315,(R Z5266 u126 126),Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z6798,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3399⟩,⟨⟨(R Z617 u92 92),(R Z4854 u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1518,Z5445,Z1518,Z1518⟩,⟨(R u45 Z2336 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3713⟩⟩,⟨⟨⟨Z161,(R Z4103 u112 112),Z161,Z161⟩,⟨(R Z988 u87 87),Z5036,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1883,(R Z5711 u96 96),Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z7393 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4444,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1152 23),(R Z5157 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2041,(R Z6273 u16 16),Z2041,Z2041⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7679 u88 88),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z475,(R Z4752 u78 78),Z475,Z475⟩,⟨(R Z1358 u94 94),Z5315,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2234 107),(R (R Z6853 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3464⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4909 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u28 Z1630 28),(R (R Z5471 u96 96) u126 126),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2508 113),Z7091,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4937,Z808,Z808⟩,⟨Z1776,(R Z5606 u126 126),Z1776,Z1776⟩,⟨(R u113 Z2549 113),(R Z7182 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,(R Z4168 u78 78),Z187,Z187⟩,⟨Z1008,(R (R Z5078 u78 78) u96 96),Z1008,Z1008⟩,⟨Z1943,(R Z5761 u96 96),Z1943,Z1943⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7457 u30 30) u94 94),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z353,Z4524,Z353,Z353⟩,⟨(R u23 Z1204 23),(R Z5206 u126 126),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u120 Z2081 120),(R (R Z6590 u30 30) u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7788 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4787,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z5361 u126 126),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u45 Z2299 45),(R Z6929 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z4980,Z906,Z906⟩,⟨(R u107 Z1830 107),(R Z5638 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4248 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1089 u87 87),(R (R Z5117 u78 78) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1981,(R Z5838 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2921 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,(R (R Z4570 u96 96) u112 112),Z380,Z380⟩,⟨Z1292,Z5247,Z1292,Z1292⟩,⟨Z2176,(R Z6773 u16 16),Z2176,Z2176⟩,Z3351⟩,⟨⟨(R u28 Z579 28),(R Z4833 u112 112),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1491 u30 30),(R Z5398 u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2324 109),(R Z6979 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R Z5010 u126 126),Z934,Z934⟩,⟨Z1866,Z5674,Z1866,Z1866⟩,⟨Z2670,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z276,(R Z4330 u96 96),Z276,Z276⟩,⟨Z1127,(R Z5139 u78 78),Z1127,Z1127⟩,⟨Z2006,Z6138,Z2006,Z2006⟩,⟨Z2992,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4704 u112 112) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1322 28),(R Z5271 u96 96),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2219 43),Z6810,(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3420⟩,⟨⟨(R u45 Z634 45),(R Z4861 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u23 Z1577 23),(R Z5449 u112 112),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2360 109),(R Z7062 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3719⟩⟩,⟨⟨⟨Z166,(R Z4116 u126 126),Z166,Z166⟩,⟨Z992,(R Z5057 u78 78),Z992,Z992⟩,⟨Z1887,(R Z5720 u112 112),Z1887,Z1887⟩,⟨Z2731,Z7405,Z2731,Z2731⟩⟩,⟨⟨(R u23 Z310 23),(R Z4474 u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1156 23),(R (R Z5163 u78 78) u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z2047 u111 111),Z6334,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7703 u30 30) u94 94),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨Z483,(R Z4757 u78 78),Z483,Z483⟩,⟨Z1397,Z5320,Z1397,Z1397⟩,⟨(R (R u107 Z2241 107) u111 111),Z6858,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3489⟩,⟨⟨(R Z748 u16 16),(R Z4913 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5494 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7112 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,Z4921,Z753,Z753⟩,⟨Z1745,Z5589,Z1745,Z1745⟩,⟨(R u113 Z2518 113),(R (R Z7139 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z175,(R Z4138 u78 78),Z175,Z175⟩,⟨(R u28 Z997 28),(R (R Z5063 u78 78) u96 96),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u45 Z1898 45),Z5732,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2763 120),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z330,Z4489,Z330,Z330⟩,⟨(R u23 Z1161 23),(R (R Z5173 u78 78) u112 112),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2053,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2053,Z2053⟩,⟨(R u45 Z3113 45),(R (R Z7773 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z500,(R Z4762 u78 78),Z500,Z500⟩,⟨(R Z1410 u92 92),Z5341,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2246 43),(R Z6889 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,(R (R Z5612 u96 96) u112 112),Z1781,Z1781⟩,⟨(R u113 Z2554 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1031,(R (R Z5086 u78 78) u126 126),Z1031,Z1031⟩,⟨Z1959,(R (R Z5769 u96 96) u112 112),Z1959,Z1959⟩,⟨(R u120 Z2869 120),(R (R Z7492 u30 30) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z360,(R Z4535 u112 112),Z360,Z360⟩,⟨Z1218,Z5216,Z1218,Z1218⟩,⟨(R u120 Z2091 120),(R Z6715 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7798,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4801,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5367,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u45 Z2308 45),(R Z6947 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4012 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z922,Z4991,Z922,Z922⟩,⟨Z1841,Z5655,Z1841,Z1841⟩,⟨(R u113 Z2617 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z4272,Z258,Z258⟩,⟨Z1095,(R (R Z5122 u78 78) u112 112),Z1095,Z1095⟩,⟨Z1986,Z6010,Z1986,Z1986⟩,⟨(R u113 Z2937 113),(R Z7574 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z388,Z4596,Z388,Z388⟩,⟨Z1304,(R Z5253 u112 112),Z1304,Z1304⟩,⟨Z2200,Z6779,Z2200,Z2200⟩,Z3373⟩,⟨⟨Z604,Z4843,Z604,Z604⟩,⟨Z1509,Z5432,Z1509,Z1509⟩,⟨Z2329,(R (R Z7005 u30 30) u94 94),Z2329,Z2329⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4089,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,(R (R Z5016 u96 96) u112 112),Z971,Z971⟩,⟨Z1875,(R Z5691 u126 126),Z1875,Z1875⟩,⟨(R u49 Z2687 49),(R Z7373 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z289,(R Z4362 u126 126),Z289,Z289⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5146 u78 78) u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2021,(R Z6233 u16 16),Z2021,Z2021⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7667 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4738,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1342,Z5286,Z1342,Z1342⟩,⟨(R u43 Z2225 43),(R Z6824 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3454⟩,⟨⟨(R u109 Z664 109),(R Z4889 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1586 23),(R Z5459 u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2457 u16 16),(R (R Z7073 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z762,Z4926,Z762,Z762⟩,⟨Z1768,(R Z5593 u112 112),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R (R Z7143 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,(R Z4146 u78 78),Z179,Z179⟩,⟨Z1001,(R Z5067 u78 78),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R Z5741 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2776 120),(R Z7431 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z341,(R Z4494 u112 112),Z341,Z341⟩,⟨(R u23 Z1165 23),(R (R (R Z5185 u78 78) u112 112) u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2060,(R (R Z6570 u30 30) u94 94),Z2060,Z2060⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7778 u30 30) u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4772,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1416 28),Z5352,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6898,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1793 43),Z5625,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),(R Z7301 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5092 u78 78) u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1969,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1969,Z1969⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7508 u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z369,(R Z4556 u96 96),Z369,Z369⟩,⟨Z1278,Z5236,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6736 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩,⟨⟨(R u107 Z554 107),(R Z4811 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5374 u96 96),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u45 Z2312 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3620⟩⟩,⟨⟨⟨Z87,(R Z4043 u126 126),Z87,Z87⟩,⟨Z926,(R Z4997 u112 112),Z926,Z926⟩,⟨Z1853,(R Z5663 u96 96),Z1853,Z1853⟩,⟨(R u60 Z2648 60),(R (R Z7340 u16 16) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z267,(R Z4276 u96 96),Z267,Z267⟩,⟨Z1101,(R Z5129 u78 78),Z1101,Z1101⟩,⟨Z1990,(R Z6054 u88 88),Z1990,Z1990⟩,⟨(R u60 Z2957 60),(R (R Z7600 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z397,Z4628,Z397,Z397⟩,⟨(R u28 Z1309 28),Z5260,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2204,Z6793,Z2204,Z2204⟩,Z3380⟩,⟨⟨(R Z614 u92 92),Z4850,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1515 u94 94),(R Z5441 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2333 45),Z7024,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3707⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,⟨(R Z984 u87 87),Z5030,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1879,(R Z5708 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z7386 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z296,Z4424,Z296,Z296⟩,⟨(R u23 Z1149 23),(R (R Z5151 u78 78) u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2029,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2029,Z2029⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7675 u88 88),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z470,(R Z4746 u112 112),Z470,Z470⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5301 u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3460⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4905 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u127 Z1614 127),(R Z5466 u96 96),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2505 49),Z7077,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u111 111),Z4931,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1772,Z5601,Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z7163,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,(R Z4156 u78 78),Z184,Z184⟩,⟨Z1005,(R Z5075 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z5755 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2808 u56 56) u63 63),(R (R Z7454 u30 30) u94 94),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4514 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1173 23),Z5197,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2076,(R (R Z6578 u30 30) u94 94),Z2076,Z2076⟩,⟨(R Z3179 u64 64),(R (R Z7784 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,(R Z4779 u112 112),Z512,Z512⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5356,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2272 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,(R Z4961 u112 112),Z894,Z894⟩,⟨(R u107 Z1819 107),Z5632,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R Z7314 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4232,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,(R (R Z5100 u78 78) u126 126),Z1076,Z1076⟩,⟨Z1976,(R Z5823 u112 112),Z1976,Z1976⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7533 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4564 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1286,Z5241,Z1286,Z1286⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6765 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3325⟩,⟨⟨Z565,Z4829,Z565,Z565⟩,⟨(R Z1488 u30 30),(R (R Z5380 u96 96) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2317 109),(R Z6976 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z5005,Z931,Z931⟩,⟨Z1861,(R (R Z5667 u96 96) u112 112),Z1861,Z1861⟩,⟨Z2664,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z271,Z4318,Z271,Z271⟩,⟨Z1108,(R (R Z5133 u78 78) u112 112),Z1108,Z1108⟩,⟨Z1994,Z6110,Z1994,Z1994⟩,⟨(R u60 Z2962 60),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4656 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1316,(R Z5268 u96 96),Z1316,Z1316⟩,⟨(R u43 Z2214 43),Z6801,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3412⟩,⟨⟨Z618,(R Z4857 u126 126),Z618,Z618⟩,⟨Z1572,Z5446,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3715⟩⟩,⟨⟨⟨Z162,(R Z4104 u112 112),Z162,Z162⟩,⟨Z989,(R Z5042 u112 112),Z989,Z989⟩,⟨Z1884,(R (R Z5712 u96 96) u112 112),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z7395 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R Z4452 u112 112),Z300,Z300⟩,⟨(R u23 Z1153 23),(R Z5158 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R Z2043 u111 111),(R Z6286 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3045 107),(R Z7682 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z476,(R Z4753 u78 78),Z476,Z476⟩,⟨(R (R Z1359 u92 92) u94 94),Z5316,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3465⟩,⟨⟨Z724,(R Z4910 u78 78),Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5479 u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7095 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4939,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1777,(R Z5608 u96 96),Z1777,Z1777⟩,⟨(R u113 Z2550 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z188,(R (R Z4170 u78 78) u112 112),Z188,Z188⟩,⟨(R u28 Z1009 28),(R Z5079 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1949,(R Z5762 u96 96),Z1949,Z1949⟩,⟨(R u120 Z2819 120),(R (R Z7458 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z354,Z4528,Z354,Z354⟩,⟨(R u23 Z1206 23),Z5209,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2082,(R (R Z6594 u30 30) u94 94),Z2082,Z2082⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7791 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4788,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1424 28),(R Z5363 u96 96),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2300 45),Z6933,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z4981 u96 96),Z907,Z907⟩,⟨Z1833,(R Z5641 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z7328 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4254,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1090 u87 87),(R Z5118 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1982,(R (R Z5845 u112 112) u126 126),Z1982,Z1982⟩,⟨(R u113 Z2924 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z381,(R (R Z4572 u96 96) u112 112),Z381,Z381⟩,⟨Z1293,(R Z5248 u96 96),Z1293,Z1293⟩,⟨Z2177,(R Z6774 u16 16),Z2177,Z2177⟩,Z3352⟩,⟨⟨(R Z587 u16 16),(R Z4836 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R Z5401 u126 126),Z1503,Z1503⟩,⟨(R u109 Z2325 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4076,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R Z5012 u96 96),Z936,Z936⟩,⟨Z1867,(R Z5678 u126 126),Z1867,Z1867⟩,⟨(R u120 Z2673 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z277,(R Z4331 u96 96),Z277,Z277⟩,⟨Z1128,(R Z5140 u78 78),Z1128,Z1128⟩,⟨Z2008,Z6174,Z2008,Z2008⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7655 u30 30) u88 88) u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4733 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1323 28),(R (R Z5272 u96 96) u112 112),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2220 43),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z3432⟩,⟨⟨(R u109 Z657 109),(R Z4862 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1578,(R Z5452 u126 126),Z1578,Z1578⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z7063 u16 16),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,Z3724⟩⟩,⟨⟨⟨Z167,(R Z4124 u78 78),Z167,Z167⟩,⟨Z993,(R Z5058 u78 78),Z993,Z993⟩,⟨Z1888,(R Z5723 u126 126),Z1888,Z1888⟩,⟨Z2734,Z7406,Z2734,Z2734⟩⟩,⟨⟨(R u23 Z314 23),(R Z4476 u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1157 23),(R Z5165 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z2048 u111 111),Z6338,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 (R u28 Z3068 28) 60),(R (R Z7769 u30 30) u94 94),(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩,⟨⟨Z488,(R (R Z4758 u78 78) u96 96),Z488,Z488⟩,⟨Z1401,Z5321,Z1401,Z1401⟩,⟨Z2242,Z6867,Z2242,Z2242⟩,Z3491⟩,⟨⟨(R Z749 u16 16),(R Z4914 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5497 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7113 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z755,Z4922,Z755,Z755⟩,⟨Z1754,Z5590,Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,(R Z4140 u78 78),Z176,Z176⟩,⟨(R u28 Z998 28),(R Z5064 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u45 Z1899 45),(R Z5733 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2764 120),(R Z7428 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z331,Z4491,Z331,Z331⟩,⟨(R u23 Z1162 23),(R (R Z5176 u78 78) u126 126),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2054,(R Z6470 u88 88),Z2054,Z2054⟩,⟨(R u45 Z3115 45),(R (R Z7774 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z501,(R (R Z4763 u78 78) u112 112),Z501,Z501⟩,⟨(R Z1411 u92 92),(R Z5342 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z6892 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R (R Z5615 u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z7293 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4206,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5089 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R (R Z5772 u96 96) u126 126),Z1962,Z1962⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z363,(R Z4536 u112 112),Z363,Z363⟩,⟨(R Z1227 u56 56),(R Z5217 u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(R Z6719 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7803,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4802,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1430 28),(R Z5368 u112 112),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2309 45),(R (R Z6950 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z923,(R Z4992 u96 96),Z923,Z923⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨Z2626,(R (R Z7337 u16 16) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z261,(R Z4273 u96 96),Z261,Z261⟩,⟨Z1096,(R (R Z5125 u78 78) u126 126),Z1096,Z1096⟩,⟨Z1987,Z6030,Z1987,Z1987⟩,⟨Z2942,(R (R Z7597 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z390,(R Z4604 u112 112),Z390,Z390⟩,⟨Z1305,(R Z5256 u126 126),Z1305,Z1305⟩,⟨Z2201,(R Z6781 u88 88),Z2201,Z2201⟩,Z3375⟩,⟨⟨Z609,(R Z4844 u112 112),Z609,Z609⟩,⟨Z1510,(R Z5433 u96 96),Z1510,Z1510⟩,⟨(R u45 Z2330 45),(R (R Z7006 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3683⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,⟨Z972,(R (R Z5019 u96 96) u126 126),Z972,Z972⟩,⟨Z1876,(R Z5693 u112 112),Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R Z7375 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z292,(R Z4363 u126 126),Z292,Z292⟩,⟨(R Z1144 u88 88),(R (R Z5148 u78 78) u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2022,(R Z6238 u16 16),Z2022,Z2022⟩,⟨Z2999,(R Z7668 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4739,Z455,Z455⟩,⟨Z1343,(R Z5290 u126 126),Z1343,Z1343⟩,⟨(R u107 Z2226 107),(R Z6826 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3455⟩,⟨⟨(R Z665 u78 78),(R Z4892 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1589 23),(R Z5462 u126 126),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7074,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z764,(R Z4927 u96 96),Z764,Z764⟩,⟨Z1769,(R Z5596 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2524 49),Z7152,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,(R Z4148 u78 78),Z180,Z180⟩,⟨Z1002,(R (R Z5068 u78 78) u112 112),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R (R Z5745 u112 112) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2779,(R Z7432 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z344,(R Z4495 u112 112),Z344,Z344⟩,⟨(R u23 Z1166 23),Z5193,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2062,(R (R Z6573 u30 30) u94 94),Z2062,Z2062⟩,⟨(R u127 (R u109 Z3147 109) 127),(R (R Z7779 u30 30) u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R Z508 u78 78),Z4773,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R Z5353 u96 96),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u43 Z2251 43),(R (R Z6908 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4955,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1804 43),Z5626,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),(R Z7307 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4214 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5095 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1970,(R Z5802 u112 112),Z1970,Z1970⟩,⟨(R u120 Z2878 120),(R Z7509 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z372,(R Z4558 u96 96),Z372,Z372⟩,⟨Z1281,(R Z5237 u96 96),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6739 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3321,Z7843,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z556 107),Z4826,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R Z5375 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z6967,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3632⟩⟩,⟨⟨⟨Z88,(R Z4044 u126 126),Z88,Z88⟩,⟨Z927,(R Z5000 u126 126),Z927,Z927⟩,⟨Z1856,(R Z5664 u96 96),Z1856,Z1856⟩,⟨(R Z2651 u56 56),(R (R Z7341 u16 16) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z268,(R Z4296 u112 112),Z268,Z268⟩,⟨Z1102,(R Z5130 u78 78),Z1102,Z1102⟩,⟨Z1991,(R (R Z6066 u30 30) u94 94),Z1991,Z1991⟩,⟨(R u60 Z2958 60),(R (R Z7601 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4632 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u28 Z1310 28),Z5262,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2205,(R Z6794 u88 88),Z2205,Z2205⟩,Z3392⟩,⟨⟨(R Z615 u92 92),Z4851,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1516 u94 94),Z5443,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),Z7028,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3708⟩⟩,⟨⟨⟨Z159,(R Z4101 u112 112),Z159,Z159⟩,⟨(R Z985 u87 87),(R Z5031 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1880,(R Z5709 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2714 113),(R Z7388 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4430 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1150 23),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2035,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2035,Z2035⟩,⟨(R u107 Z3041 107),(R Z7676 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z471,(R Z4749 u126 126),Z471,Z471⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5305 u112 112) u126 126),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2232 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3462⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4906 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u127 Z1617 127),(R Z5467 u96 96),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2506 113),(R Z7083 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z775 u111 111),(R Z4932 u112 112),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1774,Z5602,Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z7167,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,(R Z4160 u78 78),Z185,Z185⟩,⟨(R u28 Z1006 28),(R Z5076 u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1936 109),(R (R Z5756 u96 96) u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7455 u30 30) u94 94),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4516 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1202 23),(R Z5198 u96 96),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u120 Z2078 120),(R (R Z6582 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7785 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4782 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1421 28),Z5357,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2277 107),(R Z6926 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3980 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R Z4964 u126 126),Z904,Z904⟩,⟨(R u107 Z1827 107),(R Z5633 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z7317 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4236 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,(R Z5115 u78 78),Z1077,Z1077⟩,⟨Z1979,(R Z5826 u126 126),Z1979,Z1979⟩,⟨(R u49 Z2902 49),(R (R Z7534 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4566 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1287,(R Z5242 u112 112),Z1287,Z1287⟩,⟨Z2155,(R (R Z6767 u16 16) u88 88),Z2155,Z2155⟩,Z3326⟩,⟨⟨(R u28 Z568 28),Z4831,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨(R Z1489 u30 30),(R Z5385 u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2322 109),(R Z6977 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z5006,Z932,Z932⟩,⟨Z1862,(R (R Z5670 u96 96) u126 126),Z1862,Z1862⟩,⟨(R u120 Z2666 120),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z272,Z4328,Z272,Z272⟩,⟨Z1111,(R (R Z5136 u78 78) u126 126),Z1111,Z1111⟩,⟨Z1995,(R (R Z6133 u30 30) u94 94),Z1995,Z1995⟩,⟨Z2965,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R Z4668 u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1317,(R Z5269 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2216 43),(R Z6806 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3417⟩,⟨⟨(R u45 Z622 45),(R Z4859 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1574 23),Z5447,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2338 45),(R Z7060 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3716⟩⟩,⟨⟨⟨Z164,(R Z4113 u126 126),Z164,Z164⟩,⟨Z990,(R Z5045 u126 126),Z990,Z990⟩,⟨Z1885,(R (R Z5715 u96 96) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z7399 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4470,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1154 23),(R Z5159 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z2044 u111 111),(R (R Z6314 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7699 u30 30) u94 94),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨Z477,(R Z4755 u78 78),Z477,Z477⟩,⟨Z1360,(R Z5317 u96 96),Z1360,Z1360⟩,⟨(R u107 Z2239 107),Z6856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3467⟩,⟨⟨(R Z746 u16 16),(R (R Z4911 u78 78) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5486 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z4940,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1778,(R Z5609 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z189,(R (R Z4172 u78 78) u112 112),Z189,Z189⟩,⟨Z1018,(R Z5081 u78 78),Z1018,Z1018⟩,⟨Z1953,(R (R Z5763 u96 96) u112 112),Z1953,Z1953⟩,⟨(R u127 (R u120 Z2821 120) 127),(R (R Z7459 u30 30) u94 94),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z356,Z4530,Z356,Z356⟩,⟨(R u23 Z1207 23),Z5210,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u120 Z2085 120),Z6630,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u128 (R u127 Z3238 127) 128),(R (R Z7792 u30 30) u94 94),(R u128 (R u127 Z3238 127) 128),(R u128 (R u127 Z3238 127) 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4789 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1425 28),Z5364,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u45 Z2301 45),(R Z6934 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4009 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4985,Z908,Z908⟩,⟨Z1837,(R (R Z5645 u112 112) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7329 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z4256,Z244,Z244⟩,⟨(R Z1091 u87 87),(R Z5119 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1983,(R (R Z5855 u112 112) u126 126),Z1983,Z1983⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z383,(R (R Z4582 u96 96) u126 126),Z383,Z383⟩,⟨Z1299,Z5250,Z1299,Z1299⟩,⟨Z2178,(R Z6775 u16 16),Z2178,Z2178⟩,Z3353⟩,⟨⟨Z592,Z4838,Z592,Z592⟩,⟨Z1504,(R Z5403 u112 112),Z1504,Z1504⟩,⟨(R u109 Z2326 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z941 23),(R Z5013 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1869,Z5681,Z1869,Z1869⟩,⟨(R Z2678 u124 124),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z283,(R Z4332 u96 96),Z283,Z283⟩,⟨Z1131,(R Z5141 u78 78),Z1131,Z1131⟩,⟨Z2017,(R Z6186 u88 88),Z2017,Z2017⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7656 u30 30) u88 88) u94 94),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4734,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,(R (R Z5275 u96 96) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R Z6821 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434⟩,⟨⟨(R u109 Z659 109),(R (R Z4863 u96 96) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1580 23),(R Z5454 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7065 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3733⟩⟩,⟨⟨⟨Z172,(R Z4128 u78 78),Z172,Z172⟩,⟨(R u28 Z994 28),(R Z5060 u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1889,Z5726,Z1889,Z1889⟩,⟨Z2754,(R Z7411 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u23 Z317 23),Z4480,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1158 23),(R Z5166 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2049,(R (R Z6366 u30 30) u94 94),Z2049,Z2049⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7770 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z489,(R Z4759 u78 78),Z489,Z489⟩,⟨(R Z1407 u92 92),(R Z5322 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6885 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3493⟩,⟨⟨Z750,(R Z4915 u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5501 u112 112) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7114 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35578 ok35578)
