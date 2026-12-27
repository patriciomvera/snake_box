import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (node (lf 1062946280693858444) (lf 1004417077253636134) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728667) (lf 141304224686273)) (node (node (lf 2885787659) (lf 13423181896) (lf 2885787659) (lf 2885787659)) (node (lf 855784546461073558) (lf 1099005867393450088) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449944167) (lf 3424567)) (node (node (lf 14295408773) (lf 138552290541646) (lf 14295408773) (lf 14295408773)) (node (lf 8412670170696942895236) (lf 96767761154096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298226494919463764140) (lf 3441023)) (node (node (lf 352291) (lf 1044957718492545036) (lf 352291) (lf 352291)) (lf 7583965263) (lf 16443547861) (lf 1116999922857476160))) (node (node (node (lf 1335435) (lf 9371900836136794882072) (lf 1335435) (lf 1335435)) (node (lf 16040583335) (lf 1004417077522071594) (lf 16040583335) (lf 16040583335)) (lf 141302345375905) (lf 3260675)) (node (node (lf 13758734477) (lf 1117004869317623884) (lf 13758734477) (lf 13758734477)) (node (lf 21207416893) (lf 140748226887688) (lf 21207416893) (lf 21207416893)) (lf 136905372803303) (lf 3547567)) (node (node (lf 88520954929289) (lf 9150539929242110165056) (lf 88520954929289) (lf 88520954929289)) (node (lf 128107132035209) (lf 1071971071261786192) (lf 128107132035209) (lf 128107132035209)) (lf 17114718415) (lf 107213927727134)) (node (node (lf 1368103) (lf 1071979316391034894) (lf 1368103) (lf 1368103)) (lf 132506252353737) (lf 1153058410315284712) (lf 1117009266760155220))) (node (node (node (lf 13221568645) (lf 7084369466302363254814) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 1004417077924724784) (lf 12953460909) (lf 12953460909)) (lf 1925351) (lf 3195157)) (node (node (lf 3288457229) (lf 112162400469046) (lf 3288457229) (lf 3288457229)) (node (lf 1144019871287656606) (lf 8707800026287440527368) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7449976939) (lf 3473761)) (node (node (lf 10403094669) (lf 9150539936938691559502) (lf 10403094669) (lf 10403094669)) (node (lf 100344237589254090412032012) (lf 140749299974192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419363561) (lf 131952939393136)) (node (node (lf 15637815463) (lf 116010289201200) (lf 15637815463) (lf 15637815463)) (lf 134154714497172) (lf 141304224768237) (lf 7526983234382605828120))) (node (node (node (lf 11208351879) (lf 8855355976573503766558) (lf 11208351879) (lf 11208351879)) (node (lf 11946721428) (lf 17181696060) (lf 11946721428) (lf 11946721428)) (lf 7315693637) (lf 3326245)) (node (node (lf 12013723795) (lf 113263120072776) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 8781505939988143390732) (lf 1663171) (lf 1663171)) (lf 13429788191944845590604) (lf 3457393)) (node (node (lf 8191210140627843104918) (lf 1044957718224109576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12322920481182758551566) (lf 1062963868517138492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9224480056519836713138) (lf 14228414548)) (node (node (lf 1342130965958639626) (lf 122606552842276) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 794697) (lf 9445881521099733975230) (lf 1116987275789402136)))) (node (node (node (node (lf 155655) (lf 9150485864056349065240) (lf 155655) (lf 155655)) (node (lf 12819243175) (lf 140752454991910) (lf 12819243175) (lf 12819243175)) (lf 1126021966727823514) (lf 141303956119745)) (node (node (lf 11476770955) (lf 15033794656) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 7674476113383164837896) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16577798375) (lf 3277113)) (node (node (lf 10671562903) (lf 136353669906516) (lf 10671562903) (lf 10671562903)) (node (lf 13490512007) (lf 140749300826160) (lf 13490512007) (lf 13490512007)) (lf 69826572574799) (lf 878288798956634136)) (node (node (lf 1400995) (lf 122606285078542) (lf 1400995) (lf 1400995)) (lf 7583965261) (lf 16712130791) (lf 954873085252239432))) (node (node (node (lf 1089541) (lf 9298275989428408090648) (lf 1089541) (lf 1089541)) (node (lf 1071961176731369638) (lf 1071972721200316458) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1153045214564843680) (lf 3326211)) (node (node (lf 2080497671) (lf 1117005968829251662) (lf 2080497671) (lf 2080497671)) (node (lf 69823350956087) (lf 7231916385199915925512) (lf 69823350956087) (lf 69823350956087)) (lf 15638257865) (lf 3293509)) (node (node (lf 84122707067016) (lf 9298077857433082495048) (lf 84122707067016) (lf 84122707067016)) (node (lf 1044949476249747592) (lf 1099008062188847212) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856913457) (lf 918841536971112478)) (node (node (lf 10847144912192639614982) (lf 1004399483859370004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1080987069898670284) (lf 140754200461544) (lf 1135030264486920288))) (node (node (node (lf 11074183301) (lf 112160789856286) (lf 11074183301) (lf 11074183301)) (node (lf 1378131176212152338) (lf 1099000916437008432) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1990891) (lf 3375385)) (node (node (lf 5436219407) (lf 131953610063926) (lf 5436219407) (lf 5436219407)) (node (lf 35738356228145) (lf 1153049057083326472) (lf 35738356228145) (lf 35738356228145)) (lf 16846266603) (lf 3178857)) (node (node (lf 10738679948) (lf 9298276022413756923988) (lf 10738679948) (lf 10738679948)) (node (lf 114912724033677) (lf 7674701315354766327856) (lf 114912724033677) (lf 114912724033677)) (lf 141303419347153) (lf 13087719478)) (node (node (lf 15637717129) (lf 122608298491966) (lf 15637717129) (lf 15637717129)) (lf 1728663) (lf 139105000128748) (lf 8855148807692109463576))) (node (node (node (lf 1122313) (lf 9298113863140357341214) (lf 1122313) (lf 1122313)) (node (lf 16375906452) (lf 1071979319612260414) (lf 16375906452) (lf 16375906452)) (lf 6778560549) (lf 3162411)) (node (node (lf 1243039678052057092) (lf 136352864600136) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 97926681079912863791333380) (lf 140748226936846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307900154029) (lf 3277173)) (node (node (lf 10805829785) (lf 1004380791624548364) (lf 10805829785) (lf 10805829785)) (node (lf 8781650092566125297862) (lf 8781587032269226901566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13724936101522781798484) (lf 15033172035)) (node (node (lf 97318390292645) (lf 1004417077119418404) (lf 97318390292645) (lf 97318390292645)) (lf 598041) (lf 141304359002361) (lf 7379517368183718068248)))) (node (node (node (node (lf 1138821) (lf 9371864807339775852568) (lf 1138821) (lf 1138821)) (node (lf 16040468623) (lf 116009885696042) (lf 16040468623) (lf 16040468623)) (lf 8389369941) (lf 9482770506747171569856)) (node (node (lf 13624500363) (lf 17047060606) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136281) (lf 1152999579059339272) (lf 66524279136281) (lf 66524279136281)) (lf 16577781927) (lf 3244349)) (node (node (lf 12282159251) (lf 136354475212896) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 17181179960) (lf 1646665) (lf 1646665)) (lf 16175194343) (lf 927831143637172248)) (node (node (lf 160535408844834) (lf 1004396184921784334) (lf 160535408844834) (lf 160535408844834)) (lf 114912858317001) (lf 17114783975) (lf 1117002671837872200))) (node (node (node (lf 2483134469) (lf 918828892587393054) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 140751649718314) (lf 1450033) (lf 1450033)) (lf 876647) (lf 3178765)) (node (node (lf 113810124955787) (lf 1144030865128407124) (lf 113810124955787) (lf 113810124955787)) (node (lf 106115691372703) (lf 936823494652919816) (lf 106115691372703) (lf 106115691372703)) (lf 16712016101) (lf 3490125)) (node (node (lf 2080595987) (lf 8265096218100487585864) (lf 2080595987) (lf 2080595987)) (node (lf 13758980235) (lf 7010555471708161441828) (lf 13758980235) (lf 13758980235)) (lf 62129454063665) (lf 1135014319085289502)) (node (node (lf 12282290311) (lf 1044957719029415956) (lf 12282290311) (lf 12282290311)) (lf 1728707) (lf 16980599019) (lf 1135039060579942512))) (node (node (node (lf 1105927) (lf 131951999451166) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 122608297689144) (lf 12282388627) (lf 12282388627)) (lf 1990819) (lf 3473695)) (node (node (lf 1225023080049508360) (lf 112163071557696) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 141300197744801) (lf 7010429357724455305228) (lf 141300197744801) (lf 141300197744801)) (lf 16040943819) (lf 3342697)) (node (node (lf 34636696870927) (lf 1004392885984198664) (lf 34636696870927) (lf 34636696870927)) (node (lf 936861435992506508) (lf 8707800048277673082928) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445818464107210014896) (lf 12886237248)) (node (node (lf 1044931881714614408) (lf 130856044986478) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 2023623) (lf 210015244730430) (lf 819749700382408728))) (node (node (node (lf 10268778631) (lf 12215222326) (lf 10268778631) (lf 10268778631)) (node (lf 34638441930791) (lf 1099000917779185732) (lf 34638441930791) (lf 34638441930791)) (lf 15638241445) (lf 3178801)) (node (node (lf 1220755) (lf 123158993305676) (lf 1220755) (lf 1220755)) (node (lf 125907840344261) (lf 936838893184614436) (lf 125907840344261) (lf 125907840344261)) (lf 132507057627309) (lf 3187075)) (node (node (lf 123708011454623) (lf 950352989259120652) (lf 123708011454623) (lf 123708011454623)) (node (lf 8781650092016033906830) (lf 1153035866970128452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549) (lf 16644595832)) (node (node (lf 97318390243469) (lf 1099000915631702052) (lf 97318390243469) (lf 97318390243469)) (lf 1007691) (lf 141304358969569) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 9298086838244058185752) (lf 1204359) (lf 1204359)) (node (lf 12819193999) (lf 950363986388828202) (lf 12819193999) (lf 12819193999)) (lf 2089183) (lf 3187075)) (node (node (lf 11610988683) (lf 1117002670294368328) (lf 11610988683) (lf 11610988683)) (node (lf 11511308769138242404376) (lf 855771899257929736) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 66528037642313) (lf 3375425)) (node (node (lf 6715326495144419672198) (lf 138555109113976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 128106595147913) (lf 1044939577892864062) (lf 128106595147913) (lf 128106595147913)) (lf 17114718443) (lf 1116982327987077144)) (node (node (lf 1351813) (lf 1004407180038225934) (lf 1351813) (lf 1351813)) (lf 132506252353743) (lf 2039929) (lf 1080976073842098252))) (node (node (node (lf 4630814725) (lf 1116987276192055326) (lf 4630814725) (lf 4630814725)) (node (lf 12953460909) (lf 1004407182319927344) (lf 12953460909) (lf 12953460909)) (lf 1925349) (lf 3440913)) (node (node (lf 13892706439) (lf 1144050656337707128) (lf 13892706439) (lf 13892706439)) (node (lf 12819292319) (lf 7674701293364533772296) (lf 12819292319) (lf 12819292319)) (lf 16175145161) (lf 3391835)) (node (node (lf 1269899) (lf 8265069198701746569292) (lf 1269899) (lf 1269899)) (node (lf 59928820162629) (lf 7674701309857208188966) (lf 59928820162629) (lf 59928820162629)) (lf 13577312604388730732592) (lf 1597612)) (node (node (lf 11879637157) (lf 116009618112550) (lf 11879637157) (lf 11879637157)) (lf 64327135043605) (lf 2072701) (lf 774706007527112728))) (node (node (node (lf 10134560903) (lf 8265042151815214858270) (lf 10134560903) (lf 10134560903)) (node (lf 12013838485) (lf 17181696056) (lf 12013838485) (lf 12013838485)) (lf 7315726437) (lf 3195173)) (node (node (lf 1204243) (lf 136352327729216) (lf 1204243) (lf 1204243)) (node (lf 140750441808032) (lf 1153018271025725452) (lf 140750441808032) (lf 140750441808032)) (lf 62129722712141) (lf 3342701)) (node (node (lf 157234323775502) (lf 122604673794056) (lf 157234323775502) (lf 157234323775502)) (node (lf 1695823) (lf 936853181466918968) (lf 1695823) (lf 1695823)) (lf 7852679219) (lf 13691543628)) (node (node (lf 163830118498314) (lf 950352990869733412) (lf 163830118498314) (lf 163830118498314)) (lf 794709) (lf 141304358985967) (lf 927836091439497240))) (node (node (node (lf 13490135177) (lf 1116992774689718326) (lf 13490135177) (lf 13490135177)) (node (lf 1396149973103861798) (lf 140751650029648) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16443547845) (lf 3162419)) (node (node (lf 14295441557) (lf 116562057658446) (lf 14295441557) (lf 14295441557)) (node (lf 125908377182341) (lf 1062940782262845478) (lf 125908377182341) (lf 125908377182341)) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 123708011454617) (lf 950363984375562252) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465229) (lf 1153055660864077932) (lf 5436465229) (lf 5436465229)) (lf 16712114405) (lf 918841539252813888)) (node (node (lf 792728653582860428) (lf 1004399485067329574) (lf 792728653582860428) (lf 792728653582860428)) (lf 2056415) (lf 141304224751857) (lf 123155503644696))))) (node (node (node (node (node (lf 90117) (lf 7527172385566955733016) (lf 90117) (lf 90117)) (node (lf 11879669927) (lf 1044957720237375526) (lf 11879669927) (lf 11879669927)) (lf 2056395) (lf 141304224555201)) (node (node (lf 2885804043) (lf 13691617356) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161190) (lf 1071986468652433516) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047274535) (lf 3506487)) (node (node (lf 1745045) (lf 139651802185806) (lf 1745045) (lf 1745045)) (node (lf 8412670172895966150788) (lf 855780696961564720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298240007367613317292) (lf 3473791)) (node (node (lf 417827) (lf 1071979316256817164) (lf 417827) (lf 417827)) (lf 5436448841) (lf 9298276040563618513108) (lf 1135014321366990912))) (node (node (node (lf 1597579) (lf 9150593950447406153752) (lf 1597579) (lf 1597579)) (node (lf 16040386703) (lf 1044951123436044330) (lf 16040386703) (lf 16040386703)) (lf 140752589668560) (lf 3285391)) (node (node (lf 918828891447050372) (lf 1135019267827138636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 173731159212093) (lf 7674584199774221926408) (lf 173731159212093) (lf 173731159212093)) (lf 16175145191) (lf 3178821)) (node (node (lf 88520954912905) (lf 7600977402648716738632) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044949476249747652) (lf 140751448309840) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9372026984762366017742) (lf 10940039198)) (node (node (lf 1324087979878400006) (lf 140752454795278) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 8855446076609906966728) (lf 140754200477940) (lf 1117009268907638868))) (node (node (node (lf 10000375941) (lf 7822239229252087496734) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 1044957720908464176) (lf 132504104607917) (lf 132504104607917)) (lf 1990887) (lf 3277077)) (node (node (lf 5435940877) (lf 113261912113206) (lf 5435940877) (lf 5435940877)) (node (lf 1581121) (lf 8781587002582412951560) (lf 1581121) (lf 1581121)) (lf 7315742763) (lf 3490145)) (node (node (lf 10805747853) (lf 8855446074954330406990) (lf 10805747853) (lf 10805747853)) (node (lf 100344827939109294114947084) (lf 936845484885508144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419363537) (lf 131954482970736)) (node (node (lf 15637733513) (lf 122607358967856) (lf 15637733513) (lf 15637733513)) (lf 1098995421161226388) (lf 141304224719085) (lf 7600770210677578252312))) (node (node (node (lf 13355835527) (lf 9150503881753393463326) (lf 13355835527) (lf 13355835527)) (node (lf 16376021156) (lf 950373883335802942) (lf 16376021156) (lf 16376021156)) (lf 7315693605) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 792721504877281294) (lf 1613893) (lf 1613893)) (lf 13429788193594314358860) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 1062972116733624328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1504262754050629646) (lf 140753326932028) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 2007157) (lf 14228676692)) (node (node (lf 11611234443) (lf 1004407181514620964) (lf 11611234443) (lf 11611234443)) (lf 991329) (lf 9445881521099197104318) (lf 1135001674298916888)))) (node (node (node (node (lf 155659) (lf 8855355973274968883224) (lf 155659) (lf 155659)) (node (lf 16040468647) (lf 950356289807319082) (lf 16040468647) (lf 16040468647)) (lf 6510321749) (lf 141303419248833)) (node (node (lf 13624254603) (lf 16107536496) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1152998479547695112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257863) (lf 3309881)) (node (node (lf 10268893319) (lf 138552693194836) (lf 10268893319) (lf 10268893319)) (node (lf 15503843527) (lf 10737909816) (lf 15503843527) (lf 15503843527)) (lf 13503521126143666995278) (lf 10939990040)) (node (node (lf 1466531) (lf 1004392886386851854) (lf 1466531) (lf 1466531)) (lf 6510223433) (lf 16712130743) (lf 1008916280780783688))) (node (node (node (lf 1409359877) (lf 9372062965723380514840) (lf 1409359877) (lf 1409359877)) (node (lf 1071953479747289230) (lf 1071979318270083114) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 843877) (lf 3350935)) (node (node (lf 5301854223) (lf 1135020367338766414) (lf 5301854223) (lf 5301854223)) (node (lf 69823350956063) (lf 7674638242969750470664) (lf 69823350956063) (lf 69823350956063)) (lf 136905372803301) (lf 3342661)) (node (node (lf 87971199107208) (lf 8265069196502723313736) (lf 87971199107208) (lf 87971199107208)) (node (lf 1663051) (lf 140753327358060) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 1008895937332641822)) (node (node (lf 1499303) (lf 1004407180440879124) (lf 1499303) (lf 1499303)) (lf 1080987069898670280) (lf 8523849851) (lf 1144037461594194016))) (node (node (node (lf 13221666949) (lf 113260301500446) (lf 13221666949) (lf 13221666949)) (node (lf 1378164161762451490) (lf 140752455073840) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 1925315) (lf 3424537)) (node (node (lf 3288440841) (lf 136351656640566) (lf 3288440841) (lf 3288440841)) (node (lf 35738222010417) (lf 1153051256106614792) (lf 35738222010417) (lf 35738222010417)) (lf 15906726091) (lf 3211625)) (node (node (lf 10335977612) (lf 1004379691844468744) (lf 10335977612) (lf 10335977612)) (node (lf 130306155323533) (lf 8560145030894435418160) (lf 130306155323533) (lf 130306155323533)) (lf 141303419347121) (lf 900827140072210486)) (node (node (lf 15637815433) (lf 116011631378500) (lf 15637815433) (lf 15637815433)) (lf 1827015) (lf 140754468897004) (lf 9150296712871999160344))) (node (node (node (lf 1677795333) (lf 8855446048566051340318) (lf 1677795333) (lf 1677795333)) (node (lf 1499191) (lf 140752455188542) (lf 1499191) (lf 1499191)) (lf 15906709733) (lf 3195179)) (node (node (lf 1243039678253408260) (lf 138551887888456) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 97926681115941660810297348) (lf 1153018271159943182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091621) (lf 3342709)) (node (node (lf 12953329823) (lf 1004384090159480844) (lf 12953329823) (lf 12953329823)) (node (lf 8191291231262545068174) (lf 1153035866567475262) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724936103172250566740) (lf 15033983072)) (node (node (lf 97318390292621) (lf 1044957720103157796) (lf 97318390292621) (lf 97318390292621)) (lf 991257) (lf 141304359002337) (lf 7527091320773662916632)))) (node (node (node (node (lf 1335429) (lf 7822347312344609701912) (lf 1335429) (lf 1335429)) (node (lf 12819194023) (lf 122606955462698) (lf 12819194023) (lf 12819194023)) (lf 8389369933) (lf 9482770506746634698944)) (node (node (lf 7453250302387237781643) (lf 954868685662224448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023577) (lf 7674512142180183867400) (lf 66524816023577) (lf 66524816023577)) (lf 15503777959) (lf 3277117)) (node (node (lf 10671546503) (lf 138553498501216) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874309) (lf 104464342564924) (lf 57729796874309) (lf 57729796874309)) (lf 17114734831) (lf 927848735823216664)) (node (node (lf 1315106069256880132) (lf 1004399483456716814) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 123709085573325) (lf 17114783927) (lf 1135017070347386952))) (node (node (node (lf 4630618117) (lf 927836091842150430) (lf 4630618117) (lf 4630618117)) (node (lf 7583834161) (lf 140752455024682) (lf 7583834161) (lf 7583834161)) (lf 942183) (lf 3293453)) (node (node (lf 13892706443) (lf 1117024660526923888) (lf 13892706443) (lf 13892706443)) (node (lf 140200686117047) (lf 882780298319200264) (lf 140200686117047) (lf 140200686117047)) (lf 15638241481) (lf 3359055)) (node (node (lf 2080595979) (lf 9150539933640156676168) (lf 2080595979) (lf 2080595979)) (node (lf 15772278987) (lf 7674701308757696561188) (lf 15772278987) (lf 15772278987)) (lf 13577312605488510992464) (lf 100067102187574)) (node (node (lf 15503646887) (lf 1062972117538930708) (lf 15503646887) (lf 15503646887)) (lf 1990867) (lf 17114816755) (lf 1135043456478969976))) (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 122609505796152) (lf 16308953267) (lf 16308953267)) (lf 1597603) (lf 3490079)) (node (node (lf 1225023082331226124) (lf 113262583201856) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 141300197630113) (lf 140748226920460) (lf 141300197630113) (lf 141300197630113)) (lf 16040943787) (lf 3195245)) (node (node (lf 157232243359758) (lf 950352988990685192) (lf 157232243359758) (lf 157232243359758)) (node (lf 1062963875027697804) (lf 1153035865627951152) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8892402629997261095088) (lf 13087801408)) (node (node (lf 127554490237064) (lf 130856850292846) (lf 127554490237064) (lf 127554490237064)) (lf 1630359) (lf 1720444884832075838) (lf 11543969816))) (node (node (node (lf 110511187370119) (lf 918834391085056054) (lf 110511187370119) (lf 110511187370119)) (node (lf 34638307680295) (lf 1062972121565462608) (lf 34638307680295) (lf 34638307680295)) (lf 16443613413) (lf 3211569)) (node (node (lf 14295408787) (lf 136353133035596) (lf 14295408787) (lf 14295408787)) (node (lf 112713432342661) (lf 1062939682751217700) (lf 112713432342661) (lf 112713432342661)) (lf 139104127590573) (lf 3219847)) (node (node (lf 12953329817) (lf 1004399483322499084) (lf 12953329817) (lf 12953329817)) (node (lf 1712209) (lf 1153055658179723332) (lf 1712209) (lf 1712209)) (lf 139104933028069) (lf 16913031292)) (node (node (lf 130304007577765) (lf 140752454975524) (lf 130304007577765) (lf 130304007577765)) (lf 614427) (lf 141304358969537) (lf 112160387203096)))) (node (node (node (node (lf 1335431) (lf 8265096191712208519192) (lf 1335431) (lf 1335431)) (node (lf 16040583339) (lf 950367284923760682) (lf 16040583339) (lf 16040583339)) (lf 1826975) (lf 3219847)) (node (node (lf 13758472331) (lf 1144024268058640456) (lf 13758472331) (lf 13758472331)) (node (lf 1405189058732695576) (lf 882793497022201864) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 13282196226605860044900) (lf 3408193)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (node (lf 128107132035269) (lf 1062953976402378814) (lf 128107132035269) (lf 128107132035269)) (lf 140203773452495) (lf 1116999920173121560)) (node (node (lf 1876133) (lf 1004417075643023374) (lf 1876133) (lf 1876133)) (lf 123709085556937) (lf 66528306077753) (lf 1144026468625399884))) (node (node (node (lf 9463472261) (lf 1135001674701570078) (lf 9463472261) (lf 9463472261)) (node (lf 16174686381) (lf 950367285326413872) (lf 16174686381) (lf 16174686381)) (lf 1990885) (lf 3457297)) (node (node (lf 13892837519) (lf 1144052855360962684) (lf 13892837519) (lf 13892837519)) (node (lf 17114325175) (lf 1153025967338799112) (lf 17114325175) (lf 17114325175)) (lf 16712016073) (lf 3318163)) (node (node (lf 10671579283) (lf 8855365009061525962828) (lf 10671579283) (lf 10671579283)) (node (lf 44535388872717) (lf 8707800042780114944038) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107241) (lf 107215270019136)) (node (node (lf 11208532105) (lf 122606687879206) (lf 11208532105) (lf 11208532105)) (lf 134704470204565) (lf 68727329366077) (lf 6715326495137909162008))) (node (node (node (lf 11208302727) (lf 9150485867354883948574) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 122608297689148) (lf 16443138213) (lf 16443138213)) (lf 7852597349) (lf 3227941)) (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 7231979437793722482700) (lf 565315) (lf 565315)) (lf 68727060930637) (lf 3162479)) (node (node (lf 1288063580369010702) (lf 1004407179635572744) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 61028331806735) (lf 140750642249784) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515) (lf 13691805772)) (node (node (lf 163834346430498) (lf 1004396186398179364) (lf 163834346430498) (lf 163834346430498)) (lf 696393) (lf 141304358887615) (lf 954857689203769368))) (node (node (node (lf 900803497552822404) (lf 1135007173199233078) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841255) (lf 140752455336016) (lf 105015642841255) (lf 105015642841255)) (lf 16443547813) (lf 3195187)) (node (node (lf 10268876933) (lf 123159127523406) (lf 10268876933) (lf 10268876933)) (node (lf 8412670172896167502018) (lf 936842191719497770) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007368016167084) (lf 3359103)) (node (node (lf 1008911880453079192) (lf 1004407179904008204) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 5436465225) (lf 16712114389) (lf 954870336271843392)) (node (node (lf 1062946280693907620) (lf 122606687027238) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1826971) (lf 141304224751841) (lf 131951596797976))))) (node (node (node (node (node (lf 155653) (lf 7600959361861928157208) (lf 155653) (lf 155653)) (node (lf 12819243179) (lf 1062972118746890278) (lf 12819243179) (lf 12819243179)) (lf 1663131) (lf 141303956250849)) (node (node (lf 9597722763) (lf 13825835086) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161174) (lf 1099008066416705644) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7449927719) (lf 3211577)) (node (node (lf 14295408773) (lf 123159530176596) (lf 14295408773) (lf 14295408773)) (node (lf 13893181639) (lf 936845490254381104) (lf 13893181639) (lf 13893181639)) (lf 1957999) (lf 3506559)) (node (node (lf 1351843) (lf 1099000914021089292) (lf 1351843) (lf 1351843)) (lf 62128917192781) (lf 16712130803) (lf 918844288233209928))) (node (node (node (lf 1597587) (lf 9371954879332323426328) (lf 1597587) (lf 1597587)) (node (lf 16040583311) (lf 1044957720505810986) (lf 16040583311) (lf 16040583311)) (lf 123709957996704) (lf 3293443)) (node (node (lf 1171471) (lf 1144026467081896012) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 7674593206973476683784) (lf 1564735) (lf 1564735)) (lf 136904835915977) (lf 3195205)) (node (node (lf 720660063086346376) (lf 8265060189303468556360) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 936859236700815496) (lf 1062977066146562152) (lf 936859236700815496) (lf 936859236700815496)) (lf 1974385) (lf 13087522846)) (node (node (lf 1324114369164140578) (lf 950352989795991572) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1008921229322191048) (lf 136905708437736) (lf 1080987068958376032))) (node (node (node (lf 11074117765) (lf 105563719991326) (lf 11074117765) (lf 11074117765)) (node (lf 16174817457) (lf 1062972119417978928) (lf 16174817457) (lf 16174817457)) (lf 1892547) (lf 3293461)) (node (node (lf 3288457225) (lf 116560447045686) (lf 3288457225) (lf 3288457225)) (node (lf 35738356260921) (lf 9002947931467330224136) (lf 35738356260921) (lf 35738356260921)) (lf 7449960491) (lf 3514795)) (node (node (lf 87971266199692) (lf 9150593983432754987092) (lf 87971266199692) (lf 87971266199692)) (node (lf 112713566560397) (lf 140749300006960) (lf 112713566560397) (lf 112713566560397)) (lf 141303419347177) (lf 136352529481848)) (node (node (lf 11879620745) (lf 14966587448) (lf 11879620745) (lf 11879620745)) (lf 1728711) (lf 140754468946164) (lf 7822131139562495524888))) (node (node (node (lf 13356032135) (lf 9150512888952648220702) (lf 13356032135) (lf 13356032135)) (node (lf 16376021140) (lf 1004417078864248894) (lf 16376021140) (lf 16376021140)) (lf 7852564549) (lf 3211559)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 936836692953399310) (lf 46734412161093) (lf 46734412161093)) (lf 132507057873069) (lf 3178869)) (node (node (lf 8191210140627843072142) (lf 1071979315988381704) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 131405666967755) (lf 7674728344649111994430) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867093) (lf 15033172003)) (node (node (lf 15772000427) (lf 1004410480049553444) (lf 15772000427) (lf 15772000427)) (lf 794649) (lf 9445881518900173848766) (lf 1144008873553674264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150503878454858579992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819243151) (lf 1004399485335765034) (lf 12819243151) (lf 12819243151)) (lf 6510321741) (lf 9482770506747171700960)) (node (node (lf 10403045515) (lf 16644407416) (lf 10403045515) (lf 10403045515)) (node (lf 35737953558553) (lf 720654014831771656) (lf 35737953558553) (lf 35737953558553)) (lf 15638257831) (lf 3178813)) (node (node (lf 12282175639) (lf 139652204838996) (lf 12282175639) (lf 12282175639)) (node (lf 13893165191) (lf 104464342564920) (lf 13893165191) (lf 13893165191)) (lf 140203907735787) (lf 13087473688)) (node (node (lf 1351717) (lf 1004393985898496014) (lf 1351717) (lf 1351717)) (lf 7583965257) (lf 17114783987) (lf 1080973874818842696))) (node (node (node (lf 2483101701) (lf 819749700785061918) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731369614) (lf 1098994318964588586) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 876645) (lf 3178761)) (node (node (lf 9961593097067773902854) (lf 1144027566593523790) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 69823216672799) (lf 1153018270757289992) (lf 69823216672799) (lf 69823216672799)) (lf 16175145189) (lf 3375437)) (node (node (lf 87971199090824) (lf 8855365006862502707272) (lf 87971199090824) (lf 87971199090824)) (node (lf 5302231115) (lf 1099009161700474990) (lf 5302231115) (lf 5302231115)) (lf 62129722695729) (lf 1008913529518686238)) (node (node (lf 1368199) (lf 1004410478975811604) (lf 1368199) (lf 1368199)) (lf 1080987069898653896) (lf 17114833147) (lf 1144037463741677664))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (node (lf 11289920813158002606098) (lf 1004410480989077554) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925283) (lf 3473689)) (node (node (lf 5436219405) (lf 139650191573046) (lf 5436219405) (lf 5436219405)) (node (lf 1441187619047702576) (lf 1153055654153191432) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906726059) (lf 3228009)) (node (node (lf 10738630796) (lf 1004380791356112904) (lf 10738630796) (lf 10738630796)) (node (lf 130305886822541) (lf 8781505959779352690736) (lf 130305886822541) (lf 130305886822541)) (lf 141303419314385) (lf 1116999922186387510)) (node (node (lf 96768164659336) (lf 116012436684880) (lf 96768164659336) (lf 96768164659336)) (lf 2023647) (lf 2089087) (lf 9297870665461944008728))) (node (node (node (lf 4899151881) (lf 9150666011339979096094) (lf 4899151881) (lf 4899151881)) (node (lf 34638441930803) (lf 950373883738456132) (lf 34638441930803) (lf 34638441930803)) (lf 16443580645) (lf 3244331)) (node (node (lf 10268876947) (lf 139651399532616) (lf 10268876947) (lf 10268876947)) (node (lf 97926681115943859833552900) (lf 936826793187803150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057823917) (lf 3252619)) (node (node (lf 15100813471) (lf 1004392886252634124) (lf 15100813471) (lf 15100813471)) (node (lf 8781650092566125297806) (lf 1153049060707205182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104933028083) (lf 16107724912)) (node (node (lf 130304007577771) (lf 1062972118612672548) (lf 130304007577771) (lf 130304007577771)) (lf 761931) (lf 141304359002305) (lf 9150404799263056248856)))) (node (node (node (node (lf 1597573) (lf 8855364980474223640600) (lf 1597573) (lf 1597573)) (node (lf 11476983951) (lf 116009885728810) (lf 11476983951) (lf 11476983951)) (lf 1843423) (lf 9482770504547611443392)) (node (node (lf 1155085) (lf 1080969475228827712) (lf 1155085) (lf 1155085)) (node (lf 1405158271937331224) (lf 792721504474628104) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 9076870068535266164902) (lf 3326269)) (node (node (lf 12282224791) (lf 139653010145376) (lf 12282224791) (lf 12282224791)) (node (lf 7047028805) (lf 129753110380604) (lf 7047028805) (lf 7047028805)) (lf 16175194319) (lf 954852741401444376)) (node (node (lf 1315106069256880132) (lf 122605076414478) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 123709085573321) (lf 16577781943) (lf 1144024269602144328))) (node (node (node (lf 2483200005) (lf 954857689606422558) (lf 2483200005) (lf 2483200005)) (node (lf 167133284139057) (lf 122607358115888) (lf 167133284139057) (lf 167133284139057)) (lf 942187) (lf 3244303)) (node (node (lf 10671480967) (lf 1135039059036438640) (lf 10671480967) (lf 10671480967)) (node (lf 12953575583) (lf 936823494652952584) (lf 12953575583) (lf 12953575583)) (lf 136905372803273) (lf 3457359)) (node (node (lf 1302683) (lf 8855446071655795523656) (lf 1302683) (lf 1302683)) (node (lf 13893197963) (lf 7674638259462424887334) (lf 13893197963) (lf 13893197963)) (lf 13577312605488510795824) (lf 107214598930486)) (node (node (lf 12282290311) (lf 116009483894820) (lf 12282290311) (lf 12282290311)) (lf 1728659) (lf 17114816747) (lf 1135043458626453624))) (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 127558314950712) (lf 16308920467) (lf 16308920467)) (lf 8929278100447367282850) (lf 3522847)) (node (node (lf 1225023082331226120) (lf 116561118134336) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 106115624206496) (lf 7010501415318493364236) (lf 106115624206496) (lf 106115624206496)) (lf 15772246187) (lf 3260781)) (node (node (lf 157234323775514) (lf 1004396184519131144) (lf 157234323775514) (lf 157234323775514)) (node (lf 1062962225558880396) (lf 1153051258790969392) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445818464106941382832) (lf 13423108168)) (node (node (lf 127555161342088) (lf 17181696160) (lf 127555161342088) (lf 127555161342088)) (lf 2023575) (lf 210015244632126) (lf 900814493675225112))) (node (node (node (lf 13490004103) (lf 927841590339813430) (lf 13490004103) (lf 13490004103)) (node (lf 11437260579666835947558) (lf 1071972723750453328) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906676933) (lf 3244337)) (node (node (lf 10268876933) (lf 138552156323916) (lf 10268876933) (lf 10268876933)) (node (lf 117111478853765) (lf 792724804620124198) (lf 117111478853765) (lf 117111478853765)) (lf 130307497500845) (lf 3375485)) (node (node (lf 15100813465) (lf 122604942196748) (lf 15100813465) (lf 15100813465)) (node (lf 44535523156041) (lf 1153055658985029712) (lf 44535523156041) (lf 44535523156041)) (lf 139104933028053) (lf 17047249022)) (node (node (lf 130304007577741) (lf 950352991003951142) (lf 130304007577741) (lf 130304007577741)) (lf 1007643) (lf 141304358904033) (lf 113259898847256)))) (node (node (node (node (lf 1597575) (lf 9150539907251877609496) (lf 1597575) (lf 1597575)) (node (lf 16040419471) (lf 1004410480452206634) (lf 16040419471) (lf 16040419471)) (lf 1843297) (lf 3227907)) (node (node (lf 11610988677) (lf 927853684967718988) (lf 11610988677) (lf 11610988677)) (node (lf 21206925373) (lf 936836692550746120) (lf 21206925373) (lf 21206925373)) (lf 13282160193960349040712) (lf 3440961)) (node (node (lf 31337759285257) (lf 139654889193596) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455598217) (lf 1071961175657136190) (lf 114912455598217) (lf 114912455598217)) (lf 17114718439) (lf 1135014318682636312)) (node (node (lf 11611185285) (lf 1044957718626762766) (lf 11611185285) (lf 11611185285)) (lf 132505178579145) (lf 8121032761) (lf 1008922877850550356))) (node (node (node (lf 10000343173) (lf 1144008873956327454) (lf 10000343173) (lf 10000343173)) (node (lf 1581233) (lf 1004410480854859824) (lf 1581233) (lf 1581233)) (lf 1876163) (lf 3522833)) (node (node (lf 927828394254614662) (lf 105565330604086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 140200551833759) (lf 7674728314962298044424) (lf 140200551833759) (lf 140200551833759)) (lf 9150666052579048063176) (lf 3375457)) (node (node (lf 10671579275) (lf 8855446073854818779212) (lf 10671579275) (lf 10671579275)) (node (lf 59928551661581) (lf 8707800044979138199594) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363565) (lf 109962706837576)) (node (node (lf 15637733541) (lf 116009886548010) (lf 15637733541) (lf 15637733541)) (lf 134154714497220) (lf 14020088513050675347548) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 9298059819944828796958) (lf 13355786375) (lf 13355786375)) (node (lf 16443138197) (lf 122609505796156) (lf 16443138197) (lf 16443138197)) (lf 7047258149) (lf 3260709)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 7674701295563557027852) (lf 1614019) (lf 1614019)) (lf 13429788193594314408036) (lf 3285391)) (node (node (lf 105014166282383) (lf 950373879711924232) (lf 105014166282383) (lf 105014166282383)) (node (lf 1504262754050629706) (lf 1062963868517138488) (lf 1504262754050629706) (lf 1504262754050629706)) (lf 16577880243) (lf 13825761358)) (node (node (lf 1342130965958639626) (lf 1004399484933111844) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 991317) (lf 140204578824383) (lf 1008900884732313624))) (node (node (node (lf 1138699) (lf 1144014372453990454) (lf 1138699) (lf 1138699)) (node (lf 105015642841239) (lf 1062977070374420584) (lf 105015642841239) (lf 105015642841239)) (lf 15369543845) (lf 3227955)) (node (node (lf 14295441557) (lf 131955220676686) (lf 14295441557) (lf 14295441557)) (node (lf 7822338331541218279556) (lf 1062942981286101034) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8855504637150434525356) (lf 3383707)) (node (node (lf 303139) (lf 1004410478438940684) (lf 303139) (lf 303139)) (lf 62128917192783) (lf 16980549861) (lf 1008913531800387648)) (node (node (lf 1062946280693907596) (lf 122606687060006) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1728715) (lf 141304224751809) (lf 136349643374616))))) (node (node (node (node (node (lf 90119) (lf 7822320290746845429784) (lf 90119) (lf 90119)) (node (lf 11879669903) (lf 1071979318001647654) (lf 11879669903) (lf 11879669903)) (lf 2056347) (lf 141303956250817)) (node (node (lf 10403029131) (lf 14228488276) (lf 10403029131) (lf 10403029131)) (node (lf 1107986125593821334) (lf 140753327874156) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040927463) (lf 3227961)) (node (node (lf 10268893331) (lf 131955623329876) (lf 10268893331) (lf 10268893331)) (node (lf 15503794375) (lf 1062946279820984368) (lf 15503794375) (lf 15503794375)) (lf 69826572574823) (lf 3539327)) (node (node (lf 1368227) (lf 140752454778892) (lf 1368227) (lf 1368227)) (lf 6510223437) (lf 17114800375) (lf 954873083104755784))) (node (node (node (lf 7158066364012550996100) (lf 9150666008041444212760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780697633505422) (lf 1062965521945559082) (lf 855780697633505422) (lf 855780697633505422)) (lf 140752589668512) (lf 3318163)) (node (node (lf 2080497675) (lf 1080977171810222158) (lf 2080497675) (lf 2080497675)) (node (lf 35738356211743) (lf 7674611221371986198536) (lf 35738356211743) (lf 35738356211743)) (lf 16712016103) (lf 3260741)) (node (node (lf 87971199107220) (lf 8855355999663247949896) (lf 87971199107220) (lf 87971199107220)) (node (lf 1044945627757707400) (lf 1071986464424575084) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946225) (lf 900827138461597726)) (node (node (lf 1324114368157466630) (lf 1004396185324437524) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1080978823360118984) (lf 140754200477928) (lf 1117015865977405536))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1071979318672736304) (lf 1466419) (lf 1466419)) (lf 1892515) (lf 3326229)) (node (node (lf 5435940873) (lf 123157516910646) (lf 5435940873) (lf 5435940873)) (node (lf 35738356260913) (lf 1153035862943596552) (lf 35738356260913) (lf 35738356260913)) (lf 16040960235) (lf 3539297)) (node (node (lf 10738679956) (lf 9372026969911710318676) (lf 10738679956) (lf 10738679956)) (node (lf 130306155323589) (lf 7231979457584931782704) (lf 130306155323589) (lf 130306155323589)) (lf 132507057856721) (lf 12215148598)) (node (node (lf 15637815461) (lf 14966587452) (lf 15637815461) (lf 15637815461)) (lf 2023635) (lf 140754468946156) (lf 8264852997332330070040))) (node (node (node (lf 7305658333200028598407) (lf 8265096195010743402526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152365310100) (lf 1044957721847988286) (lf 134152365310100) (lf 134152365310100)) (lf 7852564517) (lf 3227943)) (node (node (lf 1243006692703223812) (lf 131954818023496) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 46734412128261) (lf 1062937482520002574) (lf 46734412128261) (lf 46734412128261)) (lf 139104127639725) (lf 3195253)) (node (node (lf 8191210140077751713934) (lf 1099000913752653832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 131405666967695) (lf 8560226103384309628990) (lf 131405666967695) (lf 131405666967695)) (lf 13724936103172250681444) (lf 15033720928)) (node (node (lf 1053936882281627786) (lf 950373881590972452) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 991305) (lf 9408965512754617893054) (lf 100065759117336)))) (node (node (node (node (lf 1106053) (lf 9298077831044803428376) (lf 1106053) (lf 1106053)) (node (lf 16040583345) (lf 950357389318963242) (lf 16040583345) (lf 16040583345)) (lf 8389402717) (lf 9482770506747171700928)) (node (node (lf 11476787339) (lf 16912842876) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 7674485120582419595272) (lf 66524816023607) (lf 66524816023607)) (lf 16040911015) (lf 3195197)) (node (node (lf 10671546515) (lf 131956428636256) (lf 10671546515) (lf 10671546515)) (node (lf 8486430125394151096454) (lf 129753110380600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194347) (lf 900809545872900120)) (node (node (lf 160531180961796) (lf 950352989393338382) (lf 160531180961796) (lf 160531180961796)) (lf 7584096337) (lf 16577880247) (lf 1117002669690388552))) (node (node (node (lf 1409392645) (lf 11544018974) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176731336846) (lf 1099000916034355242) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 942181) (lf 3293449)) (node (node (lf 10671480971) (lf 1008922876307046484) (lf 10671480971) (lf 10671480971)) (node (lf 12953575607) (lf 7674647250169005228040) (lf 12953575607) (lf 12953575607)) (lf 136904835899593) (lf 3391821)) (node (node (lf 1269787) (lf 9298086864632337252424) (lf 1269787) (lf 1269787)) (node (lf 13893214411) (lf 765702100633337892) (lf 13893214411) (lf 13893214411)) (lf 62129722499121) (lf 1134996726899245086)) (node (node (lf 1892519) (lf 1004417076045676564) (lf 1892519) (lf 1892519)) (lf 1745107) (lf 16980599027) (lf 1117024662070427760))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1378164161560985618) (lf 14965768248) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1990851) (lf 3359007)) (node (node (lf 5436219401) (lf 109964048269376) (lf 5436219401) (lf 5436219401)) (node (lf 1441187619047669808) (lf 1152999579327774732) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16846282987) (lf 3309929)) (node (node (lf 1302559) (lf 1004384089891045384) (lf 1302559) (lf 1302559)) (node (lf 1062963875027697860) (lf 1153025970023153712) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303419117745) (lf 1144021519950659638)) (node (node (lf 127555161342116) (lf 122609506451536) (lf 127555161342116) (lf 127555161342116)) (lf 1826967) (lf 210015244730478) (lf 9371657641756916432920))) (node (node (node (lf 9740205143286557491204) (lf 9372062969021915398174) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 1062972120760156228) (lf 31339772796967) (lf 31339772796967)) (lf 15638241477) (lf 3260715)) (node (node (lf 10268876947) (lf 116561923440716) (lf 10268876947) (lf 10268876947)) (node (lf 117111747322053) (lf 8707800029585975410702) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091565) (lf 3449251)) (node (node (lf 123705863954585) (lf 1004393985764278284) (lf 123705863954585) (lf 123705863954585)) (node (lf 8781650092566125265038) (lf 1153052359242137662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712114419) (lf 16644333688)) (node (node (lf 130303739125901) (lf 1071979317867429924) (lf 130303739125901) (lf 130303739125901)) (lf 761883) (lf 141304358969585) (lf 105563317338136)))) (node (node (node (node (lf 1138823) (lf 9150512885654113337368) (lf 1138823) (lf 1138823)) (node (lf 16040419495) (lf 122606955495466) (lf 16040419495) (lf 16040419495)) (lf 1827023) (lf 9482761497348356702400)) (node (node (lf 1207006482449645572) (lf 1080973873275338824) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1405189058732695606) (lf 87970057519112) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1908841) (lf 3350935)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 17181179964) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485263) (lf 954870333587488792)) (node (node (lf 1417381) (lf 122605076447246) (lf 1417381) (lf 1417381)) (lf 132505178595529) (lf 9372063017957968363702) (lf 1008918479804039244))) (node (node (node (lf 4630683653) (lf 1080958479173025822) (lf 4630683653) (lf 4630683653)) (node (lf 1450157) (lf 122607358148656) (lf 1450157) (lf 1450157)) (lf 1892581) (lf 3375377)) (node (node (lf 113810124955783) (lf 1135043457082949752) (lf 113810124955783) (lf 113810124955783)) (node (lf 17114341567) (lf 140746615652360) (lf 17114341567) (lf 17114341567)) (lf 16712081641) (lf 3539279)) (node (node (lf 1269907) (lf 9372026963314640552008) (lf 1269907) (lf 1269907)) (node (lf 1679437) (lf 1153018272770555942) (lf 1679437) (lf 1679437)) (lf 13577312605488242360368) (lf 1409187)) (node (node (lf 15503646887) (lf 122606553661476) (lf 15503646887) (lf 15503646887)) (lf 1744981) (lf 1144052860663513322) (lf 1144052856904466556))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177395601554) (lf 130856849883192) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1876069) (lf 3178789)) (node (node (lf 1225023082331209736) (lf 123158187999296) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 140750441922736) (lf 7010555458514021908492) (lf 140750441922736) (lf 140750441922736)) (lf 1941613) (lf 3309933)) (node (node (lf 1288063580369010702) (lf 1004399483054063624) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1062963875027648652) (lf 1153055656837546032) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9445818463007429755056) (lf 13423370312)) (node (node (lf 127555161325704) (lf 1004393987374891044) (lf 127555161325704) (lf 127555161325704)) (lf 1108007568218308758) (lf 141304358985975) (lf 918828892184739864))) (node (node (node (lf 10268778629) (lf 1080963977670688822) (lf 10268778629) (lf 10268778629)) (node (lf 1396149973103861810) (lf 1071979320820219984) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 15906676901) (lf 3260721)) (node (node (lf 1253525) (lf 139651667968076) (lf 1253525) (lf 1253525)) (node (lf 117111747289221) (lf 936839992696242214) (lf 117111747289221) (lf 117111747289221)) (lf 139104127393965) (lf 3391869)) (node (node (lf 15101075617) (lf 122604942229516) (lf 15101075617) (lf 15101075617)) (node (lf 62127843434573) (lf 1153055660595642472) (lf 62127843434573) (lf 62127843434573)) (lf 16980582645) (lf 900827140743299136)) (node (node (lf 130303739076749) (lf 1004396186532397094) (lf 130303739076749) (lf 130303739076749)) (lf 1558312547454107674) (lf 141304358772929) (lf 116558433779736)))) (node (node (node (node (lf 1204363) (lf 9298113859841822457880) (lf 1204363) (lf 1204363)) (node (lf 12819161231) (lf 950373881993625642) (lf 12819161231) (lf 12819161231)) (lf 193520556802128) (lf 3252619)) (node (node (lf 13758472325) (lf 1080976072298594380) (lf 13758472325) (lf 13758472325)) (node (lf 173731159212093) (lf 1062937482117349384) (lf 173731159212093) (lf 173731159212093)) (lf 13282196222757368004680) (lf 3506497)) (node (node (lf 1261038683667202056) (lf 9150485886046581620800) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 128106595131529) (lf 1062957274937262148) (lf 128106595131529) (lf 128106595131529)) (lf 16040911055) (lf 94568940027934)) (node (node (lf 15369347237) (lf 1062972117136277518) (lf 15369347237) (lf 15369347237)) (lf 132506252353741) (lf 141303956283625) (lf 1080980471888609364))) (node (node (node (lf 11074084997) (lf 100066161770526) (lf 11074084997) (lf 11074084997)) (node (lf 1974449) (lf 950373882396278832) (lf 1974449) (lf 1974449)) (lf 1876131) (lf 3178773)) (node (node (lf 1006739465) (lf 109963377180726) (lf 1006739465) (lf 1006739465)) (node (lf 17114325151) (lf 8560226073697495678984) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3408225)) (node (node (lf 10805797005) (lf 9298276018015710412876) (lf 10805797005) (lf 10805797005)) (node (lf 100344827939109294114947140) (lf 936845484885475376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192107217) (lf 109964250415176)) (node (node (lf 11879637129) (lf 122606956314666) (lf 11879637129) (lf 11879637129)) (lf 117112082825364) (lf 14020088513050138345532) (lf 7379409281792660979736))) (node (node (node (lf 10134610055) (lf 8265060166213724373022) (lf 10134610055) (lf 10134610055)) (node (lf 16443023509) (lf 130856849883196) (lf 16443023509) (lf 16443023509)) (lf 7852630117) (lf 3309861)) (node (node (lf 12013707411) (lf 112163608428616) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 8560145011103226118156) (lf 1630403) (lf 1630403)) (lf 13429734148749317144652) (lf 3375473)) (node (node (lf 8191075032088930599054) (lf 1004417075240370184) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1504246261309063182) (lf 140753326932024) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 16846315699) (lf 13826023502)) (node (node (lf 1342130965958639626) (lf 122606552809508) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 696345) (lf 9445881521099734106334) (lf 1080958478770372632))) (node (node (node (lf 1006739467) (lf 12886310976) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322675) (lf 1071984269629177960) (lf 135802505322675) (lf 135802505322675)) (lf 1892455) (lf 3359031)) (node (node (lf 1220741) (lf 136353267253326) (lf 1220741) (lf 1220741)) (node (lf 8412634141899923931268) (lf 96767761121328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368015970476) (lf 3408255)) (node (node (lf 319523) (lf 1004417075508805644) (lf 319523) (lf 319523)) (lf 6510223439) (lf 16980549845) (lf 1080971125838446656)) (node (node (lf 1062944631225090188) (lf 950373881725190182) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056403) (lf 141304224686305) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p18486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c5628bc11792028c449834d07852ef60c086630cd2069c2b4c00703b907a60048877155500ce0cb8199156a10c42818aa70302076c0048ab10ad207542388aa5090a2b0c21984310856140c55381810cd6186c33281a3000e07a4557825904b62a4c0198ac4916b186434682a28ad3140c5588431154a1214561827115722a9c0c085690c3219a40ee8083177915a65588bbf156900ce0048aab0596140c55381810066076c54486690c321a3436486e5053e15a445a4bcb95622ad45e586690c322efe3468bbe8ad3131c5e48bb70ad12efe0048bbf15552f2e03e8503154e2ed60c081d883d3140c5528aa7030210c421981dd0cd619b430d861f1562199433e826f03d2068a45ac5bb158122565eb8a9c8a0700245558ab10a0621de1658ab48a07140c55c8bcb00122aac5da817f0a062ae455880091556086c10c8a8f1786198c30c8671046a2f44045450395622f6430c86630a062f345524503979e140c0cb8877037a2afc0048bdb155521de0d588768a0706f455f8bcf054a065c5588009155609b4557825b156a2b142cd82150a062f4c560852d0b76225445988b50bfa0b5a281ca890012140c5554bdb842e14a45614bcf80122aac5da8bd90c32198c5e78ab1001213342698ac30aa606f4552817f04e212140d24bd997b200245558bb58112023c5da4bd98ce200245558bd1179e134c0458234979f065c5e74bd1832e2f425ebc2d1158d2f560bf826f04952f0e5e6805515722f0c0d3427382fe06940d3827300aa2ae410c8a8e978712145e14bd381122f462668bcf830a079a5e6c17f04e206940d1848500aa2b0c10e8a8e976f16e427d8ac70a4a14f42a28ac3157e166c5db4bcb84262a925e4c3b707722af45e3c2dd06070d3418142ed85b611941dc82ec8cf31bc433c4bc5858e0a725e1c21b15852f06544803315691ba603183d68dab0b7418146238daa188c349829e8d4f1a9c36e86e889bb137411a86d30de619ca5dfc2cb05392ef61128a8e8db318ac36c4bb98de2198a5cfc337012d1b9e29e8ac68daf187c33346a38986076a322c4f90992132c2044641822e0a22318c63103b62a2426181f7158118c604081d889c31994379866a801306e400441f383e619e2124c0db049107ce30c868d053900ce040829d03b21564346400980122b14552817f03e62a4c55881c704b62afc557848301b609bc124867b0c3619940d24009954a18c400481c7157d00260198ab104e22ae455a817f090600242dc85bb15822b1c23b854b09f612fc2668aa7041a2a3c0418bb30cca186c33581dc80132ac42cd845b03e62a4c2418009093e0c44270856b0dd2188c35385630c8211f418a8abc88fb0b74026847d05fd19060f98a93066e190455e82db006e0bb2320c1f312ba0b74026847d0dad13861db83b9157a00be16e804d08fa0c02004cab10b36116c0f98a930d921b2c30c861b0cc6190434786d30dce15ac2b383b7077210d455e82dd009a11f41818337001213845604009956a0d3454482a3005e2ac4241817f051a039c00481a68c632a940bf81f315262ac40e38abf08b6166c2418645076e0ee455e82dd009a11f41808311093e18c43644645954a071c55f84831562166c22d856303e62a4c4ae8645157a0b74026847d0d46127c18886d787820c02351c17f0d921b2c30c861b0cc619045cf80010d4519160e38abf09062ac42cd845b02fe07cc54980370c8a149424d86c90d96186430d86630c822e7c351c00901d119160f98a93006e071c55f848300662ac42cd817f0c620b6c22d86a30d921b94176849b0ad60cdc26d85b909fe2b0231fc17f0349189e31386448c63186433181a48ab31bc433441f3956206e40e3825904be2a9455f8aaf158a05fc241826f0ab2069412586650de619ea0f4c0090499077e5ce814a806700cc55e847d03e62b0455a81f1151207a4553819d0102130c5dc8a9303be2abc12d8ac508be2b142dd8a93005e0204261895d0c62138404b86d70c671aec319463185ba0cdc1e0830283bf00bc16e80810302036c0ef86690c3218c431f809701d20cdc1db83029773130c0c0825904be2ac45578ac508be16ec2ac81df0cd219b430c861f0d1a1b9433e829f0ace0a3c125403383e22a240f48aa7010207cc56084c303020cf401981df0cd218645dc4bbb8dda196a048c4d50122079a5dcc631012d2ede240849a976b2a24281c0c1151d13fe27f84390a052ece0c08055034d2ec631b892d8dfa193a491cbb11246249c1bc892c92470e241c0892297630e341c1837b12752ebe0298483034d2eb60ea81cd08e212f25d5c4bd038e11ac0ff4ba9833a03fc1344ba78ab611b42c14ba5882a18142134ba3882a0e4c197836a971b04d40af4a3b882e2e324bdca3d14760f5a4bcc97912f60f5a09dc13b02ce2e8609e8026973f120c0d444d185ba0eec23c8302899f13442678408973b04dc09c8026973704f40494b99866a0dc20e9c185030e074a5cbc41907ae175c2044b95857e24325c9c0fd02512e4620b8305065e0e441b54b8f882a0e545c6c30506dd2e2e1828415072a0daa5c4c4150736108a5c3c5d1170b194c36287048277043c09d816689e7139c279845497070a9c0aa4b81826a05825bfc40d070e107a045cac31582149c5554087810e022c2044b7d8302076a5bdc17d0325) (ReplayFast.packedGroup 6 0xcbc1a944eb8bf215dc56285c509d616ba21ac59108692abe1d78103155d13ae275857d0b951b1620b830507ad109620a839b08491ac636286b08dd710543754bc3821a04a214bc5870b46169c2b782968b630e4c1a741c183820b3a2d7c5b10b5e115237ec4070b911bee37e86fb0ba119f6376867c9783162c2bb85a2977f162c2d34bbd876a0f5a2c6c4c70b192ede3598636975b161c2d14625801a1aec31246a18afe1a12325c2ad02a918f6350863c8c73047c32586388d671bf43594b878bfe2a2234ec64b0d392b061d78ac0831f0ebc0c746e18dc61b82562c58909421682561c4190bd2161c2f04ac18aea0f0233fc67f0dfa2afe34c82ce957b0e5c51d4ab98ae21152361c1050d850a0e23d826085030a041ea8282956b2e1c0aa4ab181f209ca45ac4190bda22d2557c57f07812aae26d8b1a954f043437b4aa582aa07660ec82ce95472e740a24a938dfa19fa2c6c58d0b221152547c3f50ad12a2620a83a10845257638186b58dc61ad245ac5ad0bc11b3615686cc884f180c21348958bd6109a158c13505611a161d78684912701b40044877810e009a39dc5af0b891bde07b81268ddf16ac2b446eb873e108a366c5ab0d9a055232ac6a10ca91a0637786808c971bbc32546e789b62de2366cb850ad11b0e07980268383070437d46a98b6a16cc22a46a3875e0f0234acb0d05962c0a1dec3af07791a4e36286c28d0b03e41e0467b88320afc28985e489570c241eb429789560a5a335c5190a3a1152334c56f0af21152158c41b056204540b0466382ea051a32dc4b50b4d194e083810b004d124620a84908c9f1bf437d4609855217422b9c0f7028d15b607c81468ad30ab42e8449182ee1242286c0f501da009a0edc41503b5140e20a842689870c1419444938df21bda248c609084d11de0848126886b121c2ef42978b0e106425084550b6a14342ef4273821a049a105c0ab01a9080e2b6857308a90776362865283b717ec21341d98c9e070637e8698834b105421241938072064a0c7c2ef077d0206249849107ad00260048ab08067079422a400980122ae40e08aab156a0b1c0198aaf04da063c32c86f30d0a0a541f5829680130024551817d01022a941098221043e2a9c5618a8f03ba18d2040c081154e0024551818f0606195c54786f1044a11da040c033155e086c561848504e619ec331403380122a8c0be8ab1031e195c378866301022a940d28ab900662a9c10c8bc3151d06960408aa5031e195c37886690cc62ac40048aa302fa09c45e681a503462a9c21885688117010c013408181022ae40c786570de219a40048aa302fa084c110821f0cd62a9a040c18f0cae1bc4334800915460704555817d01162a240608a8f044608545618aa7098a0202045c1c115562ac4164818f0cae196437886f30cd219cc11a808b09862a9a045c1c10316085c04584cd011207bc0f3403380122a8c0be81db031e195c3788669086a076455280830065076e0048aa302fa2b0c26281db03bb19b4376865b031d07060048aa302fa080c55381c1154a19ec21a41c184062a9c0048aa302fa070455f845d0416140c56140818102077233dc6f10cae063a101c18f0cae1bc43318203156119ae5618a8f0c6b131431a418f80122a8c0be818e860701540be8303034e10ac21881910c3618d2181c17d0cc6199437886f30cae19ac0c8842d0c69063e0c884bf031e118c56283031581199e36e86928c6b020c0ee46318c861b7432e462b8b16187e25d85a48407080c1028aa5179a2ae230dc5590cad186635d86a88bbb2ee432b4345868a10222edc48908a9159e18480268abf0b6c1dc82ea8a07131428181da8787020c1e145038cda1bb432d81908987130c0418a8f04462b0c268c4c516f9130e00483c315450c0e2398009154600a401c803500622af45498a8905ba0eec18144bf82fa119c0c84477958612142628bbc886b19a433181db03b210c400381a6878705f40ec4359806206f60be818e832b05f422e8194815b012c268403384462a3a004c197156a140c55380ad09862b0423b84c5158612fc21a842d006606f455f8ab100122aac16586e709f62b1c2dc85c3053e2b1434a859b0ace18ac37540ad815a2ad20f4c52d0469075637686cc815b066c0048aab00662ac416581bd157e140c553818103b619a430c86710d1a08d414f85250a5214b42dc8ac31582131c27d40338a062a945538181156200cc0568aaf04de0694332861b0cd619ec5ea843503b502b60198ab10a062a945538181015a2ae413881a50cca186c33586310a062a9c0c08aa5001200cc55880ad157209c40d286650c3619ac33186190d921a3455582c903aa11c412d8ab5158a076c351829f085a12fc5db8ac0815b00245588aab10ee00cc2818aa5154e2ad412d8ac5015a2b0426185bb116a2ef2056c95f030a00240ea847103d2121c263853b032e13ec1e184fd015a0d642e243c3880616bc2ee84550a460b7c112836a86b3075424385db0bfa148c1128b91175902b60cb800903aa07a429d8471098e13ec281848700662a9455381850e76115411282530abe2a3c2e2808300aa2ecc2ed86670582148c30f814f06b218d405641e9832e00cc00481d508e22ac45e58503154a2a9c0c08aab12ba2b0c26281e9177a18643388235112a022c0cc825904b6)) (q (ReplayFast.packedGroup 6 0xa7c20c84150b7216ec306859f13e1137611a86730d72106420a842b192e137419b85b90b7627c4236859f0c1a15344f4833913ca0b740238ab90da9254665189511315328e04484170836086410e89e313de0b1c2938485046a19d436b81a700a202f24a8c417082a0314064895113d20c841d5854d13e532860428c9e932303144c84c9f80ae02f264ec2630776098264dc48119331174639803116f5325e215843109bd32560b9814c82f305e40934c91898e13e22bac5750779173e18f846f00820c022d0c46b08e616821bec0a102950d761be85090b9e1c0c35a835c991b12c42d245ed808211bc18f82fe8a2717b42898c908b1b03e41df4513992a17b4646858d0a26112c21e8c8b09f9325627b8c8d0e721632646cc8d0e6d324e13480df81be095a648c5ad0b8d1e2e3d384990f15323e1a583a8991b17b4645c24105ad322631e86c6990f08e40fd4c858726108a289c5ed0b5a144a641c071004d32061c3838f101531e60b58c7898bb12e462e400d801a0baa026c187030a0742024c049009a0efa606c4130b56136c0d28373065a2fe437f86af09260cfc60685bc8d630cb428483430d62173a63fc335004d31f6071802698f7010c02383be98f304d40a44ba1821e05940b18113174131de04a8c538712314a63acb7b18e7127434b866098e30f4c193410f821e2e02637c135028d1b3e27b85c68c5f18bc367436786ce0ea2636c32d06c1178e20185e297bb044c5ee480787ba0f9c4034c518bee140a0adcc5102b531ae2da85e689df13bc1004c69855a214a40dc3e31035319e02586d490370f741f5881a98cb31941b54945903a0f944a24c65844a0da2631c39106a110a61cc842898c309041004c5f873e10a262ec305072e0ca262dc38f083d040617a8101077d313e627832298b3004403d47d58fae2e243ea400d8d560032047c08f004d315e03a802698ab02ec1b84c5389b60d0a28dc87f02ee146a2aac3990a2a1552628cbfb06c5144e28985e2989f010436a4c4d8a26179232dc6070cb5312e25885a89893169c2f085e50af2121c354470187aa059a341c1b5004d1a06243846d08a9192e341868103ba1c043254c478356073a622c19b039d310e0d681cc916b0fac446458d988616b42f685c708e622d42c685e2988717b42d685c4988311cc263845498770abc61d4c3f8022026c0ef451d815614741b04c3d8976169a456c0ab115930ee11e82d68fbb0abc16b451b8a361f6c1f288ae8a370f7c1ec87dc8a2f12dc2d4413d8a36145c22a40b1827a02c40af4c3981560d7a358c6b10e0930de18680b9174530d623c82fa975b17c45d64c33973a009c04d814498630c141b44c2f80e2042c0924c2d80e2042c0944c2b808e0bf2614c3d5024d309e23c8300984b12dc2d34c23860211d41a94c2182ce02d605780b5004d307e2c385a6983b17a42d68c1b8b0e177a60cc4b108a9305e1978370982b09845d38268982703dc0964c118a120d8a28ec3f302a514663278bf88407147428c8202981f016c0e74c0d85c6158c1de43d187a20dc2605c04705fd302605b8b8c980f0e840d24c05826a04540b0c2b902c10fc61a183f10b7918863338620892b06cc2ca84949807010403d4c018b260af42f34bff80ae01ea5fcc5ab17f115ee055857a97fb17842ef82a50a0a05641b08bfb8d6a1942255c05f09552fe628485ce97ef0f442d34bf58b1e094c2b04087810e028a547c92d0c9e192e547864a97e717ac2d68bf18b260aec2f04bef807a01ea5f5c03b06a12f56290836c822304445ea4be581362faa2b4c2ad17ca15a25f6c03b0146005c03d4beb86620d425f4c04105f92f9e23985a4849f045c1274be58e0a2f8e0ee815897c318142114bdf8bf6108a5eec10f004d17462d585d097b7136c29a4bd989b60b9458f4bd7892e16925eac25101c52f4e23c82fe97a30cbc1b446f98b5a178a379c46f05fd1bc60d582888c8306c432046ed865a0d72371c1ab05011b7623782fa8333066c0cc86d48db7158c2de46d3807a01041df46d1822e1aee02e83d6849f0444013413b883604ea0c9c469032509260c18248834705fc0d1424d83060932125c183049507860c1824e834f05fc0d3418183020782174c2db05d10bae16d82ea832305f40c8461d8dda1872343c6ed0d0d1a9637986a48d1f1bcc34746598de6196235cc6f30da518ee371863a87ef1be41fb46af8df21aba34bc6970da11aae34b86aa8c5f1aec31746898dba1a22321c6dd0c8518a637886da87ef1ae41fb400d8c520032310c6210019187630e800c979f120c0d4c17f03512f3609a81690212058221ac41908692f2e0ba8aa6912b106444a4427882a109a176c03705d918d60c08634971b106c5c64b99882e2e6217dc2dd05f50c0616e83008ac30ecc2b040e3876a038a214c4150851108e20a8422877f0ebc1df42fd85ba0bf217fc2dd05fd0dae20b836a861f0b7c18741e78312079a1b6c41706d90da620b836886df105c1b74371882e0dc22f3c4190bcd177e20c85de8bc710642f142578316095a5e4c10d0255059620d81649703106c5c0415f8836057a0b0c41b02c1058e20d81628bc310642f045e588321792158c16b05612b0e2d68ac2812306240484ac580820d420b3c41b02cd0f061d78103078115ee0a983f306bd0f062bd83c08b23) (ReplayFast.packedGroup 6 0x3a411a40058006075400281ef130613044c0845d0322195c5dc81e183c2085c4b741e18906069c02a821d12d10016001808303aa078432c8673082e105400282350a4a078432b8bb900162594541852d0a5e29fc53b83210755002e29284170832134c10b8523043a11fc243800b0a5a267c14f8a048017280c14f899c800b00a41618419083600140f082cb0cae0ba45288bb904320b0410d89a104d61672002ca5f0436296a001c08303aa105c20d835b0cde000c0f78089000a002c11a825d017a086402b895b058e256212ec1d501060d6c337800303de0014005823504ba00a40058235069a0b2c174400b8a4e002c4b1434d93fa084c52d425d84ba17740f042e994a2084c4fd425d8a0a08c420c841b0342121433b863f045e267c135852705820b0c11a41e182fa064c0de8191097e00d422e84630a7503a6074899701922972074c2cb14a603244ca400b882e105429285270a52002c1d5832114f900a616382c9149d00160f7866f000a002c11a80c5019e266c52e82c704322992005c52b0a4e29ca002c0890cde0014188831f014200b40de86571772105c20a841b0752149411a80c50016265c05e821500a21372005c2c70596002c2a68a548017268c10c8a6a800b028420b84150749000e0ea808306b608c40cb81fb000a195c32f8bb90ab21864001800b0052105c20d834d018a033c4cd8085017a01440308629140100a603484170796105419283270696151c1d4400b83c200e4234866f00520c4418f800a8053097417483a30a5603a41a580288747097420b8415069a00a41bd838b128613c449c434d882e10541a583a48053105c20d802884bb105c20a841b066e0e940148417082a0e1c1bc8383125503a620b84150836149429583a3005328844af84c50c6a06044cd807d193d002e2688a1712aa28941908a210a5608d41658a1280070014023834d08ea2f1c17f831100160c7c0014005837a00140c8400388ea011c1a682ff005213145e386570cba15643218181000603a4081867480170c4418f8029098a00b4005861b037900a6512825d00510c7e22e8529090231cc0c8400b862200b40de865d0cc2190c34b800b08ba14a4240849c8017002c512825d8636033c510400b876e002c067810313620c6c4d741e189a22872074c047069a2f1c17f83b7001600a64aa831f1449002e0c0800b01d10016233845d08d210bc21684570052000c002802d006a199c0c0866d0cfa1b5c4d68a7104ba078452646d7869a0bfc33a80ad150217b44b34675929e0c7c4d8466f82fa19d43388bbb0ab2064c0de8191000600b401a8457085a117423384630a7607bc0c08667943a269c517834d0776319a29dc66714f90d6e041823103aa065c10089770a7614943378675177606f41ad81908cdf1b5c11a453b92ee14ec0c8865f0cb21864339866f0daf0b2c4ba466f882e105411a852b12fe0eac1d4834706220cdc4be803905d114ee20c841508ba119c4c08985130e167c2e1860c86b7119c4c2845d130211a44be802d006a252c29d896a81070f2c1e683cf06b619bc04181eb040a25e2337c35b03aa065c4b98a390dae07ec506866f0cae2ee42ac884b148e088411289f90606264a425c4c50c6a06044c98007043e18a44fc46d786b628e44b981d503de291423181910d1b195c5dc82190426086c4c989f9148e19de02a862886b708dc1ad459d80aa068a1adc08303aa25cc0f78a4508c6064432b8bb906b627e42ce82711469167631f81a3090a0154523821d13250d6e10b8215148e264c0d584170832106c33b8857109620fc154850906b6292c4228851148215343038a4318d2167451a46778156105c20c8903055a230a041c1d5032e08dc4b981fb141a19bc32b8bb90ab213445238b7d176a10c40038083034e264c11189f88cdf05f41e583cd079e064c0de84bf12f600d4524834d015a26a2333c96313662a14537853b8776173a26ec62913f90a7e02a81a683ab065c4b681d509ba0a7c4f7866f098208c40fd44c1890e105c20c84c70a76148a14fc29f047213044f186d7136d1306282841708360a94260429f853e199c337c23713b9199e2828417083608c4260c22d04520a8e042806101790a7e4ed82a3053e2772151c209098212144eb429f93b613145be85590ce219bc33389e1083210541518235053e14942dc861313e518a624281a689bb065c0ea89db12da13744f681f50c5202844db8143058627744f0826908e61b5c4f182d7178a170c34686670ab219dc268823513de149464846d785a227ca35cc4e908a918a60cb896d13da07d404c80a113ba105c20a841b039e075c0d680bd131626dc0bd8079074a03244f444df810a02f226ec4d7046e07ea260c209041e08344eb89ef131611665d984e10c6907560cb896d03de07ac4f089ed13ba079426e81d505470b2c4ef41d583de27b44f5845903d6277429681e5082e105411a86750ce6075436b86b9054618a44f785530982120426f849d066e0c441d24629843a085c4c589d70a17015424181a6854727b429682350cea075422c89e10a16126c2cc89f30a5a08d4339868f0832105430685b90545142e20b841908fe120429189ee89bb06244a889d7042e084c10a848d13de278c4c584c10a4e0b1c11a89f30ce219cc314868f09ba142c1ad89e90a9a))) (q (q (ReplayFast.packedGroup 6 0x2d54583842116a1253e4a78b0e92ab255458a46fb85560b3c552869907ea1bea4accb0112af2d142108b4292ab2d8c2108b6092a32cfc2108b40929f2d7c2108b5c915b22b441e494d83122a8c04480268cdf03dc337494b813a251607f814c925704e404c81489207065c0e6485185be0ec41eb484b8b1a2f4c34240e3820e038a403c3c9024d019e0858066812704e419a80928f17062c0c382868e63101c0a4446f86520c9423786d48e5f03dc2c6868508f20bfc63d814c8de304e409b80f7025a1a3601d868c8daf04dc0c58257089e2e72358c5090baa257463646958576164c08686f08d1b028c341c1970cfb09a4130855b04ad19de0598b988ceb1cbc39880268ce3042c03981248cdf01e4096408b828e03c404581488ccf040c0a34643872a069231ac4db106d18c62b1811382061a8a06ec11301ba009a14bc5ef052d002e154800a8c53206c4a2461b8b5618220c9c3eb100d05f60be81928c2305d428145dd82e231422d8c36f06da0c3463f447782d211da2cec26904c2156c2c1454785ba150608183be8a7f1a5416282c715fd144e15b85128a77181c16c45318dfe14a624985bc8a230ddc358450f85ba0b842d844dd85ba1632268c5b70811130607b814c88ff1e2c3d2432785ba0b7c193446784721f72122c24505b1115e2d68419085f0b841d88135081110b61d882df0b1604341eb43cd832e09040eb43678ef20b943bd435b832e098a181cc9109f213242ef42a387122f6a10bc4a71831079e2f8858718922eb20f0c565110d072e32a87070ba506fe0238475178d039e288850f08a9036620b8415191d020e03480d680a3105c20a8a7b150e323c4c34005800a000c43f40298bba2dea002c41b08320b0c01482c1082a06ac0df8005041a08fc04189d500a2184c06c81c7131226ec4df8303136d020e1618415079e106c0f0817b0252071413480831412268c519830313e5020e1518050800b06fc1e783cd083610641618029058206ac1438415042e020c0f0817b02520d9c115842f01ce311c12d8004837f106c20c82c300520b041e783cd03560a1c128818b06b6000c044820503ce020c225835b058610541e7841b03c205ec094803b1905039e1e68419082a14f422b40d9879a106420a854b0b86119a014c2c3079a0f3c0148a5b0de201fa014c029085a2722014c2c3079a10541e7841b005205ec0f0811b0252036403f81bf0511036601483cd079e06fc0e5828914ce07144d589e304d2098401a855b04ae117406c8b7b0c62039a014c02908fd12fe0d5828688ff296c51c82cb14a1119e2d2861488af185415185a486b70d6c22b400587f20f3420c84150b9200121adc2c306b5115e1fd814888630f643fb435d865a16ac1ae442f89821504028436784ba0d6a1a6c259028607e2174c05b00ae08aa10bc2e914c103a60f1868280ff106420d836700fe002c46e407f86ce22f2001c003012a03a411c807f0187065c0fc407f81d208e400181e300fe065c06189dd14721a341ac40c3869a030c10b434d882e106c0608999019602f402b895a8187086416880c2842f0b544db82190426086c1ac8989137610bc4e940c38182268a03fc2a503c603a411c8003032e030c03f89dd0182262a061c4170836085464f81cc80ff000c1ac86590ce6197c319803101d208e46458197012a31841618431042e115c0eb84670182291c03f8a430902149427884ed0a9232641a6831100820bfa03fc07f082e10540618a41173e0ea2233c993133a2684294823488af070c22b89930196253222bc0c1017e255a218c1cf098208ba217c5dd0ced00a60148a37058a28d2216c2c513890f2e25383c3835e073a074c003012a0d6c074436788360d9c1d1c2ab055220fa1b3c419119a106420d82a710ad0d6e1fd81e102950d364ee8a41148628f4190c31319350ba652c82cb14950a8e20c84150b86184a0f0c415083603dc0bd41d58832106c16040e980060fec04a81488107271c4e182cb1389002e1568844800b1694308400383aa065c04182310006001401681bd0cae19645dc85590ce603a40058201130613040f089808017065c0ea80830006001401681bd0cae2ee42ac86590ce603a40f7808900150a7e02981a880a30fe420c84150c2618542bb85c88017105c20d80c5001602f410e8215043201445038a69034609c452b400b9342265c005823505962652074c23102fa07ec0fc80e9053e0a8c26082e9018a26745d7898c85d3033c11282e90a4a14fc11a8a65058e2972174c41b082e021405e8051098e106420a852308fe069c1748a008547281c02981a708622df214fc41708360a8c14f80c513410a7e20b8419098e123c291853f018a033c4cd40e9945613045128baf13ee088c4c840058006020c11881d5032e00140fd81f901d228ac4b2825d13420c0c50381c314fe11740c8829f0cad097620b841b194103a620b841b098203a4512896104ba32844ce425d89820c0c501825d0ce20a7e2ac83c281d311740c886570cb2156433980e912aa256414f83c312990a7e20a829f0a4a14c400482e986960d9a14fc235058e08944ad40e988ba064432c8673082e106c12e82e9194211740c886590ce603a414f823485d3105c20a834b0a7e0ea214fc5311442266c1818a0084bb131c20b84190446123c29185250a7e) (ReplayFast.packedGroup 6 0xbd409e81a501fa0bdc1df42f5883a268420e813d01fa13741df872f05ea01143ac8968934301144774983808a1fca09ec13d084a260c0c949878576261a4c1c1a50a82040c17bc3490299013e17b86d3009d04f609e893187d61fca027c049009d1a3633589b08cef06ac2c982bb051114c6177858c89df0e4c0d2447d8142052217cc521136104f620e804481bf0ab445e4045808a04f45e5817501ee0cdc0a386f10299011602283e711c9011602289830a6226aa022c045027a260c11882331112243c03c82f8808b04f44c185310d1a231c1ee8045059e2a9434c812f0ece1dac4828581125a2a4c03c810101f223ec0ac827904ee0c142908677014a068412380de85f3065c25c81d681bf019c0718026808b24544d0898313560cdc09e8983008a2684498884b0b1a0be4605847d0df6037c1188233025e231c444890f0d9a13bc48949a1866e04f4022810d135203e44d049a9808a24c206fc13d066e24c42c6884b01f2037a457cad9155a02fc5754045808a22bc4c1813d0a6226ac4d4891493570a3c46349a98df608cc2c0890f11f601e462e45318a6204f22c0c0ab065a1602298c0f70a61268642586d302511b1623a82fa8a63043403c8128827b01144be8531155e04f2318c395084504f61f5813d0ffd16060ac8bfb138d15c62c982bb135504f609e853187d60b8e1ee87f6827b04f41f585310a820b8c20987f50ff60cb4055837909b60cfc35686b3138d14c609e89d5138a0fac4d087f510020cb405589d70e061ad44e3413d8c6227541ca84230b32151c08083af138a0fac298860f0226040c2c085710e161fec362813d04661f9c5c7828f054e02940ec453193aa271420989db0a62135c25c89a893b7269c1f5880093af0aac2e849d587d60f9c3f84531855614c24e9c0e50295272605580d2938f0de41af49c587d61fba4e1c383065a30e24dfc305072a0c922b3c2df0acd26ee1c180d687e31abc24983f0936f065c43f429198f60a424d9c395060a313c26149b18b260aec2f349af8b260aec62649ad8132093a0e6c1ab039926ae2fa8c4c935308fc1cc85150aa525ae11b896a920708dc48149a78bea0e6421149a3846e25ac2f689028d8b164c20a86c5060a0e5408b824f08462e7419a84090bb20da24d0c5f5151126762c982bb0bc9266e2d588dc9333065c13049038356240a4cbc1030b01167613484730b392616202814a8b0316043514983808a235a4bbc3df1209253609c8408915f235c15589148d1b0a9c46340a3880e052a022c337008a05cc0518bcb01ee1a3433146f3929a2e7421f81850daf113427c8c8689a3113c22582e109a11b4621e8445097919c609c8401021a1e2c42886d10a19190621f8447030e061425e81ce8a870dc42a1836a847b16744bb82608147028c1ee89048427084c0e740a3808a05cc07c84dd0b1a0cdc11e83370146011211ec1010ce215b455889690dae061464e40a382e61cba022c0a3047a01141f587fe847b08f42bfc1770c060b621e6c64100f5028e051881a869b04dc12b42b39926098a06fc047029501d64b7807503ad028e06f810301450a463518bd3077d09ee18e86d305fd09160a0840881bf040c06f4241830a06240fc41e1922a0ab446340df808a244c2bf86a2808b01141e6899901be05dc2b2824509b609ec0f0824105aa2c3c3fb856505220abc462427b82ee158c12285250b720cdc2cc84ff13060904495827b05a9037e4cc83cd0ac6011412282c3066e037c159814313410ace19b8045048a0f342b185651332037c26d85250b7216645878985115e090415940df8a4a16e42cc84ff130609040cb826301be0acc1a684cd133a13e2159c2d905aa0acc306431b86361bca1e6c0451332266c0bb824509b60f345948337048a14941e681770b7213fc12082d50a4a0cdc2dc84ff1256260c2cc827b81e203fc0cb82630316037c13d81cd039e11ac27c84410896315c25e43cd848a14942dc83370b3202b41e6825f02ee136c0c98311163e2bcc1ee89969343146c4cfc19718c126762358c469337206c4ccc1030089265e01c846905d6186432f8b7a932b133427c49938bee263612082d8848b0914081898102ee26344c8c60b04860b62122c245111508be11c822e931b0f74483498b835a0742298c5ab0a6109fe0fb84fe808b260413f823d02ee16642dc82d5028e04e409b8337029a01142ce8c1504c2073c21d827b04ad26260cb8268930f04442c9824f004e06d414443cd930625fa13fc98101471a8c1df847902ee069419b814d028e31ec6058139063a0c6c1e680a284fb09fc13e83d6930b1fe414888c68a6314c42e842278356089a4c1c43b089213e2122c98102ee182c122493187ba0f9c49840898112028a4c0c3e312f925fe239858292fb0fac3fc497b861a0dc24bcc0b9004d25de21d825692eb07ec051496f92de075a4b9c4e508a925be607807a822304dc088496d856e3132117c2af05a903a611780e9045925ae0cb8c4688ef03dc23b4045808a065c05140dd826a2e040b1808501b925a607b872f0ada19c45ce496786da0dc418283ac92cb11cc6488c6b09f1258e32785d092c3090416a495f830a0982346cc95025a04dc09c868c928b30ac4a282fc90af0a9c46643a38746215a261c395098507660ec815892bb2c342108b5892b7)) (q (ReplayFast.packedGroup 6 0x1bea2b9c1750ae50ad60d284bb074d05c615a81708b5f27141aa44c58316061c1404007890a1314003447982d22e3217ec2ab0b010a0e23584f882cf0afc05d85e70806101c1b883d302cd08f608380ef024d04962bb85168023004407b8bcb02ea1bdc6098107038a19f2080c2a71195026e0ba80fc803f026c0ba85af0b4603f442480f702ea04f437b89a1185e041c00f871f1865026e0ba81a5083a0cdc022809b0b1a151c07c868508f209ec09281090e46040204dc175002222542d78bcb01ee1bdc60981c5020e08f2008c17501ee00440a6401f8e8a03f4390401181ee05d461781750c2206942fa801101ee2f2c44a85af0cde1bdc4d08c130c82041c17e80270b1a113c12b8282802319bc042809b0046008400f801108320e9c3ae8b990bb221dc37b436786ce1dda046c08d026a02f217ec349063a1cbc17e46a5830e062411542eb820e21da14fc02b08b60c5c1dc82eb0d4a127a014c02d00520a7a517c50907020a8c36f89ef8d661bb20b8c171028e31e406ec0ff01b905ae15a816b05a9278e2fe898c939f03dc4cc49cd87322f824e4c197042e073a4c3c39313dd25b62fd894582da140a47ec2bb03cd194e0b989d50dee252c04c86528b5f17c430845a3857e2f32244c5a90b4612242d748f9821601cc0954815822a19da380c16d112914fe38085e688e715e423585a8859311cc29f82c916151a9e23283b90abe1a9c2b5478b86e20e9a126cb0915d20304569418184de0932003c1a7000e06023b0cb69163a10845b7475d87a61bda389c13502cd1c4619b83b705ca251454d44298bfe10a2363c0ff013a052a080c72f020225a2358c6850b1a11e407c8175025a09ec0d2468d86ee1ac231ecc8901a509365dc8679053e10cc12644e1976a138431f40dd828603722d9c16b0aeb04d43334531939a273c204442f883610ba257c2ab0b56174c5c2815487db04d40b143d18476039c2a843ab8146171a1b0c16d180d054e1bf83d10d7a0d840a9430f82ee140a14bc5f10a050a0e1418264831f15d40c7415b821a162c3c541398b0e17bc612406580ca0dfc47e896d0eba1d7c14b83ec81031aa4346406580ca056c4b6813907b223e45178080827301943ae875f02b605cc469896d07da107414b888501421af4496875d0ebe03dc1be80a3025e101409c8b830756230c4c3868d0ade2ea2032c15712da0fb40ad82a515860194040c3d9083e0f8420788eb0a62242a032c96d02b60fb42d985870d7a0d8c363863d054a0f4428285e707820f64203840307fe17bc15382a50b0e10643b18761118a241c086828904662e5c040806513921aa41878095095e0bc45f383548b67056c2bac17307b2235429883e1119d129625784a50d510fb60ad83ed07b223e429883e111c10fb61ec815b02e625b40ab83c1121a0aac46a43d18d66278a0adc96d07ca10740a7817b031e056c1bf838b071e20142ba881482b70f944b6815b031e10740a7817b0e261c442c385f3083a0adc1e885e10bca100c2d9866b07561f620adc18f0b0e10740a7817b0be60fb42d68c1b0a0a056a1f6c18f083a053c0bd85f30b0e0d8c35e83e51471054e20f83ed02a528e63ff8a0d881e107a1b1c0ab0d66280c15285e50a0a0d8a4b6ca3307c60f64484853107c223a242bc2ab02ad196e1f187fc8747215c1d1457b86f615ea2bac5870cb50f462c385f312d90e761e885e4831f0e745198a39147a063c520451984b6311a0c7c18f05de15d447e83e50ff61fd43ff840f0a32283247ec38f06fe23f251ec3e5100112d625a8430873b0f64519814f083a05ec51c839d147929061ec8a3d87ca1fda25ac3c114650e76303839d096a0bbc5fb832294730f8451bc3e50fe128d61ec890894670f8c1f287fc9443142450b415781560dfc51083ef07da055c5fd8c38945f03e4560436187de107a0a9c0ab02a60d8228ec37f1442107c15286bd0bce24b435985050a39056e2f082a501560dfc5fe83f302b528ae5478a0c944b13c41aa4a2186fe107c50186bc943b13c41ce8352942f193c2ea4a138b12169a506c6bd083d282617082dd06a916fe2d585be940f16ac2e94a05815615a2501c92d140302ac0ac42d78c0e0b5a145c59305760a2c34649fd81fe052a4fdc3d911dd27e61da825693ef01e463881288757028427a835306aa0bc41d549f389ee07fa4c3c10d0b261e2c07b875f130d27c61ec890c81070254041495f8316257a4f7c32f06d927b61da83b304ad0a0e141858280cf06b403349c986fe272225cc4b90645063e1978391031d27ae0558c10809f027c0274979816625e24f2c405027e0d52352c6a50d9514761bf851c8d1f1a3c33249e381560d8a4f0c24f051104460788110938f271c0a549df865e0e4461849dd80da03520c7c2ef031e050c1a84985930a0d4243bc3c9021621da4edc30b07ad14ce24b853293572c444d58b0893af0a9c0ac428b8316061c14548578556215a35bc04510050b2616282c9160111ce29f8b12877b11d423983bc82a71adc32a815293ab03dc64a49c7880a2b145ce49c5880a05224d8c057004d26ae1658b169353308c1a849a180ee03ec09642f7854e2a92044c03b01110bd65d880d481fb0bd407b83e301fa0114478813d11110bd61f580fd07c61fe209ec0a1029903f61ee82f5084a03f41f388e281fb) (q (ReplayFast.packedGroup 6 0xe044f54075801e01d21a7c3b109a100860108c3e81bf0aac06f41b782e60b520b7c23305ee0b3c1f7869f0d26316a0b3c1b70511058622e803518e901be08e806e82a714840b34109857e148405d839d02ce175c29f40d58e3a1ea204dc1971829007e06a81610136007c3018108803f03540b0809b02de007c2cc815302ee18320a9c1610136148c06a401f82de1dd404d8161003e1d7c1a786030c021dac3b6850902a50d3e06a816101360d3c291c60b02110d3e0b7844b0eea03543af84450eda148c28485470ee61664227843d0ec6160c2b28b2c82df026c0b080d50bee042204dc161003e053c06a875f0046007405e81090ea6053c04d870d07d21d5c25c876d084e0e043ba85eb01fa10841a787b082c314a400f80d50ed61844022870d0eb62e241f4875682130f8c3b5401f81aa157c392852901aa1dac00f844501aa1664084841b10a2113c2cb8135021205bc0b0455f87d61c32294c3e301a907763a0878881ab0354397872481ab1f443dc87710ebe07742af877501aa14a43b640d58be21054216870d0b1602ac1c0823306c618dc06a806d0e421d5a1a7c2dd05c2112c21e834f06a21bee05084fa8abf157c3dc87710ebe1db432582fd0eb5157e213875e83bb07743a44205870208120eec2c30f721cbc3b8875f054e157c16081dd0ee62f7c1b986fb0c9616043ad46fb8eea1d7c22584450eda148c37d41dd8eea0a9c20a83b10b72186c38281dd09a204bc0aa455f882a161c2f886110abd1cbe3b0876b0e5e1dc2337c28d0cdd1f463b887b909221d4a3dcc7610ed51ec621e844b09f21d6c3b987250eda02ac26d8aee8ec31d843cfc3d90ec51d8616e858d0ec11e4e12182d6864f0c9c3b0c3e50e190c9e1f083270ead1cd639a87388e3b15943ce47178e2e159438e47438f3e15943d847418aca1e4a39fc72d008a1e5a389c1150e251cf62b2877a8e6b0b7417080a1144912e616e82df074212e2399c71d00da1e4a15bc2b719150c9e03c84bb064d178610785e08e5f106c1d88135128a25b42f884d08df714243b046eb8c0a184233dc3c10f3d192e30286ea8bdf161c2f7867a8b97028450444eb882a21421fcc3ff07f20f5a147c4ed12e50936447824d02da15cc0b8896d07ce0fa43f0424d8c9605dc417864b049a223c43f8175051e21c4153841d09d61f7c2e587d7008a1f845ef83990ddb16043ec45cb8bfe1baa275c3eb07d213ac4598b87113113ae4458b870e7e1cf4275428f90fe172c14783eb0fa10a3e20e804510fe0a3c2f583e707d61f52147c28f04661bec1f587e48b9708cc37687350e6621e42fd85ca8ddb0a9c3e9828d07d20b3c34c892d151e275c055888d17be1bb460e852111091bb644d8395115919be11982a914422afa325c88f03b605c42d9c3e7111910a61f48170873f0a9c155887c849b223c1268bf3112109364478bcb0fa610a443f8bcb0b660e7c12681db0c9510a63018c3a849b05c418885ff0852317c0368aa1047e2fb41268057011a05121cfc66f0bfe108c2d9817710fe19bc376841d073e0e64397804511051cbe45082fd11511bb62ff8bc08cdf19bc5e0817710fe192c2d9466f8b6605dc43f85fb0c97222c4468635846617622d9c5b30bbb05b441745d588422d222bac58b184909e632582788a5317bc4d7447985522a3c1468abe88b318146124427870211620b8c1710cde220215ac10908f108163978a0082e322040b88529040a10943eb887f0a06190c3ec8233056a1f8c51787e50be21f8421383dd0aea1f6a15ac1a506e61f5c20e81db112a1f843f280450a12175438186b50dd90816294842502e2190c0d2820503b62254441888510fe0dcc15a83eb11710fb6108820f07d90ad615a845981560aac3978158856b116434c85090466175438186b518da029415a82cf05260a3441c8c0510f117562ea82a910e216ce602882e88b314244f742b5854a0fb441742058a4a109427f81a506e6190c43f82331106177431a84db12b62c6c1078205041208342d982b5164e2bf457c8ae7164a120422c463590fe06941b988ab0c6a21ec602883b07d602ac45b8159052e1cbc45d463584660a3416786990c9e0fac45b8297117614242ea45dd911e1094441887f0a4a13fc26d81a506e6253c16289548b6721fc5878293111914a6603888a884f03f43dc417191021094248817111420fac3eb41718a52109c1b08643111e04d42d987410e8605c22d9c491111a177431a85b307ba22c231ac8850b56136c2098511012a31e2294c427084a227441d88310922301c18784130c8620e441b86350bee20cc41e8c0d17f216ac41a86ff0aca14a244ec427084a28e44518c07061e190c0d2889f0bee22741b988a501562fe438186b5182128e620e8491008a223250bc187030a073a250c5890942169a2afc01d004a046442844a58b0e12942d3439781ee257a1a2c39718610c6e1a4831a810f011c1a28086830300dc2af40db81b60602372cbb90dc918be24f862f00dd04ee05a813a8ae704d42b948778556285a3a2c17503491cbe32886b513d51c862c58c3c8d3b0aac50b8abe828b2fbc03d803b02890dee036837b01a1178e34e811e873b178c1ce471f87260d42342c077025118f631e841e8407080c60e45cb8aee12262e585c508e61222320c5770b5a17a42e245d98526) (ReplayFast.packedGroup 6 0x632137c38d112504962fc812484db162c2d2425b875e0ef4322425986d6007a125c2ab10a5092607382e118aa007a11ac61f046904ee15c8285051209440da813a846b0f6c42c422587262f42061c237018506ce5eb853882cb06cc0e7415389ea1ae207dc0fb0d0904761c98590821f0afc0a9810f003e04720a9c2bf02a602ec1ea816483a70afc11640138036004c03d81d28447148400f866a84131aa460d41f387d2239205bc577175902c605880b7004d07a60d5823b12d61b8c25184ad04a611540f2818081a318e406841e186ee31b20e3c05b03f504ae085812a838b161c2d083028387259c1d441c18be60ada0ddc2390bfa1f720dcc47108f616920d4c371003d065627481e503f906461a48200831b182414681c08303039c114412785be0b841b4801e8247078442740e78a2a007c073411d816a2e82080c127020e19f2075c10110a5036e08a82b91841022e09a8bdd1812022a067c0db0192033c54640db952a031c57140d78c52206c1ec83df1045025e2c38bad08da169a03ec011112205d455387450dd605d423b807d01ae025c11882c881af173412685b9119220b4213839f10ea0e4c27f8aab10e5025e3a2837302ea093415485d10e0618ec07b8c13134230b403480d70e6e1ce404a8aa280fb173416182c080df08cc445405b84d2170c2ce4053863a2fa2018c3b307621a02015c02b049601ba015c053134a00c44ec806f075e0f241618a1100b6096c516807d012e00ac50d83b908ca036c0fb80eb02521f6a075c06f006227640c285d7039206ec4c78a2313ea166c28586e50ad5036e4d2803113b2016c12d807d07fe036a015c03113b2096c516806f142a00ac50583af033206fc19b8349144e287c22f852f0c46138a04bca1100de00ac505803113b206141d7811d12a6175c4c78097143600bc18e80c9143d025e516803113b20ffc04b80db8b92065c44740978056282c01889d9030a01bc08e89530bae263c0648a1f023607dc1a581c917da288c188859b0abd01f65168a11058601bc50a803113b20ebc2dd8a2703ee01f408d851b137901f6037803113b228542dd8a27075e06fc50d83b9006e28c42dc80eb0c8e189c355868b05da0a6c19b859b04fe1514511405b942a26941618a11141e016c13681f3049101be037803113b210040cb81bb0392052c51189f5142200c44ec83c70792097c12c8a2d0b4a283c143859b04de21e2037c02b0449016e4de805b1431014e0158a0b142a00c44ec8a11059626da015c03113b2065c04b89530062276403e825f134a00ac0dc81c713ea284451180530906036c50d831700de18b45dc81a904de096c50740db80a600c44ec825f134a00ac1d7802f0622096c03780db141d01f604b803113b20ffc1d783c5145a048c0dc81c713ea2844511845b0b3606040cc802f06520d1c03e41819446120c4a980530062276450d8317093e1b245dc81a904de096450741239422025c4a989a5005600c44ec83af023a06e40e389f51446014c241845b0b360a7c50d802f062218ba04bc031038a276203eca150b9209c451340318062284202ac45d0906127201cc20f06e100d6200814a8063063402a89f5041200c401a865d0cb21a24339803880b70b445184039937a282c02d898f007228c202dc0c50386254a01cc21f091a285450582cb030e0ffc1d983b1076a0f1c50c82350a4a00e42358455098e28a42f3852b143e108402d811b052a09ac1368257141d016e50a8a0b05960ecc1d883af0a3607e427985d7028618344a989a50b32047414d4039941628541658235144e149c11140318412282c50a82cb144611740c886590ce600c40f48a26806300c402d89bc80630ebc01c8031143606fc4b8405b858a254c1048a0b144611740c886610d2e1b641d7805b06b20c740df8a1f019a25c202dc05513ea0b144a9805b0412282c50a8a2308ba064432f86330596061c0c683b1075e0ed450d818112e207e428d8a3100ee048c4fb8027067601f404b418180aa27d40c385d7028626940c083110626287c1a58195146106061048a0b08ba064432f861900aa27d40c383b307620c7c0c08a29145a123c62042c58412063403481d68413082416989bc8413285402a89f504120ecc1da82c50356095a162ca19058a0f1c1e48a0f050a09b445e433b866e0cec19e8a1f144e10842a483ac86b301041d78c2717d20c04516833708ea166c513852d192e126a112ca0b12e2032c4a94223844628a20cac3fd078a10841d285430759015602a826f141e0ecc13589f880ab00d432b8bb9032a18fc0d1848500aa28a4112898e84e316ec4474035806a0ebc1ac4195875e0654332865904e20d6623484631436289c0df835912e109c60ca86650cb200d65bd8035006226944b8824b828626f20caca1904e20ebc12586790cae06545e781a9144610ac5bd8039005a286c2e78952832b0ebc000805316f606544a984691446173c50d424b943209c41e383c903420a241d983b504ae283c31f843304950b4e1698a308baf00ec1d883b5010a26c206dc0db0c590e2e1c5838f124d165e1d784088b1f0e241c789248053121401445658b1e176a2afc0370d4d14fe0bb899080cf01c40334021804600820c0c465030114a60b9875c8a1f143c00f40e98d4a03a2291c13f0de113461fd8670873b))))) (q (q (q (ReplayFast.packedGroup 6 0x174c576815107ed05164b3850508d9048e0e081c6820b05cc11740f587d60f8c073c257045e01c60b580e700e2124446583eb01ce01c424881050e9a1fb407a80f7028904160738071083a041409186b107ba23bc0228842828b05e408581ae82471eec02287ea820b039c0388177084a048c1f387e880e305ac08280e7092224641f5810501ce05dc4958491028a1ecc3da882901ea01c428681ae828b041407381450f9a048c358886903e60f6c42e4145820a039c20e804511ea041409187fe820b039c0828491028a08d41f488e8828b039c082821f0bee051429f849102ee190c11a891b0b5608e416a82a50ba21c0c35a823d10c621b4432841309b6078418780c10a2108f61e38568846b0fac082421f82ee26320a2c17708fa04bc2128491131a17dc1f5891b0d9a0fa442d410581ce0514082853f092205dc20e821f01be0f3c2d582350f962034377841309b61bfc38184930d6a16f42b18113103a08f440b864307b60cea11ec0ab03c108d60a280e7043e10743f980450f79087e07b80e7028a3254291866283e705dc495853f0c8623e400f81f30a1a10fc0c281890dad07ce07a853f02ee198c09b86f2835f198c4af8b9c828b039c082849102461ff40bb8491014205340a2847d025e0f7408186cd0f890516415810307ba2082091c0a113a904160bb899281cf039c46380e707ca1f9c3a387490ca5039e082891302d6121409187930c0e090c23284b7032e15bc0738a17039e154410f81af09ca0a141384123890a0f0408282d904fe16ac0f98145047a21ac433885f09b6048c2e886ff092616f42b181970566161411a423d87820b0c15681450b562ad454785690ed21d9448788f104ca24120f9c27f047a041442785ab03e50b4e09b867c83e715a405280ab11f62e440f9427f820a0b6448a42658d5a1bd41f98131026602a41c484db05ce0c6a11ec16b020a121411e825705a508f6082827f047a1cac39686530f8d08f624282d9020a0cfc11e825782e61fe211ec5ab0dde1bfc24987f90782051407b8397047a194c22787a50f2e095c26d86db04c90cfe41287ad0f56194a13fc0a113aa1fe2082c10502d60f943de83970e4a194a082c3e505b2121408283c10ffe275420f80a10815041624283c104fe181c082843084ff103c11c82d9067e09fc20fc17301ea14a44ea86f7072e08f44b080990216009c170801f18ca0dcc5158774867f103c16180a1031e11f416a812f080a0a94366815507b224b435e83e1083e0dcc1c78351128e0bbc49b42e7867e0a74173862085b30704242410582e6275407b82d903e20402065c8af020a03140658ace890b121448881c787ca071c3fe8485838e26020b5c23902d5071e0b980f513aa0e5c05081c709ba25a20e3c23901ee05cc16a82d9032e071c04d82128907129c509412b85be0b74191407180e204aa205c40d081623ba1ddc4f7014216bc23e814d07761bf2239c25f040103d604e80f5192909fe20788010fce09fc3f9447182060532187c177084a0c3c32188630bee2194517886e868f0e1c23840df81be20aa0c8c3470321059e0b38080806708040fe819f006511c61c7886088db158c2dd85330b4906a621e81a880cf02e4033446b807e00f413440fb972603ec641427b8af209a2033c30d00cd09260c5843f030a11442c1826280a709ec02941d788a60922073c23f01cd0406139810081d30a1407440b58176007c05a4083832e14dc29a849709ae075c041820088cb181c28b446387821ff222fc579189510462b78bf487ef10441fb42bd857a1c4a22ec0450ff9116e290899c886730d436e85a888571b743628556820b041454543a380da26ea18fc31f0f79002e1d1800a877b300c5f5405d80ba2e8a0a2c4110779024e26d895a8037078c0494017826a005c00e8144802f04d40a28017001e006c02b837484170e0410540df8f9e0114408400b91ba037c005884087ff109c44243ed89b60fb21e7c3cf104d0c6e26d831a859b136c166869b09260c6a1f6c06d153d0f3e3e4804510150f2629e8126878f02ac47f43bd882623ba1dcc16d03490ebe04c8b9d028631f21d6c9fd135107be2398208811307bc044425985be0b8412c4017802e31621d2c06d152d0e7e2d686ce87170c441d6405980b21aea1bdc5870bc2306a0d4c44f05c2088c0d44377871a163a1bacbdd17190d66281830382860a4205ec30303ad017e05e805f0dd10bfe1e383ff0bbd017e02f80bc82bb05740bd40078ab2001a0dac1b506b106a616f81a8834f0c4417f4055827e1022000c45d0906015436486cb177219640d3800116f50d7e1c3838a86b30444013433b86761efa19ec3ed06e1042609a810886771adc404432d8b0e116218fc9830ff90c7642788f1008a244218dc4130b7d0c0e01d896e82cf16540b342ed855a2ad20f0c50903c10bae2d5891a85a7090c29d4181835e060214dc29b0ca10b465b68b6708422c6213cc2ad04f10b1609385b0857315e4646424985be092204bc5f1012d008600b8020808f011c18d42b786221c4214fc3cf05d50a6e35a8220820b0304548404f820a013a14ac221176e0dea143c4170b2a276a110c32d0441092621e844f04910a1616f82e1035105be14682a702dd09fe1c38a2a84430dd41af40e7942e039c1108c4484e319a428b418d8552) (ReplayFast.packedGroup 6 0x7a01cc4f70b9500960b8870d02e2007c012801d032a04640ca801f082e00e409a896d069d00e60c1875301420654095806902e2007c20b82e10896113c1d8803917be06940bf85b700a900e611982dd003e26fc225843d06e60e4c04185fb084213e40b58093153e00e4155879b09b61eda049c06d0e661e1411b80928073007c17082df152a01c454c80a5007105ae00a802500460074393872907da19d2041c23301061c9c03682371559020e1198083050a02940b583e90f2a0aac0ec416b851a0684155807100da240c3a54083846614140b5879510ee18dc36f8237010505ae282823300da05ac14681a105562ab41078aba8343240c3a7416b84661a743ba41198b0e0a5c2f884eb02da116c08c40a1832a04ac0c1877f00d20b7400f89bf0f1a01b40b5817f001202841c1879882d708dc33d801f07261e6416e89bf0f1a01b41db82e5056e2acc5548421059605aa095c171003e005400e807b072a12ec095419587be0f040ca419b803e0b7417080a118c506561f2879c831f16ac0c64183800601a20b8c17100d105fe0bb801f089610f412c812717be145410e821109f205e60fe806882ef007c16e82e10e3d05ce050806882e3007c20b842d004a03dc3414151802a009422980b50569043e28a812681eb0d2c21140ad83fe01a2053c579037209a204fc043021d01f60bf818304e901a603483e300fa221c1e0888c8123066c13d408782a216f203ec3d900d3222407a888900d221fc248888c80d305e4034888c80df147c112406980d2222403e87d280d322240bb818f00d2021c048806f02e201b41b98069055609342d5818d00e202ac43883c1110e05c4188824d0b72162c15c888511160e4c27f888305f62f62048c087111210840ca4087810e222412681770b56063c0488233031a21c2048c24d0b5601a40d788c9051a09e40c6856907d2068411880a5112e0f040b98b91097626ca043c087111205dc0c780691115021e0c78177084e221404388890236024439c8737110209bc61b807b17de027c4e34091810e063c0bb8233055602440ac86510c76220c440838313b902464448177031e01a412685b909fe021c05280a7015a1414283836d04d606ac441888101220e0c26d8b3d09c22cea056c2330159021e0c781771112093411982ab0b5606cc0db808702b2029451d8505015b21dc36f82a31105021e182824d0b56105432a87070ba614141b4862b09760ff42018405064602b4043814a836f2e444ef80a50a0a072c0ac41b3831e0ffc0bb4195831e22240bb8069049a16ac2118195072a1c840d7c1af114e281446441af884e08cc0c68874832b22041e083db110d01a63758605174a192c5f08399151215d415580690dda1f5a034c06910e60bf443a4069849a16ac14682ed151e06342b4812f0c9208c40528069032a052c14883df110d06560a180ca80d301a45f689d3023d063e44485dd031e1f4c2148888831f22240bc807d08ee20e20bbc177112105e607a888882ef22240bb85f1111a03d61ee80f482ef22244a2882f02f222d40c7817902ee21fc444858710e20a9c146819504661164445419588460dcc2c383e9059e220434c839506c622120c7c8890e721cdc0c788fd1119063e1f58179911200443e94177911205dc0b884910b6505ce2588c4482d710cc5ad41518ac616ec0d940f5910e03d40a8817081eb03d4417816d062206940818541029a0d24148415182ea0fac3e940f587d603f40ba87d281d302844f94003800603a42fe81bb0aee065c07a414584a20a0207ac73b056503a60a280f501d205440bb891082a303a40bb897c828b28cc07ac17301d3000c4f18003028a000c074816b047203d418e40e981d205ac091c3e310a503a600189e3045e000c0a280e902462442074c1231196048c00180e9151e1af45bf8a35077623ca074c12301d2246a091c0030246051611c857e8247000c1f18045047223c407ac0a109ee1cc40a684730b9103a6289800281cf0d7c0f0407185ea0562001c00300e205dc117400380e20ac4073885500e2039c07a82b100060abc3c98852800701c424282d904720abc11780e90006048c21e83b1089e112c17084f90b6e01544cf41238b1605e40c7810503c6030a082c4c5024503a62428105014201c415782390236162c07482e1002a0b7400f83510722071a074c0a101d1041607380710562051408287c6828b01c4242858b01ce0ac420782d9028a0d1c11c82af098a06dc3e487cf0e121f0450685ab06ba136c35f87c3092616f42b18111175207020a2c071056202840a2870904720abc074c19502a1039e03880e7023603a42c582af08ce06bc481896b038e167c23541e186ee24d41c1893c838f0f3448141af80e206bc07441c192f2006c09141af897625aa0c7c19d175207e4100857903ca13e20bcc4c5013a02640bc81b5051105e604e89ac8037026400d4151898a06ac3718253139103a607480f51221039e07480e6828b162c0b982731792134423e40e987ca03a403881050ffd03a61f280e8824706d44f040e98246071c03881110782162c20780f504d60b0c11c82af045e0b5c0db84c5031e320450686bd0d7e1b04359864f09261b8440085ab0fee1fec38687f3073a136c18d87f50b7a0a742b1869117521a1c4bc80e90532051428283650656)) (q (ReplayFast.packedGroup 6 0x5c11083a50cce0a4c036811f0c9a18ec324864f11de0e8c1638a990ba22e52110c01f023205b409a80cf0cce010c4778715104203740d481c7054a02942e8870301e21ad4058822110250346036829301a1085603682b6840f207449988ef052a25020e8c16d174a074409a82070cce2482103c16d174a07441b083db123d07461b083e7119d072e09a816d0ccd06062218437047e06020ddc54b0159033e0cb80ce82c311442c18266819f05cc0fd81fd03f103160678b0515ca031454e40cd813a06740fc400180020e6428a836f061a0db420281a5047e0cd426a830b07a6062400e814b049e089401382550395007607f80f1004d00060f28197040e085428a83990312000412784a3039d00060c189a7017606ec0058197040e085410c80b90a2a0e642928251003a02740fc84230a8a0744020825700022b6c0668b64800305841688b3916660c54000416182c2033456a4161819a2b845688adf09020c4c0b0425795ae2d2c5a48b31168e0c845a6401d8172065c128801d04aa0982128c0f101fe00720ddc189043206ea127c1b301ae12b42a9424d89461252030c08500c2009a082c4870209090e46c83e311ad0176188811b065e0e4c137805d077a01ea02ec05700b9082e1058637125a1acc2bd403d807a05da120c419099e306a0bec17d000e195a079c0f303cd08f61c38389121d057e0d4815e847704d410f411d82e607b408e41d9921e0f8c48b406983b201a211cc99900d1027e04f80688037006c0344237943a01a20c8c19100d1072e0e58068846b0e7c0344231934601a2061c0c300d1054e0a98068845f0d6c03441bb837601a2112c6c700d1087e23e80688137026c03441b3836601a210bc9cf00d1066e0cd8068832b0654034413d827a01a2108c90300d1083e4b580688413252c034420386fa01a2100c4e700d107de0fb8068833b067403441f183e201a20fac1f500d1027604e806883d707ac03441e583ca01a20f1c1e300d1026604c8068832f065c03441ff89ca01a20fec23b00d107ee278806883f3080403441f389da01a20cfc19f00d107be0fc806883db13dc0344033806601a20f4c0f103cf02d40e341e18cfe0aa413b40e981d201a20efc56303bb262403441d981ee15dc4c440079772001a082c4d301ad000e00181048067000c01941d7800625e20b3c00302cd0206001808081f7000c07d413b800604ea0e5c003075d072600181ee836b000c0da41c780060dd20e0c0030411054e00181528163000c05841bb800607a2045c0030115036e00180da8373000c61041b7800615920d9c003051d06be00184a48353000c5ee41a180060a7a0cdc0031391065600183d082ff000c14540dd800603720bbc003049d05c6001821682d7000c0f341698006080a0b1c0030cd10546001850c8293000c361412b80061aa2093c00303bd043e0018b9c81af000c22a40278006009a04fc00309420a3a049c9e713d21022047c093011e0de41bf893c81270e041c4838f1271023e4a183871275020e1208068807307ec0344025925601a2011c16d0232027c00fc16d18dd00760018189011d005624480038a8e007c04980230c22005400e863100f610f42228083004a12f401c8003021e049c0a4806d01ae2b2409587b48293008c00f80930c6200e401281dd0f21035e00181270106043c1c6806d01ad049e01180930c2200e401287170e35035e001801f0126008c3088015003a18c403d80830072112c21e8ac7156e0e4c2dd84f91595000e00f80930046184400a801d0c6201ec21e84450106009425e8003089e00e42c182dd16ee2b345b983170f1a08cc034823716ad008e049801f0046035c1cc83c881af008c21e80390896049c27c402381260094287808301ae008c36840d78126143c21e801f13661d5c01283e70ee1000e01c800303061e0a001c1830006009439e87808107020c04940038126007c06b8003024e060c3bc4127812600e4225843d0a1e1bec0bb4003866e000c01181830291008e21e8039089613e4049801f05ba00541708023137e0e545c589b3024e084410e8179039225d20a4c0250f020f9c3bb400381260094001860b0f020f743bd40038292007c0498399066e113c012843d0072160c16e844b16e62dd419c8b790a02000c1b341498972024a06ac23700d102860b484c08127024c1f18093004a0282049c09301aa172c03440d5804a00e40c1877d02921e9411987a701aa113c21e85830c2e2d5c049844b088a13ec0fa81ed03362eac23f8b7682931cd4049c09303ae1e5c01287a7007203543d48183089e10f42c1844b0f4a13e430b86e6825700e424c81dc821f00e401287430f5d020e06b801e8073007c01c808301af0e64087408381061dd40c18753025600e420e8025003e1dc43b6804504661d6c2ec83930e8a1c3201cc03901ae1e7c049412b81ae1c9201cc03900d1035e06b816d0256007c17082df01760cf2095c0d700d2007c0b68135085e0b8416f80bb06e2058c10d85030b82065c0fd40d7804a054406b4119826a05b40a4408388ae020c034879f0072024a050c3d90f45024e012873f0f4d020e2d6801f082e0b8422583b108a610f44d385eb0b8e020c27e85210352225437c80550432030a041c01f089e114c16f843d04460892012c025064e1daa012c025139a) (ReplayFast.packedGroup 6 0x149402788e100220a4c103838101aa2542008c0bb07c6239400887f0809f02ec07983e311ca011446f8755017a0e4c1978111009e075c5ea40bd817603cc1f188e5008a237c1c9832f02e602f41d640f3902a211a05ec40705f102ee05d803111d102ee0f088e8814f164c086821701ee094c05382bb02cd02d605d80b5017a23940ed88e9017a239408f83eb0fe102f61068aaf0177060c05e80bb016a03cc2e6860f0a0502ee05e80b501e6069447580bb11ce04040f385ab082a02d40ea8025046606343aa88bf0b160444104802702ee05841eb80d51381040605a84ef03aa211c47080b5043e04bc257850911cd02ee47580bd016a075405d85ab040e063460288be817703cc08c80bd016a069408f870f02e602ea079c18303aa02f42e68613016a03544d540bd81e607f405e40f383aa003c0c540bd816a02f40ea84b7059226ac0cb821301e502f605a84b7032e02f407b8100840f075411988e683c30f0410a40b583c20f0410380b4842b2394106c3d911c5081e471811f07b2239205ac1e1016a1fc20f0c1e102da062a0f0c1d503c2062c00788e6805b003c01641e183c2062c0f3c11f0fe1078642381d50c6a23a20e0c3c507fa298c0e08a3e83ab060c46740c181820a8a0e8c5eb046902ee05d83a6802b15dc00a418b831623920e2c2a9051a07820b2c09d02c9064e0c981c481db04d407641c587c623920c9c1c5032507261ee88e28327047c0c941c58396211a076c22501d9041e04c81e303dd02be04c80af03c62e6a037c30b00dd02ee00d816d023202ec04e81c681df041c0778128838308341b541bd87c6232a0dac331129905460a689e50405038e0a880e2835f060c307402d823e1fea003c02d000e195c0de418b87c623a20c3c10b00b204a2042c03b010a06d20bcc1e302ed05d60b1825304c5021e36f86f5010d05c659a8b3708422bd20b5c99b11b505a60d481b8825b0ea40478b22823f0e5c07b8175082a05340a38807185204b408f818680ef01dc087416180320c342b383a681eb075c4bd802681db044406d40eb83ae0b1206dc13501b5032e07b8bc2815b0f8c48c409783160582046c0eb11b100c62f88031175a02b404681630be2120a046c5b506f500c65d680ad006215bc2bc8222806303d4018803903f217c421185870bca08640b980ed080602b419685f10b0e025c2d381af0382122c3c540318be2161c2d38bad08f617c40568031052e03d42b78171083211042da80cb03821014046805502f100c65d680ad0be20bfc0b48031032e06220b4c5f1183d03d65d680ad065a17c40b580f502d207120b5c1d103de17c42c380ad0b4e05ac10d84a7039107465d681d104be028a0e8c0ad0b0e17c42d38bad01da10d426381628313134c2638038816f05cc1aa40ad8be20cb405b81d1171206240c281c5015a140c0a1895e83a317c4308875507d21c2a06ec0dd023106ee0b98118836b015c01341958802061e02c810e83030ed402a41658132009a073c373011e28ec07340dd81ba007a08fc03b008604b2089c177177a009a082c5ad0bd205a42e240ed8be2306a068c5e3059d032e2da8240819305cc18140158bf60052059c447030102c62538164813f060c0ea4061830e0182046c1890209006e059801a80eb062c2ad80d680a7061c0da404d85360562007c00f00ea2a244a28847001e01d4308894507d21ef2009c8e9008a237a007c2ab001e01d45448611019e108c1cc8013009a203c2c08818809b0fa449482fd125d004e03a842307322a2430880cf155e0aac009804d07b623bc2c08812809b200c2c0880480270fa4058400f80ea1844544800f096e117c28b856f0026027c0ca400f80ea013421183991512033c1ac81130a82040c4cb8bd300a6052c007808d03fa032a026c0d1055601d454480c9009a174438186b500ea2a2430880cf03fa0fa4406881d13860e0c1728817073210ac5b840d180ea251442980c980ea1844067841d0192011449840c980ea18444a2811e80eb005c07680d10c0a03240dd81d1022207f403a800105fa23fa03ac76f032e00e407985450132027403a802683a3181406880ed10a606ee20e81ba819318142ff80d101da107406481bb808a047e1f587bc8193173416182c10016246442985ab0ffa232c2b4828d031a03244ae40ed8b9a0b0c0764033836607f401940f3837607ba068c5cd05860344076c74502ea153c00b8bcb05820b22068c0cf1262033c30288f2809b005c026861111d2273442385ab016a201405585690aea1fa205ac3c101630f7c471404d8c0a23a200bc119003e02c40b68ba506c2005c3c7804301e203b40f340178162072c4a2801f0232010c1b0816d07ba1e1c07880f7002e02d402640b1803e03dc05881cb128a17fc0c181d102da2e941b080cf002e0344414893f042a2522068c01f0bfe046404a80e5019e013405283db11de034440f404d803e0464021816d077215342a78099009903461c180d081630f6c058404d809a071a076c099023102c608c8099003e0464021816d174a0d84067811f016203cc42582b501da1e8405a40f3803e0464021816d174a207438c80f28163047c00f8119008602540b68ba506c2033c08d81cb0f4206a40e380f1014a02c4103411f928a17d40c181d10232025400f80e502da0d8409a80cf0ae6))) (q (q (ReplayFast.packedGroup 6 0x2e9c107402f829e166418e81ed02e61a8407b83ab040600bc04440bf8ece00a203ec0690ff202ec09287670c8224542bb822f048e01f401488c680fb018c11981c480d70f944788063071200dc4278233051a04241d480d5167d00de119828d0236053c15382f708f20fa416783ef07e61a6434d83eb125a280c3578159014a00343b3816f122a244447d81050a42060c4898c1706e223c463b89c4801b0a9c119828d059e1a64496815901520294549807d0d361abc50183eb05ee04cc09883f307de04bc1f48479029e09ac01b80d107be01ac06380bf001a04540b9805315ba043c03d400d86860d0423082db001900de07281470296025410181150712314c1a1834108c2136416d80370c3a189433686910cbe2df45bd82a112ae07ac0f88b2e822b23dc01888f2821f00c447f852103060dba07ac471109902be19880ae81d7104c1f840e787f60652017c1fb005d038e228817480f3162c03c40e18b9a05aa06fc31106010046194801081b30c8c00840c9864a0042062c391002102e61778010814f0bcc008409f89520042049c2f10021023e2598010810b0c64008407380e60042040c309002101fe183801080f3045409d406380f2047c3fd83df120e01e408f87fb0782018a03cc1d90782241c1ec890e80c70fac48b40618976004202fc3a1002101560f681c880a70e6c008405182b6029a023c41d01be00fe1f5891a807700ec2f68041155e1b542be843b041e0aca01dcaaf033100e621387bc805706ac10880c3044e05140424029835603540cb8007033602c40ba401f872a0042003c1e5000d006607c814b0ada032404c816500f2038c0708128801305cc0a84007800e00e426484cb03121124226844103de08040d9815300120ba40148165076a102420d84150832036403f825d01ce01ec0c9400983de113422084490072054c0d98201087200240a0801f00560ed400c841b0c8900ae01581ef0012050c2268441089200e40a98141013a041c0d984c90996062407a808f075214c2015c01f0072132c26481ef001205040a1809d031210541228597076a00ac0df8061139627444da817d1371007e003800903de113401c84c909960624115822d013e09141da81ad02c900260f7809d089a112401c8201000e13242658189001204fc01f8415003e01542cb83b513da059401d8061045201ec018897f04cd00fe00481ef089a1104224803902a606cc10084c90996062401f81c301ce011c0b7841b03a601540598a78808f07bc04e8046807f00e426584c903de002404e8107089a00fc023c1a10251006600c83b509be105c322403f827e05740b7841b035206040dc400983de0274083844d0882112401c81530366080400384cb0312051c20083fb026e04d41a6810f01ea00fc00483a9029202cc2c3805f018900fe0f7809d089200e41008007031210e401f8061045201ec018898b04ce160c0d28047077d00fe0c4803b835a08aa014c03b05d2043a004c09d01ea04b2003c1ef02e607bc0c48107013a075422681ef000e0444042400783ae10e40f78039007e08042248441089a020413584c909960624003800900320ed402a841b082e137a004c13f013a0594075806100c60024491808f08de105412d4009827e025426b8009012600a420a80b300a100a609f805504b627fc53a81bf005211a4536400783de075c04e803f089a062408880eb00c2014c0048afb16422bc40038af680a70694047403f807207fc01c81ef0696080422484410872113404084c90996062406c81cd00aa014c115803f01720ea41d385030956162c0d7403f889a00fa029c1ef013a041c02941cd889a07bc0c483b502ca0ba40e641d783fe00e20eac0530455072e10c81ee839316b42e4419381662daa0c8c203032e0b4a045c135044a0094045418b83f226540f7418781ee080c010867d080206740c38026830b0824001404382da046400f8043004a07a20c1c305002100fe0888164800300040cb803f03fa00e20b5c18302d502360c1808c82f7060c121400b8306002a0aec18302b901fe0c1807e82df060c0bd41678306234a0b0c18311a905260c186168203060c46c40f38306234205ec1830fdd02ee0c188d6816f060c3a840b38306184a044c1830c29020e0c1884480f7060c160405b8306237202bc18311b500fe1cc803f0a8a108a01fc0570a9600fc0cb80ba807f0e6401f84c3034a07dc30280c90286016a01fc399007e00ec041853d0112047c03d4089807e020c0f981ff019e0e6404481f7134e0c144d981a50396050c35180b300ea0982059c1830a7a093416080b2810702dc01fc03f00af07f42aa403f83e60e64067854b0a7a020c05e803f023e01ec55e89b3068a015c19a8149024d01ee03d8bff061a0dba05ec54b017700040f740b783ea1552002c1830009025e21f8185012d00be2028173046e10140b980b706a600bc2a78190816b01e4008404f884a0042009c5d5160500460278011002602d42f7819311d1013e00988468023004447340138022239c00988e5016a0f8c09c88e8802702d401880cf083a004a008c011108e02d402788e50062007c47481030391013e51b8011108e168c05a4011816a00440ea804f017623940b788be817702d401883eb11d1013e02780b5816a23b2027c1d5017603cc07e83e311ca) (ReplayFast.packedGroup 6 0x5cc02080210296101409b83e900a60d4401680a7004d004e1198003023614942dc814902de01045848b2b03ea0532004c0290a4a004c07e800904660072004c5b90292002410f401d8006013c036801c8057136c26b803d0eb20aec06a80cd0cee05e4015404180060f7c081884c807b05cc0018815007a03f41ef80f4807b000c0b984d7102a046c009816f07ce014c1ab80b907be213201ac003023620540b7801311e6136c1c4802904661494019c2bb0b72164c06a895b12ca0772009c003102a046c0b78003005208cc009806d07d60076105805d11fd004e0298013028600cc00e8103006900761a883fd17ca00742c98419019200f41eb401d97ca020400e40338026106405c804b012600b401a8033078a01fc09581b5003900d62dc8248806700cc0f180c28067164c20c8112805b024c2c98419022e02041fc83d7076605fa009c593083216e40108013012e05cc0a58035130a04dc053802702ee0102014c00307d60402009c0b9077d00262038bf08007000c004811f005d002620e800300260024016802908ee012403480328053000c004802d072e00a2016c06701f2265c369858d005a0e5c0868111016a03ec01081a6805b10740098019037900260018009083a004c00c80cb037900260018009005a103420e8051002500260018009005b107423b80cb0091002600180cb083a004c00c80091181004e20e817b07820f640b04003817a004c01783e30ffa000c03180190fce1c2c0fe807c8027000c03180bd083a005c01680cf0f7a20043f9803108b9000e38580130006010c3de4003802602143ff80bd083a000c3f980450ffa00c440085ab00f2136c20984150e1608cc1c480590fce2a3c37a805480b316ac155858b12c6021a02ac5bd0ac600e601480d5032e09a41318107056600744f6855d00b2310a009c4b5005d000e001807300a9000e01c80030a4a02141c9808900aa000c01c8393034a0e3405e823302da20040328c8500d601ec06a801280d705cc1e0805500720e4c197870b06a2164423a80df01fe01bc051841102a5015601c832f000620040c180c517a20dac28280a500aa021403287ff034a281c0b6870517c61ef202ac0c5030600bc02a806b00c20362035c0b90861015632d802e80731fd402a808d007201ac2a087f6811b01cc3fa8003100202f40b9808c80ab1fd402a87f700d60f6c01c4089835e108a01cc003100202f402981a502da00e202ac0b907ce118a001c055000600c43fe83dd0fee0f9c05c4055800600c43fe854105c5000e05e80190fce164c02a802f07c61ff438582bb000605bc104405580aa06ec0174055817a08cc09a870b083a0e3c00c87e7057a029402a87ff081e044431e8095029603fc06d4055857a04d42d680550406300410e825f01d1021605e8085100202243f9811d02e61fd4046c119007102263858089002a1ff2044c0851002019420e870b008a1ef408c816d013a02640e380a50d1a022c3fa4085883a00c438081d1063d01e605e823310020b34032c70b017a0a9415580dd0f79000e03c800302de0092024c083003220fa020c08107ad00ce0178049081e0f040288033154e0102028c0f7072e00645e1812901de0f54085867d02ca0674051802700a2006c4614051803200bc42b851d119900ce1e08121008200bc07b8005072e162c0888065014600d420883d700e601fc0428bbf00a200cc059407387c200ba032c09102c9010600c80891189002607b839702e60024101813d014604342c58bc30822100403280e7050e01040a98150809301cc0174019803202bc0248069005e0124039c3c107b2242a024c02f00e62abc0564019815e09ac00c817300120124039c02f00cf0f8c51a400981ee080c09b8173000a0f041cb81870cfa0f542c28589033a067c0948153024e002406f8072803300bc0508019078227ec0178b7f09b61af4031864f0272186c4f84019805e0f8c057826b11e61dbc5bf86bd125a193c30d891b0b46048c046815702aa23fc097806707b2006448440a1805e028405883e311e502c6050802f078227ea050c02f081e02bc5bf86bd0d7e24b424980a1078211dc05885bd07ea2e0c1ec884c816302bc07b81de814302bc07b81df005e2dfc35f84930d7a24b41c3840f015e0f8c2de80eb07ea02545c180a110a502be01780750cb601d401783c108610126017839701f209ac0a581370cfa0124093810b172602461f0807280ef0f0c003816280eb0f94017406b87b200be017806b122201d42d1897c80eb01dc0358911109e0c7405880f7032101ae03b88c7005e02ec035884f0272018c01b819701aa1fe400380f70122077413083cb00e901ae03b88c7005e1d9c05d85a3057e17bc3fc806b032204d40574077817e24440178077109e1a54058c16f01f902be11280f1015e05a203bc76701d900be01787f900ee0fac488407d832e02c408884b7039e06c40b281ef03f2133407181b280ef00bc3fc83c112ed00be0178477109d00be017891100fa00bc4888077078203dc0cb89050cfa03bc044c3db016901de0178911021a162c25f8077096e07f428c826c80ef01dc478802f122202ec03180b3047a08cc5df8061071603545a940778ece03dc6168191040601dc5e1402f829e1d9c2cc831d005e03dc0c881dd00420434088823901f6)) (q (ReplayFast.packedGroup 4 0x17c2114007800e0084017802b001e018c11980270ede004409a816d0232037411d8025012a027415288f302be0e2405280d30c6e288404588fe80231dbc0178003001e018c01688530496081401b88ff119604744798389001e018c11981ab01aa05c44ac801100da01c405482a10d1e068a008c0d50036047420a801f0306108c0e08b49002209f4632809f011e100c19980d7036e15841eb85c3019a05da008c0d900760042016c00307d62462015c03f0005001e0038013804200ba003c029000e018c001811b002e033c0078046800f00a42dc8525035e000c0038293046603545a04007802616e429281af00060bac48d8233031a232c0158853000e05cc0a1820f04620efc04d402b800605b403a4007846614942dc80030236053c155820502de23fc06a81970186083c5a781f9000e072c10d89870505009e1f58002802716e429281af002600a2010c3e50005004e11980d51611002629285b90012004c017814907c623cc1c280211646116c1d4402180262054001811b02dd004e004800300260fac47940138026009415d85930309004e00e85250b72004c20e8045001200d40a180d5041e065c047818a803b0fa400140138052149400488151092214c015823300260e240208032801300a440a800300121c8c429802b0026) (q (ReplayFast.packedGroup 3 0x3a004c007001a006400483c10022006c391801510a9006e003800d003200c4031800312da05b448e81a50cde0fa400f89008023001c00680190062018c0018233031e24341ef8002801b002405b80830042010c0174009800601d40318003029e09ac00380310016003402d8a8f040a1ab436f8167003a007c0c18bdf00ae0384366856907de0fcc0528ba306de03cc28280c118a5001e01380090052001c3b788cb003200440118852802300a400488cb003600a400180091196006400383e90021006e0318019083a00dc0014009800601d401380070ae22fcc03189190012001a008c5f5001d001e0038028801f) (ReplayFast.packedGroup 2 0x1d0002001c030820e8003001c00e806100021d1c06a8007000a065c03b803880030024000801700250006004800702720034041826b0006002c03a800d0012001c30280cf0002003c079816701560132006c009000e000c00c860507d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18486 : (runProg 6 (evenMask 217) (s18486,get4 s18486 0) p18486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h44 h64 h78 h84 h87 h90 h92 h93 h94 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u41 := (R u44 (R u43 Z2210 43) 44)
  have u47 := (R u44 (R u43 Z2211 43) 44)
  have u35 := (R u44 (R u43 Z2212 43) 44)
  have u59 := (R u44 (R u43 Z2213 43) 44)
  have u11 := (R u44 (R u43 Z2214 43) 44)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5011 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1147 u94 94),Z6380,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 Z2324 109),Z3305⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1407 u92 92),Z6684,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2576 49),Z3575⟩,⟨⟨(R u78 Z503 78),(R (R Z5736 u29 29) u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1781,(R (R Z7334 u16 16) u94 94),Z1781,Z1781⟩,Z2785,Z3883⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6084,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u8 Z2059 8),(R u90 Z2992 90),Z4580⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5046,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1192 87),Z6428,(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2481,Z3323⟩,⟨⟨(R u78 Z293 78),(R Z5485 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z6778 u16 16) u64 64),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,Z2659,Z3620⟩,⟨⟨Z596,Z5776,Z596,Z596⟩,⟨Z1882,(R Z7385 u16 16),Z1882,Z1882⟩,(R u87 Z2833 87),(R Z4196 u22 22)⟩,⟨⟨Z936,Z6160,Z936,Z936⟩,Z2092,(R Z3099 u108 108),Z4682⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1238 84),Z6472,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u113 Z2511 113),Z3413⟩,⟨⟨(R u8 Z356 8),(R (R Z5655 u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1621 u93 93),Z6870,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨(R u78 Z702 78),Z5840,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1965,(R (R Z7651 u64 64) u92 92),Z1965,Z1965⟩,Z2871,(R Z4354 u22 22)⟩,⟨⟨(R u84 Z1022 84),(R Z6246 u16 16),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R (R Z2204 u108 108) u110 110),Z3186,Z4929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5288,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z6600 u64 64) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,(R u49 Z2528 49),Z3496⟩,⟨⟨(R u65 Z446 65),(R (R Z5718 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7013,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2759 u22 22),Z3829⟩,⟨⟨Z773,Z6012,Z773,Z773⟩,⟨(R Z2020 u47 47),(R Z7783 u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2942,(R (R Z4530 u29 29) u93 93)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z6316 u94 94),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u44 (R u43 Z2247 43) 44),Z3260,(R Z4963 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5026,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1179 87),(R Z6400 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R (R u109 Z2328 109) u110 110),Z3309⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1411 u92 92),Z6725,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2603 113),Z3585⟩,⟨⟨(R u107 Z545 107),(R (R Z5740 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1819 107),(R (R Z7342 u16 16) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2795,Z4056⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6108 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u8 Z2065 8),(R u107 Z3033 107),Z4600⟩⟩,⟨⟨⟨Z35,Z5054,Z35,Z35⟩,⟨(R u87 Z1196 87),Z6438,(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R Z2485 u110 110),Z3327⟩,⟨⟨(R u8 Z305 8),(R Z5491 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1579,Z6822,Z1579,Z1579⟩,(R u84 Z2664 84),Z3639⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5794,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1888 u108 108),(R Z7393 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2847,Z4224⟩,⟨⟨(R Z960 u20 20),Z6188,(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2099 u72 72),(R (R Z3104 u92 92) u108 108),Z4704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5260 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1275 u26 26) u29 29),Z6488,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u113 Z2515 113),Z3432⟩,⟨⟨(R u8 Z363 8),(R (R Z5659 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1630,(R Z6877 u64 64),Z1630,Z1630⟩,(R u113 Z2712 113),Z3793⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z5860,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨Z1982,Z7661,Z1982,Z1982⟩,Z2880,(R (R Z4472 u29 29) u93 93)⟩,⟨⟨(R u84 Z1031 84),(R Z6264 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u107 Z2234 107),(R (R Z3209 u94 94) u110 110),Z4933⟩⟩,⟨⟨⟨Z141,Z5301,Z141,Z141⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z6620,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R u49 Z2532 49),Z3517⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5722 u29 29) u93 93),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1754,(R (R Z7067 u16 16) u64 64),Z1754,Z1754⟩,Z2770,Z3847⟩,⟨⟨(R u78 Z804 78),Z6032,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z2043,Z7805,Z2043,Z2043⟩,(R Z2971 u26 26),(R (R Z4535 u29 29) u93 93)⟩,⟨⟨Z1122,Z6328,Z1122,Z1122⟩,(R u44 (R u43 Z2251 43) 44),Z3291,Z4993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5035,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1184 87),(R Z6410 u92 92),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2335 45),Z3313⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1423,(R Z6747 u64 64),Z1423,Z1423⟩,(R u113 Z2616 113),Z3601⟩,⟨⟨(R u107 Z554 107),(R (R Z5744 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1837,(R (R (R Z7361 u16 16) u64 64) u92 92),Z1837,Z1837⟩,(R u87 Z2820 87),Z4094⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z6120,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,Z2076,(R u107 Z3042 107),Z4612⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5214 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z6446 u64 64),Z1201,Z1201⟩,(R u49 Z2495 49),Z3372⟩,⟨⟨Z341,(R Z5498 u22 22),Z341,Z341⟩,⟨Z1604,(R Z6842 u92 92),Z1604,Z1604⟩,(R u84 Z2669 84),Z3677⟩,⟨⟨(R u45 Z631 45),Z5802,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u109 Z1925 109),Z7426,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2859,Z4248⟩,⟨⟨(R u84 Z970 84),Z6216,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3139 109),Z4716⟩⟩,⟨⟨⟨Z88,(R (R Z5264 u29 29) u93 93),Z88,Z88⟩,⟨(R u90 Z1283 90),(R Z6540 u92 92),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2519 113),Z3464⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5709 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1661,Z6909,Z1661,Z1661⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨Z738,Z5972,Z738,Z738⟩,⟨(R Z1991 u110 110),Z7674,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2888,(R (R Z4514 u29 29) u93 93)⟩,⟨⟨(R u84 Z1038 84),(R Z6282 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u107 Z2238 107),(R (R (R Z3234 u47 47) u59 59) u64 64),(R Z4954 u22 22)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z5443 u22 22) u29 29) u93 93),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1365,Z6648,Z1365,Z1365⟩,(R u113 Z2552 113),Z3545⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5727 u29 29) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1769,(R Z7301 u16 16),Z1769,Z1769⟩,Z2776,Z3866⟩,⟨⟨Z813,Z6050,Z813,Z813⟩,⟨Z2048,(R Z7822 u64 64),Z2048,Z2048⟩,(R u90 Z2982 90),(R (R Z4544 u29 29) u93 93)⟩,⟨⟨Z1133,Z6344,Z1133,Z1133⟩,(R u45 Z2309 45),Z3296,(R (R Z5003 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1188 87),Z6418,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3318⟩,⟨⟨(R u78 Z281 78),(R Z5478 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1436 u26 26),(R Z6771 u16 16),(R Z1436 u26 26),(R Z1436 u26 26)⟩,Z2645,Z3614⟩,⟨⟨Z559,(R (R Z5750 u29 29) u93 93),Z559,Z559⟩,⟨Z1873,(R Z7372 u16 16),Z1873,Z1873⟩,(R u87 Z2828 87),Z4110⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z6140,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,Z2083,Z3052,Z4636⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5219 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1229 87),Z6464,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u113 Z2507 113),Z3394⟩,⟨⟨(R u87 Z345 87),(R Z5507 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1615 87),Z6857,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u84 Z2673 84),Z3735⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5818,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1955,Z7540,Z1955,Z1955⟩,(R Z2866 u64 64),(R (R (R Z4328 u22 22) u29 29) u93 93)⟩,⟨⟨(R u84 Z1016 84),(R Z6238 u16 16),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2175,Z3158,(R Z4922 u22 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5280,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1341 90),(R (R Z6568 u64 64) u92 92),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2523 49),Z3489⟩,⟨⟨Z406,(R (R Z5714 u29 29) u93 93),Z406,Z406⟩,⟨(R (R Z1677 u92 92) u94 94),(R Z6981 u64 64),(R (R Z1677 u92 92) u94 94),(R (R Z1677 u92 92) u94 94)⟩,Z2737,Z3817⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R Z5996 u94 94),(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,⟨Z1996,(R Z7742 u92 92),Z1996,Z1996⟩,(R u49 Z2902 49),(R (R Z4522 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z6298,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u44 (R u43 Z2243 43) 44),Z3239,(R Z4959 u22 22)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5451 u22 22),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1385 u11 11) u59 59),(R Z6670 u64 64),(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,(R u113 Z2556 113),Z3553⟩,⟨⟨(R u78 Z498 78),(R (R Z5732 u29 29) u93 93),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1777,(R Z7316 u16 16),Z1777,Z1777⟩,Z2781,Z3875⟩,⟨⟨Z822,Z6070,Z822,Z822⟩,⟨(R u8 Z2053 8),(R Z7851 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u90 Z2987 90),Z4560⟩,⟨⟨(R Z1142 u94 94),Z6356,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u109 Z2320 109),Z3301,(R (R Z5007 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5021,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1175 87),Z6384,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u109 Z2325 109),Z3306⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5456 u22 22) u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1408 u92 92),Z6692,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2579 49),Z3578⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5737 u29 29) u93 93),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1782,(R Z7335 u16 16),Z1782,Z1782⟩,Z2786,Z3884⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6092,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u8 Z2062 8),Z2993,Z4584⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1193 87),Z6430,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R (R Z2482 u108 108) u110 110),Z3324⟩,⟨⟨(R Z296 u72 72),(R Z5486 u22 22),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6787,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u84 Z2661 84),Z3632⟩,⟨⟨Z602,Z5789,Z602,Z602⟩,⟨(R Z1884 u108 108),(R (R Z7387 u16 16) u64 64),(R Z1884 u108 108),(R Z1884 u108 108)⟩,Z2834,(R (R Z4210 u29 29) u93 93)⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z6168 u64 64),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,Z2096,(R (R Z3101 u92 92) u108 108),Z4684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5252,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,Z6476,Z1242,Z1242⟩,(R u113 Z2512 113),Z3417⟩,⟨⟨(R u8 Z357 8),(R (R Z5656 u29 29) u93 93),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1625,Z6871,Z1625,Z1625⟩,(R u49 Z2688 49),Z3762⟩,⟨⟨(R u78 Z708 78),Z5843,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1967,(R Z7654 u94 94),Z1967,Z1967⟩,Z2874,(R Z4356 u22 22)⟩,⟨⟨(R u84 Z1025 84),(R Z6248 u16 16),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z2206 u110 110),Z3195,Z4930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5289,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z6606,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u49 Z2529 49),Z3498⟩,⟨⟨Z455,(R (R Z5719 u29 29) u93 93),Z455,Z455⟩,⟨Z1731,(R Z7056 u16 16),Z1731,Z1731⟩,(R Z2760 u22 22),Z3830⟩,⟨⟨Z774,Z6016,Z774,Z774⟩,⟨(R (R Z2021 u35 35) u47 47),(R (R Z7793 u64 64) u94 94),(R (R Z2021 u35 35) u47 47),(R (R Z2021 u35 35) u47 47)⟩,Z2946,(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R u87 Z1071 87),Z6320,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u44 (R u43 Z2248 43) 44),Z3261,(R Z4964 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5032,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1181 87),Z6402,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 Z2330 45),Z3310⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R Z6730 u64 64),Z1412,Z1412⟩,(R u113 Z2604 113),Z3586⟩,⟨⟨(R u107 Z547 107),(R (R Z5741 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u107 Z1827 107),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2810 u23 23),(R (R Z4078 u29 29) u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6112,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u8 Z2067 8),(R u107 Z3035 107),Z4604⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5055,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1197 87),Z6440,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u49 Z2490 49),Z3328⟩,⟨⟨(R u8 Z309 8),(R Z5492 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1582,Z6823,Z1582,Z1582⟩,Z2665,Z3641⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z5797,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1890,(R (R Z7394 u16 16) u64 64),Z1890,Z1890⟩,Z2850,Z4234⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z6204,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,(R Z2100 u72 72),(R u45 Z3108 45),Z4706⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5261 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6492 u64 64),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u113 Z2516 113),Z3434⟩,⟨⟨(R u8 Z365 8),(R (R Z5660 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1636,(R Z6880 u64 64),Z1636,Z1636⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z5956,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1985,Z7662,Z1985,Z1985⟩,Z2881,Z4480⟩,⟨⟨(R u84 Z1034 84),(R Z6266 u16 16),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u107 Z2235 107),(R (R Z3210 u94 94) u110 110),Z4934⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5303,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1360,(R Z6628 u64 64),Z1360,Z1360⟩,(R u113 Z2549 113),Z3519⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5723 u29 29) u93 93),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1755,(R Z7117 u64 64),Z1755,Z1755⟩,Z2771,Z3849⟩,⟨⟨(R u78 Z806 78),Z6036,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z2044,(R Z7807 u64 64),Z2044,Z2044⟩,(R Z2972 u26 26),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨Z1124,Z6332,Z1124,Z1124⟩,(R u44 (R u43 Z2252 43) 44),Z3293,Z4994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1185 87),(R Z6412 u92 92),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2337 45),Z3314⟩,⟨⟨Z244,(R Z5467 u22 22),Z244,Z244⟩,⟨Z1432,Z6758,Z1432,Z1432⟩,(R u113 Z2617 113),Z3602⟩,⟨⟨(R u107 Z556 107),(R (R Z5745 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1849,(R (R Z7362 u16 16) u94 94),Z1849,Z1849⟩,(R u87 Z2822 87),Z4096⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z6124,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2077,(R u107 Z3044 107),Z4616⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5215 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1221 8),(R Z6448 u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u49 Z2496 49),Z3378⟩,⟨⟨(R u87 Z342 87),(R Z5503 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1605,(R Z6849 u94 94),Z1605,Z1605⟩,(R u84 Z2670 84),Z3680⟩,⟨⟨(R u45 Z633 45),Z5804,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u109 Z1930 109),Z7462,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2861 u64 64),(R Z4322 u22 22)⟩,⟨⟨(R u84 Z971 84),Z6220,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109),Z4722⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5265 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1284 90),(R Z6548 u92 92),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u113 Z2520 113),Z3465⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5710 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1671,(R (R Z6931 u16 16) u64 64),Z1671,Z1671⟩,(R u113 Z2720 113),Z3811⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),Z5978,(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,⟨(R Z1993 u110 110),(R Z7677 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2889,(R (R Z4516 u29 29) u93 93)⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z6284 u16 16),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,(R u107 Z2239 107),(R (R Z3235 u47 47) u64 64),(R (R (R Z4955 u22 22) u29 29) u93 93)⟩⟩,⟨⟨⟨Z176,(R Z5446 u22 22),Z176,Z176⟩,⟨Z1371,Z6660,Z1371,Z1371⟩,(R u113 Z2553 113),Z3546⟩,⟨⟨(R u78 Z492 78),(R (R Z5729 u29 29) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1770,(R Z7303 u16 16),Z1770,Z1770⟩,Z2778,Z3868⟩,⟨⟨(R u78 Z815 78),Z6056,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z2049,(R Z7832 u64 64),Z2049,Z2049⟩,Z2983,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨Z1134,(R Z6348 u64 64),Z1134,Z1134⟩,(R u45 Z2310 45),Z3297,(R (R Z5004 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5042,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1189 87),Z6422,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3320⟩,⟨⟨(R u78 Z282 78),(R Z5480 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z6772 u16 16),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,(R Z2650 u20 20),Z3615⟩,⟨⟨Z565,(R (R Z5751 u29 29) u93 93),Z565,Z565⟩,⟨Z1875,(R Z7373 u16 16),Z1875,Z1875⟩,Z2830,Z4112⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z6148,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,Z2086,Z3067,Z4648⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5220 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1231 87),Z6466,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u113 Z2508 113),Z3395⟩,⟨⟨(R u87 Z346 87),(R Z5508 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1616 87),(R Z6862 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u84 Z2674 84),Z3756⟩,⟨⟨(R u109 Z657 109),Z5819,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1956,Z7553,Z1956,Z1956⟩,Z2867,(R Z4332 u22 22)⟩,⟨⟨(R u84 Z1018 84),(R Z6240 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z2201,Z3176,Z4925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5282,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1342 90),(R Z6572 u94 94),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2524 49),Z3491⟩,⟨⟨(R u1 Z414 1),(R (R Z5715 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7009,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2748,Z3818⟩,⟨⟨(R (R Z750 u11 11) u47 47),Z6000,(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,⟨Z2006,(R (R Z7753 u64 64) u92 92),Z2006,Z2006⟩,(R u113 Z2928 113),(R (R Z4524 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z6300,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u44 (R u43 Z2244 43) 44),Z3246,(R Z4960 u22 22)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5452 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1397,(R Z6672 u64 64),Z1397,Z1397⟩,(R u113 Z2557 113),Z3555⟩,⟨⟨(R u90 Z499 90),(R (R Z5733 u29 29) u93 93),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1778,(R Z7326 u16 16),Z1778,Z1778⟩,Z2782,Z3880⟩,⟨⟨(R Z828 u72 72),Z6072,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u8 Z2056 8),(R u90 Z2988 90),Z4568⟩,⟨⟨(R Z1143 u94 94),(R Z6364 u92 92),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u109 Z2321 109),Z3302,(R (R Z5008 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5022,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1176 87),Z6388,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u109 Z2326 109),Z3307⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1409 u92 92),Z6696,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2588 49),Z3582⟩,⟨⟨(R u90 Z505 90),(R (R Z5738 u29 29) u93 93),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u107 Z1815 107),(R Z7337 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787,Z3885⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6096,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2063,(R u107 Z3028 107),Z4592⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5050,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1194 87),Z6432,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R (R Z2483 u108 108) u110 110),Z3325⟩,⟨⟨Z300,(R Z5487 u22 22),Z300,Z300⟩,⟨Z1572,Z6800,Z1572,Z1572⟩,Z2662,Z3633⟩,⟨⟨(R Z613 u108 108),Z5791,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1885 u108 108),(R Z7388 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2840,(R (R Z4212 u29 29) u93 93)⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z6182,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,(R Z2097 u72 72),(R (R Z3102 u92 92) u108 108),Z4696⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5258 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1245 84),Z6480,(R u84 Z1245 84),(R u84 Z1245 84)⟩,(R u113 Z2513 113),Z3418⟩,⟨⟨(R u8 Z359 8),(R (R Z5657 u29 29) u93 93),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1626,Z6872,Z1626,Z1626⟩,(R u49 Z2694 49),Z3763⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5854,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1976,(R (R Z7659 u64 64) u94 94),Z1976,Z1976⟩,Z2877,(R Z4360 u22 22)⟩,⟨⟨(R u84 Z1027 84),(R (R Z6256 u16 16) u92 92),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u107 Z2232 107),(R (R Z3207 u94 94) u110 110),Z4931⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5295,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z6608,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,(R u49 Z2530 49),Z3500⟩,⟨⟨Z459,(R (R Z5720 u29 29) u93 93),Z459,Z459⟩,⟨Z1742,(R Z7062 u16 16),Z1742,Z1742⟩,Z2764,Z3842⟩,⟨⟨Z775,Z6020,Z775,Z775⟩,⟨Z2025,Z7797,Z2025,Z2025⟩,Z2958,(R (R Z4533 u29 29) u93 93)⟩,⟨⟨(R u87 Z1072 87),Z6324,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u44 (R u43 Z2249 43) 44),Z3262,(R Z4965 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5033,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1182 87),Z6404,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2331 45),Z3311⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5461 u22 22) u29 29) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1419,(R Z6732 u16 16),Z1419,Z1419⟩,(R u113 Z2605 113),Z3598⟩,⟨⟨(R u107 Z548 107),(R (R Z5742 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1828 107),(R (R Z7354 u16 16) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2815,(R (R Z4080 u29 29) u93 93)⟩,⟨⟨Z883,Z6116,Z883,Z883⟩,(R u8 Z2068 8),(R u107 Z3037 107),Z4608⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5210 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1198 87),Z6442,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u49 Z2491 49),Z3351⟩,⟨⟨(R Z326 u23 23),(R Z5493 u22 22),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1591,(R Z6828 u64 64),Z1591,Z1591⟩,(R u84 Z2667 84),Z3671⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5798,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u45 Z1892 45),(R Z7395 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2853,Z4236⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z6208,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,(R Z2101 u72 72),(R u109 Z3134 109),Z4708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5262 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1278 u26 26),Z6508,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u113 Z2517 113),Z3436⟩,⟨⟨(R u8 Z369 8),(R (R Z5662 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6883 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2714 113),Z3795⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5960,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1988,Z7664,Z1988,Z1988⟩,Z2883,Z4504⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R Z6270 u16 16),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R u107 Z2236 107),Z3211,Z4935⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5307,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1361,Z6630,Z1361,Z1361⟩,(R u113 Z2550 113),Z3521⟩,⟨⟨(R u78 Z486 78),(R (R Z5724 u29 29) u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1756,(R Z7131 u92 92),Z1756,Z1756⟩,Z2773,Z3854⟩,⟨⟨(R u78 Z807 78),Z6044,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z2046,(R Z7811 u64 64),Z2046,Z2046⟩,Z2973,(R (R Z4540 u29 29) u93 93)⟩,⟨⟨Z1125,Z6336,Z1125,Z1125⟩,(R u45 Z2299 45),Z3294,Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5038,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1186 87),(R Z6414 u94 94),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3315⟩,⟨⟨Z247,(R Z5469 u22 22),Z247,Z247⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z6767 u16 16),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,Z2626,Z3604⟩,⟨⟨(R u107 Z557 107),(R (R Z5746 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u44 Z1851 44),(R (R Z7366 u16 16) u94 94),(R u44 Z1851 44),(R u44 Z1851 44)⟩,(R u87 Z2823 87),Z4098⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z6132 u92 92),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2080,(R u107 Z3045 107),Z4620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5216 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z6456 u92 92),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,(R u49 Z2499 49),Z3385⟩,⟨⟨(R u87 Z343 87),(R Z5504 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1606 87),(R Z6850 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2671,Z3684⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5807,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u109 Z1931 109),Z7506,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2864 u64 64),(R Z4324 u22 22)⟩,⟨⟨(R u87 Z979 87),(R Z6234 u16 16),(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109),Z4724⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5266 u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1290 90),(R Z6552 u92 92),(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u113 Z2521 113),Z3467⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5711 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),Z6938,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u113 Z2726 113),Z3814⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z5980,(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,⟨(R Z1994 u110 110),(R Z7684 u64 64),(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2891,(R (R Z4518 u29 29) u93 93)⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (R Z6292 u16 16) u64 64),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R u107 Z2240 107),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4957 u22 22)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5447 u22 22),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1382 u59 59),Z6662,(R Z1382 u59 59),(R Z1382 u59 59)⟩,(R u113 Z2554 113),Z3547⟩,⟨⟨(R u78 Z496 78),(R (R Z5730 u29 29) u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1772,(R Z7308 u16 16),Z1772,Z1772⟩,Z2779,Z3873⟩,⟨⟨(R u78 Z816 78),(R Z6064 u92 92),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z2050,(R Z7842 u64 64),Z2050,Z2050⟩,Z2984,(R (R Z4552 u29 29) u93 93)⟩,⟨⟨Z1137,Z6350,Z1137,Z1137⟩,(R u45 Z2311 45),Z3298,(R (R Z5005 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1190 87),Z6424,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2435,Z3321⟩,⟨⟨(R u78 Z290 78),(R Z5481 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z6773 u16 16),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R Z2651 u20 20),Z3616⟩,⟨⟨Z579,(R (R Z5752 u29 29) u93 93),Z579,Z579⟩,⟨Z1876,(R Z7374 u16 16),Z1876,Z1876⟩,(R u87 Z2831 87),Z4116⟩,⟨⟨(R u90 Z926 90),Z6152,(R u90 Z926 90),(R u90 Z926 90)⟩,Z2087,(R u44 Z3072 44),Z4676⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5221 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z6468,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,(R u113 Z2509 113),Z3399⟩,⟨⟨(R Z348 u72 72),(R (R Z5653 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1617,Z6863,Z1617,Z1617⟩,Z2675,Z3758⟩,⟨⟨(R u109 Z659 109),Z5828,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1962,Z7619,Z1962,Z1962⟩,Z2868,(R Z4334 u22 22)⟩,⟨⟨(R u84 Z1019 84),(R Z6242 u16 16),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R (R Z2202 u108 108) u110 110),(R Z3179 u64 64),(R (R Z4926 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5283,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1343 90),(R Z6580 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u49 Z2526 49),Z3493⟩,⟨⟨(R u65 Z434 65),(R (R Z5716 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7010,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2756 u22 22),Z3823⟩,⟨⟨Z758,Z6006,Z758,Z758⟩,⟨(R (R Z2017 u35 35) u47 47),(R Z7755 u92 92),(R (R Z2017 u35 35) u47 47),(R (R Z2017 u35 35) u47 47)⟩,(R u113 Z2934 113),(R (R Z4526 u29 29) u93 93)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6304,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u44 (R u43 Z2245 43) 44),Z3252,(R Z4961 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z5453 u22 22),Z194,Z194⟩,⟨Z1398,Z6676,Z1398,Z1398⟩,(R u113 Z2558 113),Z3557⟩,⟨⟨(R u90 Z501 90),(R (R Z5734 u29 29) u93 93),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1779,(R Z7328 u16 16),Z1779,Z1779⟩,Z2783,Z3881⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6076,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2057,(R u90 Z2990 90),Z4572⟩,⟨⟨(R Z1145 u94 94),(R Z6368 u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u109 Z2322 109),Z3303,(R (R Z5009 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5023,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1177 87),Z6392,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2327 109),Z3308⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1410 u92 92),(R Z6700 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2602 113),Z3583⟩,⟨⟨(R u107 Z542 107),(R (R Z5739 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1818 107),(R Z7339 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2792,Z3886⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u8 Z2064 8),(R u107 Z3031 107),Z4598⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5051,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1195 87),Z6434,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R (R Z2484 u108 108) u110 110),Z3326⟩,⟨⟨(R u8 Z302 8),(R Z5490 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1578,Z6812,Z1578,Z1578⟩,(R u84 Z2663 84),Z3637⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5792,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1887 u108 108),(R Z7392 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2844,Z4220⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z6184,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R Z2098 u72 72),(R (R Z3103 u92 92) u108 108),Z4700⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5259 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,Z6484,Z1254,Z1254⟩,(R u113 Z2514 113),Z3420⟩,⟨⟨(R u8 Z360 8),(R (R Z5658 u29 29) u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1627,(R Z6873 u64 64),Z1627,Z1627⟩,(R u113 Z2708 113),Z3764⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5859,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1981,Z7660,Z1981,Z1981⟩,Z2878,(R (R Z4470 u29 29) u93 93)⟩,⟨⟨(R u84 Z1028 84),(R (R Z6260 u16 16) u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u107 Z2233 107),(R (R Z3208 u94 94) u110 110),Z4932⟩⟩,⟨⟨⟨Z139,Z5298,Z139,Z139⟩,⟨(R (R u90 Z1358 90) u94 94),Z6612,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u49 Z2531 49),Z3501⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5721 u29 29) u93 93),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1749,(R Z7064 u16 16),Z1749,Z1749⟩,Z2769,Z3843⟩,⟨⟨Z776,Z6024,Z776,Z776⟩,⟨Z2032,Z7803,Z2032,Z2032⟩,(R Z2968 u26 26),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨(R Z1093 u93 93),Z6326,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u44 (R u43 Z2250 43) 44),Z3263,(R (R Z4991 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1183 87),Z6406,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 Z2332 45),Z3312⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1420,Z6742,Z1420,Z1420⟩,(R u113 Z2614 113),Z3599⟩,⟨⟨(R u107 Z551 107),(R (R Z5743 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1833,(R (R Z7358 u16 16) u92 92),Z1833,Z1833⟩,(R u87 Z2817 87),Z4086⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z6118,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,(R u8 Z2069 8),(R u107 Z3041 107),Z4610⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1199 87),Z6444,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u49 Z2492 49),Z3357⟩,⟨⟨(R u87 Z340 87),(R Z5494 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1603 87),Z6833,(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2668,Z3672⟩,⟨⟨Z618,Z5800,Z618,Z618⟩,⟨(R u109 Z1918 109),(R Z7414 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2856,Z4246⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z6212,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3137 109),Z4712⟩⟩,⟨⟨⟨Z87,(R (R Z5263 u29 29) u93 93),Z87,Z87⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z6536 u92 92) u94 94),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u113 Z2518 113),Z3460⟩,⟨⟨(R u8 Z372 8),(R (R Z5708 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6900 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2718 113),Z3799⟩,⟨⟨Z724,Z5964,Z724,Z724⟩,⟨(R Z1990 u110 110),(R Z7666 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2886,Z4512⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z6272 u16 16),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u107 Z2237 107),(R (R (R Z3232 u47 47) u59 59) u64 64),Z4936⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5311,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1362,Z6640,Z1362,Z1362⟩,(R u113 Z2551 113),Z3522⟩,⟨⟨(R u90 Z488 90),(R (R Z5726 u29 29) u93 93),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1768,Z7159,Z1768,Z1768⟩,Z2775,Z3861⟩,⟨⟨Z810,Z6048,Z810,Z810⟩,⟨Z2047,(R Z7816 u64 64),Z2047,Z2047⟩,(R u90 Z2976 90),(R (R Z4542 u29 29) u93 93)⟩,⟨⟨Z1131,Z6340,Z1131,Z1131⟩,(R u45 Z2301 45),Z3295,(R (R Z5002 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5039,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1187 87),(R Z6416 u94 94),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3316⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5477 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z6770 u16 16) u94 94),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,Z2628,Z3613⟩,⟨⟨(R u107 Z558 107),(R (R Z5747 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1853,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1853,Z1853⟩,Z2827,Z4100⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z6136 u94 94),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2081,Z3047,Z4632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5218 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z6460 u94 94),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,(R u113 Z2506 113),Z3392⟩,⟨⟨Z344,(R Z5506 u22 22),Z344,Z344⟩,⟨(R u87 Z1607 87),(R (R Z6855 u64 64) u94 94),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u84 Z2672 84),Z3688⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5813,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1943,(R Z7511 u64 64),Z1943,Z1943⟩,(R Z2865 u64 64),(R (R (R Z4326 u22 22) u29 29) u93 93)⟩,⟨⟨(R u87 Z980 87),(R Z6236 u16 16),(R u87 Z980 87),(R u87 Z980 87)⟩,Z2155,(R Z3153 u93 93),Z4732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5267 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1306 u93 93),(R Z6560 u92 92),(R Z1306 u93 93),(R Z1306 u93 93)⟩,Z2522,Z3488⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5712 u29 29) u93 93),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1673 u92 92) u94 94),Z6974,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,Z2734,Z3816⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5984,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1995 u110 110),(R Z7687 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2892,(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z6296,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,(R (R u107 Z2241 107) u108 108),Z3238,(R Z4958 u22 22)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5450 u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1383 u11 11) u59 59),Z6664,(R (R Z1383 u11 11) u59 59),(R (R Z1383 u11 11) u59 59)⟩,(R u113 Z2555 113),Z3548⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z5731 u29 29) u93 93),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1775,(R Z7314 u16 16),Z1775,Z1775⟩,Z2780,Z3874⟩,⟨⟨(R u78 Z819 78),(R Z6068 u94 94),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z2052,(R Z7848 u64 64),Z2052,Z2052⟩,(R u90 Z2985 90),Z4556⟩,⟨⟨Z1140,Z6352,Z1140,Z1140⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3300,(R (R Z5006 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5045,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1191 87),Z6426,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3322⟩,⟨⟨(R u78 Z291 78),(R Z5484 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z6775 u16 16),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R Z2652 u20 20),Z3618⟩,⟨⟨(R (R Z586 u11 11) u16 16),Z5758,(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨Z1879,(R Z7379 u16 16),Z1879,Z1879⟩,(R u87 Z2832 87),(R Z4194 u22 22)⟩,⟨⟨(R u90 Z927 90),Z6156,(R u90 Z927 90),(R u90 Z927 90)⟩,Z2089,Z3089,Z4680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5247 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z6470,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R u113 Z2510 113),Z3412⟩,⟨⟨(R u8 Z354 8),(R (R Z5654 u29 29) u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u87 Z1618 87),Z6869,(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2681,Z3759⟩,⟨⟨(R u78 Z699 78),Z5835,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1964,(R Z7646 u92 92),Z1964,Z1964⟩,Z2869,(R Z4336 u22 22)⟩,⟨⟨(R u84 Z1021 84),(R Z6244 u16 16),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R (R Z2203 u108 108) u110 110),(R Z3182 u64 64),Z4928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5287,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1353 90),(R Z6592 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2527 49),Z3495⟩,⟨⟨(R u65 Z440 65),(R (R Z5717 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7011,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2757 u22 22),Z3826⟩,⟨⟨Z772,Z6008,Z772,Z772⟩,⟨(R (R Z2018 u35 35) u47 47),(R (R Z7765 u64 64) u92 92),(R (R Z2018 u35 35) u47 47),(R (R Z2018 u35 35) u47 47)⟩,(R u113 Z2937 113),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z6312 u92 92),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u44 (R u43 Z2246 43) 44),Z3258,(R Z4962 u22 22)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5454 u22 22) u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1399,Z6680,Z1399,Z1399⟩,Z2575,Z3572⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5735 u29 29) u93 93),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1780,(R (R Z7333 u16 16) u92 92),Z1780,Z1780⟩,Z2784,Z3882⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6080,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u8 Z2058 8),(R u90 Z2991 90),Z4576⟩,⟨⟨(R Z1146 u94 94),Z6378,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 Z2323 109),Z3304,(R (R Z5010 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18486 ok18486)
