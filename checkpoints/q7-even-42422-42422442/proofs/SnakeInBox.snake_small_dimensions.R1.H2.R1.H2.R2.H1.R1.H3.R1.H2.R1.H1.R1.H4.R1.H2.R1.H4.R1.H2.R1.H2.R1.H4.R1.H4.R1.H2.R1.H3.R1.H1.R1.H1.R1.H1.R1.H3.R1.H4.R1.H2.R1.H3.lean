import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 69826975227967) (lf 8781713106670514438158) (lf 90117)) (node (lf 10551960982613777367054) (lf 11544059948) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592305) (lf 1144030862041055260) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 14161117196) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205138888510980100) (lf 3162407) (lf 1062947379332612146) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 1144024269602144328) (lf 15637733541) (lf 15637733541)) (node (lf 13490495625) (lf 139649520484396) (lf 13490495625) (lf 13490495625)) (node (lf 9003074085041038983332) (lf 1004407181514620964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113810124955787) (lf 3375445) (lf 129754184122416) (lf 113810124955787)) (node (lf 1369155862660481040) (lf 954846689523630104) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16174932169) (lf 136353133035596) (lf 16174932169) (lf 16174932169)) (node (lf 132507057873101) (lf 15972810835) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 900806791724777500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023623) (lf 9372026958916594040896) (lf 2023623) (lf 2023623)) (node (lf 66528305913909) (lf 882793497290637324) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335443) (lf 3285391) (lf 90169885884436) (lf 1335443)) (node (lf 106113677910161) (lf 12214362166) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 98966650126366) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1062972117136277518) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 3277107) (lf 1098986071956291652) (lf 7379382255801213173892)) (node (lf 1342130966025822242) (lf 711647907975233552) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 13893197963) (lf 9150485875051465343020) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 1004410480452206634) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005488064790536) (lf 3473761) (lf 8707746012778725933118) (lf 1225005488064790536)) (node (lf 92487031301390908245950482) (lf 6715389545532692463640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008919579920498832) (lf 7379517383576880857140) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 69826572574799) (lf 78074452492296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 107212584484888) (lf 10671562903) (lf 10671562903)) (node (lf 66524816023607) (lf 12214255644) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 122607358337072) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8707628891700623392780) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 129752305074196) (lf 11074084997)) (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 125907840311429) (lf 9150395795362336374814) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 1044957719029415956) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 3473729) (lf 9002812838871671652388) (lf 15944059559947)) (node (lf 7315234859) (lf 8855211853688846254096) (lf 7315234859) (lf 7315234859)) (node (lf 14832738501) (lf 9372062976718496792620) (lf 14832738501) (lf 14832738501)) (node (lf 15638241481) (lf 14966718512) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715081) (lf 3285391) (lf 10805715081) (lf 10805715081)) (node (lf 3557187605) (lf 136349643374616) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400632852) (lf 7600977391653600460852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560971784) (lf 1144021517937393688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 137451705614506) (lf 1116991671687872540) (lf 137451705614506) (lf 137451705614506)) (node (lf 1007699) (lf 1062965519663857672) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363702) (lf 134149814779916) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 801734202898137130) (lf 10134560903)) (node (lf 15369281669) (lf 900825489529700416) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 8855392005370522796062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 122608701145156) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 3457353) (lf 134151559610406) (lf 774698310208405636)) (node (lf 130303739125901) (lf 8264961079325340647440) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322848423038629232654) (lf 131953610063926) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943819) (lf 1099000917779185732) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 3473785) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 7527136356769936703512) (lf 99517749035156) (lf 99517749035156)) (node (lf 778263) (lf 9150539923744552026166) (lf 778263) (lf 778263)) (node (lf 16175145137) (lf 6124958620587021942796) (lf 16175145137) (lf 16175145137))) (node (node (lf 2080595987) (lf 131954482479132) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956063) (lf 1144019866924613660) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 1004393985764278284) (lf 1728667) (lf 1728667)) (node (lf 136905574121688) (lf 90169483231246) (lf 136905574121688) (lf 136905574121688))))) (node (node (node (node (lf 1106053) (lf 14093884494345342271550) (lf 134149948997646) (lf 1106053)) (node (lf 105014166282395) (lf 878301994438541356) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691323553) (lf 1144050653250650140) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 122606285078542) (lf 1826911) (lf 1826911))) (node (node (lf 10268778631) (lf 3309863) (lf 127554087092280) (lf 10268778631)) (node (lf 11879620745) (lf 1144026468625399884) (lf 11879620745) (lf 11879620745)) (node (lf 15638012041) (lf 9150395803058917769260) (lf 15638012041) (lf 15638012041)) (node (lf 7047274535) (lf 14161313828) (lf 7047274535) (lf 7047274535))) (node (node (lf 927820697673220230) (lf 3490133) (lf 127555295051826) (lf 927820697673220230)) (node (lf 11879686289) (lf 6346391613663047041048) (lf 11879686289) (lf 11879686289)) (node (lf 16174932113) (lf 136353267253326) (lf 16174932113) (lf 16174932113)) (node (lf 132507057823917) (lf 16376389748) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087250813060) (lf 878285499884830736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642742935) (lf 1008893184392282140) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 9150539933640156676168) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 10738565132) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 872488965) (lf 3350935) (lf 792714902036152340) (lf 872488965)) (node (lf 123705863905425) (lf 12885450816) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 113260301500446) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272225) (lf 14161133582) (lf 15101272225) (lf 15101272225))) (node (node (lf 5033271307) (lf 3506487) (lf 15570567272) (lf 5033271307)) (node (lf 15772000427) (lf 954842291477118992) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 8265069181109560524844) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 14161362986) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731956877) (lf 3162467) (lf 127556503011396) (lf 9731956877)) (node (lf 133602945179827) (lf 7822194189957278826520) (lf 133602945179827) (lf 133602945179827)) (node (lf 1080987069563076752) (lf 9150404814656219037748) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507192090831) (lf 738678308946083848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282159251) (lf 774702703288090648) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 13825064988) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711950553) (lf 1004380791356112904) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 9002803818478277361676) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3457297) (lf 765702107344224292) (lf 13221601413)) (node (lf 1466531) (lf 878307492533633076) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 8264961087021922041886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1098994317488193556) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3178821) (lf 11006312484) (lf 42333143965709)) (node (lf 3288702989) (lf 100065222246416) (lf 3288702989) (lf 3288702989)) (node (lf 14832738445) (lf 112162266251316) (lf 14832738445) (lf 14832738445)) (node (lf 16712016073) (lf 116011630624824) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 3825639445) (lf 7527082313574408159256) (lf 3825639445) (lf 3825639445)) (node (lf 134704470204565) (lf 9150593965840568942644) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 96766150443016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307817394325) (lf 548892) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372394033306) (lf 918834384642424860) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1007643) (lf 1099000913752653832) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 765699907113009166) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 1062942981286101034) (lf 11208351879)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 130852622024787) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3375437) (lf 107763548586026) (lf 918828891447050372)) (node (lf 130303739076749) (lf 9150503874056812068880) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 112163071557696) (lf 13893197967) (lf 13893197967)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566636692) (lf 9371810764144247308312) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038938879508502) (lf 7822320312737077985344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 720657313635139596) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 13087522846) (lf 1302683) (lf 1302683)) (node (lf 12953575583) (lf 1144024264971190300) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 116007872430092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 96766553096206) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1597573) (lf 1148555359906676926) (lf 87970862792724) (lf 1597573)) (node (lf 8191075032088930599054) (lf 1008913530458210348) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624206496) (lf 7379472335485979164702) (lf 106115624206496) (lf 106115624206496)) (node (lf 778271) (lf 1004399483456716814) (lf 778271) (lf 778271))) (node (node (lf 9731907717) (lf 3244331) (lf 882809991307231294) (lf 9731907717)) (node (lf 96768164659336) (lf 1080987068958376032) (lf 96768164659336) (lf 96768164659336)) (node (lf 7181279307) (lf 7600878308063751618604) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 3424599) (lf 1062953972912341048) (lf 1187857)) (node (lf 132503030833297) (lf 7084261376612771282968) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079629) (lf 136353669906516) (lf 16175079629) (lf 16175079629)) (node (lf 1080994218402152620) (lf 6493884492663606050824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1677910023) (lf 864780748316999696) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974220161174) (lf 11543085084) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385241) (lf 9150539936938691559502) (lf 5973385241) (lf 5973385241)) (node (lf 136905641074869) (lf 7231862344203410636812) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 97866467393556) (lf 1409392645)) (node (lf 1008894837821472912) (lf 13691805772) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 97926681115941660810297348) (lf 136350046027806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 950349691261059092) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3244349) (lf 1099009161700474990) (lf 11476770955)) (node (lf 26941055131685) (lf 6346391609265000529936) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124496039062568972) (lf 8855392013067104190508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282196222757368004680) (lf 122607358115888) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10805715087) (lf 3342691) (lf 129757942218856) (lf 10805715087)) (node (lf 16308953267) (lf 9371720692151699734552) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 7822284277342989189172) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 855771899257929736) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6715326495144419672198) (lf 878301993096364056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819259563) (lf 16643981340) (lf 12819259563) (lf 12819259563)) (node (lf 16711884953) (lf 950350789967396872) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 104463000387596) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 882795697656070180) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 864791194952532022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302198343) (lf 7527136360068471586846) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 122606956314666) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 129753378816036) (lf 81000834017446539126980612)) (node (lf 7315234853) (lf 131951059927056) (lf 7315234853) (lf 7315234853)) (node (lf 130306960629901) (lf 131953475846196) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 1728568) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 9371756720948718764056) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 7527136373262611120182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792527921200) (lf 104462731952136) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 972865490711134356) (lf 105564055535644) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 532509) (lf 1116992771199516700) (lf 532509) (lf 532509)) (node (lf 1810635) (lf 950337596096102412) (lf 1810635) (lf 1810635)) (node (lf 13872496542763149099064) (lf 882793497424855054) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 855780696961564720) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 1080971125838446656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532526851584983048) (lf 105564659515436) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638241477) (lf 1310803) (lf 15638241477) (lf 15638241477))) (node (node (lf 17043571204103) (lf 3490125) (lf 801737494453698608) (lf 17043571204103)) (node (lf 1062944631225090188) (lf 774702701744455704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 131954281152576) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315742797) (lf 1099005867393450088) (lf 7315742797) (lf 7315742797))) (node (node (lf 83418980840616371656237060) (lf 3441021) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930791) (lf 8855392002071987912728) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 7822347334334842257472) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 8781316788803793485836) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378253) (lf 864780749256523806) (lf 1946378253) (lf 1946378253)) (node (lf 140200686117023) (lf 1117004865827602460) (lf 140200686117023) (lf 140200686117023)) (node (lf 794717) (lf 1044951121422778380) (lf 794717) (lf 794717)) (node (lf 2056435) (lf 8781505941087655018510) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 10738630676) (lf 1597575)) (node (lf 8191210140077751713934) (lf 12080930868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 950363984509779982) (lf 1826975) (lf 1826975))) (node (node (lf 10268844169) (lf 3260721) (lf 12751994942) (lf 10268844169)) (node (lf 127555161342088) (lf 6346364587667236257808) (lf 127555161342088) (lf 127555161342088)) (node (lf 13893214411) (lf 9150404810258172526636) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 1071979318001647654) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 3318163) (lf 1099008059235991608) (lf 26939175837705)) (node (lf 132504104607889) (lf 9150296712871999160344) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141137) (lf 139653010145376) (lf 15101141137) (lf 15101141137)) (node (lf 1080994217999302828) (lf 6051171642093026263048) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080563207) (lf 1008913528579162128) (lf 2080563207) (lf 2080563207)) (node (lf 35737953558581) (lf 954857684640038940) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901705) (lf 9150666041026793046100) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004367540) (lf 9002749775282748817420) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 9002893894868871446548) (lf 4630683653)) (node (lf 1008911880453030032) (lf 14228676692) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377215173) (lf 7379508364282998194206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1004399483859370004) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3244351) (lf 8707628904894762926116) (lf 13624270987)) (node (lf 3020251173) (lf 6641602564839673528336) (lf 3020251173) (lf 3020251173)) (node (lf 15906480331) (lf 9150593961442522431532) (lf 15906480331) (lf 15906480331)) (node (lf 15638257865) (lf 1071979318672736304) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940489) (lf 3178861) (lf 134156257230956) (lf 9731940489)) (node (lf 3825639475) (lf 113259898847256) (lf 3825639475) (lf 3825639475)) (node (lf 1744981) (lf 9371810779537410097204) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 1098966279136378888) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10330428896601853558792) (lf 918841536568459288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845889707) (lf 900818886352863260) (lf 16845889707) (lf 16845889707)) (node (lf 761883) (lf 1004399483054063624) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 127552744914956) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 765703206855852070) (lf 4764803079)) (node (lf 11611185285) (lf 954870335600754742) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 7822320294045380313118) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 14161281080) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 3342663) (lf 792724797640802342) (lf 112711552835723)) (node (lf 97318390292621) (lf 7084360451406527102992) (lf 97318390292621) (lf 97318390292621)) (node (lf 43435743043599) (lf 109963377180726) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 14966833214) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944596496403) (lf 3375481) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 8264961083723387158552) (lf 99517816152213) (lf 99517816152213)) (node (lf 729111) (lf 9150449851752004452406) (lf 729111) (lf 729111)) (node (lf 16175194345) (lf 130851011411976) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 116559171977244) (lf 1269787) (lf 1269787)) (node (lf 1423172670111186972) (lf 927847081589604380) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 2056415) (lf 116009215295500) (lf 2056415) (lf 2056415)) (node (lf 136905708437736) (lf 10738581518) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 40133852209159) (lf 3227941) (lf 1071953479075741744) (lf 40133852209159)) (node (lf 127005875298439) (lf 918844288233209928) (lf 127005875298439) (lf 127005875298439)) (node (lf 15638012103) (lf 116559775957036) (lf 15638012103) (lf 15638012103)) (node (lf 15906676901) (lf 1004396186398179364) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593089371192508422) (lf 3440975) (lf 8707746005082144538672) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 864774695634042904) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101190349) (lf 136352864600136) (lf 15101190349) (lf 15101190349)) (node (lf 7584194605) (lf 1099008065611399276) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516071190661) (lf 3408255) (lf 99516071190661) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 9371954879332323426328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728663) (lf 9150539929242110165056) (lf 1728663) (lf 1728663)) (node (lf 7852679253) (lf 765699906978791436) (lf 7852679253) (lf 7852679253))) (node (node (lf 34636696838159) (lf 954870333990141982) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551833759) (lf 1144027563506122780) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 1071972719187050508) (lf 6241820701) (lf 6241820701)) (node (lf 958573) (lf 8707908115977032499214) (lf 958573) (lf 958573)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529118) (lf 129751902421006) (lf 155653)) (node (lf 86441664369572064459407374) (lf 11543273516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 1117015860944044060) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 14966423564) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143286557491204) (lf 3211559) (lf 1098976176351641650) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 954875284275494988) (lf 11879637129) (lf 11879637129)) (node (lf 128106595131529) (lf 6715425585324827770924) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1062965521542905892) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955783) (lf 3391829) (lf 130853695766576) (lf 113810124955783)) (node (lf 11216124835161333661712) (lf 1008889885857382424) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 13893181585) (lf 139651667968076) (lf 13893181585) (lf 13893181585)) (node (lf 132507057873069) (lf 15973638254) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954846693886673028) (lf 1597475) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 918821190502694940) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 9372062987713613070400) (lf 1630359) (lf 1630359)) (node (lf 7852564565) (lf 1044923083876270092) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597587) (lf 3293443) (lf 91269397528596) (lf 1597587)) (node (lf 123705863954577) (lf 13087719478) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 100066161770526) (lf 1663171) (lf 1663171)) (node (lf 193520556818524) (lf 1071972719321268238) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 1138699) (lf 3309875) (lf 13154648132) (lf 1138699)) (node (lf 10994736873683535806474) (lf 774698303697944592) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634004080183119200394) (lf 9371846803936382615596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 1044957720505810986) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 3490145) (lf 127556100358206) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 7379472332187444281368) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1080977173958426768) (lf 7822239241346715402292) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 69826438324303) (lf 720657313366704136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893319) (lf 878288798956634136) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 12885426204) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 630578720192692232) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 93467883945996) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3375377) (lf 130851816718356) (lf 13221568645)) (node (lf 1351843) (lf 819754091852234787) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 9371756724247253647390) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 1062965520469164052) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932939) (lf 3506497) (lf 97867541135396) (lf 42333143932939)) (node (lf 59926403964941) (lf 9150359758868735950864) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480325) (lf 100067638165556) (lf 15906480325) (lf 15906480325)) (node (lf 136905372803273) (lf 1004410480989077554) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879587985) (lf 3375473) (lf 11879587985) (lf 11879587985)) (node (lf 7852171315) (lf 139648178307096) (lf 7852171315) (lf 7852171315)) (node (lf 134704738771141) (lf 9150503893848021368884) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 90169080578056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929301) (lf 107212987154460) (lf 88520954929301) (lf 88520954929301)) (node (lf 137451705614490) (lf 1144013269854748700) (lf 137451705614490) (lf 137451705614490)) (node (lf 679963) (lf 1062972116733624328) (lf 679963) (lf 679963)) (node (lf 2039929) (lf 8781316789903305113614) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 93469226237994) (lf 11208302727)) (node (lf 99517413499013) (lf 900827140743299136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9150539910550412492830) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 127557510103144) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 3490121) (lf 8707655929791062081578) (lf 918813498284261508)) (node (lf 97318390243469) (lf 9150404794865009737744) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339945998) (lf 136351656640566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943787) (lf 14161576004) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751396) (lf 7600923333064909127704) (lf 134152566751396) (lf 134152566751396)) (node (lf 974919) (lf 9371900852629469298742) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 6493893502061884063756) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080595979) (lf 139651063988252) (lf 2080595979) (lf 2080595979)) (node (lf 69823216672799) (lf 927851479636181020) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 950356287794053132) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 8560054940210190172174) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 140204578889919) (lf 738678309751390228) (lf 1138821)) (node (lf 105014166282391) (lf 900814488306286627) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115624206496) (lf 94568603549726) (lf 106115624206496) (lf 106115624206496)) (node (lf 794719) (lf 950349690858405902) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3326247) (lf 129753110380600) (lf 110511187370119)) (node (lf 15637815461) (lf 1008922877850550356) (lf 15637815461) (lf 15637815461)) (node (lf 8560262138234951729288) (lf 9371756731943835041836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927751) (lf 14966620196) (lf 7449927751) (lf 7449927751))) (node (node (lf 927828394321764490) (lf 3539285) (lf 129754318340146) (lf 927828394321764490)) (node (lf 16174686381) (lf 86871619387416) (lf 16174686381) (lf 16174686381)) (node (lf 15101173961) (lf 139651802185806) (lf 15101173961) (lf 15101173961)) (node (lf 132507057627309) (lf 5239505895649074839560) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 107212047613968) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1080950779503951900) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 9371900862525073948744) (lf 6510288981) (lf 6510288981)) (node (lf 134706483601589) (lf 6125057699778824273932) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8707655917696434176020) (lf 1409359877)) (node (lf 123708011454617) (lf 13087801408) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 116558836432926) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764448) (lf 14966439950) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 3178809) (lf 1071986464424575084) (lf 2885804043)) (node (lf 15771984011) (lf 1008885487810871312) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 9150512896649229615148) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642313) (lf 14966669354) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 88520417992841) (lf 3195235) (lf 8781713136357328388164) (lf 88520417992841)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 696403) (lf 9371765743541136310324) (lf 696403) (lf 696403)) (node (lf 140203907735783) (lf 765699906710355976) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023577) (lf 14227767324) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 950340894362599432) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 96766418878476) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 801730904363253796) (lf 11074183301)) (node (lf 1351717) (lf 954870335466537012) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 9150404802561591132190) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 14161182740) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3195205) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 7315267629) (lf 105562780467216) (lf 7315267629) (lf 7315267629)) (node (lf 15906480269) (lf 113261777895476) (lf 15906480269) (lf 15906480269)) (node (lf 9150666052579048063176) (lf 129756532932664) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852204085) (lf 8264952076524132401176) (lf 7852204085) (lf 7852204085)) (node (lf 9003002018649834406084) (lf 9371954894725486215220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171752) (lf 97865662087176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 119307817394313) (lf 1597468) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362510381) (lf 927841584031383580) (lf 4362510381) (lf 4362510381)) (node (lf 104576584825608356753915930) (lf 9127485448) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164280) (lf 792721504877281294) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 1098971778305130538) (lf 13355835527)) (node (lf 1324087979878400006) (lf 954870336271843392) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57729259970569) (lf 9372062969021915398174) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 130856850292846) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3391821) (lf 127554758180906) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 9150539902853831098384) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 113262583201856) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 1071984268823871592) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237074) (lf 3375485) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 8265042170506912530496) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 6493920523659648335884) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269907) (lf 878300893987373086) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 927853678659469340) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 1004407179904008204) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 1098956382189060110) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138823) (lf 1148553160883421374) (lf 1062937482922655764) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1116987273641295907) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624206496) (lf 7527046288075924013086) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843423) (lf 950357387439915022) (lf 1843423) (lf 1843423))) (node (node (lf 10268778629) (lf 3178801) (lf 1044939577892864062) (lf 10268778629)) (node (lf 127555161342116) (lf 1144037463741677664) (lf 127555161342116) (lf 127555161342116)) (node (lf 7181295691) (lf 7822239236948668891180) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 1044951123167608870) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 3490135) (lf 12751192120) (lf 9346855575561)) (node (lf 12953460881) (lf 7379409281792660979736) (lf 12953460881) (lf 12953460881)) (node (lf 15101173905) (lf 139652204838996) (lf 15101173905) (lf 15101173905)) (node (lf 8855504637150434525356) (lf 7231754255613330292744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691192343) (lf 878307490117713936) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 819749693805658140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288969) (lf 9371900865823608832078) (lf 6510288969) (lf 6510288969)) (node (lf 134705544077493) (lf 8560027917512914272268) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 1098959680723943444) (lf 2483134469)) (node (lf 1008911880453079192) (lf 13826023502) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681115943859833552900) (lf 139648580960286) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 950350790772703252) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3277117) (lf 15973220462) (lf 13624254603)) (node (lf 3288703019) (lf 86871082516496) (lf 3288703019) (lf 3288703019)) (node (lf 12249124504285601153036) (lf 9150539918246993887276) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136905372803303) (lf 950367285326413872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456911) (lf 3211625) (lf 130857453863016) (lf 11879456911)) (node (lf 16308920467) (lf 98966247473176) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 882793497022201864) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 864780748853870616) (lf 1253401) (lf 1253401)) (node (lf 12819259547) (lf 17046683676) (lf 12819259547) (lf 12819259547)) (node (lf 9150593986187708924056) (lf 1004393985495842824) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712130791) (lf 8707745985290935238668) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1071946882005975076) (lf 1105927)) (node (lf 10773348927598900822020) (lf 878307492667850806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 7600923336363444011038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 116010289201200) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 130852890460196) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 136349106503696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 136351522422836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960523) (lf 1826872) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (node (lf 7852171301) (lf 7379517368183718068248) (lf 7852171301) (lf 7852171301)) (node (lf 9003002017000365523092) (lf 7600923349557583544374) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 107761266884616) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972861642219094152) (lf 107215269134364) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434221) (lf 1144014369366392860) (lf 434221) (lf 434221)) (node (lf 2056413) (lf 1004380791624548364) (lf 2056413) (lf 2056413)) (node (lf 136905775554793) (lf 1044923084010487822) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1122313) (lf 3522847) (lf 882802294725836848) (lf 1122313)) (node (lf 12282290311) (lf 1144019866924613667) (lf 12282290311) (lf 12282290311)) (node (lf 12101532535098123534344) (lf 109962706092076) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241445) (lf 1728672) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3539277) (lf 855780690384846896) (lf 43432789811215)) (node (lf 1062946280693858444) (lf 10200776728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532684431) (lf 136352327729216) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194661) (lf 15570985064) (lf 7584194661) (lf 7584194661))) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (node (lf 65425170178103) (lf 9150539907251877609496) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777815) (lf 8265069192104676802624) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329101) (lf 878307491057238046) (lf 1946329101) (lf 1946329101)) (node (lf 12819292319) (lf 1144026463994478620) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 1044957718492545036) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 104463134605326) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 6567779561946705330196) (lf 1204363)) (node (lf 88521357598865) (lf 12080144436) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 8855211861385427648542) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1004410478573158414) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3162419) (lf 1044942876427747396) (lf 110511187435657)) (node (lf 127555161325704) (lf 83572547584016) (lf 127555161325704) (lf 127555161325704)) (node (lf 15772262603) (lf 9371765739143089799212) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1098994318696153126) (lf 16040911015) (lf 16040911015))) (node (node (lf 1224988445433233416) (lf 3375457) (lf 15838576696) (lf 1224988445433233416)) (node (lf 1080969475564863632) (lf 9371657641756916432920) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174882961) (lf 136355548954736) (lf 16174882961) (lf 16174882961)) (node (lf 1957999) (lf 6124958618387998687240) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 1080971122617221136) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 1080958476085461020) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973286937) (lf 9372026969911710318676) (lf 5973286937) (lf 5973286937)) (node (lf 9150688575524852891828) (lf 90169349013516) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 107762072190996) (lf 4630814725)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 7527082316872943042590) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 116008409301012) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3350935) (lf 93469494558756) (lf 13624500363)) (node (lf 24741897609229) (lf 6715389541134645952528) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 9371954890327439704108) (lf 13758980237) (lf 13758980237)) (node (lf 136905372803301) (lf 1098994319367241776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 97317584773261) (lf 3195245) (lf 134156391448686) (lf 97317584773261)) (node (lf 31339638579237) (lf 116558433779736) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 7527172400960118521908) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374734) (lf 10738532360) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12013887643) (lf 918833285130780700) (lf 12013887643) (lf 12013887643)) (node (lf 778315) (lf 122604673761288) (lf 778315) (lf 778315)) (node (lf 17114783975) (lf 9003074034455920082956) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 1062940782262845478) (lf 2617368583)) (node (lf 15369347237) (lf 1008913531129298998) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 9150485867354883948574) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 14966587448) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3375433) (lf 97867675353126) (lf 95117487743109)) (node (lf 130304007577771) (lf 7527082309176361648144) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197556239) (lf 112162400469046) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1062965523690389572) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 8855256894083166552088) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 9371810780636921724982) (lf 680007) (lf 680007)) (node (lf 16175194289) (lf 134149546344456) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080612379) (lf 116561319460892) (lf 2080612379) (lf 2080612379)) (node (lf 1564735) (lf 954868679756480540) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 122606285062156) (lf 1826971) (lf 1826971)) (node (lf 136905708437720) (lf 6125057700878335901710) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 1098975076840013872) (lf 13745036271621)) (node (lf 1035927981061849222) (lf 954873085252239432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 123156845821996) (lf 13490512009) (lf 13490512009)) (node (lf 16443547845) (lf 950356289404665892) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3457359) (lf 107763951239216) (lf 87420906365067)) (node (lf 62126769446929) (lf 900803493189877784) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174932173) (lf 139651399532616) (lf 16174932173) (lf 16174932173)) (node (lf 62129722466349) (lf 1099008066416705644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 3441023) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 10603446300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827015) (lf 9371900858127027437632) (lf 1827015) (lf 1827015)) (node (lf 8121131109) (lf 792721504743063564) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960965571011592206) (lf 1080971123556745246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287656606) (lf 1008922871206674460) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761933) (lf 1071979316256817164) (lf 761933) (lf 761933)) (node (lf 893021) (lf 8781695092272004923406) (lf 893021) (lf 893021)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 9003083042754686468110) (lf 90119)) (node (lf 88521357615255) (lf 13087637548) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543153) (lf 1144037459110920220) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 950340894765252622) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3227943) (lf 11946688562) (lf 84122371432583)) (node (lf 15637815463) (lf 1008918479804039244) (lf 15637815463) (lf 15637815463)) (node (lf 15638143177) (lf 8264952087519248678956) (lf 15638143177) (lf 15638143177)) (node (lf 7449944167) (lf 1062972118612672548) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 3424597) (lf 134152230699056) (lf 711647915559436422)) (node (lf 11216124835161333661712) (lf 1116976278524887064) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16175079631) (lf 116562057658446) (lf 16175079631) (lf 16175079631)) (node (lf 130307900154029) (lf 15973736558) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087250813074) (lf 107214597963811) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642841239) (lf 927828389891653660) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 7822347338732888768584) (lf 2023575) (lf 2023575)) (node (lf 7852433461) (lf 1062937482385784844) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 93468420816916) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 12885426211) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 105563719991326) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 1071979316391034894) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1006739467) (lf 3359031) (lf 1062977066146562152) (lf 1006739467)) (node (lf 10994736873683535806474) (lf 9663905808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 1071979318270083114) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 88520417992845) (lf 3514795) (lf 129755123646526) (lf 88520417992845)) (node (lf 12282405043) (lf 7527046284777389129752) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069697327248) (lf 8264961099116549947444) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826438291535) (lf 8781316786604770230280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282175639) (lf 774702701744513048) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 13422362652) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 950336496316022792) (lf 14564368537) (lf 14564368537)) (node (lf 8121147447) (lf 7231916387398939181068) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3408145) (lf 134150351650836) (lf 10000375941)) (node (lf 1368227) (lf 819754092724666420) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 7084369466302363254814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1062972117538930708) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559941) (lf 3522881) (lf 1062939679261130788) (lf 15944059559941)) (node (lf 3288703013) (lf 9371720687753653223440) (lf 3288703013) (lf 3288703013)) (node (lf 13758931085) (lf 105565196386356) (lf 13758931085) (lf 13758931085)) (node (lf 16712081641) (lf 14161428530) (lf 16712081641) (lf 16712081641))) (node (node (lf 6493974569610265067656) (lf 3408241) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987412501) (lf 6715425574329711493144) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 9150539922645040398388) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946225) (lf 93467615510536) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929289) (lf 107213926793244) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451705548954) (lf 864791188308672540) (lf 137451705548954) (lf 137451705548954)) (node (lf 1007691) (lf 1071979315988381704) (lf 1007691) (lf 1007691)) (node (lf 66528440295481) (lf 81373390077966) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 882798996190953514) (lf 13355786375)) (node (lf 125906229502117) (lf 918841539252813888) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 9371900839435329765406) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 129756533358700) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 96768432144426) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 9371810759746200797200) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879339913230) (lf 139650191573046) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250155) (lf 14966882372) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509573) (lf 3539321) (lf 46731190509573) (lf 46731190509573)) (node (lf 134152566751380) (lf 7822284261949826400280) (lf 134152566751380) (lf 134152566751380)) (node (lf 581655) (lf 9150593966940080570422) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 8781289767206029213708) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 774708756708950046) (lf 10671579283) (lf 10671579283)) (node (lf 1432179870104207390) (lf 954873077803057180) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1663131) (lf 1004399483322499084) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 7231916388498450808846) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 1148555360443678942) (lf 765699907515662356) (lf 1204357)) (node (lf 105014166282383) (lf 918841537910636588) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953567408) (lf 6641602572536254922782) (lf 12953567408) (lf 12953567408)) (node (lf 778319) (lf 950350790370050062) (lf 778319) (lf 778319))) (node (node (lf 13490004103) (lf 3162411) (lf 134151156957240) (lf 13490004103)) (node (lf 15637717129) (lf 1080980471888609364) (lf 15637717129) (lf 15637717129)) (node (lf 1663051) (lf 7379517379178834346028) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1004399485067329574) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764486) (lf 3359063) (lf 134152364916786) (lf 927828394321764486)) (node (lf 106114751766673) (lf 6641539518842936737816) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174915785) (lf 123159530176596) (lf 16174915785) (lf 16174915785)) (node (lf 130307497500845) (lf 720652915320127496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910035) (lf 13087408144) (lf 1677910035) (lf 1677910035)) (node (lf 855784546461073558) (lf 1116979577059786780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 9371954907919625748556) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205973) (lf 6272631652368769122316) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 96766955749396) (lf 2483101701)) (node (lf 123708011454609) (lf 13422362659) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692805) (lf 123155906297886) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 116009215361044) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3211577) (lf 1099008062188847212) (lf 9597722763)) (node (lf 1053936882281627786) (lf 1116971880478375952) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285601153092) (lf 9371873825534146887724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282196226605860044900) (lf 950357389721616432) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731956873) (lf 3228003) (lf 129755526299716) (lf 9731956873)) (node (lf 16308936883) (lf 8855211858086892765208) (lf 16308936883) (lf 16308936883)) (node (lf 942163) (lf 7379562419573154644020) (lf 942163) (lf 942163)) (node (lf 132507192058063) (lf 792721504474628104) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282224791) (lf 13087473688) (lf 12282224791) (lf 12282224791)) (node (lf 11511056563710617616408) (lf 15033171996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16711885001) (lf 1004384089891045384) (lf 16711885001) (lf 16711885001)) (node (lf 7986798647) (lf 9395699724) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221666949) (lf 3358995) (lf 90170691354660) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 1008913530995081268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 9371765731446508404766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 14966489108) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3227973) (lf 127554355527716) (lf 42334217805837)) (node (lf 59926672416781) (lf 109960827043856) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 130856849883192) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8855247886883911794712) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 9372026952319524274228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662171696) (lf 9127264264) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 720660063086346376) (lf 100066497314844) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532533) (lf 954863182198259740) (lf 532533) (lf 532533)) (node (lf 1827037) (lf 14161084424) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466033208) (lf 87970460139534) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 11409817642) (lf 11208417415)) (node (lf 1324114369164140578) (lf 1008911880586788928) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12101532535098123534404) (lf 98967589650476) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906709733) (lf 134151156957267) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3440973) (lf 129753781469226) (lf 1171471)) (node (lf 1062946280693907620) (lf 9371954874934276915216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893165199) (lf 116561118134336) (lf 13893165199) (lf 13893165199)) (node (lf 7584194667) (lf 1071984269629177960) (lf 7584194667) (lf 7584194667))) (node (node (lf 83418980840614172431630340) (lf 3391869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638441930803) (lf 7822347312344609701912) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827033) (lf 9371846814931498893376) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 7231790286609372577804) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 819744752982736926) (lf 1269899) (lf 1269899)) (node (lf 106115691372703) (lf 954875276826345500) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 950367282910494732) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 9529917454) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1071944682177413140) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1116987273641484332) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953452704) (lf 7600833264370896437278) (lf 12953452704) (lf 12953452704)) (node (lf 1827023) (lf 116008006647822) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3211569) (lf 1062953976402378814) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 1144046259834699888) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302214667) (lf 8264961094718503436332) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 1044957720237375526) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 3359067) (lf 13153894456) (lf 26939175854093)) (node (lf 16174817457) (lf 7822131139562495524888) (lf 16174817457) (lf 16174817457)) (node (lf 16174915729) (lf 131956428636256) (lf 16174915729) (lf 16174915729)) (node (lf 1080994218401956012) (lf 76974940848136) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 2080563219) (lf 900827137522073616) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220062870) (lf 918828887084204060) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967257) (lf 9371954909019137376334) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004498644) (lf 8707601870102859120652) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 9932570644) (lf 4630618117)) (node (lf 1008911880453079184) (lf 14227767331) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 6715425577628246376478) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 1004396185324437524) (lf 942183) (lf 942183))) (node (node (lf 10403045515) (lf 3309885) (lf 16375873652) (lf 10403045515)) (node (lf 26941055131661) (lf 9371657637358869921808) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601103884) (lf 9371900847131911159852) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175145191) (lf 1062965522348212272) (lf 16175145191) (lf 16175145191))) (node (node (lf 88520417976457) (lf 3309929) (lf 134155988795496) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 100065759117336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990867) (lf 8855301945472603127860) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 1062937482117349384) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 31337759301641) (lf 878307490654584856) (lf 31337759301641) (lf 31337759301641)) (node (lf 16845889715) (lf 819754091852234780) (lf 16845889715) (lf 16845889715)) (node (lf 761931) (lf 1004396184519131144) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 107761535320076) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1098968479770247204) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 900827140072210486) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893181639) (lf 7822284265248361283614) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 122607358967856) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098436) (lf 3211591) (lf 134151425392676) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 139647641436176) (lf 7315234829) (lf 7315234829)) (node (lf 1695823) (lf 139650057355316) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1071979319612260414) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 3424627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852171285) (lf 7527091320773662916632) (lf 7852171285) (lf 7852171285)) (node (lf 729159) (lf 8265006136212335362102) (lf 729159) (lf 729159)) (node (lf 16175194349) (lf 127552476479496) (lf 16175194349) (lf 16175194349))) (node (node (lf 972865490711134344) (lf 109964249595932) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 434205) (lf 900825483422728220) (lf 434205) (lf 434205)) (node (lf 1810587) (lf 950340894631034892) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 1071944681774759950) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 1044931881311469616) (lf 13745036271623)) (node (lf 15503646887) (lf 1144019869408149568) (lf 15503646887) (lf 15503646887)) (node (lf 12101532535098123517960) (lf 112161729380396) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443613413) (lf 1310815) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789794827) (lf 3359055) (lf 11811618864) (lf 43432789794827)) (node (lf 1450033) (lf 810731499300290584) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 139650862661696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722662989) (lf 1071986467847127148) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307680279) (lf 9371900836136794882072) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728711) (lf 8855365002464456196160) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 738678309214519308) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 954876376337989660) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1062965519932293132) (lf 6241820749) (lf 6241820749)) (node (lf 1007733) (lf 8781532962685419290638) (lf 1007733) (lf 1007733))))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 738671706507608084) (lf 1335435)) (node (lf 106113677910169) (lf 13087703092) (lf 106113677910169) (lf 106113677910169)) (node (lf 614467) (lf 9150359766565317345310) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1044957718626762766) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490069641) (lf 3195187) (lf 1062957274937262148) (lf 13490069641)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 7822320301741961707564) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 14161330214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1225005488064806924) (lf 3408225) (lf 15972810808) (lf 1225005488064806924)) (node (lf 1466419) (lf 94568200896536) (lf 1466419) (lf 1466419)) (node (lf 16175079569) (lf 139654083887216) (lf 16175079569) (lf 16175079569)) (node (lf 69826572574827) (lf 6493893499862860808200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3691175943) (lf 1144021517400522768) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 1116987273641295900) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901657) (lf 9372062998708729348180) (lf 8120901657) (lf 8120901657)) (node (lf 1103514964915290292) (lf 91268860657676) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9003056024455457079316) (lf 9463472261)) (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 7822230222052832739358) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 950367283447365652) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 8707655926492527198244) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 7379472327789397770256) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 9150666019036560490540) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1099000916437008432) (lf 16175145189) (lf 16175145189))) (node (node (lf 10805715085) (lf 3244397) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579221) (lf 123155503644696) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 9150485879449511854132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341966) (lf 6125057697579801018376) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10330573028832560988180) (lf 1008913529116033048) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845791403) (lf 954862082686615580) (lf 16845791403) (lf 16845791403)) (node (lf 1007711) (lf 950367282642059272) (lf 1007711) (lf 1007711)) (node (lf 17114783927) (lf 129751768203276) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4764852231) (lf 3490073) (lf 11141382182) (lf 4764852231)) (node (lf 12148056197) (lf 1080971125167358006) (lf 12148056197) (lf 12148056197)) (node (lf 13893165191) (lf 9371864810638310735902) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 122608298491966) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3408201) (lf 1071947978161717286) (lf 112711552868493)) (node (lf 95119232770189) (lf 9150395787665754980368) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 116560447045686) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1062972120760156228) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496389) (lf 3424633) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573461) (lf 9150404799263056248856) (lf 134702322573461) (lf 134702322573461)) (node (lf 974931) (lf 7822320307239519846454) (lf 974931) (lf 974931)) (node (lf 16175177961) (lf 720654015100207116) (lf 16175177961) (lf 16175177961))) (node (node (lf 1946378259) (lf 123156241842204) (lf 1946378259) (lf 1946378259)) (node (lf 35738356211743) (lf 1008911876090232860) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1004392886252634124) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 7231862345302922264590) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133852209157) (lf 3309861) (lf 11812470832) (lf 40133852209157)) (node (lf 11879637157) (lf 1008916280780783688) (lf 11879637157) (lf 11879637157)) (node (lf 14564270277) (lf 131952938975276) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 1004399484933111844) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 3490127) (lf 127555160834096) (lf 87420906365063)) (node (lf 1369129474381414416) (lf 918817891967795224) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13893214353) (lf 116561923440716) (lf 13893214353) (lf 13893214353)) (node (lf 7315497005) (lf 15839420524) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 3473791) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 810734797835190300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023647) (lf 8855446067257749012544) (lf 2023647) (lf 2023647)) (node (lf 8121131093) (lf 87970325921804) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613777399830) (lf 1144021518340046878) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1080980466318344220) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1098994316951322636) (lf 6241755165) (lf 6241755165)) (node (lf 1711434936395595868) (lf 9003056021156922195982) (lf 1711434936395595868) (lf 1711434936395595868)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544365527102) (lf 130851414065166) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 819749693805658147) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047669808) (lf 1144046255204073500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123160135106764) (lf 116009215311886) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 9731907719) (lf 3260711) (lf 104464342564920) (lf 9731907719)) (node (lf 15637733513) (lf 1080976073842098252) (lf 15637733513) (lf 15637733513)) (node (lf 14564270217) (lf 8855247897879028072492) (lf 14564270217) (lf 14564270217)) (node (lf 7047274567) (lf 1098994318561935396) (lf 7047274567) (lf 7047274567))) (node (node (lf 7600770206283894702214) (lf 3473749) (lf 11945836594) (lf 7600770206283894702214)) (node (lf 12953460909) (lf 1143997876691763224) (lf 12953460909) (lf 12953460909)) (node (lf 15101190289) (lf 123159127523406) (lf 15101190289) (lf 15101190289)) (node (lf 132507057823949) (lf 16376291444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 107215269134371) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322675) (lf 954849988058529820) (lf 135802505322675) (lf 135802505322675)) (node (lf 9076798002143725928598) (lf 8855392028460266979400) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 1098966279404814348) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1089541) (lf 3326211) (lf 6567833605142233874452) (lf 1089541)) (node (lf 106113677861009) (lf 12886237248) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 109961766567966) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1098994317085540366) (lf 15101304993) (lf 15101304993))) (node (node (lf 2885787659) (lf 3424567) (lf 1071984265401319528) (lf 2885787659)) (node (lf 11611234443) (lf 819734300642738192) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 9371864818334892130348) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 1099000916034355242) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 97316511015053) (lf 3539297) (lf 130854635290686) (lf 97316511015053)) (node (lf 100617462112403) (lf 7600833261072361553944) (lf 100617462112403) (lf 100617462112403)) (node (lf 1080987069697294480) (lf 8855256909476329340980) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 140203907735787) (lf 81372987424776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 774708756306296856) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023605) (lf 13690830876) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272265) (lf 1004379691844468744) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 8707655913298387664908) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074117765) (lf 3440913) (lf 747687708834709540) (lf 11074117765)) (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 7822239229252087496734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1071972719723921428) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 3547567) (lf 1098968476816965668) (lf 24740957921293)) (node (lf 26941055082509) (lf 98965710602256) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 109963242962996) (lf 15906611405) (lf 15906611405)) (node (lf 16175145161) (lf 122608297689144) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 3825639461) (lf 7084360455804573614104) (lf 3825639461) (lf 3825639461)) (node (lf 121510330671253) (lf 9371900851529957670964) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 8781442887394336833544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954912905) (lf 1335324) (lf 88520954912905) (lf 88520954912905)) (node (lf 137450900242586) (lf 900819985864507420) (lf 137450900242586) (lf 137450900242586)) (node (lf 614427) (lf 1098994316682887176) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 738678309348737038) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 1044928582776586282) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 927847087293972544) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 9150593953745941037086) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 129757338665068) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 3342667) (lf 11408965674) (lf 918828891648401546)) (node (lf 130304007577741) (lf 8265060158517142978576) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 109964048269376) (lf 16040714443) (lf 16040714443)) (node (lf 15772246187) (lf 1062977069569114216) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 8265006119719660945432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 9371954895824997842998) (lf 974871) (lf 974871)) (node (lf 111830139851395719213236274) (lf 78074720927756) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579275) (lf 878296495940796446) (lf 10671579275) (lf 10671579275)) (node (lf 12953575607) (lf 1008916274136809500) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 950357387305697292) (lf 2056347) (lf 2056347)) (node (lf 1007731) (lf 8560081961807954444302) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335429) (lf 1148555360443547838) (lf 801728704534691860) (lf 1335429)) (node (lf 105014031999119) (lf 954870334929666092) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953567392) (lf 6715389548831227346974) (lf 12953567392) (lf 12953567392)) (node (lf 1040479) (lf 950356287928270862) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3195179) (lf 1310776) (lf 84122371432581)) (node (lf 15637815433) (lf 1144030866671910996) (lf 15637815433) (lf 15637815433)) (node (lf 5302231115) (lf 7527091331768779194412) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 116009617260582) (lf 16040927463) (lf 16040927463))) (node (node (lf 927828394254614662) (lf 3408215) (lf 1044939574134423608) (lf 927828394254614662)) (node (lf 132504104607917) (lf 6715326495137909162008) (lf 132504104607917) (lf 132504104607917)) (node (lf 13758963857) (lf 131955623329876) (lf 13758963857) (lf 13758963857)) (node (lf 1080994218402152652) (lf 6051162634893771505672) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080579607) (lf 878301992559493136) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161190) (lf 1144001175226662940) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901717) (lf 8855392031758801862734) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205941) (lf 6493992581253686394892) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 9002812830075578630164) (lf 4630585349)) (node (lf 864779649745617040) (lf 13423370312) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 97926681079912863791333380) (lf 131951999451166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 122606285127700) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3277113) (lf 15839002732) (lf 10403029131)) (node (lf 1417261) (lf 1143993478645252112) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 8265096202707324796972) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040712) (lf 116010288349232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 97317584773263) (lf 3309923) (lf 130855037943876) (lf 97317584773263)) (node (lf 12282388627) (lf 9150359763266782461976) (lf 12282388627) (lf 12282388627)) (node (lf 679955) (lf 7527136372163099492404) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 87970057486344) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159239) (lf 878300893584719896) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404404) (lf 16107044892) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14564270233) (lf 116009215262728) (lf 14564270233) (lf 14564270233)) (node (lf 16712130803) (lf 8707718963693170966540) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 855774099891798052) (lf 13221798021)) (node (lf 10773348927599370608674) (lf 1144021519816441908) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 7379562407478526738462) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 116009483894820) (lf 1925283) (lf 1925283))) (node (node (lf 80999653353768227677749252) (lf 3260741) (lf 9003074047650059616292) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 116557896908816) (lf 3020201997) (lf 3020201997)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 134154579509304) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 9150395792063801491480) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 9372062981116543303732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792662138928) (lf 8707718961494147710984) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7969714099905612644488) (lf 107214597963804) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532525) (lf 1008906378532012060) (lf 532525) (lf 532525)) (node (lf 1810643) (lf 14966390792) (lf 1810643) (lf 1810643)) (node (lf 13872496543862660726840) (lf 855771899660582926) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 96767761121328) (lf 13356032135)) (node (lf 1324114368157466630) (lf 1008913531800387648) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12101460469257547055112) (lf 100067101294636) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443580645) (lf 134154579869812) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3457357) (lf 134151828045866) (lf 17043571204107)) (node (lf 1062946280693907596) (lf 711652306021744664) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714383) (lf 123158187999296) (lf 16040714383) (lf 16040714383)) (node (lf 62129722712141) (lf 1099005866588143720) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 83418980840616371454885892) (lf 3416479) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 8265096191712208519192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777863) (lf 9371864829330008408128) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8707529812508821061644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378261) (lf 878301993499017246) (lf 1946378261) (lf 1946378261)) (node (lf 140200686117047) (lf 1008918473160097820) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 1004410478438940684) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 8707718964792682594318) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1098966279941685268) (lf 1335431)) (node (lf 8191210140627843072142) (lf 12080021539) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 7822194193255813709854) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 122605076414478) (lf 2089183) (lf 2089183))) (node (node (lf 13490004101) (lf 3244337) (lf 1071961175657136190) (lf 13490004101)) (node (lf 127554490237064) (lf 684626310076760080) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291179273090748661770) (lf 8855256905078282829868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577847527) (lf 1062965521677123622) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3391835) (lf 15570108472) (lf 26939175854089)) (node (lf 16174686353) (lf 8264852997332330070040) (lf 16174686353) (lf 16174686353)) (node (lf 16175079625) (lf 136354475212896) (lf 16175079625) (lf 16175079625)) (node (lf 1067481769849749676) (lf 720654014831771656) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691175955) (lf 918841536031588368) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 927836086473162780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 9150593983432754987092) (lf 6510288921) (lf 6510288921)) (node (lf 1117027414004498612) (lf 8781388846397831544844) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 104463537258516) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 14227767363) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 112713432342661) (lf 7084360459103108497438) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 950356288330924052) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3211583) (lf 6494019616045590200356) (lf 11476787339)) (node (lf 59926672416811) (lf 94567664025616) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980293) (lf 8855446056262632734764) (lf 13758980293) (lf 13758980293)) (node (lf 16712016103) (lf 1062972119417978928) (lf 16712016103) (lf 16712016103))) (node (node (lf 97316510998665) (lf 3342697) (lf 130857722298476) (lf 97316510998665)) (node (lf 1482805) (lf 105563317338136) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9150449850652492824628) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374758) (lf 1071944681372106760) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819194011) (lf 864790088797028380) (lf 12819194011) (lf 12819194011)) (node (lf 1007709) (lf 950356287525617672) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 8707908114877520871436) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3408153) (lf 11007164452) (lf 2617319431)) (node (lf 12148121765) (lf 918841538581725238) (lf 12148121765) (lf 12148121765)) (node (lf 15503794375) (lf 8855301933377975222302) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 10738098232) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3293511) (lf 93469628776486) (lf 95117487743115)) (node (lf 97318390292645) (lf 6715425569931664982032) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556295) (lf 105565330604086) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 14161526846) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7822239225953552613400) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 8855301946572114755638) (lf 974937) (lf 974937)) (node (lf 132507192107185) (lf 129751499767816) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972865490711117960) (lf 112163272884252) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 368669) (lf 918839882200645660) (lf 368669) (lf 368669)) (node (lf 1827027) (lf 1004384090159480844) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933528) (lf 1098966279539032078) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133315338247) (lf 3195173) (lf 1062946279820984368) (lf 40133315338247)) (node (lf 15503515783) (lf 1144021520621748288) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 113261241024556) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 1826976) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789794823) (lf 3408207) (lf 104465416306736) (lf 43432789794823)) (node (lf 62126769446957) (lf 819738698689249304) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893214409) (lf 116561655005256) (lf 13893214409) (lf 13893214409)) (node (lf 7584194637) (lf 1071986468652433516) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 65425170161703) (lf 9150593950447406153752) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023635) (lf 8265096213702441074752) (lf 2023635) (lf 2023635)) (node (lf 8121131123) (lf 747685508469276684) (lf 8121131123) (lf 8121131123))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1117005965339246620) (lf 17114325151) (lf 17114325151)) (node (lf 761941) (lf 1062972117002059788) (lf 761941) (lf 761941)) (node (lf 1007725) (lf 107761669537806) (lf 1007725) (lf 1007725))))) (node (node (node (node (lf 1597579) (lf 3260675) (lf 9002749779680795328532) (lf 1597579)) (node (lf 123705863954585) (lf 12214255651) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 9371720695450234617886) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1062965520066510862) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 13490135177) (lf 3227955) (lf 1071964474192019524) (lf 13490135177)) (node (lf 1342096881098178570) (lf 7526956208386795044880) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 15772278987) (lf 8855337969871575646252) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 1004399485335765034) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225005488064806920) (lf 3440993) (lf 16375513144) (lf 1225005488064806920)) (node (lf 11289650596080848748562) (lf 6641602569237720039448) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1080987069697327304) (lf 139654620758136) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 69826572574823) (lf 8781289765007005958152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268893331) (lf 89620398440472) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 12080021532) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272277) (lf 9372063005305799114848) (lf 15101272277) (lf 15101272277)) (node (lf 1117027413064843444) (lf 6494019602851450667020) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 127553281785876) (lf 10000343173)) (node (lf 352291) (lf 16644595832) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 8264952079822667284510) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1004410478975811604) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3440961) (lf 96768029491236) (lf 1155085)) (node (lf 3020251149) (lf 8264916043329066860560) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871693) (lf 9372026947921477763116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 14161412144) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456909) (lf 3342701) (lf 11879456909) (lf 11879456909)) (node (lf 3557187621) (lf 131951596797976) (lf 3557187621) (lf 3557187621)) (node (lf 102762089264516544363790356) (lf 9371846808334429126708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983758) (lf 7231862342004387381256) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573028832560988168) (lf 1080971123154092056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 104465551409306) (lf 1008905279020367900) (lf 104465551409306) (lf 104465551409306)) (node (lf 680011) (lf 1044957718224109576) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 130851279847436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9597689991) (lf 3522841) (lf 792727003643379754) (lf 9597689991)) (node (lf 15369412773) (lf 1144021519950659638) (lf 15369412773) (lf 15369412773)) (node (lf 15503777927) (lf 7822347315643144585246) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 116011631378500) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3424585) (lf 129753513033766) (lf 112711552835717)) (node (lf 130303739125925) (lf 9371756716550672252944) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339946054) (lf 123157516910646) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846282987) (lf 1098994320709419076) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 9371765728147973521432) (lf 134702322458773) (lf 134702322458773)) (node (lf 778311) (lf 7822347328837284118582) (lf 778311) (lf 778311)) (node (lf 16175177905) (lf 6051171644292049518604) (lf 16175177905) (lf 16175177905))) (node (node (lf 1946378251) (lf 123158389325852) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956087) (lf 1116998268757737500) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 950350790235832332) (lf 2056403) (lf 2056403)) (node (lf 136905708339416) (lf 8781388847497343172622) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 97867272749106) (lf 40133852274697)) (node (lf 11208532105) (lf 1080973874818842696) (lf 11208532105) (lf 11208532105)) (node (lf 15638012101) (lf 136350985551916) (lf 15638012101) (lf 15638012101)) (node (lf 15369543845) (lf 116009483042852) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124972175) (lf 3539279) (lf 9003074054247129382960) (lf 113810124972175)) (node (lf 1369155863667154988) (lf 927825091356753944) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101190345) (lf 123158993305676) (lf 15101190345) (lf 15101190345)) (node (lf 110016382146554406048989228) (lf 15839518828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283269) (lf 3506559) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 819741997224149020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826967) (lf 9150593972437638709312) (lf 1826967) (lf 1826967)) (node (lf 8121131061) (lf 855771899526365196) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777399822) (lf 11543085091) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 1117009263874179100) (lf 4362592313) (lf 4362592313)) (node (lf 761885) (lf 1099000914021089292) (lf 761885) (lf 761885)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p35871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e2e4924c918b231c46252c592fa23ee4a588faa5870584960c77d24794afe37b80c909654af603f81bea57705840de52b981923e22942c61107c64a1295bc0c91f094ad61f58410a56716542f98620a4b3201492c8620a35f46bc1e252b18c320fdc8aa454f82fa153a957c5990d561f3a956c32506c94aae1928392a55314d42f452a7a28e0092952c73b1cd54a8e2b18472a5431ed43ed529f8fca493294ec56503754a6e03f81baa533186494c52858fca4a148a5461f8b26187a94cc3e922a94a5e2f9861ca40714c490152958c3a063c49381fd10e7231c439529386a6430a453c95f114d4a462f985970c3a06f4947c91f251b257c42c528b8dee44e2944c78524794a1e3d987af0ca948e64bb9238a50b0f049264da38192166c03f84511b4606fc2b4885512ee2432916d22d12e949a630b83f10426179c4074869a4d221a2941c4ef0e714a063f687eb0ca949fe29a87eb0ee549f630b87ef07ee205293dc5310c0a153a93cc5310a9d152e21a854aa4ef19b43885071a10e101483849238a62152a393c92512451aee35d8726a4eb1a8c3ef52738f121e3c32a52718fbe19bc3ce526f864a0efa936c325078549ae2d881d0a4cb183c932526992ee246a91cc60f2471499e3d087dea4cb188448d8977247321a44ba9238a4c716c4918526183ce03ec108523d8b2214ac91e48c392462494461525f8b5a1b0c3ef523fa47e240a92ec1a30049496e3f2914d249a496648d925792ee25d292ac11303e9494e3da81ad24a30c941c8524f8c1e1eac1ef8804a49b183c3d583e31009492e1f981ad22a925b64b7896ca493032403f8f0ca48f240c922c96f11b924164af8904a48714ac2c58541248345f48a6523f92de25e291ec541037a48ee481896f10ad48e60fe8567100948de3f787b1246b185c1f5880ea4671a3c40647278f62185c35986550fda1c9c4065231834a0742438c92510e1218e4b78862a45f248c4928962a45b25dc45e522b834a1ef41c8522990d225dc430522783424552912c7912447168c3ed522183ce084a128c03b04a1487e30284350a9948761d5859d037d486e0588718910302044408967105d486634f869d0b0d485e3718736a42b1fbc3de880ea427199437f521192c62176492885ca41f02c407051eb824e038249fc2fd127e21da075c69523d5039e073800b01d546de34d86e3236e09ea906c58503a5482e2d887b10fb9482636b82f0911f1b54151462d80b608ec447826f0c5a18cc12791ff0545223e11d88811106259c4b48875111e093c31782a2a40f019c2c348b3928222ca902c68f0e6d0a8e05582a2a40718042a75201816e0ab28ffc88d10e9234648c88d0a3fb221443a44bf897e13442f451fb8d121ac28fcc0a701a547de20c853b08610ac605582b0a3eb1b548a251f3847619a41a9824ea3e3029408a80ce856308ec158829ea3df1d0438751858b42161a3f0c04d23091f663ec85710fc147b60f681eb004947ae034827a907325a441c51e9912220748d651e78c961cda40bc817000d47960f98b90a3c71d0417f51e1822a0bf28efc1eb07854776440896711260bf240cc819000d476e33c8710841f083c08251d98e8e1ab2372c6e50bd1475e4ab893c889b107c267844ca3ab1064333853b0865133626684bd0bd1226e427885f92ce226a416c82d10bd474e0358586a3a3107c22651cf80de161a8e6c93b127f25a444a4829905224fa442c9671101207640e8884926318dc414893085431b4415051cb8e1e472636c86db0bd1471e32a802504f2195401287bf238b06bc1ca51c3848619f43b68267001a0cd28e0c883237f25a444751bd8dba0ab2450c149063d208641088a0a377107c027867f0891214e20f804f0cfe112a412c82510a522364b3888ca3731b74389489d910625a444e51b780260ab241ec919107946d641d91b392ae23328d8c93d10f3255c43c492d903a24b431b51af816e1c6637182ac8e2b1c5431d8718a35b08fc02d826e95d7210c086c97710d1042e085801302192b7656e878515d546a68d49134969f2b745a7807f1a7946ae02b868904dd46a689c87432275469e14c82910ce61b2a8d2c6cb051619b417851a3817617a28d0c76d0cde1e528cfc69b0dae1cfa8cec95d12be22fa8cdc9612333252c47051978c2614c42cf8586a32b184c2d4862aa32702c416c80e0a3231b8c39c518f8dca0ab28c6c3c723171fcc3f88654a313456c10c918783ce00928c2c41f0a9219ec22651838dc21b7c2f451818b5e074a8bfc5af03a945f648e917b92de240a8bcc1e7017945de2fc853f22eb07d4482917392be21928b8c5f303ea187c8b7c86312de24728b6c48f095d45ae25084f4a2d3090c122829691fb185c2c3880b0bd120ae41588fca2cf05f40e945618ace158440251658fde204239ec3eb18651cee39e86430e75458e0df916190d225dc42a515f8b6207528aec805078321c4492897e83af1b9c2f441cd83ae15cc0e643bf8782179c1df515b834e079410c51598cde1b2a8abc61103b6453a8aac1e90425454e2c08571013e122a8a8c59d07461f328a7c3dd22954536305858b0bda18828a5c19b03f9452630585970c4918762cb861ca28f02bc05985e8a28b08fc150514382a20cd28a0c23b04a144fe89f8033005a3c4a89fcf9100523cfa89ec04501c5) (ReplayFast.packedGroup 6 0x16043ee52438b461f6449192790d7e013422451b7903603428c4d23b0a7d45de25c85e8a2e31c8426f51678ce2111240dc81b107525de3da87dc92df1dd43fe4969807e010c2a64967835e01942c3495f887a248a4aec77502ae15424abc6eb0ff925560d4802492a718349af49518b4a4d524a5c5b10d7525063059290927718648c449378a5645da497c60b22e124ae2f6924284a319ac12849298c164aca151c23d0545249612391b69143090445042a1847e0a8248cc5a522cd1cf61f4873c83ff18440ff426b847a09aa312c60b0c490c86120832086470904191431f84820c7a137c23d04dd09b611e826c853f08fc14f42a5847e0a92217c419085d10c620c843088671064219424f8476093a12ac23b04a9138630684e08a8314ac2a0453d8a5614f2311c60b0c45201630788048407184410141fb8c2207ea100c6110401201e30788069007183c40144e58c1a139226fc60d09bd138e30684e284a708ec129424d8476093246cc92511b1238e49288e29037255c40d48e792d2239a40cc9691031232e4b488ca90ef25a443b491792d224ea477c94b11dd21264a588488ecf257c3b3456992be15a2489c95f12b924464b7891091cb25bc47248eb92de23aa46ac9771225172e4bb85ca829725dc0a548bb91762352413c8bb104d245645d893691a722ec46944539232114a419c919106522be4a088ae90a32504428463792ce18da24bc967092d205e4b388169083259c420476792aa1d9a489c9510ecd24464a987668c6f24a431b490f925e18da473c92b0c6d172e48a85ca91cb245c2e54569922215a246cc9130ad1235e4878568892f239424b48d591ce125a229c8d708a5213646a8452904f2364229414b909a052a003c827000d207e40f80069037206c003536b8d1209c611e82708c3f182c30f5369833607f630881fca6cf165c310454b8b4218142a548098c1e20228a8c7a522a1453e308914ea467185c91953378b624cda910c6192441489e30c9226a3ab00e48ea40eb848a03aa447c23f111d48061239200a437091c90d51c386b6470a9b2c69b2321463e123918ea2cb185c8b2516b8c2a45aa133c24304cd111620f84448897107c22547738a6a1dca0aac53702a909ee122827a8c57184c31545538a62154a2a6c5310a99154629885508947108c2514447883e111a224c41f089111862108460855b091c15644f58c2a13d240ac6171029203630b880c9023185c408433584920cd28a1c2492285085e30c82168423186410851558c324552109c6190425085630c8214901f185c40748138c2e204a979c3f325e549fe3db927ea2b718648ad5363833e073a10cc61904314d861ed933ca6bf07ec2e384e0a6bb1c5437b90ae8c3b165c30581bf251e18729add2cd0f994d660c98380a4671eec91953578eea1f729aac1d103aa05d404252618c3249829a9c3f3035a0e428ebc53b1d7523368eb88cca647076c94248dfa646237a478c92511e14d464848972a69f1dd43ec534d88a245b42379245a48a23aa9a5c1a503a51aee3d887db0fbe1e2435d5247a48e11b294bc60b252d23864a5856311c211ca9a4c0fb01fa009296ec59d0bfe4b729a3c1a1256118863058620a68b06fc90887cea687087c9255341864a0d8299fc17d25c54cf6308818f03f948b69168406a677055c93c48c792be237a433c8c710cd25d64bb860f12ea201244fc957113d4ce60648f14a4cb49942ac855722b94cde3da87dea66b14dc2c353338f4a1f3a998c8f511b514fe295853ea65f057c2fc878124794cb628e822ea657058491e532992861d3a993c45108e54bbe2fe92eea64b1d444ae932392be251a990d2db19754c7e96d8c6ea63b16c43ed531b84860d8a98cc7b10fb54c5e4518823800e2464411522b87ea48aa98ac5f303b64a563089294a62707b438cc2470e314c463368654a61f2b140648ca6991f2aec0648c8ea61b0c941b1514b8c220f8c8a552db8c2e4b6a985c52b02ae1502484c92512114c2607380c91f55212e463884a91eb25dc47a5307807a03828dec613043e16ac31541c1848e46f20dcc1c10ab206e2982c5590aae0e02981c52b0b1e059c3c085f90a81152e298854aa603032408e521f8a62487a4a4c94b12914bfe2b985850fb548ae192922aa5fb185c3d8880ea35f1ef48d7927ca5f722f420352bb8b224aea97cc1a10c32086c10881d503a203ec0b980848a9f14c42a751af8fde0fd40f491af25e54576307915ca42b167490a5173837617f4064885990b245cc0fa52f78b3a17fc29581610efa150497ac08f0f994b76295816125b905de0bf817700494bce30c81ad03d20862978c5830b020e42977c0c903e94bb624c85e8a5d7179426952e98f9a0d540de52598c1617c43f29258a5cf17dc4815215837a48443e6438f87ce184c90a438d871a16141c749038fca1e8c295858f0efa240a972c5f902c2063c91e52a3a5461f228aed15d03f94b8e0d285a503a14b862e985d507854b7e29592dd8efa1502925c61924954b6e1fa9214a5b31aac37b90a4a5af13bc08552d587ea4942481c541120624244b7892512b625e44b987c910061d0c3fe408fa2f6256a042c08f010a0092969c31908294b4629584270a7922964bb88a4a59f256c3e652cda4ae2562486c977121a15a2965c7b70f761952964c8c3080d)) (q (ReplayFast.packedGroup 6 0x14ac30881f71976326c98a929712820dcc48d891d123e24348bd928d0a8214fc0dd877508ce513c92d550fa80a1392a86c39b2479542e1348298aa130e6c0de55078eea244c8a8550581620ab2a81d3f11235540621185e8a8831dfca2054ff8cfa1e52a7ec315081953ee1ed840ca9f31c9c8a65375a6ea48bc8a654f783160e42a7ac9271096047a434c869229953c635f87d8a4e31ef4a789271263153ce3be93d0a4b73044646925b194553c63da931907de1f7c40788130f1e53be3479280a9db161410c53e180fe1aac9f054eb901e204c98c87df0fda1faca74c68f0cde1952a73c6e701760ab2a72c5730ae20f9c92854e3808e099aa70c7a30f99537e35c86c10ca953764138006a9b719d4a6cc6d70ca9535e206838d04fa0d8aa6ac90f11a210baa69c32529a31fbc1e154cf8fca1e8c3fe87c90e86200aa29c0f328a6138aa66c6c90fbd20b641681bea997171c25954c981e6046aa63c0f303f5513e03981b7289e4a42a62c91f251a246c4528193037a06fc0ab807306ca0a6418e826906fd530e38a911a995f064c0c78abb0442303a594d4c31652165c65754c38b22162c59554c191a621fa816d0fb0a7640b2a5fc7330e621952a5ec0252977079c0808210a973076c8a554b78e421f9492b944d100e03b41ed8216a96b076c0fe519b88da466c3e454b388c2161aa58c427225952be07993c4a75714f49d584b4a95b17d48b693ab0a7923c6478897e811f023c3e4549b918e15a4239818b293523663e488d912c5515ea2b81faa9574c043a284b2a95319bc8ac94a78c8a1e5aa52c67b0889528e37b8fbca9431274269496590e625928b7d16f0c411dae3b58796a93f02b4070549d873a1f32a4dc07303a952663499158a92f06940ea4951a4c22542a4ac60524f615343ba842526e1524e2e284b2a923244c4639370a84f1bdca1384aca91f04c427a548d8e4e188aa45c08903465182a44c48f0b95521e3d78772a90b15c42c281cea90716c4a3e94818b0a0742a3fc45126bd51f62d8947b8d8a1f7aa3cc5ed0b16109c9d454778d8a1f62a0ac451282951d63d887dea8e721a4310547181320732a37c7b1101951b604c81d4a8d70cc43b954698ade160c0e954678f564e8245dc8bb000d519635f8654a783231c48993c0a8c7126427a54618b62074aa2fc67f23a146861b091a106d151762c281d4a8b723ec490545983420752a2bc56509c1515639084e509c61594a29c5c703f5514622a8524a89f109429f544da4ae23d4a25c7e50e42200c2b184e4a8931b5c389544780c60a4aa22c85727f703249fd544383260e8c95d544187521f32a1fc68f0e7150f697a8540a6f301fc9bc543b8e36200aa1cc04908914d469a887fca86f183c0c987ab11b225fc401543589be4b144015433831e03cc0dd9431a51a4f4a72bce57121950be2c28212a85b1144079942d27a548ee91d8540a85b231c239542b918e11ba94ec47508e614ec94e54298966509e2e287fca84b17dc0b187850a81508e21281570a994f362cd87750aa6109423a93cd08dd50862b281bea83f178c269541d84ea1efc350541b80860282a0cc82d25754ffe3f287a327fd505e0c7941581e6254aa09c7152823039ca03c6f7280d503e1fb9408a81b0284a05c015030150263f7880ea80f03247de540591f621ba985c7752615500e3f28802a8030ea40de85670f994ffe3908802a7fb16043ef53fb8bfa218c47581f50b8e12ba9fcc04501c14fde981878125e94fd63dc83290ee54fce2e28802a7e3043492b92c7a58e452a9f7c1e9064a4bcc1e183bf0fe648029f6c6cf0cb21abc37f8917922e24ca9f5c8fb09c54fa63f293e78f46200a9f2c4650f914f8e1de85e8a49b49349669150a7c34f249089332a7bf07a410c53dd807e02829edc01b030120b64168980a7b319143ca539783524e5a9ebc8f509c94f5605b8718a7a721b447c8952a7a34f249089150a79f1bcc3fe53bb87c64eec92653cd8aca1f1c0df53798d5611d423984250aca158c0dd87c902ae4de29e5c7a310094cee3ba933a89e3460c27884a2a6670e8c99953c983260e8c0df53c78f4649629e2c45109c14f0e35688e712654f063be92a38d564a8a9dfc6750e214ef624d85e892ab06bc4aa53bb92fe21c410053afa75e24028bac5ff02c245d496e53b9831e076c0fd53b78fca1ff29dac5ed0efa4ece8a6917d0a794ec62f9862103b6246c9d7c10d03f54eb6213853f095a4eae4778906a75314fc8bd891d0c41491e2fa8427248e14fa9d3c4df0e9620ae415894ca48b11b492284aca7374e6c40a53a5834e00929d1c7a327431f94402539f83d208429cec6f70e994e6e38d84e4a52316b4364929109154e6635187dca72f0c9c0aa479f8cf611223ccc79f0c7a1e62967c5910efa17dc2a0923d22f6159c96753958b8e13829c9c65f22814e462f6877d271f18848be8540a71b069c0aa538b8d3609ea9c4d1830e714e1e8dd8368a31317f40b092bb084e46229c2c823121d4e0e234890ca70319c4224537f8e86137a9bec59d02c24b7491dd23b0375471613991c4a6e34dc43e4537b8dee1d2a9bcc7750aa54dde40b884ea6eb1df48a8536fa6de06fa9b9c04f0cfe099a9b7d28d26dd4dc62b1846ca6df247c312536d821a246c312535f891e137a9aac6a305354ace192838ca523) (q (ReplayFast.packedGroup 6 0x2cc43f4c3eb29f9052e5948b9100ea31c43f4814b192a4c8438fd14d193e32620a5cb291936052c8a68c9f123a45ec38f9425246e235464547e997222ca403a87e918e12cae0c983a325812c7e34a827a934f269c9448c8a940f076c0b085f90a822404086936108191fa60b08b1f192a1fa48a6891f251a281c64f8b2b07e253f264fc1f7193e329618c8230992b325465e4b1f994a2c7c1188c9b194f0fa4a7e4b1f84422c7c60c4ca583ee08c464d83190296327ea7d9314993748dc65f4c99934a247264acabd196d322663f87e7157a3252595cc9918392b0e233944f193d2af68a6917d25b92ae60b092ce80eb01d463c4a9986620c943ce493180160282481c7211f7d01d603a8b1c91bb1ef41f7880f0fd616a4938407598e22e4403a8a99044a08b40b08591157a183c4818ab125ce30742d487b50e3e1f7c59588dd0d46142c60884f900fe4c9c60a49038c1e05842fc8903153208b449888670eea242c1ea8c8907ce0c94a6b490b8b524a82433c18f03b616440b085f924761504480890b021a219c92a81fa92632b0c1ea85a90f6a1f7c55c83e7064a24c41c64abd98e22af4593c38f183d2c966518ac2957b31c455e8b23991e0e3c5624abd8b22058464d8c70953308941168abd16422c240ed8a99250a2cc4592850b16462c9c91b8b2e964f066c2c7877d0f4a1aac3e48959021a23d4a0a84f9164d2c9654c87410e2a50445924ca3a46e2b1255ec161044a08b455e8c8d991a323c64c4ca1a2c252e264cd1b7181d323e0c781db22ea4b749be8113275d32363e18a0b259d2af6112822d19422af460e8c13a646326255ec5910a562af460787e51656142c60884f9182a1c84228943696572ac43a0871501ce501c6094abd8b2205842fc81db031e328c59581f510c22194086928d120a452c0de81bb0a8201fc3ba8abc9657076c6519285191e142c64684f900fe2cac6484ca3a50a2aea650c59102c208941168c9b8e82326c5618c1d19421c540739407194932862858ca109f201fc5958caa99371d0491b8ac5183e326c38a930f01ce528c6534c9b8a16328c27c807f195a2cae2289432942b011c0704a13816e0092505cabb07462b0a503ccc12886326a4d4c3e70819269e645839b193524c6142840c8d4f545c118418d8cda1f620a5d237197501d65948b91029606343538c78800f24c403a80068d4f31c435389a71656306465c8161134a1df44ad88572802235464249a798e2453448d891d123e495c489896d0bf226944d38b09165e1df4a6791af166126968bd92dd284a307464488d587da4fba353c6a716561fa664a8cb90fcf05848db46a7a29a247c489891d12da45ec475891b24ae17e42958a0b134a26a45848b2f164208843be93b5299e1e9454c854116621f240b283f10fde1aac35386a503d20f0c18e88d50b8a1f9c3f486371192281a46ac7fd11aa1bdc37694d4941745344908949123e4a3448e917b11d6246c30585f90a56058496e85410a7e30745098a1519321de43c1822103262b0c0dd807b00fe01d4505892f019204643fc87f5085e1d343a885cb11921b4c34286369417171c0ee81df000e234c503d2bf085d063663c818d1639209e37b84b2831b052c5948b91031a31ec6389297123a1c7c8bd94250f6a0fb40d68391064a31b238fc5f902c245ec2a08775284a3034246c3e72a2506360a58b29172231ec6388b1f18e248dc2fc8161252e24748bd85410ef214fc333841910c6246c92b860b0a56209c0fa80350ff21fd42e580a9095212345038abb193632bc2b3818d0322200c411871f0e3a243a246c1610bf24a5c48e917b0a7e00d42a0866708321dd44908949123e4a3448d860b0a56064c4a081bb289e123408c807f0e9a328c505842f0e3e1c7445bc6371191209e2fc8161252e24748bd85410ef214fc33384191236495c2e48827140e2aec64d8caf0ace4964401871f0e3a239c45b83e4995f17e40b09297123a45ec2a08775123e4a344a081bb00fe2af6a278c8c904f077c0ee85c902c217e494b891d22f614fc20c85410eea247c946891b24ae182c2958193128206ec017944f091a01fc03a8ca31416001c3d58803121a1c7c3908826891b2b142468abc963f17e40b09297123a45ec2a087750a7e247c946891b0c1614ac0888221195e303c4a081bb246e513c60f8c11091b1eac233890c82972ca45c881f70462496c63c811118e214ac2fc814b16562cbc1ea877d229a2c7c48d891d123e495c475917b12da244ca67854116620fac3f7848d16420c94989448d821a076c308819b0f4a07ec48687c90d562c8c281850f164e2c9426c86f703e612ca0a5c14b091a31eaa69c3250fde4c4ea6987bd077e4c4c40a448d831e05842fc81db0c221d0498a929712820f6c48d891d10c645ec2a0853f069610943ba81610bf207d405f852b25ba1fd464485cb064a123425483bf25c20d8c65284d323b71b748ed414b82c2052c64a8cb9236f0e8c967414b831e05842fc81db0c224c5494b89411236247448f810d10c645ec94681fb03ea150429f81bb014a00bc02a841902c217e429592dd0fea284c64c85cb06da12a40a591b6a4b731e45c881f704622ca458e8c7124b6545e1f3951586261032a89c7b529ca0c943ee838d2a230a041b1525b98e248dc92d932318dd496e0c781610bf2) (ReplayFast.packedGroup 6 0x1c4e36e867905be1c4a83cd0ab20f21d2485340e985ba011c0745321861e0ab4a1e4a5d951a29744df932113c154d62ca95350c4955fe4a48920aa6b54d4490557d88c61b2aabdc24704920efaabcd579217e0b3c7d55579858a0b247cd5577aaea42ec1678fa2aaeb0afc15c8f9a9f2b3e5415f82cf21713e567d082b91f2955ce1fe830d044e01d2ab8c00b0036060aab7c009002a060aab6c207016a0412ab5c307081955a64258926aacf0874109556581920482ab1caa701962f22a39c11528e607eaab0d14727f1557e85f8f9b059a434219dc33b20ad55760448024aab701140c35559801e004496555578b2a1882aaac4e32aa716d431055519022204c3dd9280aa9f17bc310554d82060404012554b8092551aaa4c1171fb1551e05680e2aa8b02c407155438b2e01fc312928f27915506025804f0a9954fe323864d0e7154f6320800f0ca606043cb9278aa7718ec39c553984f61eec34d8814981b066c3d2859507c630349bbd5030c4105be015933d0402170c0ed81e303c201542b4816f08364dda99dc13d1f55487e489928d26752b062d0854b243e1dd40ab8ac0aa6f08f4120837eaa6b25243a65533a2c22472a98c3bf078607b4156552f90de23ec436861101e611442b4952d8b7e1382a95c59d037954a62cf86010c554f862ce93e0a677167499d9150aa4f171426f533ba67606f2478c48f0e4212cc478880295831e9456055258cea1e5aa91c59f0c025476491951d24f154860f48230aa3f49e449181512a3b01340c0543d8ba617541e25349a43209ea8c3c0c90235452e2938525116f168490f46f1808a01242a6461d8d5644ca10bd43d26920856a1e8217042a06ac8c3452f8122021c0124491808e452a229c0ad021101662df848f09222434487805908a511a625984b5092222dc21840c38ff212ca03cc5f10b2e182c30e81bd005611a403c846b121a16fc29784af095a1bc44878825018548d63f79234aa371abca8cc91510fd544e11083e9082154361f481e9078553760f48214a9af15cc2c1848a90d321a49b454d5a2a248bc94b54a38cbe45048fe826ea09719ec245500f88ca1a1ca6e500ba01e0d04805500fa01e0d4482552e98c42247c489928d25d1513e3d59258a87b07940d38212a8671e14495538f8bda4e3aa17d4c1085d4e360f2938ca84b0fa410a541583262502a03c03d01c54fde24784e2a75f03242138f6ca75b1dd490a53ab8b1e4fda9d2c1eb06694dfe0d593a4a2e3123c2289170a6c3123c9bf93aca6b7109c06494aca59f163c2cc8b6aa4d34b3c31585710ae649a2967c5d50ba60fc4a1783f1101d35363be92ce9a7f35343558d3ea6571aac85453218bf2064c995531383b64cf2987c59d00fe4f2297ac42721454b3e97a853c990f058c64352c1894617a295fd50f04054a4e2fa84272755402e19f900aa513045c7eb51bf88a246fa938c87910753e3e7c782c505720b3c7cf4f8fa4e23e3c15f90b6a4e30acc1648f8ca4b705340d852558096493633e8266890b1654242523d809a47428dfc07f286512162c7859d16dd11e624284790b0d46de34986910b0d46be2f68540a2fb2dcc2cb8d96a2c323ac2594c1385720b148724b2b96560d0c9494b2b96564352608cc11182525d64ba862098230d0c608514b8cf20ba41335091832606f2609cc1321053c263d18b22997f3bfc3fc8f08997b109c29f4cb987c6337265bc307231d32be3f2877f249932ae3bf8ca38fca4d6c4024c9f8f461e946b14c9b8f9a325e9178620991f1674489928d0f9e159c0de4c8d8ede450a644c3c3231e0efa643c5f7190d306e21394ac98270cfc82a4c1186a6412a607c2e1038130362dc85b722b92cae19f910c964f0c1c1794b2585521952591c58f0efa17dca1e4ac183264852505c4272121281e23590a293cf46fc44a40c382de030c41149e59eba3c5c08c8fca80eb01d463c49a581923eb2485c15f2a1101d603a8b1c8d7703242138fb482970f9c19292e080eb31c40a58225045a2e4403a8ac118e2164435d890b13ca279c60e89a50fca1e8c4bc880507b653f24f3cc710b22279c18a8a0693cf1df463f49e58b52269e3da947a921716440b085f9121651dc3ba89a7181e2ac40c9923b00fe145c60849a782c217e42c885411202043443394b91575242e0b085f912162cac60e490b82c217e40c7890b10ce282c91e490b8efa304a46ec3e318dd1aee35d89a718fe242c3ba8b23183e27944f388dc9647219c59249a78d762c9c59186bb983631fc2d489a728ee1dd46068c1f13ca279c35d4c0d90ce328a4d3c1610bf2269c6078c871819269e0b085f9031e48dc4d34c1b82c23232595cb2b181d2b06112822d1582306c433877503b6323c65e85a912164c6464b9285197d32163da925e92eb25d448d4189a2fa4c0a0c2c189001a0612596c3e908192ca6064892e891b05844a0414b972201d4638814b091a2c7238fc77d0f991236594848d16522cb4644871f19360f546424c9b87ce235464cc231192b0c642064b2d96522cb463d4c8783261e14a864b2d82c217e48a6891d22f61504561c77528ed12360b085f9196e32548a683d5123a321c8bd85410eea2b0c2468c96958705842fc914d123a45ec2a087750a7e247c946891b0c1e14ac0c987ab1282243456181ba829701d4638814b165a)))) (q (q (ReplayFast.packedGroup 6 0xf0c1c983fa84f31f94932426d84f20e4a087c0572ba1000e1b8826c80030abc304800100060cdcae3802d049a21dc44a810e84e3015c138410f821e0c04ad68f04821f185430c8111022e574a001c0010c120bd4ae38257066e000c17682eb055e043c7528dc5055e18c4712862d1d320a1c776865f049e21d444682b08c63185430c8c28821f185430c95cf021e3a8c6df863118523872318d5cf0c2a185c316919f1d29043e30a86170cbe093c43b8895021e36d43188da90c5a467c6d946318c2a185cad586150c320c0417fc1110215043e30a861309961d5409c852480070004ae382af066e000c1708dfb2b9e37cc32f824f10ea221408795b51bc1043e30a86190d1209bc029805b1ba602dc08740038002182417a95c704ae0abc19b82f30cae21dc44a8002826b185430c805f021d000e157800302220c04ad68dc5026a39aa001c2af0c2a184c00182ff0e8256b46e28ef70e923bb4244c4890a4d028e30a86170e75000e200861907fa15f430b857f080a3b1c1fd83b11d9a56d41c94001855e571c3048e03066e224c00082e1000618c409c80a28caf08ec128824d049e47cc01b865f0cca375a051c2af0c120cdcae38e03112600041708003014618c66e1874505fe10146dd40a3855e571c3048e03066e224c00082e10c62028c17f46318c2a184c3a087450e8e149c2448ee881471824309861907fa101411a8e5a80070cdc157802d049a21fc414887d1066234405882e11126000c23180a30c620444094830101021d1402a8e208c63185430985250e820c0408b84838c2a1864ae940a3805a0abc30a8619094a037426280a3060202043a2805300aa120a051c02d0c2a184c30c8117014608d411883fd03660bfc041874500a6120e0838e208147399c7308665085d000e15786150c26186400184a501ba149c3a082ff07fa08d473386cf2425000e30a86130a42195c28f4001866e571c3048e0311260bd412b82af05da000443a887d110a22344198003014600ec241863109961854309851f0cd2195e3a08111060118c603986150af6184c2b684630916132c3ae8525022204f4094808100aa3822241c2af112618c42318657090518c644784cb0c61223e1578301022219a630a861309961482318c6150c261d0428f4483a3ea36d42448ea28147120c36a8ea08007000419b8049099e19dc22484630146195c0014001866e0934000824e800719dc02484cf089218c436a8875111a000a051c33708c6195c31886d5005a028c8ff824c8caf197c3a386852a36093a051c463066e00b4126887d10fe20cc48a80a30cbe1d1c34286ae8147028c318c47f1d45028e2318049054a028c00280810c5f044407144838c2a1864750888f054a386c05180052ba2568c74840038092133c22491451b6a120c75140018cd2197c33586310c5e195c19b80270002000c01680371bde0a94448889f1b5a38fc770835d06463b0a6d6c4cf089236b43f08ef1214e37226d6cdad09063902449c23b055e225c4498879111a0944126824f000200b401b86570c5e197c33486651bae0b841528def9d4238d475384cf0a9248f26ebce451dd136e6126824f0cd237fc32f8df30cd637bc01680371b4e563c6eb46099d82182416c8e028c133b043048ed9066e571c76e8875111a185430b86191b420c34187840902164a941578eab111e38aa6d0c6170c3256dc1fd4c298246042a304d5c704ae0abc19b85db0bb2185c309861907b60f141e183251df637941708eb70cca093c43d88af116618246728c2307c2335c3fc8eb108163af41d6835d036638e411881b7026a36e2304c60907c6395475883711d1a569c708813d2b9918266d083370c2a182430b86130c3230cc6148c2d07be0f642ff87f70ff23af4758835d06e238e474681ef2b4e56d47088eb909b6188c472891c9df70b6c16c86170c32576c77d8c3307be575277dc3e307ba3beaaedc6170c3233946118b2707c2335aaeacb2718493bee5938cf49dbb08ec1578251049a093c01680370cbe19a433295d51c8a0b9c6f78da71bae563c6ff4e459b86391477d8edd2b1f1524ac755d980b609baaebc6150c2e1d5c39d55d59dd20b9c6f955d3821638aaae8c68d04dd573e30a86170ea61ceaae6c6150c2e18646198d0b01e62b524f3c6d513cd572e3a09592ab931c1432a55c784ae3a2aae2c05b0d1209baadac6150c2e1b8cada55c383b617cc0fa55c183a608caadfc5db0bb20f1aadec35b078d56de2ed85d92b6d56ee3ef87db0d6649ca855c791215556e61ed83c4ab6f0c941e355b58d361cfaad9c359078d56c648a888aab5f02ac4f3c9e705f956b630a86172b571d0439d55a980660932ad3c6150c32569605b95a380d2043aad0c5ab0c550dee2d887de86f30dec2b38378ab3f00b48a0559d8dba0b6c90051b1a3621bfa941c6d70d361d54941559b80664502accd1bb0892010c14d49e793ce0a92acbc5ab04560742acac76d0669564e36b870e869b406482b834d211d45e60809178ab231c6c27a558f890619c4021844aa15716c40be927b21561542949c58d2525563633686750fad562e2c98624ab1301a4a9c55878b321aaca4855858e42560c40185570ac61884a2d84deab0725f44bf88fb0e4e137c2aa8620ab031afc3ee50ab8f6a06943ee81d3214f010c33884830891) (ReplayFast.packedGroup 6 0x273c4e680248fa305f4a3847cb8f96155c3e849ef834a51b24f6c9ed13de00927b6c09f03993bfe3de87b706693bee37b86ab091e11449d34ef78bf6109c6a64ef18c1e495c48685c1279532f62fa8cbc9ddb17cc9bb490b8326242a772c59d27a13b860cd93ba9dbb12148be4ed98b164ed2488c59d26651d9e2ce93c88a5b14b43b3484d8a5a244224bc41d092d106e20d884c9d0b185c7424abf8cf62afa76ac7e5249d3b4e0d095669d9b12848bc40e9816203a2763c59d259d09462d49318847708ec1284ec38c1e4b9a75ec58b0bda4ea2750c1a11d412b162cf8ac49d7308949344eb786be4952758c32d24fd3aae2ff92c29d4f0694acb4ea58e42549c4034ea38c3e24844a48750995b0c9412f825d19593a8610e929889e314c48c240b98bd202e42784e9f8f7a4b5274cc1a51d2b027c48c4e9186d20d843b687949bc312d46f0914c9d1b086c0d081d524c20212745c48f27893a1629984210b621ec42c34e81a0e20ffc200906e9cfb39f41a58353218939f688c8347219d39e63bf877d149539de4bc896d0ff9399e2cf8601124539862d48e5d8c0618aa72ac7b106f5394620f86510c7e16942a6892302fa1e5a71fc09f1c7d393639b84f49c8b28f4720c721148138fe20f84211c7316bc2454e35aa7e51ba712c56703f9388618684149bf70c5420a424b84960b447ca4df7876e17a26f5c0c91ed937963de8dce9bc323bc4904ddd8b4615326edc5b10a6610843da8dcf834a161a6e4c257060e0a6a6e1ca65084e29aa6dcca891502109c5474cbb875654aa656c38d04e609d48f68ca9a3160f0a648c25706c5237e99388df0ea13066ac9870f0db2203260ac4510bfa166c21381610a7e491c48088f526c12e5e2fb93510a812cc63518762958b18042a64abf8a92112a551c6b728c923762d487b129d518c617c86f90e9915ee65d8c76890716549c842b18af6000430c8c0b0562237408880010af618545cb80f309050ac609a82b1082a237408886310c2618641188ec11c0604640f98dcf038e393246ec8dd026a3b0246ec6310af6224419b82fd112e21e474595a91b7118c6000857b0c2e184c2bf86190ada23741ed8b31192237dc0ea8631182a2b145518abe982b0f6c30a86170c3230646548cad182a370c5cb4dbb83b64992654c6191b76302a60cc6150c26186460c8dbb19513246598857b056204d400082271d823a2c64880e695472a8c5588dc38be6076c13c4c91894a08ec44886150c26132c2628eff1dca199401d825110fa21dc4688895085e118c8f18526966323742bd82b11b8637241ed80010c2a184c5988c7b192217c4311891b07ce043492b92c7164132461ed818f0b2e32442f88621123604341008cbb81e62ada648c5970be24ddc1f38c909663185430b861316622b1465d8cad031e165c079936d0401375e2db85c92529372600086191815370e15881351b4304f420a4cbf8b3a1e940c9933307462564452837e91bb04d420682b08af704d46fd444d809219dc22642b1826a00044488c71056237942bd8e7d05720b4474f8c0f1d6d15ee09a8001112231c41588de50af60acc1658e79181e3a122bdc00111220b1463842b18af60ac46e48dd68603193415642b186b256fc2be85d906b20d7c3b9825f048600044488c710bb6185c30c83c30602377436e88dd003e1954158827507f5237600081c0860315ec09e83008af700044488c71026a39542bd82b3059639446078e668af739541648dda826b176c2ec857b2b7215ec76c81351b4115ee00085d91b8632fc36e95d72a620ab4196801f016215ec46e8e811bd60b3caeb8ed50c2a185c63b8c810e421d7c63e48dd997e370c46e80012bae1b742ec9531065a0ab400f857b01623784701457b851615ea65fceff1b86388446e85d90bb60b4465f8e8b06b60f0a710cdc31db1237600086170c32302c640848911b938761ac83c29c3709ec14b457b8dba091c2bd857d04fa19e435086549bef15fc2b6946c9b8739dc20483b1056239dc20483b100022244638827d06c60c0409d8dc30dba19d418b87109bbb380c16a8efe9b87370c6ee82d11bed384677f82d11d1538261248247078d303e0588c0e9bff1ba432a423d847a46aa6fdcec1058a3a2a449c8931cb937ce097810a9bdf1d941914de59bde37941628ddc9bdf0b3c1648e7c9bc30b3c74548918c1239dc1fe88909b93184c30c8dc90469375e309857f0c3215b4ae04dc3859e370a6e9c32507f5372604c82329b8b20cc43e4dc385aa3a126dfc033014a195c12a4dbb81e638226dac18f268936ce3908ba89b530cb43b94d69984a33ac0798aca90531b3c37f462d87c20f8c66b44898bb617649364135881239da000c62d07fa000405f82af066e095c593830705d620a409a8e8b2b5221dc44a8d691c4a38446d98e1d05fa18543098111023236a43ae84889b670ff43a383050222120a6d6c055010135a674595a910ee22541fe91e11d8104d6ad380b7026a0a422e6c5cd0ada0d641ad927898530444118493f88c6147a449c3ff1cb522460a183009053573cada82928c5b000412b8e7706020c24088862d055e0cdc414488f8b2635a2414cec11d1624fcad4466998660f746724657a4e2033a316ce770602050c304ced3080a3b02180c6130c3208d2158c5db0bb215f430b857f0c32)) (q (ReplayFast.packedGroup 6 0x24748bd85f103660cdc0b488d1180105a64508149114620940b5816900723b62554c05d1759226e01c889a80bb595419b86112cce06cc2d58b230f4658e44bc897b22f6244c6a683d10a222aa4295858f0bee1df4468853d00ba1f240ab923103a2062c2b484651eda2f1a554c3d12a522fb428e8505155258f45fa4d4d964658e44bc917b07c21ffcb3385ab07fa07dca9495a1213217ac3018d4d11a2055c91883fa9a9b0f448478bfd17da1bdc20292ce9647599c0d99655066e59c41e8805d174248ac5d9405d8efa17dc2c7852b0c221e941d083dd03361f346a68b2312b2106401c810d114a24348a782012a6e017244dc149063e226c0b45671aa520f445d5566f854e0f1a578c25715e109563358254accf599c1d5908eacdb0f745d0566b80d20412b34c6f101c5484625692110ff9599e1e88af2accb160440656639236596c8ae56618b2a1892b2ec5f711a150aea15891e91531e940cd837d11521c9c438965cacbf1f344ac8963021a1c9cb2ed14f2cb716e43104c9b8b2a326a415c74f10561392b2cc6032b41595e2758586acab0f34b29c3d1173d59465cf964f82c22ccab26c3d1177959262139648ac9717d421386ab26e159262c785f50a7913c60d184f0ac7758ec2f44f499f563d240898fe8a54b03cc24792a481cb0b74072504b8b5e027c12b94691d220da48d0904aac8f1ef41fa8812a6e316649b85645813e460259cc0f31671590e40e883aac83055c1b4563f8df63e12952d2a504014dc629e890722f646644ad9370ac7b03cc24783e12c7225f44bf88fb10e213842b28200ac771fbc8d183c50dcf1b9c251563987c24e8ab1bc325192158d63be8e76a95f123ca5756338d562442b18c77f0efa3332901c59f240558be75d82cb1df1351e3bf8d46a85323ac4b69428ac5b210c08e562b884a2b12b14c59f0de257d2b13c959255d589641c88309b6b22fc2034aeb95d60472470cdb511c2216ab0ec6112c39588e2ad88e4ac431ef4406561d891e03cc96181fb0ab623944355211884a1dd473341e38b3a01fc35581bf24221f2a02ec05d03c2078c40f885102d11f363d283a10f99487633686ca997722fc3b2c3ab12264a34453891122a232ec90e837d07021d940a4961cac3f08f402b8880ac3b0c8c44e823cac370da433a8e909ba70f1c6e983c482df0eac0c7859d0c221e8c1f087e5100a1bd44bd897f12b2215443887cd243a06f43be816e8deb043492b86f4ac331e942ce88bd117e2294489928d06fa45441a281bca94f18e4a5350c786a2431ab0bc63f0ca21e5ab0ac27b08b61a6c27a55e18c725782b09c6470ca21f0490956118c7e191c365560fa36e1b2ab06c29101d60a6a6a3c77d1a8d393632384210c9a108c726560b815a581ab04c2db0e29581e02f8104ac0b0c1c20a545f809e517ab01c04b2b45580612b8368abff02b408255fda802023414d55fb88ba161aafcceb72376399aafbc7690f2e18e43e055f58b3e480c3cf8ac489e3116427855f3858a4342af8c243048e0baa8e3c29b29be456225ac249065e471a258c4b10b6a12d2af7c341220d43c61a090f0a2b30a6c148869522b157b61f593a90c5557ae1d882ecabd3095c59355e78db619dc2f487f30e1d4e0623f938091a3163c96f46db8cee1b6c387443188622d441d18d2a88630ea41ce8b5e84a700ec335843111a221f411d83d304a5579636e870eabc719b436595e18c861c3aaa4cf3b2a9241f2aefc7f9226157761d19214abb71164046848aabaf18ec3258796abab03cc2705525ab6e549273bc7e51ced5746ae8908aaba718ec3258794aba3404c0db8f34ab9f0a4c999829aab9b0b6407254ebab6e53aaae3c18f298d0e161c383850b0d39de73b93a2ab8315b42f455bf8eda4d82adcc6750cee154aadbc63d0c961c3aadad583101156b63bf93b4ab4f1dd44954cab873a32aaad1c67904cd565e3d283a303364852072c0b101c9563e18c8412aacf0a9c1e25531a38a0092655c7a3195553ae33a8794a93b0e8c3d28913114e45441be8775063a0d92a49d0e5058a42eaa40c45d09e951b61f59164a803500414d5465861e1032a28c7030ca9511e6e482572803511c05053d187d6103a9e4c6fd019612ca9ddc3eb08194ed62ca8621123e244c9469400a767514424553a98ae2502291ec67724794e9e3d2949c894f25b48bd85fb0b1e1df429e84a721894db621393b2a6c71e8c64d53618cfa1e5a9a8c8150bc613d422a8528a347185c3f791a307894d161f38325081a0e3413e8360894f129c3fe533380c609ea992c24306c14b9e2ce81bf0f9e01cc3518298a5ab375c4024d2784be0da25adcb5b07460ea46934b5b969a0e745ad52cf87c21f949d1897912fa26044b68949118a1ff43a887c7080d4b1e004800b02094b0e24780f303f64a96a0284e0a4ff4c943e748e7821a495c47345b78b6e524a473c3e10deb4f2c2e4933c8ddf1bd437788e69b6b16746da5269a17a0ae487152558efe1df46984ef59d6a3b9c3a38ef4a48f095c1485213884214cc2c351f38bde187a8f1c0d701b600928f0c5a502ea4d8a8d5c32b233d3ea62b58579039d3dae7d4853b1ed5467e0cf8154a30b15c4a40517d834601c28bcc249048a0e4a88cd11f206a433e29d91149c2f385c70a8586a18b14ac2fa88e4a0e327644ed8024939b) (q (ReplayFast.packedGroup 6 0x48e62c980f324715b6603986c909155b5e1ad96d58eda1e72a1dc44f0ac650ec27a56d183f603cc68553fd8ade4ff2684c0f31a115ad634d9216abab066cb5a540581e65b4431285b90b6a15540ff94052ba959ae05b966aada715648ba55538b72188a8bac0f322ea138a91cc4512aa517261f092388ac307fc10085c90ac15b46311939512355b3e0b1892a92a703cc2c9861f08a2246caa988f512a55b360869257100e20242e48e24ad9719f43ce56c98f661f7ab63caa305355b160258266ad874a3c0dd56af8a925abab60c6750f3912d63f887f31546462c3d987dc86630cc425a56bf8a6e14d419a4ea59012158c75256bd80e64a42a40c49929015aee551830905355ae6393887126ce16e499e56b78b2e063c1f187ab26ee375c2dc915cad6b1eac8ae56b38b4649eab58c5f1291b4a7ca46897ead5f4efc269490f8ef21e0c487539591ea0434079820103fe15949ca5663813e535a37acdd7031e16543d186f52cc55ab607a872527095aae0c581d2a4bb027c1b4918104ba4972072c04701c9535e2d794d703a53d460898f50ad53095c1b056a784ae3202b52c3a107ba101aa80c5332a0153fea7f8360ad471aac3a556a189a61264293569f865e467a992c24926495a76045918091532144467453d8bda14f20b5c8a902d5515e03981d2a5d30ea43d185950be24ba296fc5950c4a247c489891d22f6246c3be92dea5db185497645c581e623d408685c90b8a515ab4dc43f0a994b7e96f87c8ad33446c16090e6ad2f0c3c1565695861e4eea9b7c07f26dd51560799454ad2722dc2a593ad82ae4eb2b48c425126d4b7e2f885950a564b7c76c890d0072197434384650d5e10bc4658932ad1f03cca2944698dee12c420c8468a54701fc9515453a8a61594272568d8df20be43a848b9925a22e2b45c77d0f915a2603f811eaaa721bc08688fb1236554c27052a98caa462c9545687891e03cca2b555590de043447d891b2aa905561978154a85750ac30f4ea38d563a8a8b7c5f322de570a047c08f0a814a9e2bc81a3254d5a1622d8586831306248a6545d8ae25172b41c6a30e955a060b08540a65f063c1d4932eacff07cc258481587b62052b3ec4a9218959ee33b91d0acbf41b416090ae92cb1e941d08964ac7b0544b1cc04b030d093e332824eac4f0e841d58b58aa6f0eac59a489b913641f255fc04d157d4cfe139807091cf1e8c4739626a2af2f342138bc89afb246cac54965a2ae25949574d758d561d3a3cfc54d0f3e49e26b9c4512b16246c47a935e913b05cc44e4d6b8f42161a6abc19b07ba080264bc165270922a61d3859507ba597c1a188a8928352fc40a48d9a33224823e8c05d0c221f44b1c852b0efa163c289967b128235f4b3e8d5503361e9427e850f1ae635ac22886ab11b125063e8933f2c72163c2fb805d12812f562c78c970f912506312891d22f658f496f882583e63e223e8c05d19d21f4402e86110bf659ecb3e96390a561df42c78519104a592c2138d570a7a066c3d28901121a11442838d74904b59f43e889410b5601745ea953707ae31c412b8824ac730174b1c8cecacfb1f444a085ab13dd59ee28e87d0acf311442375639aa521f463e89638acef055c82547d18fa201744a085950c4a24748bd85f119da4b7c0ab9470a43b19dc33a89228fa31f4490e805d2ceb0f5466256738efe4e9ab38c3d51a6554de1ea8d2c92832504a9b47d1928201743e88b36a43b250402e921d15f21654312891f122616942ca87d1176e1dfc9d389ef17894b3e0228182a2eb23fc43981fa92834cfc0ed818f00ba25048ba937d25ba0f5c05f8073120231c408681fb01da4b3a4a0c05d19da54a44a0563980ba33ba4a0c05d128233ba90ec05d17b9250699f818f00ba4874b1e96712c722502b38d67100ba4cfc94b921d1236495c96d84fd19e233d49ff8ceaace3145490e49419f1207cc4a0563d81ba509a90ec05d19d2017490e908f2c730e8c66b521da67e076c2ca8625123604340c781fb01da2474431805d243a423c04e8f3b036e570c1eb80bf18e24b3e1848144a43b4cfc1ea931500ba4b3cb1c8d2d1a6a1bdc90e95e1215d58e61ed832519ce0e3413a8cf1243b1f0c37b86ab215e487485452cf83b61654312891b0be201743088e7125b6142467592cf19e954de02e8b36a84f0f5c638533f80ba2e8a967c48f0fca172a94ac6430e21458e8b18962a47f25ec903c9130f9146ae9d1923f2cb9458e39396609def063c8b181fa9a9b01ac9034bed8f164fd25e3c5f125292c8e186840a95d7017c012471f8b1e1c7a554c77d2c9524de2fd942691a3166477b48a38192109c49b489d83d646aa44dc405211d209604c830903aa0a6c14881a3163d0c8e049816f82f207320b4caeb03fd0176b2a83fd03ee01740b487ff07c242641e883fb06d658e44bf87272cc225e48bd833702de06cc99f8323246240642c4832517f642142fb877d113614f2191c1572cba2fea0b7d63912fe1c9cb308337064a4214120816f160505a61e88aa902d20f44191416b8b2a189448f89131236229408687a5074205aa191c32307422e82191d655066e1654312891f1226246c452810d17421e940b5c3dd033622a4b2f914f07021f3c100877703c2016c3448323113a09ba0b4d6672caa0dac99f922b064a42141e885950c4a) (ReplayFast.packedGroup 6 0x24142dd815729054d6ea0985ab0c56180463c877d0b1e2e442888c752822141428e8c7318ee4d6c55b5413a82631f2aefc7b528f9079e0f38210a18f577c89a4e8d9d1a0d54863573387ae2eb28c2c1cd230a0a3c1bd5731860e3724149972f80c654e204ac08b012a559e01291ed2acd4afe22880f3257d5cb610d9346ae5716c4a664df3841a37ca8fec02d04e247f48a042d38cca0b4cacd5425844a5092b77c7212dde4ffab94c7210fca4e744a1972791ea495c9af97258ac6200a658c7b507211bf637e86f719614a862cb925899530f9c92881a525661ed419294e52542103c3ef878f2a421a546544a998f6a0f9c0d283910b624a8499b866f15315c8e3ce87dcae431ebc8a1571f87464abab8ec18703a54f1e2ca93c687bb063c1ee87a52d4a0f3465d571ba77a1952928c7b524a15c662c997178ea225343938624837b064c1d181bcae2b15e42b581d2a857164c228942aae2718044b495f4ab73036406f8024a767553c9d9891aa87355ec3f787bd078a47148f651e9a3d20a8a860c7b1102540beadc855324f2133c2d094389bff14cc29a85dd0bbe37fa80dd01b20220d2c80b501b86920d54846434186820d441a9833f205d0d0680d834106aa430280dd01b0686407a7cad07d1fb204547c44f8d9f2a0b541608f8c82db05240b65701805e5c04040432186de0c82848c39f21215c460cd8200ae1f08a4ad052bd8b364af2b16c05f08a545c60f282108abb03ccb69962c83e31bdc24785ff0e421f94307845122e250d447b855d11d623940f884b2ae1b08acad0568791ea04340ed9686ae17068c10d80fd04214086b8590210682430ab85c351067e40c23e9c35d22851e5e33787d30f2d5c2624f84f4ae0f005400d8108ae0b1d1c3a49136ae07090c1228290ae03371411d56ff8be6570c431891d0c455bf61ea8cceadf716549d856f9844e3882a99c48f0dee54cc3115569aad2047231ac3f703d250248b2858527aa0862190c88510be09c431a8320adef1e8c3d28d2aadeb1654355861f245e1f22b79c5370a62061ab78cef31da21f1c78356efa58a1392b76c0550052044c04056eb8cba08f421788cb110558ee0bb9202aabf002c08454aba956557aa76c3f703d21fbc30b963a817302e4a7656e98ab2159423956e583d21fbc93e93d507895626a9c9589035608620dac59b0aca06d4239454f8b4a153ab6fceb9044a3204b6f96dd18f95b7ea948c791d865b7c63c56dd8a222f52500cc7104562e4403a8a0514020f54b488c6cad3f0f54636569187ce592c19283bf071a0d841b1827504e605dc3c9878b05561952b25c3e71959201e63d807998de31fc03c8c0a89c723d492b84e287830f843f2880707824cf2b22c6dd0db20f12aa9c0a501a152ae16282d1059e3e9aa44d21929654fce2f786228b6b250c4a688f50e4e188c31285b50aaa137a9d9c60d0bde52229d4c14f03014db629885350f39156e10f81a1273d135e2ad84d711c9138e27284e30ac64fca9a8c91f0f46064c1ef8764a5f35b4c48d95532d3d4b7e9ca955524bb246cb6e5175891e03cc2fe80c903b607ec8ba886b10de23ac42494aaa03b1fbc4064f6d805219642558eb188d610ba746d03306a640725eac51d156e31d45c880e72571280e97c81e51d1927fe3d8947c8ddf1b749004079a5be303464083eb27522e44b30891d22f631b45ea8b1d25ba31e448f928d03360e8ca95815729aa1dec3bb87750ece244c4888c0d19020fac475891b114a17cc2ca87a513fe280c90f927b0aa24b8463a8425063a0dfc344823d29fa01e44418c7d00b21bbc2564bd59722066c0ed9661123604340fd80ed181a32041f5891f122624744b688eb0c362814500889d17aa31e42d2817d26da1dd4758927906d249ec2a8943d0cfe46ec7b6964529fa49741138585055615ec9a887330ca94db60be85a50b2a186c3d287c90d4653f463e86ab18e622dc7b6809f18ea089cb4893b2a5bf0f545c8500f844e27ba5eac6110b1e17e43be96e918de066c3d2900f2dca31ccb258c7b26da2f5435592dea01f5ba463787a503361df40ed86110b1e14ac4ff8a03044e08ac55b8c7b229a3b649c7891b123e056c0b2810d121a244c0fd87c901e603bc078900eadd31df42c785390f8606941ea8c6d07ce0c94a72838d07221ee4b73822b18f64e3c0ab94ffa9fe0d92b73c1d50506102ab25cc732c965b8c637564b8b561df4308858f0a56066c3d2862b0c0631d4b248901121a114463b85052c9631f2b72c77d2dca31eca08c50b18ea145c28c8c7d0e2a504455b56e58b1e4e3c0ab8f6cadc70f9c20756e18be61882a09c7412826144c9aed35d18e9526ea1a85bf2935504e3a08ab70b562e443158603282631d2b6fc161172115861f0856094a329440d287b522f1158692b810d0ac15b7610081ff0ab2596ab69c8f5021a5a3aaaac86f2aaa23ec2aa84e4ad3f188c31285b52da551ae2f88622a8a703cc08688f5272a0f6c409871b28a550169ca891b2809257e3c685a312bd46be2c591ae997b07acb4f453d8b1614f236dc7b928d512f625e86da8b77163465e40598b760162a4dc599293552562cc9494a43f0e8c90f529d8b364a72656c243195954f6010953ca78316349e04ac187462b02a79c58f29e552462cc9490a31316448c4523b8b2248eab6dc4c30ec5))))) (q (q (q (ReplayFast.packedGroup 6 0x89c9694633805e18ca82dc0990469416600c80230362484a809c5a30fbd15062c685409e57089cac7455983f6246c2ac86209bdf1ec486094ef101d34f6213934c9a13165c4854ae9844a492a54fc1db257d213e03f8a008cc31a2435795b1235909c62d28922847f13dc0b6cd09186100ae1609063005641940b6846304e2412437582af0596417c144827d1e5641640178057109e08fc75b835b066e416a0a4c03923ed00ae138904900563cac1448dee8057418c1389049009e0abc33f8267066e05b4231866120d63adc1ad900d20c200ac0db82cb0292417c13e905900ae404a330c2712092198482c827d1bdd19863308271209205b42318057153e403401581b7010620d448a82cb20be0a2c83387c723f50c860a48320953f19841389049055e013c33f826702da118c1ac906105960dbc82f828b20ce1f1c3448a9f26d505b61389049055e2ba47958def04fa41648318d3d20ca19fc027826702da213e3fc906a82db0cdc027867f089614e455f835b201a418401581b7029205b4190884e9a7b37bc13890490516419c13e905915d23cac02b9063055e00bc2358d3d066e1fe48358eb706b6416e8069061036e0524809c083064220ba69ec6eb04e241245748def0516419c795846b20c608fc835834b0f8e1f6469e4f6d80ae4daa574cae91bdf0b2c82f4ae984e20a2482448a9a3aa00e429d88a8902f0284137c01301c1016e344805b04dd0af60a48dee856f02b48f54271857a41b211fc2af1d6e19f492694e3004e013c02082b7297a5dac145827d1eda41a4809909d15d24294ae8905b047e029c20c868900ae020c4178885102e09c40a4836b238642027b6c2c3201a4194833906320b211ac7b681b700ae3e16469883501050ade7b482b71f0a3e04786828b04fa198c7c18f771efa11ac3448057036e5db60418831106a232c48a842f0df61ababb5cf3505863caa5f8c64b0f392a7ead886b0952f2a7c06580cd152d2a7e54f80c715f92ab655680c701962fc2574d0a508d64272556cae9019a2ab2bb4d7671f1241f415a906caecf0abc07348a9915205c2b74c463014152f6a5e82cd0586417aa5ed069056a41da15bcf7b1f0a0adc7bc48e1831e16741d586ab00fe238495e4cbba97a32eab0cd6e9257952f60c99618a2ff0684191917f03aa0744291808902e652f2bb2c09f052d5d8e0be9202a43f064c90f544b87c25b32437c873130221bc47d80f328955d8611593d0a983530411d407b80d20422003c07b000d5d7e11c823503424f7abaed37f0b0d5d6e3de8394aeb30c4c04c81448407066c3d583e30405139622884e4aeaf58c46695755891e4f22ba9c019003e0422651c77d0f46328a775c7450e923baaba8c7f91d755d3e0b0853e8fa308cc3e8419180aa06440dd574d8f625022ba5c22d23295d2618697478442102aad6c5ff02be56b2ba2c1e90bd15d0e1869512a7c70eec9f157418bf25a02a64c0c92d0e210ca64573f8f225acab9ec03d01425cee00980e2ae7317e40b081f4ae6f17f4064916ca79b1ec4a0741b5a79a055c0dc81bb0f8e06d2b9ac17724f1084e0f481a10436084ab98c1a104364e7a60dc5990efa306ab6fc09303a55b763c8854eaa9701cca3054cbaad2188aa41d68710c1505e12b97308dc3244c38f44a38dc2128a6dad28d1b69504e33887d6a82318e43479722a7331314aa54eb189de1cea356c249048a0e32319c65d1d610a8e442888d235a18cc151426f84de56c4356535d87c2063c9524ffb9ff63fd42358f1ea6b73d64899846b225d44fe017913ea65b19b4387531f8192532c497517f813e45fa984d64b26194a9e19283e725660d8c94ac27d0815499e08981baa4ab14942a58526815f02bc0714c3d8492091c1e44c399872109c61e525383420842101d52f040545ce3fc87509bcb3dec0898f2c92834a044a04d798c2e379269bc63925292b7656e877d159d31ee92a8d790f0a34da473c19f254d236e63d88e711b62c7263ac17900a1236e46d8b91045631d2848c0c91ecd239e63d88e717213bde2cd909098ef0fcc92948e791ce31d61e88c7097ab1ed49124a0188a218342cd852b02c217e491d81bb0eea215442d890d23321e849cc932691cf236c1168225156e302c5c8818f17aa239c63f8c7711b62e441128c0b03b6063c1168ab70b52166c03f8a0109f245cc63a4c77972206cc46d83fd00ea055c0af92030f2231b2500cab700fe166c0c78c77298e50b4a9786a324cd239e46d88e7045a089455b8c0b1722063c5008bd598e6145c27f850b18fa31dc8ba8c749403236c47383fd17aa28046374bd591b608b455b807f1722089460581db0b3a0e8c77b857b0a0a4f8463e49a58c6a25961fb81e90fde0f12473c8db12ca088c55b8b9111ce31c41d5851118ea039c4d2496591ce06cc99688da91cf25946388c7d11b62e445ea82231816239c28c8c7291cf0eac4734bd5972231d463e8c71156e0c6c17d930892cb31c463e83ab0a262adc18d82fb21e9239e4738965263e320246dd35b163a2f54285860318e6166cb6e8c7d0a2618ac55b85a909f201fc63f8c770d56114499388db021a23d4a0b8c0b2dbe31c418d82fb20f92f565ea935d18f94d6e9ad851d28254d6e2d58ab71cba4d6c63f8c750bf6504c28b85052a5231cc63b8b9118f2109c064916d11da) (ReplayFast.packedGroup 6 0x5ee4bd186210306246c48f9257251a27bc4fa89e1139a064c364848b00e606fc1cf89d3246e27cc4f149f58a1a16b42cb841f084205845468a5903261b242458073037e0e7c5359237149e27ce39087ab280527be51993cd2a7e391480a49eb8e4228f24e1c6090c3628cc0088023003e006408397b92f4608c40c189eb0b5a14344f789c313f205844f98e2f0f625e4c82c49ef81e63f624f5c5970c42246c08680110046060c30d8231003202844f5818f298e254c0ed89d493d727d44e189f900fe27aa4f6c7210f56200a4f5c1611e4522461ed94b48c1327b444885b1201e27b4bf988910b62376c4f586470c9a1cfc51985150c123c147208a7093d7050c4f748919466186cbf997b91122272c311891d22f6246c00880232f46060c4f689eb148127ee28d8a3c93d727ac3908515147927aeb6684e303f228e44d6858b2e8212343ba834b255a2872448cf012fe627b40088023138622444f589a32f4627e40c181610a2a27ce4fe8a330c9a191c39a97ab13f527ae2d889ee91233c044f688911e02270c4f680110046089c4d197a30b2e27e40c183d502c24e3c4f587752559224630d89f3046622446ed49edafe6186c0088023003e0064bdc89ed2fea278c4e683e30f561f944ba85932fd95fd64f681db2fe629049428a2293db186cbdc97f31e0228cc0088023003e00644fe89ed0f565fd428a89faafeb1c84a01897f0e4e187c28789f4af47107c00880230b46181449197a31d0b18146ee41fd83b64c540fe936903163a144d857f38fde1934323946f0a2a1ce2831c22708253c065198f01279a492c51197ef1396418c53b97f187d25dc2831c7ab0fca28ac1f48ea1135a4a5c48d9257100639048318a3cafdf0f444e557ed8a1e2752780c64d0c8e145478087b10e7249f2780c5150442086c30d97b91466193432387352fda26d453b8a710c46165c3f287211236561478084e309b204c4a1b92f314a55fb6bf5861b04365ee40088023003e00643f283d11342278431185970e42561448d8f0109c61364098943725e62732bf5c3d113c55fa631189b113825f9e48d97e5a4ae3b52527c15f1f1a293aaaac1e9284915662f981db01e65554b698558afc7007c00c97e182124bcabefc3e92ad55f761169528afb71df411590b4afb3276c5678a7b00fe5322bebc77d13755f563be8a8eafa71df454657d19c822a52be7c99b0a322a42be6c2fb080d4ae607192b8af97088c28995291b715f26079899caf8f03cc80457c58c0a3942be1c533084216946bc57c182c23f12bdfcac51d6e399abdec5ad29995eee0848218af3b05847934f8d883e055c0b0979d151d325664a953e8497092c7c657b98be217fc4ef5659843e59629cac0f32729543e4f184a514661934323863f0e6a1c3ca8789e0909f213c531561d831e5872bdbca65045a265abdac41f0022007c54a851d0a22145ca94899d1512038c6dc80c91f015ece0d08e84acf30044011801f00322734838898b13ae27540c9839f0b224af403f842710b646668cc9678af6314442858a7eaf5f265c288899aaf5b1144993846f0cba4f0a503ca0721515eae3909014af5301fc27057a78eea0942bd2c41f0022008c5628e672f471e440c057a18f6a5e32bcfc5a30f6a484abcec5a30f221542bcdd2db281e4162bccc7912e8d5e5e2d2854caf2b18640f49500af2754fcb2353918b2a055c9c85791845600440118ea7254e061abc7c6011ca15d1e2d29746af1b184c2d49212af170884bb757898f6a18640d692128bb3177c2ec8586a64f164c9935787aad21882980c0f310864c0295fc18f257d5e1609e80e6a8a31c24a285783a07607cc7da56d78cfa5b5ab03c20d2c0d54260c99508af0316542c78d0cad171634355968aaeff0454786555f974a2e9c2138baaa6630024aaf44e188a2109c247967926621382bbec8ef095d328e1d18ca2a51f064c1d1952b251e555aaeec1930f565772bbdc6250aae4e82bbcd73311b55dde1ea8cc2aeeb1c8485957738b2e513a58fc291163e0a6a8d3c27b234d5dc6189840aaedf0fa420756a58e425c9aa7cd4f912fd36d60c98db4965f0e7c1d08b2e9de30f7c0c992bd1de22152660c7ab0f4a33026dac07f0b360e7c6da81bea5f70bec1ef8ea525f532ee1d181930f4a0f7c65d8406a33b1e941d082fb255e4674b525527830a40d29f3c4510e42549c9f3496180fe1aac957896112c6466442e9618a1f7109c87d576b8e76440a275c4eb0e754e0e0c987a512224e0c3b3574782fa1542b9fd6e72565534e1f594d2ac4705f4b9f547b8b5251ea9ffc79124053a9692b88f50e423a9240dc81b019d4fae3f287a3091e4ffc39093eb286956c647484b2a7d7588c4bc4ab987562ae2478d3ff091e1c84478972912fa04549f54ec382c23b0aa87c72129df1bdc89b54bd831e45d2a44c4510e4203cca8794c68b8754bc2b485c3298d520e0ed9431a9064bba94dc59b25354d76228935ca85b03cc228818f28624af2a06c6032e194e560648f5ca69b550492652bf8b36497603f942ca473186c46d51f7848a090c14951eb841a042a8d6d1cf2911454e1898414a1831ed42c341d783ae0f222a0c5f70a811f4e3b687d2a10303cc91c939524b91ace3d986b30fbd41a62c29153013e1f848c0506785160d8a831c3192e8d418601f940ca0bf)) (q (ReplayFast.packedGroup 6 0x10a68ca83d1082f180c30089e113420f9628b967883fb0f444c541e1832e28fc0f081fd082e06744da83e50022008c4e997a514d6060c0b089ee882f264c51985a92f12294c0088023003e087c4da97a50306274c0c98a6b02c2105c28580e314ca03247b94417936a264c2d4884e87cb107c008801f0032144428b80e303fa264c5328a6313a603241f2821f136a5e94050807f1b863c4a1f2c99314ca032420f95291b863e020fec01f00320424aaa41e180fa29bc1f481e128ca01f44ef8a3f246e2a4c75089bd032e266451980110c9a008c3238a910e6a1c8420b81fd01920f94542441793be3a844de80110046007c07183e5af462a2c0c18161208507f603e89df137a28fc00880230a4a5e8c545818302c23dc20f0c07d13be28fc91b8a9307d23a840cb899914660044326801f0c8e284407080c703c24f7c0fe8a910e6a240a0fec585031615cc03e89df137a266451f8a3324be29f403f852114025e8c54541e1aea6065e03e8a3f2fde28ec289819703c210b431f864d0a2614743878a33083e191c75c8735152a1464be58e410dee44aa0f0ca891d7229920cbc5130a3a28cc32686470ffe1cd4518851d0c7e1934289870f13d653bc51e40f7947601f651f807d01ee4f3452040f7832e0f9403e8a31146617bc24781e101ee1eacada87ab03c217bc3068721082e165c0c9862112ea246c2e0890d08a207f220bc1fd0b2617bc310891b11ea3a2c0769731135903de07b8a2283c303dc1ed841714460f7c0f044178bde537491389ad01da165c310891b11ea138c745872103fb27ec51741e1844228aa07bd24b02624bca03ec197146228fc0cb83e500fa28f421489e9022248dc3d88a332a7e591c40983db0dee17bc24784170c4654cc48d891d021a23ac0fe84ad1456260c5118035079e355c8a780f701ea078440d4429947a19343238735148228cc390861b1466107c21085b5216644bc0a0813d0a3e3efc2d684ab2d06122a03ec9e9146628fc0cb83e50aae10ac304895300fa29040cb83e50a3610a453c8a550bde5232214d58b12364fc4511407d92a6146c3a08417121e165c5158a410e4a1c8c1f08dd70c4a5ae448d891d123e25fc2b085c911d6231c96a80f709ba136c2dc81e10f4e28bc4c18a312f5a22e403e846d08525ab2487d5df1359182691b851b145e164c518954f1236043430483191482272c4d694b920c60f9c51146098632063c4e594fb296910ae2158d731461155e5188a330e3635cc215c51b145d0f960cb8a3f146626341f286090856243c38d8a330aae1ec4a0483db25be27dc9fb945b28d5155e38d8a3325f227dc4fe87e50aad243e4878a4112a71ec480e490f88561f944f4946b1dc2246c47a8a31295e288c6428a2e8aaf17bc24795832e4e200c48d85570c41046e493884b02350f9651f819707c922e69e1865d0cb212b21f2c3e50c13186c292442da79a29da0cec1a1003e00640ce43e587ca28ac4c685f1279a188c48d97e3123e4a3492b841f084210b4bf485970c12297c0c9839f257a06fc54080730d8a20162d6848a8c1317c4311891b24ae3b54511442da79a07a430c85b10342484c3d081a1003e0064084821907b64e8452043e59d4228cc4c68011003e038c4d683e91d4217c400880230b2e4d9c48e88eb22f60f940c18a39085a5d544eb8161018e3dca216c52d085a5194506442d891e10b2296d465138910b606480c32e810f961f48ea10b465e241f285a3083e193400f8791081a4c8449143e5883e0044328802303020cd49708ddc832f28fc304898d146628fc304861b07ca065c216852d100a5ee445c89e30ab25f442868a8112a6066caef8a5e917318240cb88050032007c0838a3301e6501471583e31bb6288a402c19713d114b691b8234892b164ca27442d9466065c21580190c12007c0838fd8885703cc4f441978c1228cc00f80190342065c0cec109273d065ebd98a412f663a8430d97b90c46246c92b86190b62068490987a12f12107c3f2880510060f6c390975f13f203b42868197033a493c4e98a6b1d0a05f41bac3d5149106760088023003e00640ce41978022008c00f8019032e06764e683d114a5065e2c5852b0fca186cbdc86231236495c40187250e46201447a891f0b62183420b924f130e298c22893c5121a12541ba8197033a10ac75e942b02ae515a215c42b085a208c9c2890f0a590f964d68a3f07ca182400c89c3003e5f84519861b2f4618244e188b90e82149a45cc0110046060c00c80a1003e22e452a89cd14b201fcbce48b98b2e186cbdc8621123e4a3448e917b123618340088023003e00640c988b920e227542958451279a24343d589e29173064c2cb860d1a1222e40b08a7b1496114403f93cd1f1a1eac6e5890c9173064c94d8a7f14f62b0cba043e5947e270c2cb8a330c36107c21085ad0a1a5e24bdc97a30c42246c48f9257251a0f944f08ce113ea064cb6c81ba87cb165c5198a3f0c36270c2d6978913e65ee4310891f251a24748bd891b24ae182411c923707fa5e8c0fb8e2f1d4a1c842cb84170022008c00f80190fca500c4f695850f521e9c4e6898514b20f9424997410f0622e2717c597083e2a3c4f18a5f02c25d040c987752d7a06ea4fccce1152a493c53849f3938616b4bc4850d0b2e28cc30d841f0022008c210801f0032) (q (ReplayFast.packedGroup 6 0x153235dc61b0d751726bb7822107d207a4129861b0c3201f420f89ad0b92248c35dc6050a4117263ba85c88c13248c1af854c8aa70d641ad855284a75e2c12945eb84425dc2296c3192a250d763be8a8284a7094c03e87c306ba39e42d085b886bb0d74129877500fa1654519841f0022008c00f80192fc614b42d0854b0aa2248c0ab85eb0c42247448f88eb12264a343048375139a295c24780c9018518262ca81bd131d14b61ae82530022008c00f80190a5a41c403e85950c4a247c94697e3083e273c1d190cf037914b61ae8253252e247c94689132fc601f43be8a5912221d9c35180731b920f5c507435d84a601f42ca8a3313125f5c3ba854b134226e42f8848f2a9e032448e87f922c1094e03e87c30a5a16842dc89ad0b420fa40f4841f0c9a007c12994dd2ea61aec1ae86090a990d761ae8b2319111aee20f864d003e248c304d43d16460ab2129c07d0b420fa40f485950c3228cc20f80110046007c00c82212fc6094c2e488b70a9a038c2f592e10c420d6c48e891f11d6244c8a889cd131e295c24780c92eaa54cc2598a0919c21bac18782f28b931f0c0ab835d06be0efc1e187ef2c26062c2e489cf2bba278a2e4c595003e4a5ca6a891f14be244c94687a303761f2465b807326a9094e2d0853908c6165420f80110046007c00c854b0aa2248c07185d30bd63874310891d123e23ac4899151139a263c52b97370192094c7cc45b9883e004401181812c2e1542296c07d135a14b411085b52fc6155a2dac07d0b2a136c8a6891f2fc6244c8a889ce8a5b1654925852d0aaf2964a6a89da8a5b17b426d89cf0f4a0e8c64d451f80fa1f0c31f89a10022008c0c183fd07aa26bc74884e384ae13761eb807489b705849c744ad87a22732236c5f10f46165431093c7123e0ffc370442d94ee2a3c4f18ab9138110aebf78a2a885314ec82144178efa29ea1f2d75f29b90dd68a8895d037908061fb81e9003e00640d0972d2f75078653d89d514aa510c4db419d864a53fa07bc64d0c8e1ce4a36407d80fa27a451f80f714665fbc0f0820114ee1ec4ba6901d033a5e341ed871b0a2e062c28e89d314c62a7c4c9420183c203dc51f8a33246e278c0ed83750402144428b8a8915021144961851d133908060f08a3f246e03dc10083758316066cbd08a5e840328fc91b81e101ee278c03e8a330022008c00f801904025d2cb868107133a2704bd280f3149e060c7e24201952a107c326863f0c02180c544870f0dee45d44ce822d0a3236e484e41e181ee080431381e08407193400f840d2d2e0f120f0c0f70402004400f86030406038c00c807d020e1ffc519837503c226349ca89ca86eb28cc1ba8fd501e626321bac64d0c8e1cfa101c0f704061ffc519864d0c8e08b428e873513d642ca101d7ef01ee08043008a6b13a6076c519860d0fca180c532848f218a25e447b820314e214741ba42038e424d7c2b1940284030804bf780f71466080c53583e52e1e147428c8513136a29c44e98a63182a29921f2c20104060dd651997ef132603cc00c807d003e041c07b841f06ea144428b8a631b863fda101d7ef147e03dc10189d286eb1ffc519864d0c8e29c439a8721200d080e20f8e670f220dd2100ca3f01ee01f4519801f00325d2cb8681072f4a08044ed8acf1376076c0c782030a22142c546948914f5080e07989db0022007c07190911505080651f80f72e1a5d2c3ff8a33040626844c5859101e60f944eb82010e42278428b97a913a908062fa8a33091e03cc0c796d327ee23a447f88732a1e08049e483db0a590f964c589a1003201f400f81070ffe03dc51980110c9a191c288850b0e6a27844ea80a10e4201fc78f420381ee28fc101974b1319080e00880f7147e5c3401197a50306006403e801f2e96041c51980f30406038c84880f32f8226e2101ca3301e6076c3ff80f7147e193432385110a161cd41f289bf136e52242c6820303165e844d843e581e616440b091bf1f861c84bd841fd8b2217e4435917b2f4e5a020f0c9eb0a2228c20ceca3f0c9a191c3d887392039065e0ed81fe80fb01f451d81e1032e28fc5198011004616a4bc4819d043e5e940c181fd082e0f94214842b279a2a52215c5a92f1228cc008801f0a22145c0719679279a107c5448db9149e37aa214d3cd13810f962d49789043e105cbd2841f0022007c1f289a1137e26ec288851701c626e435d89b687cb5e942d497890852278428883e4885316a4bc484170022008cbd28183083e007c2148ce114b2144428b816101c6295c9d78a54885316a4bc484172f4a0e7c0c9842b08522a32215c193073e1eacbd2860d0022007c00c85110a2e038c050842b1506368c53d442b83260e7c214d2bb2fca215220bd7a5131e2b3c4c4898b13365ebc1cf81930a2e46244ca41fd947e067410f97a50b525e240f08197146619343238741279a1cd4bf5872103fa263c567898913160f7c3d5839f0326506440441fd8e42004410f80230306410c4d6842b139e058452c419d83c2065c51f81fd033a1d04bf591950ba638d20cec5a903fa18acbc48a33033a4f34bda841683fb1ffc0fe85a92f1228cc3268647033a10a43a0873505f6004400c9729085a142c050872105f6107c84f8f3708da26c44db83df08d63a94994446d80fe10ac52a442d9372295c215c39f25f5) (ReplayFast.packedGroup 6 0x18e432287b30d6e404c3ce4413843a104a3e0cb5102c22f0a36dc7f10db51d9601e80b10272038201bc65f006e546c126473f8cd650bc11d4735a16642bc3a190a88e4b1814b4d4723a05a4412370c5231cba149a2dac63b17e116ce123800b003e02dc10a44ada0f212b43a28747214912b683b874320e90dd6420883686bb118c23042038cbe0ae48fa91ff2b3d0786958858524f903de2d8821d28b103162fc80c502ca07d203ed7ef1456272c1ba807d040607844e581db250a290203ec07d0f8603dc20b835d14b601f4101820103c1105e3268651003e18fc1f3814b064a39441df8795071f0c9464882ac8407080c0f08a3328da1c6c97c898d28da0fac64a420386ba28ea07bc07d03c2272c1ae81db01ee080c1008a5b250a2a4a101c9ad071e080c1bac3d51439080e1f3841f0c9a007ca72814b064a248c2a68609077e1dd40ab82ad147617fc2ce892922de247405f896d14822c9c3f2895681ef4b6c03e81e113960d7407b87ef135a16741f5838f083e48d42b88a3b1252105c48f877512264a3449183750baa080c6704417a9aa288a1c7c4170efa28e207bc35d03c2272c03e87c300221944011863f01ee1e540c185b306d2095c1c744178b6600440118183090a19443e1863f0f2a4ab41b48257082e0f5c4d54417895a136c20b92e48b67121473c85b30b6a0f5452545b589b64cbc52645b3937a26ec0c489ae8b13095c8d0438f939603dc1c7855787fa1372256c55715150e3e8a9801903c207dc00f81070e82193451986470e7251b425640f78e8203dc1ae81e103ee08c400884230c9a007c292914b24aa181420a830701c25aba07bc74101ee0e3a20bc3a314b50e3ea8a807d06ba07841f3820114750d7603e87c30ca218fc1ae87952fba194431f807d0f860d7420f8795158a055cbc7877503c2272c519841701ee272c0f0861b03b601f4519838f0a1616244ca899b133a1664355851f0f46481a2c4c5b30aca26fc2c48a7e8b672a044e085898b3246fa2b2c0f32dde21bc2b294c6871f272c0f081db00fa28cc291838f031e1624a63948310e616cc544898127d1162630697cf132e26742ff93ea882f107c56281570a22145c1c7859d0b12520c4c6438f83b62624a1889b886bb28cc03e81e113960d7420b801903ee007c28b8519020e18fc3be838f28da142cac997c713364a2c4cb438f871e01f451981e113960d7420b877d003207dc00f87c30a2e146408385a70c26193432886470c7e1f0439a90590456142c7eb90b10b661c3c07990ad0dee266a1c7c07d146607844e5835d082e1df400c81f7003e145c28c8107083e399c3268647071e5e4439a85b5133a219c4e045b58efa16d44c48ec3133516d60798867200a1c844df44178a2e146420f8e6703b62a34567841714b20e3cbc88a8f137621bcae344178a2e14645678a8d033645d42858a8286bb107c73381e11396076c03e8a3306ba5e4420b8a59250a5d84547441780fa07844e58a332fb60d7620f8e670022008c0c1835d136e105c53d816110ce405c116899486bb107c73385b50dc21c8c288835c8e473b1cbe986ab0efa2a0c4dd818f0a26497456746e187fa1b8439285110e451c96008841f1cce008c0c189b902c2219cbdb90168e47004420f8e670046060c3e196110d7626fc0c7816126fa40e4235903c8dc3107c73387c31506144454696110d771aac89a45b588a2107c7338ec70c1a16d435d89bb07aa5f64525822d254e39b452c851d0f4a0e8c1298a5d12b25c7a35dc011083e399c0118183084e52b48509039019208b40b089888b6b1df425287c30c9a18fc4dd97d9045a147438797d32c224b622d9ca870e422a222c4c997137246fc53c44ad9fb25dd4be4442d818e0472100ca23181a29020f0c1e113d2007c00c8201249616cc979420193d207a400f8019095a1aec216807d13d208042c485b5136a294c4e987a507464bdca948a6a895b12b42168a3300fa27a410085890b6a161428985192a7e49f472297f114ca29c477d8a62895b147403e89e9040207a42c485b5085a144400f80190a2e12b435dc109284912b600880190142007c07189b514ca274c4c9924914c510b603e89e9040216240c585b50d760ff43e1841f00221944011863f214654a40c1842d0f2a406485a853b095a26ea214d13b085244ba35dc9e90b1217262c2940e8b6b16140c58225041616d4a0485c907a226822e4c41f075612b42168a5f158a399c3d293ac895b0044011801f003212b43d183cd07be3b543b2897a8b6b089420f89b514a6274c3d283a31d5629ac56293ad1ccd16264f4801f003216241fb92b127be16ce11181088b1327a4100861900fa1f0cb0985890b4e167cbf785b3253245544da8a5314d629dc1ed8ca28b67088c1128993136a294c5358a6313a601fc0c9937c840327a430c807d0f86068410081e10b564d0cb0941e183c228ea100c20113d1147e47c897b27cd07864f4842b1d420782129c7a5032624320f0c25300fa165430d86190f8628cc00f801907d25dbc11085c90b66189448d891f251a042497993df0a3e07840c585850b6a01f4bcd97d48b6b11442ca860d0f4624342958a388a3f1724bb7822100fa147c2da85568b935dbc110801f00325f84bb7822107d2094c03e87c3083e007c00c810927be15cc35d85b90b92)))) (q (q (ReplayFast.packedGroup 6 0x28c40df8a3f080628ec2ca85f10c42249c4258509131a08048c389ca840303dc03e8501145e13ec51881bf147e100c51d85950be2188448e917b023e28e448f89130a122634100807300fe26b40d097c31232288cb398a1c802303dc03e8509131a0044100c1bf147e100c51d807d01ee13ec51885ef0a12140451784230842007c00c89e9020a13d430f871b0e5e1d6c48d8a410402512c4d48a2a837f03dc03e81bf14821cbc4a941bf880628ec03e80f709f628c42808a2f0b2614242118421003e0064aa7891b082628ac0df89e9020a4fc427a8a230eb626a20dfc0f700fa14244c680118a0228bc27d8a310022007c00c8ea1135a028403f81be8827100c51d80f700fa1404517859309f628c4aa7891b24ae14244c68615083e004400c8ed51446376c4d680a100fe104c4f481ad2f3e28e42138f52882701f42118421003e00640fb944b020a5642201c0f70a0a01f208fc77d2c9103de03e80f7023e13e4518411f882628f437b863f0c9a12943878403023e03dc03e841f002200643d8978d0abe28bc2168a39158a141c0e1898d135a028403f8f568abf13fc03e442d947a1bdc31f864d094a1c3c20f94b0882728fc51e86f70c7e1934252870f01ee01f4008801f0c8e272c28384ff131a038c51786cb01921aac7db4403947a1bdc31f864d094a1c3c07b807d083e004400f95291472141c27f89cb01c6263451780c9084e3eca08fc07d01ee13fc51786e7131a0064008811f135a028403f807d09f228c44c68011003e06fe4e580e32671047e07b86e700fa13e4518898d0032007c4af81050022087c95c89ca81ef01f451d80f7023e28ac0df895f148203b407f850313d228bc2b08d7c837f047c51580f70c7e193451e8a3b00fa108c210841313d203fc28184f5145e1c6c27e89b10b26562c518870f123e248494689490e961d340f4973107ee16e410c89ad0abe11ac0c58403037d104e07b807d082613f451844138c7e193451e8a3b01ee047c5158413145e562c49089491236043403e86150846108425286f70e1e10b427a871b135e1d2c51f87b10b72109c2358a391eae168c04c979a8b731bdc20f912c885b01f407684ef1aae591c51144138a0601f208fc0f700fa140c08f89e901ee28ec03e8a2f0b26104c4af8a41026604c427e8a310bde4ddc51183e70821104e07b807d09fa104a215c2272ee1104e51780f70c7e193451e807d08461084518870f08261bdc27a8131215d104e38d8a3d147628c48f9892112921bdcb5189b6823f03dc03e80ff04420fa4a6e40f7936a14a421585b90c8e18fc3268a3d147626344da8a2f2b1624844a489271096247c489863101da104c39b8a41139610b450280f7147e1b2c35587a3255e047c10e90a8823f00444d683a91172287207bca3b131a28bcac589271096272c48f928d118e24748bd80110046006407b8ea1135a0284bd1807f1472060c0b089811e4a1d1c94e40f7823e5a2403980f7135910b617c842c882710ac20989b7a46e28fa209c5b90856191c31f8a3d131a28ec4da8a2f2b16247c49089490c621f0c35586cb2d1a28144e58a2f147617c41f48011003226dc75182f5082626b405095ad1b9228724dbc0ed07d228ec4c68a2f2b16249c425807d083e108c37584ef136e1d1408e9689017e26b426985d51da526de30e8a2e8c6328bc51e807d0846108427a895f0e3648dc51f96a3084201f421184f50e364a344638913145e28f4323863f0f8618c22dcc6470c7e28f451d898d085626d4517958b1242252448f928d118e244c03e84230842007c00c810509ea257c294871b0b7248dc51f86318d961aac3a789b70c625f144d649b7947e1aac328863f14721e543be93c1022e3ff22dcca3b131a562c210807d0846006400f810509ea1c6c49089490e961d34b5185b90d460bd451f84cb1caa08c47ca49b58c7e28f403e84230842007c00c89b5020a13d44af84f71462564c37b85b8936b10ac1f48a3d131a26d417c956b140926d651d898d00fa26d407689cb2f7226dca6549b5947628f403e84f714624fcc4908949136926de06484f7146126d603e8423084213d427b871b273a28c24d7ca3d00fa1d34b5189af0a0628ba4d8c07d0a1213f451e86f7146118c62ce807d0dee28c427b860526f228ba2dcc07d0e36263451d85f1136a24844a48631140a1cbc3f7874d0e9626c43519237147e5a8c5178e3f00fa48dc30b84f7136e004400f860701c61684af485b8936f28c44c68011084614cc2f49795139602bc11892b6936b188c51d49b1945626be51e82fb1319157e20f912100fa140c517846b1e9e050484a407b815a04a4277807a89af157c26b49ab87ee5b924d0c02f2dd526762cd936e8e7f00ec39f44db8b16136a0dec59d0379266e05b96069333166c8df4997834a5d6a4cac2272eb1263e2c8974e9317167cb8944338cd610ca4c4c2df23b50af61a282bc930f01cc89f498582524e624c1c1232c1526062c897408293199c0a447978ed21e5a4afce4d00f91b9e283807c817702ec373495d8c0a257a234c50900f910762fd846880b3107402c4957ad8e471a487c5992545240e0c9949c91730c1ca23408f8b1e023a45bc0092bf921ce2f78de090d71674a20486783da468a427c6012c5110ce01d843289cb200c96284e490371ecc34a837a9013) (ReplayFast.packedGroup 6 0x2c82299cef90f8e3b2a087c28d017e173c29985dd115e134c164810f1b5636f46e081f309561a0a087c533115e043c77184ab1df9043e16480bf0b9e14cc2ee88af09a6000c34181f31c8e390c0878e3d0cc61bfa087c939110a043c1408e328d07095c5ca453393863aa44438695051a0b7c2bb8579059214cc1ad97151d3a37347688e4b1d8a0e4c0db836f164114ce4e18ea9110e1a54341828d05be1b7412385350a6614c41648aa329be5c5442988b51c6638ec90089da916b14c40f98b99173a2bc44e281b7075626fa37fc7450d9e12ac37f4879848e14d4299887891631fe477748af8a6211fc4294887848e14d429986dd0cf2195243cc6dd2621000e72589c31d52091c443800327aa0bd405f82f310f226bc14948798d3627041b4400383e60b2444389cd00060cdc70a91f1107621e4ad48e7e9133590cae24887800638ec16481f304ae2e42001c2c900050c164578886800724944e18ea90dc6091c29a853300061a6c1824003924a270c75486e3048e14d42998003060b097c32a4003924a270c7548247066e14cc29b868f000638cc74989d7080a07cc01888b5116620f444c91f11c1a02dc9ea82df04c63a5c012874900be0c1408c8db080071a0c49289c31d520cdc299825727aa276c20281f307b231c4458964b103a2e4c00195d906de38641d88e1293b73814202811523ba5762492c9c31d521b8c12382f5017e24941b482f313aa270434d829293af38cc20281f307b124964e18ea90dc6091c17a836106d20c94492829313ab14d429994e893a71fe478349cf854620da4e6c033006238c24e5c7552b25270e4e182571c960ad48f249c59d9e14ec76449c3856a0a7417a80bf05d6270c8f28e3093870cdc15a8033053e21d4126429f856a029c14f49c18a6a14cca6d429f911a0a7a4dfc0751b5d26f608a8e06937717842ef95b293731f7c3cd49b78a6214dc2bc856b2e3926d629885750ad6122c262945e936314c429b96388d5f1a2435749af8d1e26ba4d0c46b134126be29a85330cda53624d6c6d70e71263602681829017015408b80808dcf00fc201464d8a6214dc01f864c8d7700f42998537015a2baa326c1c70305191e2988537259d18c671b81b71b6d157e2b595c089db13b416a82c11f3d13b67d382bf21c510b618595f9052d0e1e31c863b0e6d08de106812f1be6185420492d709d208dc1fd87ef203a15dc1c3956d0bd2189c11a4387841a1024097823500be01a400b820d081208dc1fd812f25ae40742bb87ef1be613a400c842d0c2a1414313831b082626b211bcdf309d213b430a812f046e157c3138629070e14d43dc85e90b0e06bcab64387841a10246f98615085a13b427483870f8608dc09792d70abe189c27c84ff0a0a0c6c32396210c6217a432687992de118c6097861f258e55b4034805f0c6208ba323c12f0c3e4b1c29885e92ada01a402f8067045e465c3dc863190160a5a2afc20d081204bc11a4237846e090c216820d025e4b5c6f984ed283a0064204918b04b60c6c28282348033006400f8104870b3f0489d90ef21c23d6c05386e6846f37cc276842d046e0e1414b8389071617621c2c20d025e10243148234846f083409792c7081237cc02f8237039608340978df308124b1c02f8237013e071c2ef85d3070e1f0c2768615070a0d8411a850509f257d422387991656157a11bc23709fe02822afc409070e248c1068983085a071c04f86310f86339c63d86bb1a690e1e6f984e9085a0834097861f258e1854204822f046a14142d5862709f213fc18d8647131a15dc209855f07f60e1c3dc838b10160a5c4c181c705e2262ca7f94eb0ac2334a405c5ab0512095c8dd93612696399c0c3455f841a10246f9861509da04bc11a86270aee08bc2d584e90b0a104c282831b25ae10b42af880b2ada005c00c8069011226b614b82e504b61ba4965498d841a04bc96b8409131a40741fd498d841a1024216812f045e37cc11a85050b56191c27c84ed25ae187c9638615034a17642c391972c421784326818719a64d2c14487990ac11936204812f063608349638dd304ae5674ae6864c91fb163496846e7857e1082326c409025e0c6c10682f12cd61024097831b085a0bc44cd82968c8f108c3ef4631ac9a18c432383d11775191e21383d1177118c6bc18b9e885b1d84216461f802a006c08245b98e6e485c90445619d1a0d241a3834b203d157e27488fc885b1024097828b051e0c6c6f9820d045e08d42d5855f03a615e4033956d020a02b405b82f10cda10b22afc409025e0834145831b258e37cc2b080ad016e02d4178866d085a177c2af8dd32de51586204812f041a08bc0e182350b560a146f985b90ac215dc2af92ab07f51586106812f020a01ac204822f046a16ac6f986150b0e46dc313842306364b1c2b045b9820a01ac00a831b258e18540c396f3232e18048db84230ac3185427484f909fe104c07191a48abf177c2bb812f041a4b5c406442d846a13e411a86150543189c8e5426b84d6470415044218daa1082211c7b50f620fea210c10f23820a92209c3b91bed100e0a8818284033dac7d241bf83d2534207bc445294a504a008c403147606fc51f85950be2188448d925701ee080452093a3002228ac1e78a0506160ffc20090f48403108403e842301ee1cbc27a80ed09f6)) (q (ReplayFast.packedGroup 6 0x2e4e07a8d0c9187165446142878b621f740e9828707292bc6131895481eb03d45d54ac38436492a511d22f0f9903d607a86e6891333746888c0d1a25052eabc810f981e298a07accfd01ea3a846158af115860f9c35681a515160c940a594e525664bc408783bf0722288c24492190f72089c0ce841702ae071c567861b1a2216548b780bf018e31e4154865504ca1c341b182f30cde19ec187848b2d412bc656181a507ce1ed41ca9337050a26a2561caf116422b0c66e819b0be6344c1f58b930fde10ac5678b951a221e9449496fb123a03cc4318d0f1a0a0f5c27b8c7919ee505cb7a858902ae570c3fc81151d452e56a36871b0e5e4be4682442b87d610aa5c9cd110d063332597c3eb1e552bc67508af118552c867508c2a95e3076c575d28519b92b0e4018ea118562ae62f981db156332e413c4a9f844e454a07acbab01ea1b9a548c91d2dc103d607a83e715222a2c54ad56b11a92a4607a83e70c36103c20683d7151f55cc1184a8b87aa333251acc99081d03d667e8a8f01ea2eac373c3d119d918d60ab929a81eb337407a8baa82b313d42c193de81eb2cec07a83e903d205644018a350fde25940df95890dce18d251bc7a507464b9a51ad56b07ae32d2401d2371a2517ae26282f282b30fa494b89271096247c946891d12da246c92b85f303261eac3f28803194e343c4f683d71a0a31e427b8cf70bd6095c567807f2536055c1b487750ffa07cc3a2812081eb2cec94b891f251a244c48d88a50326165c5458a91152a4ec46878d13146a28dc91b8d110f4a0e8cb8f952b19ee05740ac84f701ea341254ad297123e244c2cb861b18ca48dc63187a529aa0e8c48887750d4653141898231211d2a46a7e83db07d64c5463246e7860e095ca0b91a10dce0a42547cbab16762a3666e9297123e4a346848ccc95132a2c5448c4695175adc6154a8999724c52543c28507292a1646a83e724de0a9c89e83e7064a043c24494e5256607a40d683c32432462c98486752bd12a0e28191589187189446197cc8b93172495840b98fde02e2540cca10ecd02e60f4861907ee503c05c916494ff493c1cf922c94fb0bcc175921d2bc929ee05d841294f3147c3908451293516fea1a85bf286d29de39087e50bf61bdc247972711d225ac9084a718c064bb2219d4c1086529be2628ac48af7186419a96bf0ee25d120afc15f0af62be2535c07d0c2a5402532c22728e1295619c834920610d5e85a83572031294e5298a5521c9114e235845294c7524c60982b3217d297e52f8a6305660b2c85c4a63a17a0b0485b4a5f858a0b449344a5d8656477a52dc6b50ca922460c7898112021034086889091fb17d447e4a59801e00840c1932494af296452b902894b343c452bc3490672409a52ac2bf1f55294e15982c91f4513b627682b305960b247d04a4f802a00240c34a4d884e12c2525d6511999248e9a689228deb1bd457a47538dae1d4c9024a49803600340704a41838e00fc0c04a3fa75217a251ec2cd1d5d28ee31c93d882a700540a994b294731f5c9d492c094670c1c205499787de265a518d4f5229128beab4914894575394511c1a52e7d28763fc908a9423240c4bd4a0f820245aa444c64523cd208e411835306964132411d08d068e4152410c1a32d39207e3f7923286ff18142d1892282b31e94a6a83a3122205643b38055103e208c4108889047b0af411e837e941b1814a504a0987ce10aa502c0090626097458f4a01813a4a424fdc91f122624748bd85930a7a11ac3e449f98f6a4c7208dc11b229927de29d87fc93eb055cb5549f3a59a4fa24f7d2570e4e5dea481d28d120627ae0ab81bc93d30614201836293c30ab4a7381ed0bd102e62bb80b88ac71e842b1939a93b72a8c3ec446f8b36231c946942108dd06fe1fb81be90531d0c41449d78cc600d421749cd8e864fb24e2c0b70211108605382bb0841270e2c3812f1ce5114e014961e824f049c22949c183d617a24dfc60525d926f62d18586841f161c033820e924b1e4c93c44859dba12142c5859116ed245e9df87110cf22caa45ad49f0012114a459d52f298d22be004940a90f709d41ca415f82ce057c5b247d780164f6a3c0d219072d1bbe2d185330f1a1f5a341c5950efe458c9d3457b82c62f6a1d4c3a902c61e0481945338ce219bc49143d98f6216a4128866f0fbd0b1e034934884ef38949d0424d86960d24495420d841a04c411a410f8aee15e41c8400380060cdc08789cd04ee0b1c4e18ea90bbe15dc406824d10fa20f443d88b310ea217c72581f323e238a41ec83fd080239cc76b820d07f60ec41b588a11d890b1e0878e8884ef043c1638e88821f0b2412b85e1017e043c00189c31d520bd42ee85310aea15dc2bc8533110e1a84a0e82770dde09fcb0a88af2e2a101403a8211137a05142bd8ab08a67043c00182f50a663bac77a453384ae14cc0878003116a1a0c17a8763173522d60878ef28d0707cc7238e430d061a1432c86ff122e4762341c5311c8e390c71e868528be214c252846327d917b62f68c9a8a671a0c164825704be1f0c08785350a621e5429987f923ca39222bdc1450af6381a457ce3b03e60b245c8468384ae043c00189c31d5215d42bb85790ad6221c350941d04fe074c76882f50a620b243e1868318e201d420a45338a663b9a341c3ab165e) (q (ReplayFast.packedGroup 6 0x27a41b44be5991a161a5dcc1af12aa47b4b3748a38b1a228a5cdc70d2b912e6610f9346972b18e435e95ce96eb05e4b6f4b6da81e2db459d4b71835a3a7a5b6c7bb232117262e48239025e2cba5abc2390b912c86590927c96770fdc8b24b2fa81e2c861fb858527bd0f261fb81e907912c5600a819f2965282629c8a0895d71ec4a3d447988f246b2545c64515152ae6940946e9563059ca194a8b8c961ce2504c16714952156306859d261e114442a88f52a5a094a4abc3df1b6922ce1fb83e490070bac15489568f73088c2e4455787a212260738cec8857127c374432f8456103a073cbab065e2c84073432f8aae039c1978cfd08561ee42fe87c303b62ac4401442b865e33f407385570856122456787b903b62e54575448981ce0cbc67e855708561ee459784888f73069454c8a09159e0324b7f815715160f9c31fc325033b0674259c7b9072110ae54580e71d4230ac215863f1572155a215c0e7065e33f42ab842b159e4fcc48e896d11d6032475085fd246e2c546308c630dee0f5c2ca85b70966305c3fe85c704ae22ca58ac557065e33f42158acf01925bfc0ab87ef07d648dc31f83d718f22ba62c494168c7f0cbc67e842b159e03241f3863e8857039c7508c2b15d2039c215855695732ae46894ae99412039a215cab90856344a547c6c504ae573a543ca87266d2a3685782e71f11159639d91368aaf155c2b280e71d422a3a540c09f163d23c6aa282ec90d7068c0ea456581ce5d846864557adc6039c1158d0c842f004410b44118f461bdc3f285fb11e1039e5d58b3b0aca039c2ab83e9044a0c54208455781ce0c5454680e70aca155c28b832f256a10441f3886b15012a360738557151a0f9c18c92b5151f30346154a8d81ce563c2abc56501ce14142ab4a898fee2c7a540cc8518b1155e2b280e70a2e2a041978cfd07d615941168acf0aae2a3403f8a88951b17f46c28c590fca076cb0e4a89985653246824a81a9fa039a3fbc0092e75155e2fe8c651b26076cb0e87f71455039e687832f19fa2a0456780c90aae159411283e922aa15cc073862b082250f416c8f8881cf2b3c67e80c901cd2a062b285572aaa04cca894a2b819217f424796872b61155e2ab8b3a9007200c68845579a1e0cbc67e8a2b159e155c2b28c2b031e45d467b84ff1a0929e61f5956a8aaf28ac197846310d62a042b285570b520f546898c2b2646333466e832507ce1ed4206838d050a1f7a2abca2b1a1e155c53c8a8587ce55aa540ca2b159e0cbc67e80c907d618feab5863e94f32b3c68893e119b928ae2b28a79045a141c39d90b31a2628ac6824a798aca08b41f587ef2bda48d4a3685d50f76141c8c883c494571c84687486b99fa2b3c064807f1f125cf479d40e78e2a039cb1f92388dfb1ec4ac68c188c7f33f438a80e70dfa3ef22b2cbab1676159431f8a8d1a19159659d886b07d20f5c2b2946518f115962b29237065e33f468683d710d60fa463c9749159e032494b891d12da23ac2cb85fd04ae344c3f28d0f0dee12cc3fe85c711671dd4b208b288acb21ac653832f10d618fc1eb83e92ad6159202cc68b00b115962b28c928c7f0cbc4358a8b249608841f48c7711aa0c94abd93531922095c3dc879506c218fc542486b967622cc4358d0d1512344a4f9c5e30bca0f0a459c3d707ce1034547840e90d7343491b83d525b621ac6a28d232c625352435cd0d25b61fbc1f59237252e247c4898cdd07ae344440389110d46505a2b2ccfd07fa32cc03a87150dfa0e8c845451f87b65192272c7d90f5e1e72197cb990c062ee4af6850b0a220cbc27285ab1d4215946308c6518b213e4355860f0f461f9453c8c5e89cb0cbc5cc8bb90a22142c30195ed0aca139428f8bcd193e2c045fe8c0117ca5c7c5ab89f28acb14442858e610c0657b46cc8d9d18c636243f2924b2aaa358407687ab09f22e6c6c8451f865e2e645dc85110a16180caf684e50a3e0fa494c9555031603b42898acf09f2159464f8ec70fca21ac1eb8a33193921ae307886b16e2363c670845107464c3c72b885490d72e6c5b693e11abd15966cd8c1316e9147e64f850b162a31846328c59188e5c7c489851f09f2317a272c32f17322ba4615432f97322ee4288850b1cc2180caf6886b0a262b3c27c832f17fa2ffc6008be517ea2d5c3f287a301e61392197cacf065e32145f881db1166076c9918ce10aca357a459c599193e358c6c9819b11650cbe2d58ea7034a0f9ca4b803f1456061c19796e7071921ae5cc8bb90a22142c73086032bda2a045808bfd17fe30045f2859d0d561e8c5ab93e912f6244c43589110f922ef45e68775254d2d5e39084f917e92a065cc8bb91cc234445cc8bb90c0657b46078b57181e2e645dc86032bda142c6428511192a2b3c03f8a811826366a64acc9f031e344c0ed87e522ba0f6cbb84c0f9676076c5cc8bb90a22142c30195ed0a262b3c27c8c0f1b0e362c2b28d84981f2a2c56783e7064a102c959827d06c2055c4cc8d0497732ee45d54b57981e2d5a642cd8b26463572540ca8119b9304e6b193e11b15303e9918b7497e336749918d6097732e641128c2b17322fc45dc8c0d83b62bae5758d12977308ac1f583fd17712fc65d58b9907fa08ac1f38bb987ae55ac03a499581da2652515c3e714552e761f6840c97371c842724b99894a) (ReplayFast.packedGroup 6 0xe945da497d955a3ef20afc53907a205840af4411970a10445c748fb88a252bc95288fb0ace25f49d04f9580fe0482308c7b5034a0e4a2e1c4510b3218440cd87a50b864f4a5ffc55717fd2d3693a92be8b7f1f942df47c5969a2d6c819460d88a218342ce818f01e650b495f93d30f8a170a6acd3a328ce356277ac5f71de93e3603080a080cb43cc8888749221d01860308065232d3e1e2c881610375313e30096dc970f31541e88b869703313c1e88b809efb2f0c583818507513dc62d5949683f7076c0cb81fb07b653da79bc73b1e6d3dae2d594589ed3378467a4f2f9e5e3df40898fcc9e571e949ac4f2587a22e9a791c3ab0d5601fcb0c4cab87c632aa69ec5f51a793c4e02e8f0187a22dea77ac5fb19f93bc61e88bb288cb11944864eef966e01fc6734eeb87a22ec2770c3e116f53b761e88ba49daf0fa41184a6d831e165c9d849e78232279a182c3050759277653689dc9da714d43f58ec9101d048e091962c94972d9c1d18d5494134c949394163949628240b18af29d93185c2094a6d87a229b20d3c1a722e124c6009893089d313a405d418d8cea063237fc6630e8a0b3408a86ff239a0c0a3b4c76926c13a9e8d9863284df002413742ad855e0ab2752cc710616372a6a4c0b105ba28525a5cd4907462d2a751c4630a513a4e5658aa587a22a926e5cdcb175d3a3608b95ae9c5f015c7174e7f8ba6507a0afc15f168d39e667783d1175939b6712946c8dbf1b7c39b412780d2049a4dec53113793986371943e9cbb5ef4280807d250d072e0e581c50b0d395e3ea85869c0f381c5d74e558f0e488a726d3370461391e34786970fbd391632294109c8320243ec4c879aaa34cc6438d769c7f1864bae4219a6fe086271ec2930d36573a6f9cdf3053538d64aa83929c6738145bd4e2b820e38ac8e94e318aee177c4064e2f8052020206ac11901a938ae03381068da3118c224410582220412161c6d1058647a2712c6e31c31387670e92712b35387601991f89c330b64a8248cd919a10ba70ac02d0cae35f2709c06913891d563aa944893af001404042a3854621d411d40d5806a0b3425589d7236a035214fc29f106d304e1b8936a8cd3304c334452188c61482706c4ef2321381e5d182fb154936ce6d98bb29bd737ac68c4e05954a03cc5d44df797e6109c5f448f797be1df45ed48e59ed23e0429d8f8689bf123c26f4817891e1c8426fc60f11ca23dc4bc972509bd0c6e157831a807b00f440b4d13855e344c2cf86012a52144c28e813d028632c26f9c03d280137ae3908d0699630abc6584de582a2556a658d4ab1f1e48748dc4995aa3e54740d48cb086fb02fc4ca4345868a0d3c1be4d3587c657524b0c5311a6921be4378721298e51542b388fb12fa500a0f1c9610ace078a6f0ccf10e4233aa6c4d18b1b1137760ab81612d66039a650c5311941376e6688721199516fe2cd87ab0e4211442df4dd790ae4a6a239c11708e5372e1e88cf09b8b0f446624dc381922b626dec3d119e536e61ce93aa9b6b0f4467a487b87a22cda3dfc7bf10f536c611c924a972b096c5ca4dab8f4a0e843e74da9a62e0c7a6d1c25b05e531e62d28c7925c52b9e01680831b8a35f2234c07d01fe11a44af432782e60c9c9c640c7818e2b9a6cec30b248d366e12b829291870e844614739965e503c59d896501fe1eec15487389b3322cc95881e103561cbc4e24b5396a6109c5aa4d938bf217f467e4d91864a30326c5c6ab1b15363e3ba96369b171c843a7894311ea495c9f34d89964a0f124c5d0611315361e2cf86010de2038c3eb884e9b0b1e3cac048298cb220a219ec125293d0c8619e832087931fbc1e44d7d805a4e4a4ebc4ab13ad35ce3f88da89ac70d6cadf499b8256266a4c7c5f9131d2f6e0738bda9abf04cc96b4d5d8b3a4e0a642cc8522fd06d62cc81b4812b55ec04a4d5787ea50e2473c57f11cd094e2ce8252939b1a144e64d4b874254da4f2c9e51bca045cbbf4d458c02167c17982ed016259a269ad1472cd12fb60f486010b3e184c2988325035a0fccabd81d70fe22fb23c0c59d1de1075e0eb87bf0f01348e08a8f209a274dccbdf44af82ae58ac2574c3d8c0202e24a8c3bb0bd11c9629986ca82ff05fc3924729843606844a8442b8e520aa42154a5b87ee1fbc0f48c3d08d225940df82a705520cac196852f187a0a6435e8a5a9a23503c5978b3b0f7603fc8c889649a1f06bc139839283af462c0eb86548317062c0dd4d0587aa341266ec79119b934361df93a50789341669293231a9533de1ea8c209627164c5894cdda5fe32ca666c249263529fe1ef8a7e99735c1c8ad4cb78b461e44b9a4cb5afce4fca659c79102fa5e64b119461214e1f62651c72f28dd328690c8c9f8a622574302918b2e3532763d9928723164ef264cd2ed0fe6462c9439684992b14c490e91ca992705d48cf4c198d8a30643ee443988721542646d1c90e2113862c684e0990b0264a2c4bfd97fa0d8a136c2a9054e195401287bf04d931e682d934a98cb05e4131836098c74c8c66f4c61a50e56ea62fc3d5188531669918b34988f1b14286906895cf03345734c398b9e17742694c2b8022009260cc7b3151f0c2c5474c17a6ae136a609c3fd07be18b461142878f6a06941434b4d82ce05845a64c0f987230ea606c25719222ff6985836097e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c92b8037113a186c0d08cf1002233d43d5944f28060f6c66083e50fe3040c080877796ea00923b3c03700ea3a4c234c5b108d2280a39cc30b2db51a1e0ad8c968ca705f43c897992c464e1a2e4c1570b12573a2a1c0751b79135e1fc87bd064e54c2259c8f105e510e603a8b4886770cec842441d99aa1a0c672412fa11e42141b7905c81f7209480c40759d4200da028c2490c82090c329879506c500de1e8803701f601d494b812f0b2e0142097c61b025e00dc6d843ed9e7641f408c8f8881f700dc07d4303946e09a464c423d802236220ebc25b0ca900de1ea83e9006e0f5cab58c6c82ef519c661415d8a6226fa03ac3d500e9014648f928d00a104bebc5803702570f546e240fb806e371203ac037166501464858cd6806f01d430d803712ca014407d82391b3103ee30d803700ea01442e484b30fde2dc40f483f72b12296a028c03700ea186c5ab84b30e7200de09587410c3601d402882392496207494b891f251a244c48d84b3055e0cdc30583d101f639c40978d5b1b06094c48881bd1aba1a1c01b825720ad04be94b891f251a244c48d9257123a17cc30583d1169236f4a6a8253037a4fa46ae87f503de339c26b850119d504ae40e861b00ea014411c924b252e247c94681e907a203ec44f855719ea39c494b891f251a244c48d860b07a2335c6de94d5037a4f1c6ae87750ff2055c1ed8ce7215e2b0421c96450e1d03ee03a83d119ea01d430d80510472492c40e8b492496165ca27887b07b61e4497f915480a304bc03a83ed103a12cc0288311055e1d040889297123e4a34489891b114a0f4466b8cf303261e941d194d5122206f43b3823d112e0c0c83e81f32675014623483ed103a07a425980750c320fcc0d692f324960c94abd80fb01fa04ac09292e10786177c3f8815d0aae05dc9cb802504c60d9c02887930a86075a0aed297123a45ec1e892dd19e504be03a83ed103a4a5c48f928d1226247447583d1025e227c2ab89ed14e6356c6c18d8129aa24440de96330d4a1dec3bb815d1ada2b040f9841d1add27b694b891f1226246c92b83d119ae36f49f48cf11bc258cc807412f88d220740f484b300ea186430d83f3035a4bcc92583252af603ec07e812b025e049497083c30bbe27b40bb93971876098c1798051087e579a4f6c5571b1e136a1f6c4b307da31dc40e807513da31dc3c885a3183127b65a48f9910f74a5c48f928d123a45ec48d85970c160f4467684db0eea21ea1f6c81d00ea0f448098a2718ee4a5c48d92570b2e0f4466b846919ea33c4a2787ab0fca27b41ed940319d61c6c07f83eca02731dc40e9297123e4a3448e917b1236165c03a860b20262d227ccc193252e247c946859707a235ec26d81610eea3e640dd50138326495c1e88cf519e233b43f287ab13da3ff4675900f8a06339a7ccc0732c02095c184956f163d264e2348992994f0fcc9f7489f87a2335ca218cf290f70f4466b8ced03261eac0b0898f1ffa06ec21296bd19cd207603a887a896701d41e8942680eb329c03a4329865212ca11ec89f103a08f27b5c25d06d120a61eb9661123e244c48e896d0b2a17cc305877d09061ff43e481ef094e20a27b4d00528ed3cae1eb8b1c9c830fa4a3243f1a7ba2c7a03ace4100ea0fc4ab54e55a52e165c3d294d50eea336251bc193146d39064d2807499b71dd4b204cd9923e244c1d189110d465312660c7411ed1292eb138a4a82c714e40b145db8d6e39020a9c5db02a528be2bb8a2e996f0f44b364c9d87a23e6264cc3a31e5531fe23f91ba835f06bc99f442b8fe610aa639c21f1ed52e1e0738b868b9b1ebc72a42b18b9a0ac2401d5f1100509b6123826c962b185464c4a39ade628e2216c42d05312a562bb8c9c8f030e843c04a318a6e2c520a9c53702a528be2b587de9013130ca2f45d19012529a250cd7315461f721f6d3df02b206ac2e884a1196d01d603a82f5165903ae0ab816103160da203ac07507ae03aa0c5c79101cd03ae1f4956b18f901d61f683d72f16336407583d107d2062cab5840f18de330403a8c7f03265354aa183a30ff231ccb4994c287db0fb454a418baad62ada075d00507d231dc075956b190103ae3ec83e925fe4f7c07580ed252e24844a4891b24ae403c0c58a2f28ce28c40f98371282933661eb83e92ad62c72518c7d921c21a8c8b9418b98de062c039807f19b21b246e4418b87d24a5c493884b123e4a342cb8a312aca03b466d93df1bba062a807c3e9252e247c9468597156e2b240c98257060e0da40ab81bb00e62c7cb0681ab27bd40163ba879109b6039a7fec52b02c2263c486846703753f5e6aa83d1179d28160d2925093df0244502496b92d627bc4b94fd58baa4baa6dcc78f29e1350e81590f90a7643fa447c58b111d205638d881510d10f261248247079135061238a13127534ee0088aa298af1e442d18976987724ec01280fb0472488260ac78927e9243e00892808fa307dc3e844398b4210e20dac07f1226231c94681b5121d2e063d28db896230f445888c57170e314c60a8b8096930f4466b4197a452065a56dcd431a7630ec56d8b490c1a35027e6d38b05313f0eaaf90a29f6f1bdc9494fa7920e171cbbe4fa1a94a459c3ec4a4d81921bdc5264f999f322bd41cc8af69a7b163469e4f9f9dc63bf42558e009a47348c78a4f99873e) (ReplayFast.packedGroup 6 0x453448d810d03b603e40dd93691caa1e941ed977116861fbc073914d123e244c2c583d10efa13720ddc0e7229a24748bd8191a5ba2cd207cc0d1015218fc073837d229a247c946891d22f6218c48d810d03b60cdc2c5852b0c160ebc0cd936927622d040b084db2e72263c24681bb032200d4052866706e610acb76882f1062210446580f903ae10ba1d7d14d123a45ec431891b021a076c29585f30c160f445ae818f09b65ce49dc898f091a1fd41eb8035075e172c45684a91072554a180c32517fa0f9c9378d912c96007c180437d86fa089c39e977086fb0df407383130d0a162c01b85f307a227bc27187a51caa2c6c1f587ef2ee21df4310891f122613763e486a3282e1372271c0e7006e0f446358b1907d61fbc26d977114ba1dd40c184e306d11a1601b8c4b157a2c3a1bec0e7006e17cc192858b0c4224748bd8bfd181a592ca6989fc83ff2994bb8815707b645bc1be81fe807f010401f83688c7f039c26cc58b0be6125e19283e72566453448e917b17fa09f420640a981a2039c2c5849709b23bb467085f30fca076c93283db081e089c05444d98b1600dc26c8227081e0f6ca2793c71895136601b84d916164dd461844d999c2312c7618b0e892f0f9c207863f0819034607380d1246e2b542f9858b0792453448e917b0fe2186c7768ac903f7004465440d181a248dc073831920be10341ed83e70b1617cc310891b021a495c0fd81db262a21a413b8b5e83f700dc7b48b0a81a3039c068923715aa0f242f9858b229a07ec249ceed1591034634280d101ce162c8a6891b044e17cc0fd849303b6125c3948868892f17cc073858b229a07ec91b8ce48927495c08681db1dda09dc1eb83db164631ba068c0e70d0a453491b858b0be607ec0688ce126ee3472068c0e7246e02a45a1900507ae5a9c24b40a9a29a24744b6917b10c6246c08681db0b1614ac2f9860b1dda1f941eb8a21143e2cd40b785cb031e136c9dc9739131e1de43fc8035095202a4aa984d9092620ec068890c83f724748bd891b021a48dc19287b503f62ff4076895f2c951a1607386850e7248dc01b86ad1866089c2c587768fe309241218bfc8eef1eac3f285f30eee0f6c4ba4777806e102c186876787ae302a39cc0e70b1617cc3428621123e4a3448e917b123648dc01b8b0b200a1ce43b383d713de307c606825708060da23b3c193131e10942c580370c161eac7fe8a01184d1ce634286ad806e308a342c0e70b1600dc2f9832507ce1ab41df9251140a188448e917b17fa1a141f387b5256653941408c168d0b268c1eb8b09054e2bc231bc1850462406218fc7a324ae162c29585f30c161df424193e91db21f943e4815b0d0a19742e588290da624e442f8637063e2132394c3db081d1b9e3e486a32cc518fe1eb95728a8700dc610449793de2fc2215c18f1ff90f2601b8ab286eb00dc61841efab4e27e2068c7a9125902a626d8783229a24748bd898f02c21f944908949123e4a34431891b24ae162c29585f30c16172cb9c80350152034441d88372366125c217871d28061d2c2b3846b0375075e3fa93b282df1e0c9e7412b86ea03e2042d4510856075a01bc037025501f61ea8ad8806f00dc04281a100ea186c0b783c9113a5cb44598965016e01f408181ee80fb01d4042803702de186cb9688b312ca02dc0d0889d079201f4253c5a512322dd4aae408580ea207403a861b006e05bcb9688b303421fbc1e481e9094e2274042872f24fa15c427d860714d61fc2042c07507a233b403a861b006e05bcb9688b312ca271402f80851c2606842538d9d135615c49c881d2810b02142a144a782de01d430d80372e5a22cc25384ef1675129e0b7846996da2592109c1791ed50216109807507a24f3453a80848873311cb9543e582ce51e2109c7ff02df01d41e88a27010905960d083f30c7d021603a8db502ca021421c816f07aa01d401b81a107a23a54662416f80ea186c0888543278e0f6c1f280ed07aa0f440b78cc500ea186c08893c707b60f940808103006e068444e81ef8b4a00443bb416f87aa01d41e88cc500ea0f44b30891b24ae4fa46f0871b006e16940be83d12cc2247c4638913123623d46758ce71d1633a4302949507ae1534351873918e1046e2f98621123e244c48e896d0c16120c3be81f303de1ff43e483d70236129c4fd89cc82cb10e40b7846300ea17cc30587e50a861e8cb30891b123a495c4b693e90dce3b64241877d02ca07bc3fe8829094e198c466416f8872021430d80750222150c9e383db07ca03b42f983d1111e188448d925727d21e8c3f2891f122624743058ced1db2120c3be882903e607bc3e4893d0236129c753408587a201d44c98037010a1ca4565408580ea10e401b81a107a2264c1098d8315ca35ec0f4821b24c22b0cb858d5b170234e444e808502de0092109c46900ea00dc1e894f91596084c56183db1ab111a603a86e6887310e4095c075025510e63b3803708d210e443d80751b6921ee01b81a1196631dc03a861b07a233b466b858b289e0f6c1f280ed00ea0f44676914d123a45ec01b81a110f601d401b85b118ee0f441eb8c1918e121ee3ba91af03e620960ab954b023510e603a83d1087259d240ec3d119da2ac46624439806e01d466e83d10872162c6764439806e31dc21c84690b6217cc03a83d10c42)) (q (ReplayFast.packedGroup 6 0x250423040d18b462652062c5f3263d030612b83070153208454040958516105203cc0e7156202a40608079012a03141f587ef10221c6c397855919950316073858b0be602541eb81db018201e407c80c501a2124c1be841c81a30dac66a81db0b1617cc310891f1226247448d8a1b142e0c7c66940c58b16188448d9257021a2a64062946507b621a413b8d2a818b320c9bb8c8a818301e404a80d10182334407380a903b60ddc03c92370f32162c2f9862107ae247c48980f92eae334c6368cc91256055c0628cc3079213dc66340c5802228641f596470f7a1b6c65e8733297e2e6c8e2825b2b722c9a060c0d101ce162c2f980790c42247404a891f122625b448d925703fe33440608cd30efa533c66a40c181f20f9c03c80a901ce076c1bb81a509aa162c2f986211242252448f891d12da246c92b810d0a56182c50d8a1719aa33243f282770932030407680f101de07e4a1d85690f521e9c40080c5125645bc3fc94730e9903160b781570d0e0a1c376896e8183162c2f986211236076c305852b0fca172c1bb891d10c6031492b93b10ace06640ca94030da6046c06088ba8237162c412892e81a3039c2c585f3015201e4310809503b6246c47a810d01a20fac3f7923719965a3c07985c50ac6046c66940d1999633444378cd4812b150c03cc0f9006e186c03c8095246e48ac9dd830f037502562f980e700f202540ed83d70c7e162c310891b01a24ddc434851f1901034692b810d18de51941ed827719c9025603c80e70be6075c073858b006e1ab4068946507b6513c619407981f2093491592370fde0fac03c80e71a360f5c241847318f901e621581db01f2093491592370fde0fac44e80a901ce162c01b861b07ae0ddc8a6891f122601e40cd93b10022201c0ad8095060208fc680415b8152039c2c5819b276203bc078914d123604340ed94c7123a218c062891f122614ac305816d09061df476c87a50792056c20c87c9121a28b440c86a5083505b6073858b03364ec401b861b01520f5c40381db10d245344908949123e0ddc295860b19f234040b68307282e0dcc35185890e36055c3a587f9125501e607c824d2456039c1eb92370fde0fac01b807919c6120c239c15715d101e691b8078885700dc61780e7006e093491b80f924561ab4215848d08e50c06241877d1db21e940ab842506021f22246cc312cee120a239c3d70b1617cc310891f122600dc60e84830efa3b643d28157084a1b9a215c0e70b1617cc01b92370c42247c4898c2718620f263d2968a86031a8ca6b424d849a10ac18043778b1617cc310891d11d60f22180cd1d0be6039c2c580a90c4224748bd830111d6246c08681db06ee33940cd94c71a1613dc68183c981921bdc2db83c886ef039c2c585f30c42247c4898377091a33943d2968b19f50dde05481db01ce162c2f986211236043426c891d07ae320448f88eb0a56182c672819b10d24ec467d8a4d1a060c1c1b996a71c7a1adc3a9921705d90dce24c80ed118e520427a9615089e15a41bb837321b243743a3847289b333940cd96d08857093407381db0be6162c310891d22f60c049bb891b021a495c13b83d7032231ba1e4c58b0be6188448e896d01921bdc43989f7165109362f980e70b16188448e917b0602039c2c58037184630cc1eb944f181606461ed956a81f3039c2c580a9049a45341ba8b330be6039c2c580a90c3600dc0888231229a0dd448e917b01f20f5c1e4842b168206445a184a987d628ca215d23716864ddc59a43c981ce162c054914d163a0dd648f928d123a218c48d810d03b605840c793b924ce5ce2126c037184210ac91b85f301ce162c30d8037015204441188621123a45ec07c80d101ce00dc2c580a90be6188448d92570c360444118830708160f6c61981efa8ce308a068c0370ecd02a6073837501520f240c48ad2815303441ba80a901ce00dc2f9861b0952059c495824d0eea0d0c31b81ef263a40d4b909106895348dc2c5861b15be4ddc56b83e70f6a26a4b718231034a2a1a1e4c37501522b1a1bed14d123e244c48e891b03b6162c7768a43148a0c7a1bac3751562039a1bac37501ce02a41be83c902ae2992249cd4f1dda34a21e4c0a906ea039cb27837daeae24aa1bac0a901ce0dd40b3892b049a0d4c1a19527044e41fc826963d20210dd6a8b923701ce0344054858b03ff33547768cc281a3039c054803715623082054c0a90fd2039c06885f303fe453448e917b06ea2b542c5849286eb162c18041ff8792034605480d106324eec0738375229a246c086858b03fe12a41ba80e7229a24748bd85f306fa064496e8b428323453448e917b0b163bb40c844a986ea039c2c585f306fa123668f8eed19c50dd6073837508564e44532442b86ea039c01b877d09b62c2a1bec0e703af162c24b40a986fa039c8a6891f1226034405481d708561e94568968b09062b341eb815720962ada215c0a901ce1364564437d81a202a456941d783ae453448e891f22f64a34569837d28862a6a1bed2dd1539075e30d80370462162c2f980f922f62a4207cc32507ce4acc94a8bfc815302a406881d701f107fe11381db03fd075e11380e706fa453448d810d03b6075c113863f19ca0fac205830d075f00dc30d81ba83af1ca49b441bb87ae201a07cc0d101520c4c31f80e706fa) (q (ReplayFast.packedGroup 6 0x45aa0e2c68503ad0306037825700020c1c18085310b4a05f4b0080c10f26456404481c52692583c6cd430180de095c01283070602075c31c85c8818b0f6c12b8001060e01e40c885310b4a05f4060836107620ecc1da82ed05d61bac25f80c519c631ac24a8c5a863f318c633430398d236345158d9486033a440ab81d703f335941948d9e83af039c8d58d18818b165449493c7123a2ad40628c5c80df2a1403741cb9b460c020b7d46712f6244c94688a70605021662093c7188501be0378025060e2cb4206844307b605bc67b406f804a5bf41838079006e1054b4a83eb0ab208c42d2957b0a621fbc30b808504b6096418f81f9039617540f58e5103ae02240d1829900de0ccc2c3431f8b4a14c41be831f0d72072a1bed57b0c2e17540f58e5103ae13c4199c7b725960aa468641cb87860df41e282a92af6185c965881306661a6c34c81cb05310cce1e283c32af636248c8833303ae068cafd41f98c2e583c365858503f10c7e1e1831f06fb008c3288334863f0f1415483c32af6185c32a92cb066613c40eb40858b4a1fbc30b831f0c0a02141be82932e5e0a6a1bec5a50a6252a4299960f038649e2042c09f0a960a6c58f879709e1009618380250d4e021412b837d0d8a51dc6fd8db91b920a4c3c8878900c6039c21c938b173a393221ccdfb28ee1dd418386c50526138c3b186eb0e161c0c72e843913be514440d8b2d046110e62fb914d123a45ec4b6853d276e37da1beca85175a0df404285f1060e2ec4aab85951742106e2db8af286fb1a9c5d68ea1176603c65d893c708362dea042c0251c821a9c01280f10bb60c1c36291f728ee51944d48dfb07b6573c118947d08721e843d78bad010a49642c98ba4810b2abc4f18b8f17d202148408bf881e32a143538025060e1a0c5e78b89180a300c5df929f07c632ac1be839d12f616644538be7260a1b1c07846838d4e2ec45d085f10d0616545e1937716f91a9eb4a80248d4b0da40a883628b6f1e9448f950719b100965428024815308c420a4025afbe2dec01285b71765009691b8307082a08c45d886a7175a14c43f783eb0c2e0c1c2ca9661123e244c352941704ae00940be86a301521dd43e4949922b21e840e546a797621fbc1f58bad01ce1df4495815715d21a965d08683173d1a1e50893ca8c43188459a456798620f8c2b3468582ae3a4231fcd190c6f07fc619462196864c8c58545ef9a320f8c61645eb9ace15a66318c48833306642b445c597664f1c5d845c399be30b40ed92851a3116de5d696b1174115a69e38c4c8acf367c0ad8d4e8ac71fbc8f683c48ab30fac3f7801e88232e2c5c184111541150e3d1877d247e4e8a2a0d5eb06c5147e2f78c9a86e745ec0ab854084c7098c005859f0c0205fc1b944e3803a003c12182472be2038c38582ec89bb3efc0f9904289b72d441ea8b0689b3063c7558d1e89533d6c7a9853b1e4d124e26185ea81e703cc2e1448da5965022239cbf30dee301a230cfbd0ff23f02221c3d51a0a30fa215cb7b17662e84b5b8af2883f076c9429776883b4a5c48f928d18423424611441b87c62e82194d32318cd007e00f80130016006c0eb431f86e60ca418f441980f22ec220bc3d517590ebe1be859506ee063c34192e917a50df66028bcf195e2c0a1bbcb0719562bda0ded44503790dceb348a7c86531814970943d2b2a0a9c00680e3096619d4126431f8b4a1814970831f0aa205ec8a195b709650c7e18f84430092093218fc0e3096619dc12640198032257a057c0af19290c06abd82ef05e60a9c15482590caa25543df41ff83fe186c01b8301061f08c4b714301850e07fe1ea819103b607fc2cb8b45250a2d42143c30d135109e61ea8b3283770f5466a419180f203ac0ad8190832b33740be9325082e5a420adc07901d605f40ca81bb061e33749dd81db04f20f6c0ad4279a8ca06520ddc3252d5100963f7817d0b4a5d1c1b4927b0426107c8dd8821013e54e40128298832b01e407580ef032305f49a2807919ba0eba077c30700f203ac0c880ef0fde0fac66e800102fa169429884150182580412b941722b21e4c0e2960e832301e40758cdd02fa4d140c8816f83b6056e2f982791a3e598448d810d26d23392075c19501d6056c01b861b02de4eec65293d0832b03ac0ed80370c362f1c1ed8a3481d7186c01b81950462056c1558f2b0c36076c01b85f3178e0f6c205828700e60a2411f80eb03750a1e30d8037037601e491b8791050e0c046ee81b7211a1c5450e430194da165c8b7811307ae2b549918aba850f17cc11f82871bba1c52155c61b006e0654118815b055612a40b742ab8c3600dc0ca823103b6103c1ed8bc6850f3ce43fc8f3483af55ecab3419582b6076c0eb83db07d606520fcc68f1025009652e957b004a47b41e183c5065a0aaca6f41d783ae056c01b861b03f2103213bc0711855093617582f305521c3a11fc597031e5b0c9b341f9861a06ea0ebc15b246e54541ed819983b606565e3816f98b22d0a0b6c13112bd056e01b861b0d4e5b8a08dc3e7064a0e343c8951118ad03c604f950a818b032447585f3018a25b447585b712de03c2077c17d0b4a4d2c0d285312f860fbc4cb832904fe3a641b4879301dd03e69bd957f28d503c647581570aa21094b3f40ef8c2e4c941f787bd1af2265c9a589670d3e) (ReplayFast.packedGroup 6 0x19542f283b70dd10286183802500c2176c05085a9082a08ac04693bb044a00640bb81bb04b60664140828d1f42061407382af07fa09340fc82ef0ea656dc5cf879d2f06137439184a9070a14ec7b99025014e279a0fcc307004a4eec030841504560894206808d01ce02842d4801902ee176c0dd825b033206147d0824d04c657c48c582a915464a1c5cf87732f061dd460781f9264622445a242638c265afc1d883b305420bba126c78506ee5b5c52a95ef206906eeae786bf049905de2ed973d038a1fdcb81825b04b20b748f6918b01c60f1c00d96d7066a1ebc3ed40a182ee0c1c0128061081a176c9dd8415044a00642d480af04b606641468243231613e48f5873b0c0608ac0c280e70c260abc1fe81bb05de12e45cd870525521ebc1d987730eea098c52a80a1223a1b5487341bb82ee018401285a9060e10342ed93bb082a089400c80af04b60664121918b011a214c27c91eb0e7608ac0c280e707fa0aa416f83b115464a1c3b987750376098e5cf84dd1bb607e20ddca5714aa3fb488a911d22361bfc7d64177860e0094030840d0bb64eec20a8225003216a4057825b0486462c301861305d213e439d82dd1bfe12ec2f483b303321ba455192870ee61dd40ec80bf051a47ac115818501ce0f6c15783fd03762e7c0fc817712f2218cb9c827883f3310c4488b5083772954050911d0d9e446a0ccc4e50fbd02be30186132b9e1afc05782f305d621e425c8412815f180c30984cb09760bb412382a9076e4aa2046c02500c2176c183840d07b61054112822b0b524eec30982af07fa145c28586c92f7a00648fb95cf0fb21e843d7825b04b21dd43ce86552316180436682a912c213fc17791eb0dd632541d993a923da02340508cd50fca4e844bc896d0ffa17fc2fd8bba8143295c52a8fed1e9a3a348734061804a0c1c309819900c2095c0509465172a145c05785310c02144428281c514f60baa057c0af1d21028612b8307014206ec2cf860104c622e439286910d2a3e3414841bb84ae0c1c0dd8dc9116e37cc9ee961b2bd106ee12b8589015f55bc1f840a184ae0c1c2d380a104c6142c30086131a8a02bc53e40a184ae0c1c28580a104ae16243609571227a0932050cdc9012e573c31c8a3b13d23a42030c199004a0c1c3098061172a0c0428b80a104b206ec2cf860106fa1444aeb876b0a0a28e43cf41bb81420c1c01293bb00c20c0428b94652c0a08940cc861301ce1e640c2851110a60ea40dd83290666189c2828a7b15b607e41749783181e109c9918d2083f31d8c177973d0fee3f32050c307004a0184180851728ca58140cc86130526573c71e829b116e028434e869f0ba21d8c9ee941b03f21c2c313850501ce29ec194cf071dc614ec7254301804a0184a3283db03320c1c9dd86130d461b1c180828d065214c430085110a0a1d746c38a7b05dd0ca6073879910a60ea4194433381ce353c26d8c4308621362194c18506660ca425443a9830a1e64073878506ef4464181c34920890c0603086c7004a0c1c0cc8511038a1d7417941c5ae7a2a22050cdf305d5018618080252c0a08940cc83072776184c0e2956b07b60c0c12c83770a62167c1be94a72bee028445780612bea0a6427c806d23590dde0738799030a214c2fb837707aa334c39191190efa1f1421891350e9239da181d56b07b60714180802503320c1c9dd82932b9e0a6c45b8df30d3a1a7c2e893dd05e607e42b086eb01ce0f8c66985f72c6a34fa0e2c301004a58141128199060e4eec35194a92ad60f6c181825b0d961a4434981f901ce0ddc1ea81c4860755ac18094a90d460094b02822503320c1c9dd83030c060f8c2cf83a887c70f6c07381850ac2071619981c519a50ea630985312a46480c299960f002a496a181c3072bc60c0c59380092e7a2c7a199c5f71a9e1f046a396f7011d06ee0dd8bb515ea2f040b78bb507c62df2180c0252c0a08940cc830727760c04ab583db0a1613fc8f5833307aa335466993a312fe21c413c816f262630d2199c73b1762104470290071fda3ffc7f4874716b50c0601283072776581411280190b4e066430986b90d820c0429886012a7a462c1d4956b0a1613fc63f8a7b12c20ccc73343a98c021b0418385a70c26142c4b0824c8603066407386a3004a0c1c9dd9605044a0ddc1ea94fb0602334a1bbc1850f322ec45cf858f07520ddc577440b822e2b72050c0a1234d0df62cf85310c26548c9018015029a41849a48298866754941774329838a2d3a181d5e309650c06073858f0a8633520fcd523240605348cb41c59d8e150a0ddcf7d18110666012830704561052060c08910d50096542802480df064c91d4025860e2cb4060806f246e170c01240c180de00941838079006e14c4060800104ae33743c88231192251dc1b4840b07620ecc1da854105d612fc3fb95e1163e573c36493dc818b07fc67b40c180de009406092370375030620f803719ed01be1838b2d060e26a453c806f004a0c1c060823108160f6c06281f90bd63464631816f162d031607580c519c62c64bb98c6a818b165449481990b6e2c2a060ca7900de0094ab580c503f200940378a792ad6581406283db04ae17fc18380c109c62e540e2817d2c020d843ba878b07620bb417586eb0e1639dc3fb8aed15260c0c58f95ff28a21cb4a0381d788b6)))) (q (q (ReplayFast.packedGroup 6 0xbb452f801885732864123824304920ae41a3833921850c1e31c953a860300441238a1285e337145cf42b98002006486482b921cd0bbe3f28a7e85570b4485f42a18b6248341bd428789da0bbc00c41ef83de4394160910084f30ce41a1908c84970bc4125801883ff165451196608033236c5c8803718162e441e88c71003231bc5c881db07a231c40ff9237250a3202126d009044f1fe480141ff972207fc5c8822724720f444038c70844f2e441e88c710032236a0ffc03711b507be15982cb21d906560ca90d1058242ea0cac2b905a243b20c5c247164905b673c8037173d056e16782bf217501d616a9100803301d403c80011722006403a80e70b1617c424b401980ea01e400c40d1a956483c52f40758002034446a80d100ea00045c880d100ea0062068d51701a1046e9b9892281a3034430d830e81a3065408d80d100025a7c08dc19501e30f5c00c40ef8c32168c0f48ca081a300045c8401987a62e7a000c019050e000407780f10602006418693bb2fbe034468c831f023617bc2b4411b8fca056c9e540d1afbe006418693bb01de03c4180824d01a10006000816d00324b4c36281411b9103be07780f1afbe05b400080f1023601e43c8947681e3006418689a902da006418693bb049a062c07882ab03de0ccc58541ef855605b419b83011632312c2cb8567289d03c6078818b8c6e2eca0b6c16d0602333c0b6818a839717c43f2896b0ff9062e180841682db05b401b824d055630841ea816d80320004296811b80320c344d4824d14f210aa075cb4b1a49000600c9743000103168bd88632e7259f44c74085ad4a1c844a1874a80030064b02822d018a30b4b028019045a031468a80eb03b6062c0429605003208b40629237000217fc0e587e502da33fc08d81ef01ce37ac683852b09bd07be00c83e7064a49bc95992f113e65ad4a47418bac0a006411680eb2dfa031604280eb00f248dc00c9605044e07fc0c580c50236072c94b891b24ae006418681ee839703ac042923700325814113822d0c7d03160758085246e0064b0282270189062e0758085246e0064b028227054103be00c9605045a2eb2000c019061a26a404292372c0a00040778019045a170a0b6c1db02d903460688b1682db34d466f40d196b24c8c5bc400181de034400c80dd2c0a089c04280790a62168c3c897a30c0a25741bf800100320c34af882572bd2324425a82eb097a2542077c0192c0a08b45d685f10032581413c80d1061a0374af88227010a05b457985970c4a24748bd82572bd20bac38282a701de0d8c5fe818a81df095c196832b0a5e5aea068c0eb2c0a034400c822d2df9034604296050032089c13c80eb00f2181428782a12f460374186830707ce03443ba878701de1bac0e543078032089c0ff841c854307fc58540eb803258141168bad04f20064b02822715e6006418689a916f603ac5d94279a46e0212077c5f30032089c0ff80ef0fca1ff44b98727252e2c4c31241ef881a0f6c0f742638f220dfa011c00d0046054471a416f8be636ea0adc97f10e24c4c61640ef83fe317a075d6b71741021612680eb02b603bc0428019061a098c07397dd060e05bc20689a90b2e338c1ed944f262a31aa131c0eb02b603bc29c8079060205be00c830d18ce367c4d48c6281d70c0400c830d081a0f9c00c830d01de10341ed808502b60064b7c830d0c4203ac13193c702de3122131cc691caa3132075c0eb262621b463189031acd056e5d880190542056c077808500320c3460296f9081a1f9458183db0d0e0f9c5e7415b81de021400c830d081a0f6c00c96f907ce2dec9e38bd304f22c1a077c15b010a0c0413180ef0602345a077c0ef18610c1e5bb80ef1631056e0ad83ef2ad5056e0ad8085060e00441f587ef14ba006418685592af6095c2978dc905221a8c134831d0602337a18ec911197e258c18e885d13d65aa2183c30100320c3420a82271679056e042830104c60c1c0ad8019061a0cce72a8c22860f0214180826300320c3420a822701d62c2a180c019054308b471042639762098c5d642798b2a240c436891f2cb64da2131c019061a098c20a83ef010a006418692b324de591c12b963704ea46440a08a8284c70934b3080851742165400c830d08350936b7c8018810b0064186840d07b61054116822704c629e40428279178102161ed8085187e0f9c6824085849a4c54042427996fa2efc37a8bc284c700641868415045a089c1318a7907aa00641868c0318122e3458296b713522f42131ca7907aa0064186840d07b61054116822704c626a41d74263971e4f1c5c4424d85562c320fcd5410de20bca0e2caa7006e2b820ddcb77163201d4582417790da4cf2057c8fd19b651e2054cf491a46045c08c8f66811b2cb405440618c8a1adc3d9972280332a1400c402595ea2ed41d18bc08033009418393bb00c210542d4822b044a1034046825701422a3c2d480a12b9e1b2400c80af038a06ea057c5a9015e028635b96c8811b00940308307082a08ac2d485db011a02843628511172a56640cc8ac5131622bc13d842c8143023401280610bb60c1c20a8225045616a49dd86130032028429886010b9a05dc4c58d872486148cb8188030f1a462c32a8259093e28fc3cf41778b9a0c1c20693bb0c2613e44ae80af0e76090c64f8b9b2316) (ReplayFast.packedGroup 6 0x22b6088976685e30bc400083d7173d229e1fb94dc900f1fb440346218f02188215dc2bb1c39008e00d8022913f044471948978f262e8a1ccc3a707311fc63f882b884ab00ec12a4837848a20da2e4c2470b91224652c82b88fff0ab40004781999a0ae23b6d32505710926124876d082d17d63db8ed2847b55ec11e452d8afa14b2270c6971c89047e6d982ae822b0f44579811f0b52145c44b811507a22e941e88957134e2e8208ac8910a0a145c44b83d117522e945d5807f0229047e282811e85d7294c175411f8a2e225c1e88511113e047c5d383d1174a1ffc03f935d1e0217d45ff84e101da1e022fac3d10f460eac4688baa823f2c0457e8afb160a109c2c685f5023d227e28b83d10a222f8c5fa8beb15fe2fdc3d183ab11a117d64839199120e23bc48088f5084e17d48b681131d15225e28e8aa4822b138408a8d3c85e752ac179484f8c022b1442795f5237652ac0fc489187a214445d3488fa3560ffc784478187a22ea43c08bb090f709bc20e4781974a2ecc57992f308a21e8c3c08ba090f33aa415982c11d6921ce088933090e316648cd486d87ae2ec2435cb39161521368a3871880a3014415c42c5858a39ec1658e82858b0b141688eb490833a5c3fc8e9a903b177c2ee88b1103920fe74387f91d0520ee7ad87f91ead12d608184b48f270f447708bb28a671e4c29946cb816e1b2a41bc0ad00d230aa414c443078d0e661e8839917a120965ef80371afd208e6d28da70bd120767748ee70bd1206e6f48a3d1d95172634785c890330c9400c48119aaa00dc5e243a587a20e9c1d28b048947139c251433b8676423a403c617230651ba401ccf519ae4c8c6124801a19611ac7a0411988564072067c119019d195e32b914081eb00d400091d50a76234c41f80d307a203d46bb47f58c2a595a2b6c4c722ed073e2b6857f039d0d5e1ab90568fd30f445e947c982ea30aa3d6c3d1160d018631c806087031eb434483808d5f196435747c58cf218da1cdcc9d15f22edc1cd8bc48f83321c5b347bf9c020b2475f46218ad614d431047af89da26f23d4c49114a514f6920853c8f4f168c64a479fa4de0a9c24f42af87c6372a070c2af01c11826157860880335aa400c4343855e0d0a0fcc1f90031062e0c5801882370abc08d40d1855e03422dbc5b70031124e24980188eef367400c401f803e0062000c00100311dce1578ca6807b0abc01e476b855e34da3b3c2af260d09be157826e8ecb0abcb624763855e4fe23aac2af0ea908f611e80188ea7319400c473d9b22006239cca8f003109b613680188e5b58dc00c452f8a5e0062394c2af19191c96546801883830abc0e04723855e5582390c2af2f7d1c661578a148e2f0abc4f04715855e2922388d60100311c3615792768b7316e400c433d855e0cf2385c2af122d1c2615788b48b13162400c4705855e1d92271c4e300311c0e15797848dff0abc4d246f5855e512215bc2af056d1bc615793728dcf0abca7146d3855e539a366c2af24991b2e1578c888d7f0abcad146ad855e580a353d247003112a625480188d3f324400c469d855e1c6234cc2af293d1a561578eb68d270abc90d4691855e470a343c2af231d1a16382801885d30ba400c42e585ca006212cc2590031099e157826685bb0b7400c42e385c60062173c2e700310b86170801881bf037c00c42df85be006216bc2d700310b6e16d801885b30b6400c42a98552006206cc0d90031095e12b801886230c4400c430b86160062341c70b0031195615787148ca30abc38b42f385e60062322c70d0031096e12d80188c7f1c2400c426584ca0062175c2eb003118de157871086130c2400c40d781ae006206dc0db00310a9e15380188187030c4c045eb996229f400c40dd81ba00621f1c3e3175d154600080190aa217aa070c26f01c2110c05883c483cf079c61546219a7613b43ee46098c12046a2f7cf45057e3c522f5c0e70403080416482cb1f663eec29d8f6e8bb7239415f9065201a14ec83542019a860b5410045c98dc6105a2e1c41101df0004bbc4011802203ba0c5c0110315135e00884d68b6f0044adc458f80225532246c0110919129e00884a68ad300446a044a1802212822b3c0111411158e00895508ab3004471f4219802208622a1c011157115060088c608a6700445f6426d802209b2297c011177114b60088a9489e3004458a44ed80224a1a272c01113b5138e008945089bf004464244dd802237ba26dc01126fd136600888e6897f00446ab44bd8022592a25ac0112c7512ce00892a88663004419844a98022478a24fc01112a9125e0088cac892b004446e4443802247b210ac011042910e600894be886300444a5442d802249ca215c0112595107e008918a883b004449d441b8022463220bc0110ca90f4e00083d30031104618983f9845a10520a5c001029600621f8c56b0af207521f7c0110ac50f8e00083d700310ebe000957900310e5e19b8561165605440c083970ac10ea662883d117050e5e0e18822870b08cc1a6437d8b621f721bbceb323ae38da15acebf056a38021a1c0111a6e1c4432786d715710b3e1678f9b05aa4342167c2d1059e3ef2199c6f919c10cae3de824504920fe40d6839685730ae418fc3d1138d0ae615c8a26863b1d7c125430f81c6092a186c247048657c47c7801885db)) (q (ReplayFast.packedGroup 6 0xb2c6f140318aee15ac06a800306be03a43ee8575091600c415a8ea906b2012c045853704be576c04e827f0602016c09482b3110d04a616482d51d6903a601882b51d52022c0a480f48063000c025808b048615d42b5803101d221e407280b1025204e413b8281091503a604585750ad60a2c1d240318aea15ac2488003011615d42b580310916193409c80e52ed100c600180d506b2022c2f085df0d8e1c4c1e3400381aa17842ef803106b603a409b856b0aea057c2458003011605c46f182b505aa3aa40a48eb482e3057c2b585750cb504de06a803106b617842ef813701d303a41e341378af2057c8c08003011604dc16b82df1d5e38dc7598eb51bc618c425581f315f9057e06a803106b617842ef815f02e20b7c1e3417181aa00c41ad815f0cfa022c12185e10aea15dc146827f0eaa1a84443841a82bf000c0af82891d6a21e416a80e91bc5057e12b80d480070354018835b0bc2177c1e3817101aa000c018867d011615d42bb80e902be37d444382df051a09fc159c7550d41057e0af80d482e30354001808b0aea15ac245813701d205246fa815f8596095a0a4c75d0e2504de2ef85e101aa56f4018c137029200c40748ea902be3aea09bc031011615d42b5828b05c6122c09b9766829300c4045846302e238dc75981490072234c41a82b32ece044404e81291b6e36b470742b385d21fe475a4171806203a4754815f81aa0acc12b40e9811603a2018c0d50116118c12185750ad605c4245815f059a0be40188dd51bda0af40a489af0eba1c4c4648df91d52223436a82b5228900c60018e3703e600c217ccdfd00063aea166c56b0aea05c432d42bd8ff237d20afc0d50ad615d40b8848b02be0a2c1bb415f85ea057a0b8c0d508c60a24166817106ee057e0af80031bf905c62988bdb051200c400184051bd100c62988bdb066e378c75d8e371d66052401888c9119e217c42882bd02e23ab41928eaf073e2f32166c0d507ae095a0afc3770006057a100c7f91bf9057e6ea853b1bd90356298856b05f219844d880d50082057c36686bf059a08042a885570ffd0b3640d8667059a37541a78dfc879702f4615415f81aa0a3429a85310aee15ac0af867d1371057e17c89b1000203540458531013e02741e584890d761ffc697815f1b8637521e5c6bb2ca503561e580010ad615d4245867326da26c406a85310d76594c45c8d3081ab0f2c00080d4879715ac2ba848b0ce626c433082f9011614d429882b50d8e1b24754879b0e2608042ab848907962ef206ac56b0aea122c339936d136203543ff86bb8d7639241a48ece8d770d2c1aa8e3a81ab0be433089b10d7615ac2bc91810e06118c298857707a222a406a87db18f522a616f85e10bbe14d429b83c5078e0fcc19a47038466146411746bb8a6238dc6f183771d760d540f98bbc81ab39246e38edf1bfa3be40f980d48ccf206c721834f1df10b3637582cd103638dc1a78eba8cc315d42b584908cb70a2c24542f98aea15ac17c84918516102e144848a85f3022c2ba856b05f200043738673074b122c04e976685f31244023808b048615d42b582f9091619cc14086c90dce0e9409480d704ed0e96aa385310a6a1e6c38189d30a623be470f840b1b810be6248808b08c6090c14686bb02720394754976704b6027c13f936d0a6215d42bb85790ad6199c38187dd05f2196c63d8add2ca60e9417d8e170cc23a3a17ccedf1df2198c17c4703aea23ad2333c5cf0bc2207217ccef90e92389c2f085cf1082198440e408b811614342ee85750b9e15ac17c84d30cce122c14482b513123aa2333c28b056a3aa435c888685f3022c28784cb05f20a2c6a4887885f3132c023808b048614dc2ba856b09160a2443c80b12bb630aa07acefd05963afa02dc5770af20e4c6fe8ded1bd2378c6f38ddf1be23744333836f0f8e016c17c8ae281171c0c4d885dd0b9e022c26985310a6a1c0cb6088a905be3aa428584a50a62376472f8e6f1c5a029c07a47038bba173c04584d305ca0b7c4dd8702915317742e7808b09a60b7c2f085df1152012cad996f29153143c000850b047206cc11a85dd0b9e022c26982e50a6a143425285310e065b044548e0707a200dcb3848a99c6e3acc75d8de306aa07cc45447039d7e000c700408b848614dc2bc85b70e06022c8c082dd0bc2177c29885372b66556a381c0010a16143c11c8e7284c3039c5b283d1160102562988261009e012c12e870301ce22e429885350aee15ac3cd80950fbd1c0e12e804b008e1c0a478c28b0fbd23beb298b468e07376472c8e2d03e60d243ff46518ca2000418a8654818f031c5f780cb1555194600087030ca2294a472c28b0819194638180010dba1954328831511c9239e86490d50f8e4332472c679075d237659582f08e070004bb383130e0610521a0c36706820bc246dc17d2f2d23561b488d18ac20bc2466c36305e1231e22185e8917711ac319802f1f090c161b88305182500ae01595d08b6745542d984da9173397c716853b1cdd176e2ed80e684ef15e42ba853704ed056e0ad8000901f4594407869d0aee219a45bc6d308250c7618e82ea916b0b047de415b82b655d47d1415b82b600023ffd653176d1ea636e87fe8ecb1ea4531463d8eca18f48a1407580ea3eaa3b0c7610eba0bca458c49f266a30aa3d4c7a903dd) (q (ReplayFast.packedGroup 6 0x1e243c7843901aa5b5c3ef8e61078d035617982ed01620ec489e836080fb16a43d880d50252016c30080cd0ba651bc27092fd0b9e48dc05d8aeb0c2e0394143919101d203d41e880f700f904a614687de81ef189c4f240f5a46e1ffc1e68ba281d313cc05b820e81cb016c30080bb01aa0944b6b85d30baa35241e340d5819a016c2e9946f0c0216a4270860301760bcc17680b1280e1fdc96d827b0521016e0668251013a16a402d80d505e60bb4058895301ea039417682f30c2e1e243c780e881cb138407284a31d925d3207ac2ed05e61ec430b86ef0f0e03a621c974d14f612ec20940e592a6033406a82ed15d613e48c840d58b521ec406a87de81c75d34105822e81ab094433e805b232a16a406692370176027457587b10c2e13741ed80d50d6e1b242a1890f01ca0a1c05f8047228e038c29184bb0bd2076410481531c5608bc615948b02ae59546b48fe91c0e30942ff819703e9038e27c80e281cb39842738ec881ab094404e867d0f1216a405d9237019a465402d835f01aa207c20b40d589ba190c3f688070a86082414685c9050e011c11784d903a5016e0668251013a14d4718805b0cde27542e4936d017a21e412b40cd819a16a457584f90df903363f785a90f621f7c575946f246626b205dc0cd01aa0fe405d40d58b522bac28986fd019a094430b86010f221464b8780d50a0e1fbc689884f050e51bc0fc86e3147102ee9e680ba81ab04f48ca40bb8a0e16a457585130dfa0334128809d0f6202ecb8785d5203a2a2c18387df1c8e172417696d7083502ee05d8aeb0a2603541d48519162103561e880d507b62cdc98981fd19d9035604e8494817716a428987b10a3203dc7e185a915d6144c37e80cd04a21ec4313813d05e60a1c33e80bb01aa1e243ef85c92039035612885f52d9503362d4851315d61bf457587b10b5204fc0a18507232a174ca378a8b060e1f7c2e4828b049502f637186d705d9027657585a9013a142c28c80e4813b091c1218aeb0b52027418682ed09961bf204ed3cd05722bac3d885a9017a0c7c4e885ff019a039427c809d01aa194c53440e5848e090c007801d0dfa0c3a06aca610b1a26444f887b114ce514c48087f0819b16a457582470486144c37e813f049502f615c864f048e090c00e86490c82000498c83430ace092c1898762813b264453389f113662d3453040959ad20f44702405b8b5251d2018c1a528c20c949a0827f0c2100ae0448c2a800714c401880e70512027402380032e2a016c4db4003806214c404e802b02762b3c171828b008e02fc17a82430aee15e42b5800305823aa413e80b101ca09dc0768237023a0e5418d88490a221f7c49084850c4a3b445258d9680070274323828b012a00c4298800310a63b6c7658ee71b82390c23581b716d5016e1ac805a80570fc404e85310a6e04fc967809d05c6011c04a803107e214c4130919300550276001853110a6025401885dd0b9e134c67e80030a62214c7cf40958ebe0b9404a813f0635025604a8289013a090c2eb85750aee15e42b5827d04ba03344e180bd0a261c4a066c31b05c90256172867904ce02540a1831a813b0b9401885310aee15e4066809d1da21ab434a828b04fa0d647838ef31d3a0e4c76287c706de3582066c5770ad623c204ec2892e2a0bd437580310a62000c2428e4b013a2dcc5b78b6b167e1aacb8b409d9da206dc6e640319ce600c417286790a6a090c04e86d7082e1d5c3b5409d80620b9406a800b008e070404e803105ca19e4298800310a617842ef85350aee15ac75483c7019a0d6c478879a819b0afc6f680cd1ba90356018828905ca090c2f085df0aea15dc145827d0d42221c1e28237017a04ec2659766813b027401840bd8bc2177405e409d8aee0b94356835904fa0a2c2f085df0aea0f1c44386a10eae2622018c5310a6e00c404e80d4817b02f413b40d5806214c4001885301aa0d6c19440d58a620354b6b803081ab1aec17840cd8a7637f204ec04b06b2061a018cefd04fa17842ef8031013a016c34a82d50401027614485dd0b9e14c4001885300b6134c2f085df00625c542bb8579072617842ef85dd0b9e027406a80e906de033416a8dd5036e208a066c5310006214c57b8b5516a603346f640e985aa37a206ac2d51bcd027616a8dde80b70b8c02382430bc2177c29b85750af20f1c13e80b118560a2415b80708007000c298945f0cfe14d402d809d1012143c286831b04ae1e744e98efc813b03d4001848108fe0a6202dc531000614d42bb80010de2027407480d500b6262492f94ff0762103202dc003000203a4298945f098a016a074c003000214c433f85350aee2024144828b136a5ef43ca80e8813b000c00086f10a621a541ac809d1012419c14489b501d303a43fc8efc81d337f416a8ef8813b000434a80e92c5e1fe404e8eb481eb14c4001945f04fa0a0413f89b5098603d402d800081eb14c4001945f04fe130c13e804f02525c54b7980f504ad04a6298800328be0a0413f850b0a1e09f411c85310006517c28684c3009e14dc0c18e531cb236bc7318e2d1cca06dc3a48b3e81d314c4404800281ab14c47548879089a0ad204ec00305ea14c4a2f8129098a37d2045c7f91b8d000e06a800304ad00c616b83c680070354001835f06b200c483385750ad6102a02dc1291bea) (ReplayFast.packedGroup 6 0xc82017c2e9081a0a2414584bd000206c4328850b091a0efc1ac86912406214c01741b185d21034001840f044a08ac25e825d04be01c41f1861304860004314862707520004369830f058613ac90b869d0dc61a5c009871703621762161c2c309ea116c22e841f118d0b0e00086f9226e0f5c08f40cd819a058471940d5855e047c0b080cd01aa1d0c80142bd9a7613b41be40eb9d7e3b0438b409d85660dc41e9404f809e03ac14e832506b60af4161800104fa0b2c14582b307ae054c23082d521be02741b88bd085970c544c4404f853a03ac15e813506b20004a1e83a90cf20b2c190840f06b6013ca8a854f2a410c86144828b005d013e20783590486013c225951508862084a9042cb8cf250f40018001062a1ca2075c29d06b60af4001813506b2000420483b107660ed41d48651099a03ac2ed40c7955a031c54b80370746558a15ec2bd00010b0e000829d06b60b3415ec40d0762294a14ec2c300020a2414586f1005e000435682ca805f09f418a8001005e0a7415f82bd0bde12542488f9d1f5a3dcc3288057036e0e52165c2c300020a2437882bd062a00ba161c00102e21afc00587a90ec90b060008f4505823d5a0b8c075000102ee0b880ba8443000419e8221035a21ea155c2cb05550ace89282d51f6109ae17584cb05d903d601b892b17b503a632f91fa8107020c812828b04fa0a2481a903f20463c9c344805701d20b9417190411ee60b0c7e280f5206e08dc80c40f586e209aa074c27d20460a24793828b207e020c81282c1057e41047b987570cf21bd425284cf134240ea041ce250dc60b5c7b982d520821d5c3e2402f80020a2c13e80e902a603d424f82d51eae44b489890df073a00bc23580570d2a22ec0419041019620bc19082b322160dac348449f9f6a3ef47dc8f151f3a198c235802f00ae1a24bb640f58002127c16a8fb51f723c547ce805701ea3e2460984091f61127e7ab839d036e1a5482040e98002194433c84a505f217bc7d190e921ce435c248863300ae03a446488bb110a0e8c7b644959f6a0afc8744491a1d60afc7dc448d8cf20be2242c12300be27141254391893e0e42127c6cf049d117e215927c849f19948d8824e80572274015443980664e4a205c75b1d6101ee34d807b1c1a092a1fcc463157d043e34a95790d2a043a1f7c1950d260b3a09bc195026e0b3a1eccb2b11990f4e7ce82d521bd0ea615e90ed05aa3e8a15ec2bf1169085e10b82bc874b0c2c14d40cf814e00a4067439d9eae44b48988fbd21be0274074439989b64e7a1cac4a511750cee0a8833a871b4bcc034838c869f0d3c89991310e8a43f21bbc0330cad0dbe371848c86ab1604276867b10090d3eb8291010e861d24881432fa082410c3a1903e865319d417c431b89961942187c01b0da61a1c4e042f98dba18da174c3d305e1083e6b9841680eb083c03a42dfa23e0d5481a42cd85161f6215ec69904290ade1ac963c81d718142a9402581d601e4012421982f61694060412580821afa074c65d01d1036e09280d701b608620b1c16317550ad6001884c856700bc235805711023db2140c0011d4909fe57c803716cd09de6778267806e2e8a0bdc17b0f91098604c940684a30e645ef839d178908b62ab8bcc841f0b241658fbc810b1f9437b80848237181408d40e988d61a2407486b0841716c40504201819217f445185bb084e3e9a0fec79105721e1c3c687af08be105a0f9c0052e01070e121824705d902e628880b8838342d43fc90af05c250f48174197a0420d84178417185821fe487741699d120b4477e415f885620320a9d11b05aa3eb20a4ce910f3104de058876311a904a62d8854081ef1e8c2f640f59116245444188cb08d618cc37d86ae81d311ac4998935119620cc31980cb1c5d03966a481ee80e348d43dd80710ca2144427c89ad28d901c6072800100b61fbc1f5840d00e239b440792e11ac60b3a038c3eb2af601c407140e581ca48d43de87b70aee000430b80e90fde0faca36832f01ea092ca1e8d0d0e460da207ac7ef101e1a7430092e1003655c41b4833481d31e0491a87bd0f6e00043f783eb28da0cbc03886e3055a203c215800b0036180497081831a4e0cd2038c3eb081a51b43f792350f7a1edc2c085851d7234346af827d0512097403883ee81cb08b49e840e3832a000206acff905823f8a066c86b153502eeb4c809da2721f1c898405ba46e1ec42d4809d0176016c57580cd28de03541ec84390b9a13e43ef86c904a21cc4399842d26da092447887750fea038c19d96530ffe2b646978cd11a5a34c40648fb681c7038c0e1902105e1035606a87b115d602ec02d85a9013a0334a37830715161c6c97e83db05ea4f3496d87df01420a2c2e489ad049602fc749889f16f60474421810d0aba5c445e540d58f622bac05d805b0b520274066946f060e2a2c06a831b0c2e0f449e6822f2e561f7c0508a31051617244d6824b01ca068c2db852281cb16a404e80bb00b62bac066946f279a08bc05089ad0f621f7c1458a8b060e172412580bf050a35a496d92fd046e1c6c1ed807d05ea0944a3087d3008a106c41481d900e2113c749811d02d2210c9eb8c5281ab16a4a6686e0819b1ec43f587ed1a761f7a03ec28f0fbd016e05d8251013a2bac3d885a9019a016c2e985d50c06180497e946f00fa))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc4b281bf2af6204c0f082a914ba2c8419685710b0a1eec21584e301b60994085858f16ea08e2087c72b0e5e0fdcabd80db80020f441e687ff079e25940df832d031609941fb8b710fde07a4ac48a5d0c36138c06d810b090a1dda085c31101fa12a417940db80020fdc0f488b329ba0c4406d82f280f74a0c03d40efa79a3baa075c0011d25039e073832507723054297826c81cf1e7c92840e58b2217dc39e40e39dba000467340e18d8a095c1d240d58b2a17c41ff936281a3000411c4079886201e2061c5ff11d2240406140cd82c20802063c00104ed02ee21687d8813b0004088823907d9023616f834b060501e603c86c528e901e6b2a85b10b46016c17892db00f200043e04079800233b400083d515f21e14b6740718002335a035c36906fe27a2027c1a3239d01160008e78807b3bc41f093c6805f00045d1400396760fdc1b789648003000c04680010ca20272001c071005e023400080bb000626240358a52800702ec3758071008a00bc0468003009e0a7454f800106321c0452983b707721ea401e957106ca1dd42e1807107d60f6c03c81cb176502ee0468001013b01d41898002811b000c1898da080e35454001402f80060c4c01740458822000a017c14b011a0002001c003000202740ca8003000200bc20683b1008900be00080710da602740018137005e0b3c05897671c321d8c34395d32bae065c29882b10c0a2542038c09d000600040ca809d018e0ba4309809d00060004a0685110c060f8c03880b10da61a1c27c80bb01a2103c11287630e1229bc1b080e7077617a40668e1f05a2382a066c0cd0df2390a068c6130002102445b856b0c5502ee000840d058a22da038c071013b027420a8315013a103c18d8003000255dc36e83b106521c2c466409d8ca2000c00082e9013a1b7405d876b06521c341b48363261a000c00082ad0026002c13d8297038e100c2a5893081770c6c18a8003075d027618d809c811b023415595f2811b0aac880402f805e1944000808d062a063417c84cb013b000c0ad408d805e194404e86c50e0e1c0404691f709da0dea04ec02f00060272017c003005e0bb417980b1000209bc3b389a9163d00be0018001018e02ec017861903d21b4c16781691c321324372402f818e02ec123802f00021b4c18a800307de0b3c70881691c3202c4264826f0e0a104c32187632bfe09ec14b840f0d9208c4293946928c5031e000976700e102ee00180e2813b000418d82eb05e6063417c4045832e0f6408782f3008a0342038c00100060b3a017c00103f603c2012c7d90fbe1ecc2164003805e0004bb384cb000200bc072802505d2097c0018409005e184c13e831505160fac12180012ece180c27c862b056a1cec2b785710d42107a012c003081200bc0008d492ece0094268965e804b000c1f38001005e352438c81ed00e20f1c34880b32ece1024144828b056a157c2bf857d026a396c0ea87df0236009431e901a80e3000c01780011a92102418a87f30f8a597a017c003005e01ae20480011f120b5415f90af059641b2017c003005e01ac30986030002294c36987bf082501ae00183eb005e0f6c1218001053a0fa412f817100d603bc04e83d7171e01c49e3870102522e3204ec29d04be090c000819100e21c0409485c480e30be4529406b882a3b5c001403d94a61b4c29886050bd203ac1648e02805f19440b84003a9fa0abc0388001005e00f402780bb053a097c206813504fa000c1df8989081e27cc97084bd04ba090c03585e7083e1b2c06a823127be15cc0508153013a031c1998fbc81ab103417a800104160b0c38d8153013a5ccc199953512f901ae0388001005e00f402780bb053a103409a82890516000c1df8989081e27cc970825d04be090c38b950d07861b8c11884430586068c03589190a52517c71c4071800200bc01e804f017601c415740bba5c20efc3f7880e80e300bc01e829d0002103413e8289009e0efc4c484bd02a6027403881e9038a1b2c37c80839f7a400c0898f5680e3000401e802f053a103413e804f077e262412f8153013a0acc97089f309a610940018135061e0a24145840f04ba0cdc12183fd04625ccc0d983ad1156217c03882a1017624640d183010586020c45090db1e96442402b8304817701e40738ed9176101c60ab817d1d7a039a01ec2af000201c4472803d2ecd01c6023824301c21fcc3e2403d9a9201c400081ef007a000438a80470d32090ca1e80e1077e00bc144840f046202eca3184c50ade51a430483592ab502ee3f7943d077e00041c386df0dce082c1ad854f01761064b99403da87a000427b871504de011c34c824301c21fcc2f183bf0ee200bc0fb8217043a08842bd8159007a1a44b0a835909ca0a6405d81bb0582020c0db969880e3000412180471a9203843f785e3287a0efc0388217044232e42bd873b067a097c1a793df04fa107c2c185850d4101c60238243000203843f987ef0e760d3c207802f077e0004118852700e2358c8d4854b01ce1df443640718512090c16683552e5500be000861305d201c41f1825f04ba12f4207840d04560894001828b005e0cf46a487192ece0efca1e81ed0a160d64348872914de039c42984f90e760cbc06a8428805f0ba4207822b044a00bc30f825d0002097c085840d09fe13e422487210306) (ReplayFast.packedGroup 6 0x112e0888520889304447514419822210621f5c1110a49041e0888106821304440844235822208d2068c11101a108be088822e81d70fac07543e987d203aa197c32f01d5026e04d80ea81bb037407544478a2a03aa222c51301d510ee27e80ea886f142407544358a0e03aa098c13101d504f609e80ea8287050c075413b827603aa099c13301d504fe09f80ea88631474075412d825a03aa0a0c14101d504e609c80ea812302440754223844603aa184c30901d5021e04380ea81fb03f407540ff81fe03aa06bc0d701d5086e10d80ea862f0c5c075442b8bf650a2180c3b1060110a6123845e826f17f409b42bd8f020af21c6c3f30719108e2e7881c82cb31dc0b2441d848e16ca011c02100450dd62c88374812b00dc04a439d80920e7220cc4630a4d105623184448823118c225440f88c6111a071c43b01c5103627b80e288131404071440388fe038a1fec48101c50fee21a80e287df10dc07143eb8a1e038a1f4c50301c50f9e23d80e287c711dc07143d98d8e038a1e9c6c301c5025e04b80e287871ae407143bf8d82038a1ddc47d01c50cae24380e2863f168407142e988b2038a162c45701c50afe2d680e284df09bc1e88bc884bb09741e88afe847308e41e88bca84431eb411042778fd209da13ec27d07a2267a150c31f04fd09b615083d113910046122801083f7028c9c441c18656135a0d4c39f1daa064c41640fb9da2101475f40cf880a3eb47a680cf21cd025618283d1036e076c0d4807102d21fbc04a80fb02b60f5cb30891b021a4da41ed801f07a209fca0485850056246207dccdd012b0f5c0d483d100e206dc30d816903964c541ed8a6d046609fc2f99165012a056c94794d502ae1dd40e080fa812b095c2d187910f620ba42508095061202f20d4c5f307a20f5c0d4815b0b2a598448d891d123e495c4b6891304da0abc96d819507aa533c0fd87750e5909b60d4815b2cc2247c94683b907ae186c1e883d503f609b40e582c514da063c07582bf0a02038c31a881884db186c13641a997aa0c120aac1a902a90ee61e881b6833b1f0c24193c702ae0f6c0ce43b7888609d420d43b58d92038a1d9c0e30a3203aa1d7c51701c505b600a816c8133026407543ad82da30aa1d4cfb11ea23fca08fc11f055d0e5e1ab82f0872b2cac1cb8be4840b08141ca432986523cc21d2c4c32cf50e7626291d0873744c47ab846b22590e56103820908390e1619281b0856b01cc0a2426d82fa0ad2114c22901d507de0c781f703660b14075899d0c1a0eac13682bf14d906e6946846f284606e21b8cf931ebe57147c5436f9e724a2483d426584ca0bca1b6c5af01c5064620b841f0321083e21684ed041d0dae5038f3a838b2dfc1e881c486cb1aac0ad435b883e0ab2155c2ab0329024e40280e28057024c01543599e423fdc2358ffe85872ea41e88146823f047c1e882c286ab122c071434f8a1a038a1a5c2f30cea0c820a2c14513ca03aa19ec05706671a24a5141e78342079a198c40521150cbe28d80e283cf069c0f343299f9e044c7bf432185e65794175431ba592452218cc45501c50c5635186ab2eca038a189c05b02b50c46355830f89fe038a182c3d505e10c0e2d380e286030aa41538330848309041e88b8485f3186c9a5815702fa120c5c942e98f621cc4399842d09410a7e157861d02b5089657e83d10449033e14f80ce85bf3c940f742d58f320232000c001070909460008250812b000404a42d180021ffa167c00107350b3600089dc8597000444b42c980023f5a162c0010fa10b0e0008cc08583000447b42bf800235a215ac00118f10836000820c8567000421142b180022942156c0011ba50aae000862c846b000411a42a1800228a214ec001144909fe0008a2684670004119422f800208ba13ec001136509de0008d5a84df00046a8426d80022f62133c0011ae109760008b628483000462942398002354a118c0011af508ae0008b64844b00045b0422180022da210ec00117b9085e0008bd6840300045f041fb800233120f7c00119d1078e0008cee8397000459b41c5800231120ddc00118a906de0008c24836300041fd4195800233d20c8c32d1051053e0a792ce82db068c2534147800233aa04dc09b01c500a6847802920ae0d1c178402980520d24178402980020ae480c8185115e1f5c02595291856051c0a8908504820ce40b696530ffe23bc6998a47186e165c2f9916f262a29b411f802906da01540528da882e310b44bb407594a601d44c4957882d30004401409f813e038a05cc5010171056e775810e82b3142c071415383d20fcc936414bad0e4c0209bc0c92d0e109c474916c826b3c5c7e8846b1fa504a612b829a8237046c077c0011a9603ba08dc0011dd62092085c8d9264d03be40883a304fd036e35582fb0b3201fc1d581e30ff2237a05cc10b01b6011408d8aa525b6000408580db008a046c07783d11732038c5798ba100fe53cc9f08bab1b96180405c411ba81e00045658b9900b60fdc0f485850aee1ef49ef80ed021e2e8c00087ef01c6335c7778b37261e215442d8ceb109229c48c38ce8821f0004679410b81b600043dc8e7881b7036c688800101b600dc5d18001006e0fdc8b28e070e36038c0779661124225246ba8dca81b7036c000826681b7043c00083d1079a1ffc1e7861b0fde)) (q (ReplayFast.packedGroup 6 0x324037803707a2043c2828511061604dc0b0815702d233f4a41826682d300dc288806f03b60f4445181ee826f00dc288850507a208ac112813704b9058612b85892c360a6c17982ed01620982087c0cd02b60f441578557155207bc066815b055e058403781db07a20b0c43780f3021e06520b0c4f9006d039e064819c819b03340648161006e16a41e881cb00e206943da8b751b0a227419280e70c22343c1db416187a20ac413e40cd806e016c1e893230329032603781b302c212940b4818907a2001c0db816900de058406485fd006e076c0c780cd27fe055c42c929a819b01bc00381b3045e00dc300859f02c205a4066807f02de06ec15780c9094a056c0da8865108e095c9778f9502ae0bd44928ac50bd6012436841bb806e0f44282952904cd05be0378007006e0f44a649529037505a601b806f000e058418783d1075e0abc0db94bd0585058601b83d102d205840ad806f0186183401b83d1058613e40f74161800e00dc1e8816f05be144427c82af058606dc01b806f00b60f440ed899910de055c0b093ff046105be01b83d102d305640f7410fa5b601c2062ce09041d030e00383b880df00dc22283d103de00dc21883b3086a0abc37b85ff000e00dc1e881b7058601bc247845100b6056c55485990d563bec24492450e36180421288db158a399c0e581570eea591cacb8070811f14141574007800e00dc111844508620ecc21a82af006e0f440f782c300de016c0ad8efb0e360782037c2c3055e0f440f8819480b30a84615400782de0f440f7810f00b2001c0378557006e0f440ca8a77061e0b0a02cc00702de155c61e8036800f05bc16f806f021e023c1e881bd04da0a74038819302d206543d5860f0b22058406485f90a561bdc3f28b970ef21e0c02c85c703ba077c061882724ae243447694030d164a3438e80071f0d01663f2860f0b2217e42959739018a218442b897911ae172c7c38059280505a601b805b0fce056a037c16f02d201bc0c4c3d10396122406681ee80df01bc3ba816f02d2023c01b859f0c0249e47338157084a0f440e5807103de064c9fd8dd680df05bc0b4810f011e07a403783d103de00dc300859f0e82184c64a86f703121e4489c406f82de05a40478d9307a2072c244816107a2072c038848900fe01ba0b7c10f03c605a4047803709f205ba0c4c18902b5078e0ac8036837b05a40cec3d1039506261e881cb27c201c20b7c03707a2072c03882c302de016c9f0815a82df0f442df819482d300dcb2c83d103de032408785fd034200dc10f81690586123c41388e9296e2e640ca41698542068401b821f0b5652ec19180c103a230aa087c2af006e043c10f95290342144428283d103de0b0c24480c902d2056c8af80731a7a0eba0b4c0370a0a0b0c1e8851103de306c1d7410f806e0abc288808f07a2043c0ad816902de480c7338157084a072c0f781bd00e105be2ff808f0eea00dc300859f0a2214141e881cb03de01c416181930192123c1d187a5243e485447684ae82d3056c04783d10aae072c3f3807082cf0074007862f0619043e04782af006e16a435983d70e71023e63b85ff02b6043c1e881cb0b3a059c244816125ba1df4480917b120a1dcc5b8815324ae256c4b881950fc64fa4a6787fd0f461c6c14082af0dd62cc40474167806e14cc3b9872c821f4d0c01b4095818230aa03cc36d013e074a01bc3d103c602541e880c7036e078c3058037039614ac2c5914d1236247c4898ab105e201e42b9836d0b62059c0b7810e80f30f440f180c7036e01e401b81cb031205a40ed8ab105e20f4403888690fde0f6c15083d7003e00aa0c4c3d103c6031c03c914d123a45ec01b81cb013208d49188157125659743ba89f902b501e61e880c703c6453448f89131236162c295860b006e072c0db80790ae60db42d8810f03120bc40b3816f8efa14f40b78e9f00e105be0cd87a527ca24320b3c3d103c6031c0db8037039616c4087818905e215cc8a6891b0a7206549f88071064a067203cc3d103c6031c0db80370396059c1ea82f100f206540b487e502de0be41ed8a0502b501e61e881e3018e0f5417883d7006e072c03c810f03ea120a03cc3d103c6031c1ea82f107ae45344908949036e076c01b81cb054201e43d882af047e24ac3ba87f924164b6c3f786a300e220543a5423f806e0f440e580c703eb055c11f416787a2078c04a83d1018e06dc0ed81e30be6188c48e886307ae45ec25280370396059c1788257015e0db404f823f02ae07d497780bf0612117c19783bf0641059e0b3930307ca4bbc0ad809b0b62162c2f9816707ca24ac29f83b50eea10941be858106a908fe12b81cd2696074c11a81a306122c7a01bc045036600dc11983d107ae06dc11f8095812a122211fc1db252e2474431816106ea5ce418480bf0be629b411f80ed05690aae3c982aa891b11241aa448b88d63e0a10bc4c30da1032e4568f89079e0f5c065821688ff19b4337847e890f0bb426782ea890b0f641574481816218ba0e8c173033e074223fd0af0ff242d2155c2ab036d0f4e1e982ae88fb02fc215447b8f7a185c458447790ba238cb0c446f8086103a231c511055d038607082ae88bf0c24094445b865e0aba22cc67b0821115e04c915e88ab0c2c157431f863e0fec2a643358ede0cd2088c1112dd1) (q (ReplayFast.packedGroup 6 0x68406b80fd8c32104c9ef40d7848e034429882350c3202dc10385e927c61fbc649840b18560c2c13a404380860984012800101a2071c46a867b0da209840218217098a092c25b84c1004a000406881c7046a186446a819708b214c49f1400184c20554167815504c2000402480430ec2035c18b829a81af0984000804902aa1d84021800901ae08e4012844b0c2a03f418582f3028a027414a86771f52068420a924b0b4a0b1a07ec10506160512000c15501fa00040ad80d704720094130821705a21b4433d8341081e14c49c08217048e0c5c21b82f3130a04e414a83b1042a07dc2d281cf290a47840278c2a83ef0c5c7408045036e07dc0e541558002056c15786ab04720094130842511aa04fe3ba9491123e04ceac5804481fb035c0128261027e0124125831d01f9000606b8261000204fc024831d026504fe10b82ed049604fc262862e8267000401282610092092c07ec2eb0986112418440018472098400080fd0cf610543c8834d05e103f6130823911a900060008261059d0006154824701ae08e401282610002002402180fd026612dc2498441087e0c2420c810502aa07ac10786b7049107ae17896d520150556388839682670004024802504c2112418482f30cee0b1207ec001004a098407e8155026603fc249893e82ab010c0248309028903f60f4861900020aa41238239004a098422484c1096e110425986b70c320d341788361145e4f8a000c24701ae08e4012826102aa30ac000839901fa040c20c400184c2009411c815500020c041784001a042000419b92632b2a0d5a0aac37505960ec40f581552e9a0aac84c42cba0160bc4165836686eb10741d8938c84eb112420c81032901035e130800b042e09d406b432f86120bca180c2cb06d109d6180800b042e004c11c802504c202c422484c5049602dc182424984c20a5c1a6961504ea0bc41b480190cf60922182c2af065e0a3c182432f860a04448c28321a656056a182cfd91e76044c7c4430180160c02167c30b092508e6167823881af035c153824a8603085c13082f901ae0c5c17942f9842e0b4618580b0859f01342608547081d08e60268217004a08e416780b106161122167c04d04724e0410b826106120bcc09c829a84730fe40268217004a098426284b709260c2418584190c2a092c11c8e7327c508e6608869f05e102c613084930161085e33b821683df38046e681131c5106767dc8fff02263d5205dcfaf1fde044c7a74025804a0abc1858025055e10c4282851104c202c431f86d10012002c0248043021202a2058c2f305da01242404025884a02c405d84c3098a111427c8261049607bc3fd87f9048e0bd40ce815b019a0f3401282f10ce21adc154820e804b16a412383cd05e20aa4012419d8e821094355958726e2251c3a7871b023e03341549647059e08e40ce919d048210f421442cf8d56114443887a503690b2e3c8845883df1d040f786ab02b6016c08f8564846302dc02f810883df0bd43a8894d11c608c4039807f02fe31cc17f81f1200502ee05d81ef0cf610543ba804d084a00bc9ff815b2b0e23b44b8893705bd07be05d804d04c22344026871081770984368840f0c7619dc33d86010b3e49e405d824b019a0f34178817d054e0e3c16f86f702fe06d41cf911a81771b4433d840f0b3e180493c8677270202c417a8261084a02fc09f80bb03de1bdc25888f3109639f4178817d1f2a072a05dc6410c7618e41e682f1218e02ec1b240b18e82098424982c50cee19c417982ed009202c43178435057604e414a936509590b16368804906410b0637b82de857704f40a182f30cee0c8215ac033056349c4069429d80fe05fa140c443083509f625f82a706020fd41c84205846a186410285e884db17340c5426784e609d4221818b08360e0c11e426184ae00ba128c409055d08fe18b82ae846311c42aa8474822f0ebc15740cf9fda045c7a64007800e033a115c0071b7d08960039156843b001c1bb4163800e058a100c00704a107e600382ba83eb001c16741f1800e227a0f1c0070595077e003847283bb001c70a41db800e0b020dec00720e106ee00391f081a7001c06941b5800e2e820cec00717e9063e0038bfa8313001c4ec417f800e2bca0b7c007160505a60038c0082cf001c5d94161800e2eaa0a5c00716f504de1da82968253112415f83b506aa1f843ee410fa236445c3a1911c81ef0c2c12d82f2805f001c16883cd005d032600380c881cf001c168818501a2402a066c007005d032617d802e8187001c10e8bdb01ee0802023c2c507860d52003c007060900de023862e800f0f5c01b800701860562003c0070186032407383d900df027c09440078186039c04f82af006e0c0c187806f000e0f440db81ef0586520c4fa91748193043c066800707a20b7c06481b6821f030c0f140cd806e030c18740c985ea01bc0a582c281870324037803707a2033430080c3021e0a040e58c4f11b605f4bb1815b084a1dd4ac388ed12e224dc0f7881900e203cc27c82c2821f033406483d1021e039c066803727fe056c09b82af24061dd456284252b0e25c447689370b3e095c1e8889d0eda07bc0bf8487054e0eb209bc0cd006e480c3c58ac50b3e1804492825700de1444368816703f225a427186b50535043e0be81ca819b001c1e881b7019a) (ReplayFast.packedGroup 6 0x36013843b088e022c13582470c2e010c00680cd079e037417987ef054e012c0a2829500f60784ad2404b810e02442218c2b0a6e15b2013c043001a111c15780eb0642022c0218447055e012c12b825f004e1be41a19076809701d422382af01e2096412d804b0f62090c021800d04fa07d483790890e92422a03ac7ef05e2012c30b8043088a130c265867900ea051409280410d0a02642b693a91d0a01140b08163286502669b6862080eb04b42618043001a0dac075404b8f62090c30b8043001a03ac04c915f06fa0fc42d880c1039a067c1fc869500960d7c2db818718560c243f78145141a02d42b6404380ea010c1304075801a05040a1829a808704f4223814300e9003605180dd0d46111c1578445087603ac00686eb0cda1a14021809d061a0114ac5892112921d2c08c811e813b1bac35182af05ea0272006c0a30612028c06e82f304ae111c21d80a301ba0a1c73082f3001a000473f80eb01623a1417982f1050e3984a37808d023e5b5c52a911c81630bc43398128801b028c00080dd1cfe10ec22380eb016219cc06282871cc2039c178800d0253056cabe877f2466174408f913a801b028c21d844700961adc4d88e610ce6090ca37826d023e0adc0c28a4f030e3c14154819f0019039e05182570161031605183088163028c06e832e81471a8c22382af01d6111401386f9013b1d444a687270265022e00f8308809b0f3417882a90189010e34789ac804f0bdc066401f879e033200cc9e911a9003627686b71a760ed4a43835d1cad002615384430795000600c8001001a0ebc15781590012007c01382c1215d009e1d783b3061e0564313822f004e53b408f82af058244da013d4ed0e75007e000800d02b204e40e782e70cee0024000800d075e0ecc00c830f02b2184c1fe801f0c4e08bc37582af01920a841618027023e059c3a68f591f7e250c089944c804f158c10491ca803f1bac0e78001001a0ebc1d9830f07fa42cc103811f03c20bfa004c1cf000200341d9830f07fa14c400f800d00020ebc2f085350a620ecc187815908060ff4130804300b638c418391d1073a1e54004800b004e092c41f842302124d940aa8841067a022a021c11f0e763c0a00fc2e7074a0024005810903dd0066006800107660c3c1d7815908060f8c1fe83bb04c200640ad8c73052e0bfc0f8801f0b0a06940d1938b203a047c803401f855e074c02687e111ce007c1789763074a474418382272351007e1a383531fd50066309805b023e1cec63982ff03e2078c7f88e2303620acc6e7400d80020984021800d01620c2c00c8045019a007c11a81a107fa0eec0e982a1046a18641f183bb084a055c0268ebd02c214c41fd817d0a9205d41f582f10b1e4bcc04e401f808a0ff41dd9497003e0abc1f184250092056c0e6945d02ae04a475e83fb02c1012646181b4803f0f6c91382028033033400f800107fa100c13082970086034400680b106160abc00c90871e624254849904f0e860d1c84b82f100f63f3c1948055098a0b6437b8ae724de0e7c13740198086034400680b1061601241fa80190c2a028c08f8e6a8093007c00083fd0806098414b82690086034400680b105ea038c826840703ca012445e82c905e2229419f837881c705fc1cf81b4809303447a69089209a422c20381e50cb235f445e88bf02de0b2443f88a50326240c48a83810d61006600083fd0806098414b804307c60eec1c483830716161c29b853101ce263400c401f80020ff42018261052e010c00680b10616033406883db1126038c10182730f2645a41f183bb2c8e1fbc03d801f08f601241ff8f2e840732dc0a540e387b64554a6e8579130a092c20e804d01c60fbc1a684e905e20d8430393e283cb0c6c0bf41559bea37040898e1e815320ec23081130499027619b83950ac1003600086eb00860ff40f2844d074a0024005800d020a083c054400d8986079491e83a5089a00040aa840907fa185433b86eb0086100c1f183bb04c200340d080d1013a42a479d9057040e0b6c277906d040642ca006c2150b0e003436b86972ab216e210ace4b1d120d4473982f116ea0342006c00d042a2dd49a582f1066a408210ac0d1013a42a479d905721660b6c101906c83cb19dc00081550812130c1f181e50e1e1b5cb84420f846a081e3928f3b02263f620f2c00107fa100c0aa84090086098426180e303ca0a5a0fbc23520ae1c9483690b320ba108479d41e58c2a19dc130824500d2081c0fb80b51856079408242078a8a151c46a41f78a62472a0e7c00108060ff40cbc26105350556021826100020ff420184c307d61d7c14d413fa246449c3a19124827319dc4e540d7823e42ca021c00107fa098420183090535000613080010086050c24982bb04c20004021813d028605043b0829a8087000401282610086035c09c821701620c2c11a84110c82103c3388459083204fc2778b2f070d04fe20c8217098a092c25b84c1046a1864068813f0b1e14dc44e93e311b904fe15794630b020df40ad86ab033904e613081390926013402180250002034411a81a1084a0c2c157946102b62354355813e8273012406b80250892105431f80f681af010c012800101a208d40d085a501ae01340e940d7804a035c17c844881af085c0588001004a098426284c1096e092c29880d1046a)))) (q (q (ReplayFast.packedGroup 6 0x3427c804122ca51bc106802680830abc1258041021e1cd44cd80c707fe04fa020c24b055e00049ad839b019a1d0c07590a88077002400b801f0c8a096c12582f30c723834000800d0d020a3c1df847f046e459401d84f901d6031a01dc0b10831005e00f80010012191461c8fd5001a005c179804d0076180c0ac84f90c7207ec02080c503e2033459083cd023e0bc46dc829e8077007c0048645002e0bcc006803b008319bc14780a88077007c0048645002e0134006804101a2000473f803b081a027c1b6830701ce59941aa403b803e000400b80090c8a1a04026800d008203447ea82af1cfe129420c849902ba00ec9fe837b09ea1ec41c3403b82b61e643558337219a3ee47ff91292b5200ec051404d803e002432280f68083007c0008017094a428c04e8f8880370f3406340178012007c12d4009801a01340208009081a006a004c07d09f60abc0048041009a01dc00f8001001a019c2778105002e017c03483ed00ea021c73f824b055242bc379905702be42cc79d905d03c61a348fe9099076204ba043c00d07da1bac16d81f680cf01f427d82af009a007c000806700ea02dc16d80dd010e3dd47ae8f7905463ddc141828509163c32043c00d094a00d404c90491f8e021c053828301a6273c8234099806a19ac11d81f910fa3f2441e809881bb00342528fd11f024144832811303f23ccc354828f213502de03e84fb00ce01d4026801f000212947c480b71fa2427482880a5056a0b4a05bc04d003e129404ec03520ae3f64051823a80eb007c00082e505ae39fc7ea807480fb0104026800d00370bfc0f88fd88013010400f800d0026002c00d801d093a01f417f800880fb00740058013009a007c00084a509f6110c153806700ea39fc17290a31f12415c04e906c80eb13ec30a8067009a007c0ae83c700ea092c12b96d7056e406c1784075809a007c00084a505ca15b46ec8e5f1d520274727406780ce0032020c04d003e00040068041081a13ec03e80750026002c00e81011d9a079c16d8a0d2ae20c1203ac0750082003403e840d009a007c00084a521463e241b58f3b051601fc0899057211e3f643358347020607e4178906d02fe091c07880dc80eb010427d807d055e1034026801f00021294144828f21463e2403a90a920ae00d416d8439215e21f43a1883d2166034c27780a51fb1025e490946b008901f6006804109f6019e15780c9009a41f2020c04d001a010415780c920fa01040268077003e003407a807d2496019c125896504ae047c39d81f52239019e006801f00ee0134020809705ae02dc03380e680fb007c03e82db12c9025e04b800d00ee013402080f50832007c000939f0ae6160c0d68355076a046c7974097801a01dc02680410832007c000832b07ce025c144810702163f5461c824b0422091c2c282a70ab1042e0268289020e229c03e4107801a08c4125896500f90106026801f000200341a786831faa0c2c179828707da08c40209253042206ac08840f5834210641b6809f03a903c60178173039903761918c2a80fb01dc00f800d0d060abc07380c905ca01f2033d2b1114e019c08440d7803e000400684a505fe07c47e3873f1fa101f608f976a809b007c00680dd055e032403e8077018e035c02680e70dd6131c25c8685081a03c40ad85990d565c5c02240f1855e031c06b80c9046a1864068820b0b7203c43519719059a07a425940f186f64ff427684f5041a55ea026c01f00023f5473f80dd001a01f403b80d101ae092c073840d01d605740e388d50292082c02640eb848e08d40688001079a0bc444e82a718ea30ac2c7845d04ea5ad48be40e7803e000400684a5023e106439d912f0e7e434a06ec077001a007c34180c706160bcc06bc2572ca9031e0638234816b03d4022407d801a01dc11a807d041a55ec001407d801a01dc597823480ef007c000800d0a22056427c82af00fa01dc058805b02b61aac05a819d2afa190c324868f023102d62888159001a007c00084f900fa01dc058846905fd02c615780c9023e1cec7df935b1eb244bc08986a300fe119c803882b05fe087c12e407780fa02c40ac800d00ee01fc28882af09f2007c00084a5019a02d408f873b01ae22ec84f40d7819a03243a7894302ce5f940bf8f71036902d602d815b00ba05fcb2c814a816301f40588f4d019a016c0ad83ab00ba0e9c1d082f107fe3cc40bf922b07ee0712058c51109f2047c79b407d8162007c34286eb00e6144415784f902b2180c000800d0192035c05a807d02b6166435588df0ea2051c12e894d075611da06bc2af019256848de81c703e20bfcbcb876d1fd201f4172814911a902c6058801f0002180ca50851109f2056400680d7011246f408381f1018902c60ac800d01ae180c00f800109a6126c73f851109f202c206bc28d051e0bca058c0b5055e032405880cd00fa056c35583cd222e0bc40a98d4a80fb016c2d484ed023e1cec03e9102818b0abc7ff80c50d560c4c39d40b1845e07c4058862b1ffe16a41b240c5a0063ffc3a19006816b005c00781108163017c088800b020d028e05282b0813b19ac0fc4099814a034a048cf1d1fca11ac7f340879e523f1c0898f7480eb42a482b906d1f121aa40fc404b88d63c52021c147008a042cac5402786420aba006c043088e10ec006873b01ad) (q (ReplayFast.packedGroup 6 0x56c00b80d90046004415c82f10efe006c85a82190f31006e00882f100360032008c023036600440108009003e056c00b84cb099202fc06f80d9025e003425288db02e65e040288c2b00a602240d18041046a00e43ba81db0efa1fe441d82fb031e44b445d97168073055c05a8039064a0e32020c1d5215e0db43fc8321008242d2011c0110042002400f815b002e055c265812f001a129406890af21461fec3fc90b500460bc412b90570e7e10cc1908539008311fc51d811480470f3402293b503950086011812f0042098c15c837f0b4614c400b80110012007c26480d9001a05d40bd82191482068c11a80410c3204a40fe81e92305008e004801f025e008413182f105720dfc3c3895d002e055c26480df03024ea41e6852d008a072c2f886230b2e247c946950900e2099c0114021802e0044004801f01be04bc0068043046a01340c2814f2ade060c12b814d0d4a1e3c027811100421f541b5404f801a08d420680d6804314dc010800d00121324278811e809b01340068009003e010c11a801702ae037c06c85b10182013c0b99654809f30ac0de82cd2b4e1e02026c00d0012007c0218235002e055c06f80d9025e09fc0228489125650cc3ba82f104ae01ac35285b10129010e00b815700220034026827f008a1224a1982f10192010a026d655002e055c02682cd0f02569c0c4404d801a004417d804502c2010e004801f0be202fc00694cb0c46249c425812100aa01cc490894904ae005c0ab801101be036409784a51d7a24ac3ba806b0d4a06cc2d88c2b117601043a7871b025101061da82e906a9005e0088009003e132405f80df01b204bc006801701a208d4bcb81a10082518403980450be2188c493884b01920482020c76d02b6010417887990efe1584822825b06920f3400180c28083056cbc081a10e221dd40208045091217c4311891b123a247c92b896d1226533c0ca81c100e20f2403c40418e221dd40b2803982b65e0402282fb02b617c4bc381ff01da08b42368b2f04ed005e021800d0012007c0208011099604bc01c801705b20b8c85790a320da415c376823b10ea223402682a5130602ac7ec40398022002400f84cb025e129485790a320321bb4379873f007210bc82b88c905ba22348a2906c809b0a7479d40438012007c06f80d90086067c0d1876d1855010e00484c9025e5e5c00f8011039a027c9358321051a11fc2c481eb11a9010602081cd0012007c06f80d90eda136c004801f001a010400b82e305ea132405f80df01b20d341788f3b0086103418f939f024e0a5c09b91a0808701fc0b785f1299603b41cc4041802e0bd400480bf001a01cc0908849012d005e008800d019241f2008c009003e132c06c800d00ea11540e180170082010c00882f1039a0864527955b033e457c0ad87990efe04241b740118086010400b80090996007c22a81c300ea132406f80d9025e003411a861909b6004414d8291136e013403081c900c611e43cb82708023007c004825b01be132c22a81c301b2003411a80430082005c264812f009e01342d881990532002400f80df0996070c06c84db025e0dfc3c38010809f26dc11a84db0c320bc403081c900c609c40bd87691ac6013c6a683930402033c87a406385e2056c3bf8de50f32443419c911e80c30bc4bcb82d480870104004801f002e0bc42658455038612ec26480df01b204bc0068089185614dc0218235038e0814bcb938d077a1dc417696cb0119010e0208009003e036426580df002e132409784550386022461582f10086096c16e806102b61dfc03197970f32406a031c21902a21e6413c908280c311540e18c2b033e16c4935821902a20184140404386760d32020c00d01a200a400bc0090996007c22a81c3022601d406f80d9025e0034252833704ae005c06880410086018c615810901a2069c0f8813480c70a54068806900da04d49cf81f08087019c8579057049e42ca020c009003e003400b80d101be01d422a8257022601cc088806305261a8c44d8042802f007c22a80090996070c06c802b0012007c06f84cb08aa070c06c800d024608d426d84c9025e236c12b826b09760a6c35380e1002e01048d08173106e062c29a80fc8247007c22a80090996070c03a80df01b2003409182ff2a92007c00480d9099611540e1802a8247115409f8123021201a4353413f83ce0224aa4413982a606d2099c2211b160972097c01f000103163a080c482531d0413a41258e82112208fc7410831046e3a083ea82331d0408f41158e8255f2089c34f055d043e3a0848c821710c4157410793fe0aba081c741069502e605c82ae80f71d0403d4101822a0aba07bc7410f4d03d63a089ac81e31d0432a40eb99460aba073c74103bd03763a096b481a71d0437e40c78e820e1a05bc741111102c63a085b881531d048e540a78e82137a051c741265902763a0960881331d04af040878e8256da03ec7410e2501de3a0936480eb13ec15740678eb20aba02fc72f055d013636282ae80831ad4157403b8e821cda013c63f055d005e35e82ae8013013400b801f0012191431c800d04b6092c706802702b2103417f8b3b01cd009e004803b0cde005c00f864504b6092c31c8e0d00020034013823105fe4d6c59d811e804f002401d866f002e007c322825b049618e470680011cfe) (ReplayFast.packedGroup 6 0x5fc1e7872d01ca1e440b040158006016c0bf83cf0086595400a8021129e2314071840707b655ec00b92e1287a0cb41548d3b222d005e001804302fe016c00a8021129e231407184072caa0f6c02d90f5223601c40f1801703d2184c88d8db90119005602180a300820bbc05c40038006034402283cf019e0024000831906da027c049835502b61a8c2ca9661123e244c6d581b5079e000400180d100120db40678319013e0d5400a823503421864049828b0d46010c022815b2cc224844a480250e36283c48f89130b2a02c43758029074e0bc41938b750196092c123858f035e30aa014c7cf1da235aa00ac009019e0c640018235079e0004068836d013e0d543518043008a0684049815b2cc224844a480250e36283c48f89130b2a02c437583bf008e005406182f1074e062c3e580290eea1b6a061c25716ea032c1794029808a010c351815b0b2a02c4b30891f122636ac02080b880070024014836d0006027ca2c4003808a0024014836d019e0c641e78001013e525c1aa8203076a000c0ad4029879e002400080cf06320354014966702b500a685187c3057e0ed406190a905060a24014905d20ae0cdc074951904a90356021907c81270ed404f83cf0093033c00083190125000e024800280130024092800281a70c4400140cf8006002408d40cb801218ba064c00908dd031e08c8002818b045400140c38012043c00140b9801209ba05bc0030012040a05ac315000501ee03d8002810b021400140b1ae2e000a057c003001203da055c0f5000502a600480f10005029e40b8002814700240738002814303e4001409d80123bd2032c0650005026e06e8002813300240698002812f031c0014095816e000a047c0b10005023600180090151021ebe6800280ff2aa4001407d8006002405340798012028c0014077ae52000a03ac00929d901c60018009013901b60018009013101ae00480870005019e93f800280c74e74001406180060024ae5405f8006002403e4059a55e000a029c9370005014603b8002809f56ac001404d8e8e000a021c2fb0005010637b8002807700248f7800280731d3400140378012181a013c6ab000500963a7800280431d44001401b8076000a006c3f324dd000e0668009001a011400181670042009410f817f00360404300811700fe166c2cf82df011e0b0c24781a9036a009c07692f2804f006c03f93c511f223fc0dc884b080a5a22012c00905be006c0068045011e0b0c00181670f26052c47d81168043002416f801b019654a4000816125ea045a00bc5df0bc20f1200ac00905da00dc143400d8012003400182df196a059a006c1b52caa00340ad83cf064a095c98683610eea1e440ab892b02c100360018167001a00541d382f107564f1c1ed83e124de125c9598325029609cc1b0817f035a0c9c0bc8568801b002400a83a705e20e84001800d04de09dc9f9891d22f60f3c12b8025015e08b40be8369278e1dd406a4015802a258c393946a802b005c01193f31236495c00a8ed50369005e1e7801700421dfc12b82f080431dd43bf930d05e1005e2ca800329c2059a00ac1670007002401382a10042006c59781bf12ca0fdc59d80030dfe5024153805f021221cc00a862f002e3bfa013c0cd079e1152012c455090a01ba010c14b25b606d400492db00420334101801b046a032c00090a31cea39c43f7819b008a5014161825101d6164c0ad802527e60b7a012c7a51236247c48984651b55008600d808f00b64b6c0f882ff02b63f640478021079a0f3c17882c3003608bc04782ff03e2052c004801b022e189c01280f31fee236c11240218036023c0db814700e203cc08b401b819a006c11f889a8037033400d802102b6009c10d803903c64f1c0b38039804e086c00d802102b6052c0b5802fa5b606d2013c00905be009c00d861b0466116cac5891b11ea00bc745947f01da1c6c5908166805f006c30d80270466059c05c82c2804f006c30d82330042056c01380ef08b61e8c011851f2b16247c946891b114a1e8c0bf81b51dee064c1ef834526a1009e004845b0036186c11992f301da03fc16f958b123623d474582c2804300840bf80270036086c08385f102ce188c0a595030369009e00d8021004605fc1e780272caa00c4855815728f20582013c23f01360f4c0cb402380120b7a010c00905be006c30d81b304664f3401180210036186c0d9823325e603fc1614021a292246c92b80208047006c30d91491236495c47a81b304664f3422d8e8b01da4bcc010c1b51daa059a00fc05b02cd006e0858044802f009c132401184460112006cd4b03960e8c03840098012056c00b801108c6056400680c900361c6c6ba894d10ba238c0668f2302fd006e006801109f2056423180170012006c0ad80cd02fe036c4708b3b0481006e064815b0d5604cc08c95ab220644cc03f828f1eb1002600b801108c613e4004801f099612ec06f812f001a16a402d80c9023256ac88182d905c600bc131889100d61e3c050842d083e1ba200bc02f0036004400b821f0012132409788db003e095c231815909f2132c05f800d094a032417f81f1018a400c7fb8fe1023a16243fc843306e6211200dc011002e087c23184f9001a016c17f81f1023256ac8034017801200442d5801f01be03640e880c100b100460108009003e))) (q (ReplayFast.packedGroup 6 0xf3c1848023019a010407d8001001b4404202911a8003008c066817f03d2186c00080070c320f3c036806b031a023411e803707b60f3417892250f424a840b340018046003430d80070f620fdc4b2927d0e36008c066804128d6028449086a30002252401c82f508021014032400d819a008c30d80070f6217ec02080430c4624844a4800e801300241da800c801f003c01c40138612226a007c71b24f9001e02280cd02b6001c0b5802f0079001e2fd804102b6555c2ca891d123e25b4489814b000e1ff43f180cd079a1f3409c82f0800f056c3be877f0eea010417880cd00060f3c007817f079e1dec3bf83ab2236423c0a0813d028604c47d690f51fda08ac003805f2191003e0b0817d04c22352006c0090091001600180cc800302a41708013009a005432f8005001e3efc0008fb5047621d443b8885112a57140068f9d1f62014404d869b07ea0fa4999804a801b100417e4005800a05040968fd8800b02a400086a3002e0d6405482e10026013400a8001002e006432f83e900a200347858f1b006608740028332801b197c6be802d10fa20cc006808100ae3d8200cc6a31e3e3fd47fd8f6503e6077200bc0a90026013402f82db0d46005c09890b2802b00540a0805f20ad0056009804d01520b8402f82db0d4600540008801002e006402884d51e8611ac4c38f911fba06ec0528055025500663518294802f4a0c14a40158026013405482e100be1a8c00083e9002a005c02880191e323cfc7878f3d006a22640dd40198d46261c00c8f5f1fb6114c7ee4019901620bc4188885107206ec1b84017809a432c7a08fdf1f2e00d4405962503750056054805f05b604c414a807b20a5004e054805f05b642fc05482e100260b6c00a8f1102823dea00ac0a905b6004c17080011f4a11acb8080551ec604c47bd40138152005405482db000202940098fe5026241ca009c0a5000a1a8c05482db0026000400b846b012204c479640178152017c16d83e92e023c74098829500a256947a381e1018d005632f821c8027197c054800f01520b6c09681411f95003e052821c801b275c10e400b8c2616a405796c112ed000e0068003079e0054b2a8257002e0064007800b0c76190c3258013083e062c1ad85e503da1ba401582e70036000463a401b801a0f3cb2a8257001e000c01180150026002c321863b0c96062c1ad81ed005617840ec85ab0c26010c00d81a302da074c0ab801d00ee05840a582c3111e4a1422e815b218206d200ec01502cd006e221835a802716ac009400b879e595412b800f001a000c2d5800b0027087c03e400b80360f3c00696550016004c33a871100065d8c12b83630cee01e431c800f0032005401185ab0f260e14891801d02e209ec14b809f038e282c0b0401d82b6034c0639126803759541e78257001a002c009867506c601e400b82e7002a000c0448c73052e1e4c1c280690751004e1e7965504ae003c00b800d002a008c02080030b56004c12582a7005631cc3c9808300360412009d655001a008c1e78019002e005402080030b560b6401081ed016602b42ad82ad0ba6009427a8001061e160446d8d8502b601fc0b0400b879e595412b800f0032005c00a802300820034001803b003a0b640108013001602b40c881d70ab6009606381f12001008601183cf2caa095c007800d002a0104001802b019631cc3a98793070a449200ed655001a008c01d889d079e095c0078017002a010400185ab04960a9c0158c730f26007461581050ea60ec405d401d8076006e0609125046e020a007c641003a003c123864f019600ec1254019802a0064324864f003500660118041002a0f3c04b806100861c6c0318945012a0034b2a80030032008420b868f2261008604b82570082190c154808f017e10ac3ba8213019607b4056855b06b500664b688eb012a025c027825700821a8c069815b189e0064321808f017e4d3c21540198bf6010420b82bd0d361dd414b80530ffa027c21387e502d1005e1e7965504ae003400a80230082000c0218017220602f488080970075005e1e78257018e005c35180d300de0a6c0ad8c4f019243ec0b04017879e095c02080211286251492b917b002e1dd423e80b6802f031c1e787112ec61cb40ab81b51daa05a42dd830e802b00340018b99079a0bc49158203079e095c02d815b0046010402180150f4a0e84043911b117a22fc460806d021a244c4a480590e3e008404f86a301a602d48b481f104f65c44009816d170d005600683cd05e248ac0da400d82fe0054001801f0019005602180150d460034b2a80230bf6010417787e5000616a41e7802500321dd43fe89731212005a00cc9770e221f743d98018804b315c0da401984ae0064ab7803f1c35005e0da80e502c10036b2a801702b60eac0218025223643d4038800d045e3c4a012c003002a056c013830307561a8c02181b5197600a42988601243e22fc4a3808700720f6c38d957b0046080c0b385fb004a01d44338b210eea12d2014c003002a009c18186a3013a00943be8160804b4544772895912b601cc475896d0ffa16f42e08253089e008c1aa842500a5005600183cf008605fc00a815b07561674b2a80170042019c4a387a51226323c3e581570eea1df440c92030459005602180150042005e0208022802b59544a2917b002a) (q (ReplayFast.packedGroup 4 0xf3c1e682f104ae033400083cf05e6000c1844001819a01b400380010156000c21a4001819a01b41e780010cf219d433683cd05e2001414d82930e5a4cca002c00f0199000601180cd001607640028007000217ec0a5801100ba056c02d8167086a1f9416180c71cd2029a008c0cd0002052c003822902fe0f34178801102ce0f0421a80c680230334000814b000e016cb23815b040606d4481817680170334002801100761b74327806d000e00041e7814b001608a40bf83cd05e2106c1ad832500b606d40ad83dd05ea095c09e82ea80170334000814b0dba1b64035800700ba056c02d85a9078a0ab415981b100161f7430085b480230334036800300461a8c003843507660b0c0628085003d003e001808a801303341989076800f008c003800f0f6240740098009004603340208011223610140668023079e010418491008013033401180070f6200041e78041008630a42d8837b0132440414780088027008c00387b1203a010400890ae801f00140078023000e001400980010465004e0668001002606c43349099222610140a190f6802703341e682f1019a4cdc4fc866f034a1ed48bc83cf00620c943c4817904ce1842008c18d00c1000600280010022003e06683cf0025000606680030046186c00380010436068422b4001819a) (ReplayFast.packedGroup 1 0x4002800700460334020800302760032003c023019a010400083cf00060c240044005819a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35871 : (runProg 6 (evenMask 217) (s35871,get4 s35871 0) p35871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3229,Z7167,(R u1 Z4 1)⟩,⟨(R Z749 u16 16),(R (R Z4314 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1627 30),(R Z5182 u78 78),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2356 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3498,(R Z7349 u16 16),(R Z164 u20 20)⟩,⟨(R u84 Z1019 84),Z4620,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 Z1876 104),(R (R Z5430 u23 23) u87 87),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2574,Z6320,Z2574,Z2574⟩⟩,⟨⟨Z341,Z3707,(R (R Z7684 u64 64) u128 128),Z341⟩,⟨(R (R Z1224 u20 20) u23 23),(R Z4915 u78 78),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u104 Z2081 104),(R (R Z5563 u23 23) u87 87),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2763,(R (R Z6705 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z506 u78 78),Z3886,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1385,(R Z5064 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2238 107),Z5785,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2962,(R Z6925 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,(R (R Z7201 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z811,(R (R Z4375 u23 23) u87 87),Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5222 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6156,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3559,(R Z7381 u16 16),Z189⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z4751 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 Z1931 109),Z5478,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z6424,Z2626,Z2626⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3761,Z7799,(R (R Z379 u16 16) u40 40)⟩,⟨Z1278,Z4954,Z1278,Z1278⟩,⟨(R u104 Z2097 104),Z5589,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2795,(R (R Z6747 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z545 107),(R Z4052 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1420,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z5906,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z6967,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R (R Z7289 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4420 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1776,Z5244,Z1776,Z1776⟩,⟨(R u113 Z2510 113),Z6216,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z249,Z3617,Z7442,Z249⟩,⟨(R u30 Z1104 30),Z4809,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u104 Z1980 104),Z5507,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u84 Z2670 84),(R (R Z6492 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u104 Z397 104),Z3823,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u30 Z1313 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2178,Z5625,Z2178,Z2178⟩,⟨Z2840,Z6790,Z2840,Z2840⟩⟩,⟨⟨(R Z591 u16 16),Z4120,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5124 u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2307 45),Z6014,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3047,(R (R Z7036 u64 64) u128 128),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R Z7321 u16 16),(R u65 Z116 65)⟩,⟨(R u84 Z925 84),Z4554,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1833,Z5299,Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6268 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3656,(R (R Z7566 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1131,Z4844,Z1131,Z1131⟩,⟨(R Z2018 u40 40),(R (R Z5528 u23 23) u87 87),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u113 Z2719 113),Z6648,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z3862,Z472,Z472⟩,⟨(R (R Z1354 u92 92) u94 94),Z5013,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2221 43),Z5695,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u104 Z2885 104),Z6887,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4176 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1582,(R Z5156 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2324 109),Z6048,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3236 u64 64),(R (R Z7172 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z753,Z4324,Z753,Z753⟩,⟨Z1659,(R Z5191 u78 78),Z1659,Z1659⟩,⟨Z2382,(R Z6108 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z175 84),Z3505,(R (R Z7357 u16 16) u92 92),(R u84 Z175 84)⟩,⟨(R u84 Z1027 84),Z4648,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u104 Z1882 104),Z5440,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2579 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3713,(R (R Z7726 u64 64) u128 128),(R Z349 u87 87)⟩,⟨(R u84 Z1239 84),Z4922,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 Z2085 104),(R (R Z5569 u23 23) u87 87),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2773,(R (R Z6712 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z511 u78 78),Z3976,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1403,(R Z5068 u78 78),Z1403,Z1403⟩,⟨Z2242,Z5804,Z2242,Z2242⟩,⟨Z2976,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R Z7228 u92 92),(R u1 Z36 1)⟩,⟨Z821,(R (R Z4383 u23 23) u87 87),Z821,Z821⟩,⟨Z1743,(R (R Z5228 u23 23) u87 87),Z1743,Z1743⟩,⟨(R u104 Z2479 104),(R (R Z6166 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R u93 Z1077 93),(R Z4762 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z5489,Z1950,Z1950⟩,⟨Z2640,(R (R Z6446 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨(R u104 Z383 104),Z3765,(R (R Z7826 u64 64) u128 128),(R u104 Z383 104)⟩,⟨Z1284,Z4960,Z1284,Z1284⟩,⟨(R u104 Z2101 104),Z5595,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2816,(R Z6764 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z554 107),Z4063,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1429,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2274 107),Z5960,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),Z6980,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,(R Z7294 u16 16),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5253,Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z6226,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z3632,(R (R (R Z7452 u64 64) u92 92) u128 128),Z262⟩,⟨(R u30 Z1109 30),(R (R Z4814 u23 23) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u104 Z1984 104),(R (R Z5513 u23 23) u87 87),(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R u84 Z2674 84),(R Z6542 u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1319 30),Z4983,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2201,Z5644,Z2201,Z2201⟩,⟨Z2853,(R (R Z6828 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z604,(R (R (R Z4135 u23 23) u78 78) u87 87),Z604,Z604⟩,⟨(R u93 Z1518 93),(R Z5130 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2311 45),Z6024,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R Z7055 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z7328 u16 16),(R u65 Z126 65)⟩,⟨Z936,Z4566,Z936,Z936⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z6281 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3671,(R (R Z7617 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1140,Z4880,Z1140,Z1140⟩,⟨(R u104 Z2026 104),(R (R Z5543 u23 23) u87 87),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2731,Z6676,Z2731,Z2731⟩⟩,⟨⟨Z480,Z3868,Z480,Z480⟩,⟨(R (R Z1359 u92 92) u94 94),Z5020,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2225 43),Z5755,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R Z6901 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4200 u23 23) u87 87),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1601 93),(R Z5164 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2328 109),(R Z6062 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7117 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u128 128),(R (R Z7178 u16 16) u92 92),(R u65 Z23 65)⟩,⟨Z772,Z4352,Z772,Z772⟩,⟨(R (R Z1675 u94 94) u128 128),Z5213,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6124,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3521,(R Z7370 u16 16),(R u84 Z179 84)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4696,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u45 Z1898 45),Z5447,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,Z3719,(R Z7744 u92 92),Z353⟩,⟨Z1243,Z4927,Z1243,Z1243⟩,⟨(R u104 Z2089 104),(R (R Z5574 u23 23) u87 87),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2782 u126 126),Z6719,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4010,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1409 u92 92),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2246 43),Z5840,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2988,Z6939,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R (R Z7247 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R (R Z4392 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1755,(R (R Z5232 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z6174,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3601,(R Z7395 u16 16),(R u65 Z226 65)⟩,⟨Z1096,Z4769,Z1096,Z1096⟩,⟨(R Z1966 u40 40),Z5495,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2652 u20 20),(R Z6456 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u104 Z388 104),Z3774,(R (R Z7845 u64 64) u128 128),(R u104 Z388 104)⟩,⟨(R u93 Z1293 93),Z4965,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5611,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,(R Z6771 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z559,Z4076,Z559,Z559⟩,⟨(R u93 Z1503 93),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2278 107),Z5974,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3031 107),(R (R Z7015 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z87,Z3417,(R Z7300 u16 16),Z87⟩,⟨(R Z906 u20 20),Z4474,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u43 Z1789 43),Z5269,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R Z6244 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z270,Z3639,(R (R Z7485 u64 64) u128 128),Z270⟩,⟨(R u30 Z1113 30),(R (R Z4822 u23 23) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1989,(R (R Z5517 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u49 Z2688 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3833,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1324 30),Z4990,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2205,Z5664,Z2205,Z2205⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4150 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5135 u78 78),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2315 109),Z6030,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3078 u64 64),(R Z7061 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R Z7335 u16 16),Z139⟩,⟨(R Z960 u20 20),Z4576,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1860 u40 40),(R (R Z5421 u23 23) u87 87),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u113 Z2551 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z305,Z3677,(R Z7633 u92 92),Z305⟩,⟨(R Z1146 u94 94),(R Z4906 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2038,(R (R Z5547 u23 23) u87 87),Z2038,Z2038⟩,⟨(R u62 Z2742 62),Z6684,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z485,Z3876,Z485,Z485⟩,⟨Z1365,Z5043,Z1365,Z1365⟩,⟨(R u107 Z2229 107),Z5768,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z6914,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u30 Z679 30),Z4214,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1608,(R Z5169 u78 78),Z1608,Z1608⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6082,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7149,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z776,(R (R Z4370 u23 23) u87 87),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5217,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6138,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3548,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u84 Z184 84)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4736,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u109 Z1918 109),Z5451,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,Z3756,(R Z7764 u92 92),Z365⟩,⟨Z1247,Z4934,Z1247,Z1247⟩,⟨(R u104 Z2093 104),(R (R Z5580 u23 23) u87 87),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2786 u126 126),Z6733,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z4032,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1414,(R Z5096 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2250 43),Z5857,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2995 u126 126),Z6944,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z7276,(R u1 Z44 1)⟩,⟨(R Z829 u78 78),(R (R Z4400 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1771,Z5238,Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6188,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3609,Z7419,(R u65 Z233 65)⟩,⟨(R u30 Z1100 30),Z4800,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u104 Z1972 104),Z5500,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u84 Z2664 84),Z6484,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u104 Z392 104),Z3810,(R (R Z7851 u64 64) u128 128),(R u104 Z392 104)⟩,⟨(R u30 Z1308 30),(R (R Z4972 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2155,Z5616,Z2155,Z2155⟩,⟨(R Z2836 u87 87),(R Z6777 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4092,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1507 93),(R Z5118 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2301 45),Z5984,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R (R Z7030 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R Z7307 u16 16),(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4492,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1819 107),Z5279,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,Z3651,(R Z7502 u92 92),Z283⟩,⟨Z1124,Z4828,Z1124,Z1124⟩,⟨Z2009,(R (R Z5523 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u113 Z2712 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z460,Z3858,Z460,Z460⟩,⟨Z1341,Z4997,Z1341,Z1341⟩,⟨(R u43 Z2214 43),Z5669,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u104 Z2872 104),(R (R Z6882 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z618,(R Z4166 u78 78),Z618,Z618⟩,⟨(R u30 (R Z1540 u29 29) 30),(R Z5150 u78 78),(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u109 Z2320 109),(R Z6038 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z150,Z3491,(R Z7340 u16 16),Z150⟩,⟨Z982,Z4592,Z982,Z982⟩,⟨(R u104 Z1869 104),(R (R Z5425 u23 23) u87 87),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2555 113),Z6300,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3683,Z7669,(R Z323 u23 23)⟩,⟨Z1217,(R Z4911 u78 78),Z1217,Z1217⟩,⟨(R u104 Z2077 104),(R (R Z5556 u23 23) u87 87),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u62 Z2749 62),Z6694,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z499,Z3882,Z499,Z499⟩,⟨Z1381,Z5050,Z1381,Z1381⟩,⟨(R u107 Z2234 107),Z5776,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z2952 62),(R Z6919 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z741,Z4232,Z741,Z741⟩,⟨Z1617,(R Z5177 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2336 45),Z6090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z7163,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3232 u64 64),(R (R Z7169 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z750,(R (R Z4315 u23 23) u87 87),Z750,Z750⟩,⟨Z1630,(R Z5184 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2357 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3500,(R Z7351 u16 16),(R Z165 u20 20)⟩,⟨(R u84 Z1021 84),Z4628,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1879,Z5431,Z1879,Z1879⟩,⟨Z2575,Z6334,Z2575,Z2575⟩⟩,⟨⟨Z344,Z3708,(R (R Z7686 u64 64) u128 128),Z344⟩,⟨(R Z1225 u23 23),(R Z4916 u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u104 Z2082 104),(R (R Z5565 u23 23) u87 87),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2764,(R (R Z6706 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z3918 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1397,(R Z5065 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2239 107),Z5787,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z2963 62),(R Z6927 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R (R Z7214 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z812,(R (R Z4376 u23 23) u87 87),Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5223 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6158,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3560,(R (R (R Z7382 u16 16) u64 64) u128 128),Z194⟩,⟨(R Z1065 u23 23),(R Z4753 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1939,Z5480,Z1939,Z1939⟩,⟨Z2628,Z6432,Z2628,Z2628⟩⟩,⟨⟨Z380,Z3762,(R (R Z7811 u64 64) u128 128),Z380⟩,⟨(R Z1279 u29 29),Z4957,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u104 Z2098 104),Z5592,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2801,(R Z6748 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z547 107),Z4056,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1423,Z1423⟩,⟨(R u107 Z2271 107),Z5953,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),(R (R Z6970 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3392,(R (R Z7291 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4421,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1777,Z5246,Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z256,Z3618,(R (R Z7443 u64 64) u128 128),Z256⟩,⟨Z1105,Z4810,Z1105,Z1105⟩,⟨(R u104 Z1981 104),(R (R Z5509 u23 23) u87 87),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2671,Z6508,Z2671,Z2671⟩⟩,⟨⟨(R u104 Z399 104),Z3826,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u30 Z1314 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2195,Z5629,Z2195,Z2195⟩,⟨Z2841,(R (R Z6792 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z592,(R Z4124 u78 78),Z592,Z592⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5126 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2308 45),Z6016,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3052,Z7050,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R (R Z7322 u16 16) u92 92),(R u65 Z117 65)⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨Z1837,Z5300,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z6274 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3658,Z7574,(R Z295 u78 78)⟩,⟨Z1133,Z4846,Z1133,Z1133⟩,⟨(R Z2020 u40 40),(R (R Z5529 u23 23) u87 87),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u113 Z2720 113),(R (R Z6650 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3863,Z475,Z475⟩,⟨(R (R Z1355 u92 92) u94 94),Z5014,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),Z5697,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),Z6889,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4188 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1591,(R Z5158 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z6054,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7102,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3250,(R Z7173 u16 16),(R u65 Z20 65)⟩,⟨Z756,Z4333,Z756,Z756⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5208 u23 23) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6110,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3506,(R (R Z7358 u16 16) u92 92),Z176⟩,⟨(R u84 Z1028 84),Z4676,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1887,Z5442,Z1887,Z1887⟩,⟨(R u49 Z2587 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3715,(R (R Z7729 u64 64) u128 128),(R Z350 u87 87)⟩,⟨(R u84 Z1240 84),(R (R Z4923 u23 23) u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2086 104),(R (R Z5571 u23 23) u87 87),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2776,Z6713,Z2776,Z2776⟩⟩,⟨⟨Z512,(R Z3980 u78 78),Z512,Z512⟩,⟨Z1404,(R Z5069 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z5806,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2982,Z6932,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7234,(R u1 Z37 1)⟩,⟨Z822,(R (R Z4384 u23 23) u87 87),Z822,Z822⟩,⟨Z1745,(R (R Z5229 u23 23) u87 87),Z1745,Z1745⟩,⟨(R Z2484 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,(R Z7392 u16 16),(R u1 Z206 1)⟩,⟨(R u93 Z1088 93),(R Z4763 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,Z5491,Z1962,Z1962⟩,⟨Z2645,(R (R Z6448 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z384,Z3767,Z7827,Z384⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5597,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2818,(R Z6766 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z556 107),Z4064,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1432,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1432,Z1432⟩,⟨(R u107 Z2275 107),Z5962,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),(R (R Z6981 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,(R Z7296 u16 16),(R u65 Z69 65)⟩,⟨Z883,Z4448,Z883,Z883⟩,⟨Z1781,Z5255,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3633,Z7471,Z263⟩,⟨(R u30 Z1110 30),(R (R Z4816 u23 23) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u104 Z1985 104),(R (R Z5514 u23 23) u87 87),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2675,(R Z6554 u92 92),Z2675,Z2675⟩⟩,⟨⟨Z429,Z3830,Z429,Z429⟩,⟨(R u30 Z1320 30),Z4986,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2202,Z5646,Z2202,Z2202⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z609,(R (R (R Z4136 u23 23) u78 78) u87 87),Z609,Z609⟩,⟨(R u30 Z1530 30),(R Z5131 u78 78),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2312 45),(R (R Z6025 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3074 u64 64),(R Z7056 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z7330 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4568,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1853,Z5311,Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R Z6284 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3672,(R (R Z7626 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R Z1142 u94 94),Z4891,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z2028 104),(R (R Z5544 u23 23) u87 87),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2734,Z6678,Z2734,Z2734⟩⟩,⟨⟨Z482,Z3873,Z482,Z482⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨(R u107 Z2226 107),Z5756,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z6905,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4204,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1602 93),(R Z5165 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2329,Z6072,Z2329,Z2329⟩,⟨(R u109 Z3143 109),(R Z7135 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3262 u128 128),(R Z7184 u16 16),(R u65 Z24 65)⟩,⟨Z773,Z4357,Z773,Z773⟩,⟨(R (R Z1676 u92 92) u128 128),Z5214,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6126,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3545,(R Z7372 u16 16),(R u84 Z181 84)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4708,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u45 Z1904 45),Z5448,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,Z3722,(R (R (R Z7747 u64 64) u92 92) u128 128),Z354⟩,⟨(R u84 Z1244 84),Z4928,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u104 Z2090 104),(R (R Z5576 u23 23) u87 87),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2783,Z6724,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z522 43),Z4012,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),(R Z5090 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2247 43),Z5842,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2992,Z6941,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R Z7255 u92 92),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R (R Z4396 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1756,(R (R Z5234 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6178,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3602,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u30 Z1097 30),(R (R Z4770 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R Z1967 u40 40),Z5496,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2659,Z6466,Z2659,Z2659⟩⟩,⟨⟨(R u104 Z389 104),Z3794,(R (R Z7847 u64 64) u128 128),(R u104 Z389 104)⟩,⟨(R u93 Z1299 93),(R (R Z4966 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5612,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R Z6772 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z565,Z4082,Z565,Z565⟩,⟨(R u93 Z1504 93),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2294,Z5976,Z2294,Z2294⟩,⟨(R u107 Z3033 107),Z7018,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨Z88,Z3418,(R Z7304 u16 16),Z88⟩,⟨(R Z907 u20 20),Z4476,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1807,Z5270,Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z6246 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z272,Z3641,(R (R Z7487 u64 64) u128 128),Z272⟩,⟨Z1114,(R (R Z4823 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1994,(R (R Z5518 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u49 Z2693 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3835,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1325 30),Z4993,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2206,Z5665,Z2206,Z2206⟩,⟨Z2867,(R (R Z6868 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z615 u92 92),(R Z4152 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u62 (R u30 Z1537 30) 62),(R Z5137 u78 78),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3080,(R Z7063 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z7336 u16 16),Z141⟩,⟨(R u84 Z970 84),Z4585,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1862 u40 40),(R (R Z5422 u23 23) u87 87),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2552 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3679,(R Z7644 u92 92),Z309⟩,⟨(R Z1147 u94 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2041,(R (R Z5548 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u62 Z2745 62),(R (R Z6686 u64 64) u128 128),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z488,Z3878,Z488,Z488⟩,⟨Z1367,Z5044,Z1367,Z1367⟩,⟨(R u107 Z2230 107),Z5769,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,(R (R Z6916 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u30 Z688 30),Z4216,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u93 Z1610 93),(R Z5171 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2333 45),Z6084,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7151 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7191,(R u65 Z28 65)⟩,⟨Z808,(R (R Z4371 u23 23) u87 87),Z808,Z808⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5218,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z6144,Z2435,Z2435⟩⟩,⟨⟨Z185,Z3553,(R Z7378 u16 16),Z185⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z4737 u23 23) u87 87),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u109 Z1924 109),Z5453,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),Z6394,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3758,(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1251 u87 87),Z4936,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u104 Z2094 104),(R (R Z5581 u23 23) u87 87),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2787,Z6734,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),Z4036,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,(R Z5098 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2251 43),Z5859,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2996,(R (R Z6945 u64 64) u128 128),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R (R Z7277 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4404 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z5239,Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R Z6194 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R (R Z7422 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1101,Z4801,Z1101,Z1101⟩,⟨(R u104 Z1973 104),Z5502,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2665,Z6486,Z2665,Z2665⟩⟩,⟨⟨Z393,Z3811,(R (R Z7852 u64 64) u128 128),Z393⟩,⟨Z1309,(R (R Z4973 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2175,Z5617,Z2175,Z2175⟩,⟨(R Z2837 u87 87),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4100,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1509 93),(R Z5119 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2303 45),(R Z5992 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3042 107),Z7032,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R Z7316 u16 16),(R u1 Z100 1)⟩,⟨(R u84 Z922 84),Z4496,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1827 107),Z5282,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3652,(R (R Z7521 u64 64) u128 128),Z285⟩,⟨Z1125,Z4830,Z1125,Z1125⟩,⟨Z2012,(R (R Z5524 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u113 Z2713 113),Z6638,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z3859,Z466,Z466⟩,⟨Z1342,Z4998,Z1342,Z1342⟩,⟨(R u43 Z2216 43),Z5671,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2876 104),(R (R Z6883 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4168 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1572,(R Z5151 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R Z6040 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7068,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3493,(R Z7341 u16 16),Z152⟩,⟨(R Z988 u87 87),Z4600,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u104 Z1870 104),(R (R Z5426 u23 23) u87 87),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2556 113),Z6302,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3684,(R (R Z7672 u64 64) u128 128),Z328⟩,⟨Z1221,(R Z4912 u78 78),Z1221,Z1221⟩,⟨(R u104 Z2078 104),(R (R Z5558 u23 23) u87 87),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2750,Z6696,Z2750,Z2750⟩⟩,⟨⟨Z500,Z3883,Z500,Z500⟩,⟨Z1382,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1382,Z1382⟩,⟨(R u107 Z2235 107),Z5778,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 Z2957 62),(R Z6920 u16 16),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4240,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1623 u87 87),(R Z5178 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6092,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 (R u30 Z3178 30) 62),Z7164,(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),Z7170,(R u1 Z8 1)⟩,⟨Z751,(R (R Z4316 u23 23) u87 87),Z751,Z751⟩,⟨(R u30 Z1636 30),(R Z5186 u78 78),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2360 109),Z6102,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3501,(R (R (R Z7352 u16 16) u64 64) u128 128),Z172⟩,⟨(R u84 Z1022 84),Z4632,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u104 Z1880 104),Z5438,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2576 49),Z6336,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3710,(R (R Z7687 u64 64) u128 128),(R Z347 u87 87)⟩,⟨(R Z1227 u20 20),(R Z4918 u78 78),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 Z2083 104),(R (R Z5566 u23 23) u87 87),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2770,(R (R Z6708 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z508 u78 78),Z3926,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1398,(R Z5066 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z5796,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z2965 62),(R Z6928 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,(R (R Z7226 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z813,(R (R Z4381 u23 23) u87 87),Z813,Z813⟩,⟨Z1731,(R (R Z5225 u23 23) u87 87),Z1731,Z1731⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6160,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R Z7388 u16 16),(R u1 Z195 1)⟩,⟨(R Z1067 u29 29),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1943,Z5485,Z1943,Z1943⟩,⟨Z2633,Z6440,Z2633,Z2633⟩⟩,⟨⟨Z381,Z3763,(R (R Z7814 u64 64) u128 128),Z381⟩,⟨(R u93 Z1281 93),Z4958,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2099 104),Z5593,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2804,Z6761,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z548 107),Z4061,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1425,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1425,Z1425⟩,⟨(R u107 Z2272 107),Z5954,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3009 43),Z6975,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3393,(R (R Z7292 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4423,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,Z5248,Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z258,Z3619,(R Z7449 u92 92),Z258⟩,⟨(R u30 Z1106 30),Z4812,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z1982 104),(R (R Z5511 u23 23) u87 87),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u84 Z2672 84),(R (R Z6530 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z400,Z3827,Z400,Z400⟩,⟨Z1317,Z4979,Z1317,Z1317⟩,⟨Z2198,Z5640,Z2198,Z2198⟩,⟨Z2844,(R (R Z6817 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z596,(R Z4132 u78 78),Z596,Z596⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5128 u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 Z2309 45),Z6020,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3061,(R (R Z7052 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7325 u16 16),(R u65 Z118 65)⟩,⟨Z927,Z4560,Z927,Z927⟩,⟨Z1840,Z5302,Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z6278 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3661,(R (R Z7577 u64 64) u128 128),Z296⟩,⟨Z1134,Z4867,Z1134,Z1134⟩,⟨(R Z2021 u40 40),(R (R Z5531 u23 23) u87 87),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u113 Z2725 113),(R (R Z6652 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z477,Z3864,Z477,Z477⟩,⟨(R (R Z1356 u92 92) u94 94),Z5015,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2223 43),Z5699,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),Z6898,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4194,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1593 u23 23) u29 29),(R Z5159 u78 78),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2326 109),Z6056,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7111,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u128 128),(R Z7175 u16 16),(R u65 Z21 65)⟩,⟨Z758,Z4340,Z758,Z758⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5209,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6114,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3517,(R (R Z7360 u16 16) u92 92),(R u84 Z177 84)⟩,⟨(R u84 Z1031 84),Z4680,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1890,Z5445,Z1890,Z1890⟩,⟨(R u49 Z2588 49),Z6356,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3716,(R (R Z7732 u64 64) u128 128),(R Z351 u87 87)⟩,⟨Z1241,Z4924,Z1241,Z1241⟩,⟨(R u104 Z2087 104),(R (R Z5572 u23 23) u87 87),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2779,(R Z6715 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z3996 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1407 u92 92),(R Z5070 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z5831,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2986,Z6933,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,(R (R Z7237 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z823,(R (R Z4385 u23 23) u87 87),Z823,Z823⟩,⟨Z1746,(R (R Z5230 u23 23) u87 87),Z1746,Z1746⟩,⟨(R u49 Z2490 49),(R Z6170 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3582,(R Z7393 u16 16),(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),(R Z4765 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1964 u40 40),Z5493,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2650 u20 20),Z6450,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u104 Z386 104),Z3769,(R (R Z7829 u64 64) u128 128),(R u104 Z386 104)⟩,⟨(R u93 Z1287 93),Z4962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5608,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2819,(R Z6767 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4068 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1434 u20 20),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2276 107),Z5964,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3019 43),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3401,(R (R Z7297 u16 16) u92 92),(R u65 Z70 65)⟩,⟨(R Z904 u20 20),Z4452,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1782,Z5257,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3635,(R (R Z7482 u64 64) u128 128),Z267⟩,⟨Z1111,(R (R Z4817 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1986,(R (R Z5515 u23 23) u87 87),Z1986,Z1986⟩,⟨Z2681,(R Z6560 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨Z2203,Z5649,Z2203,Z2203⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4142 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5132 u78 78),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2313 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3075 u64 64),(R (R Z7058 u16 16) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z4570,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1858 u40 40),(R (R Z5418 u23 23) u87 87),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2549 113),(R Z6285 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3674,(R (R Z7629 u64 64) u128 128),Z300⟩,⟨(R Z1143 u94 94),Z4897,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u104 Z2029 104),(R (R Z5545 u23 23) u87 87),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R u62 Z2736 62),Z6680,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z483,Z3874,Z483,Z483⟩,⟨Z1361,Z5036,Z1361,Z1361⟩,⟨(R u107 Z2227 107),Z5760,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z6910,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4206,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1604,(R Z5166 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6074,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R Z7185 u16 16),(R u65 Z25 65)⟩,⟨Z774,Z4359,Z774,Z774⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5215,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6130 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3546,(R Z7373 u16 16),Z182⟩,⟨(R u84 Z1038 84),Z4720,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1905 45),Z5449,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,Z3733,(R (R (R Z7753 u64 64) u92 92) u128 128),Z356⟩,⟨(R u84 Z1245 84),Z4931,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u104 Z2091 104),(R (R Z5577 u23 23) u87 87),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R Z2784 u126 126),(R (R Z6730 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4016,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1411 u92 92),(R Z5094 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2248 43),Z5846,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2993 u126 126),Z6942,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),(R (R Z4397 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1768,Z5235,Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z6184,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3603,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1098,Z4783,Z1098,Z1098⟩,⟨(R Z1969 u40 40),Z5498,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u84 Z2661 84),Z6478,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z390,Z3799,(R (R Z7848 u64 64) u128 128),Z390⟩,⟨Z1304,(R (R Z4967 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5613,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R Z6775 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z573,Z4084,Z573,Z573⟩,⟨(R u93 Z1505 93),(R Z5115 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),(R (R Z7021 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7305 u16 16),(R u1 Z89 1)⟩,⟨Z908,Z4480,Z908,Z908⟩,⟨(R u107 Z1815 107),Z5271,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6248 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z273,Z3644,(R (R Z7488 u64 64) u128 128),Z273⟩,⟨(R u30 Z1115 30),(R (R Z4825 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1996,(R (R Z5520 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u49 Z2694 49),Z6620,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,⟨(R u30 Z1326 30),Z4994,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2212 43),Z5667,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2869 104),(R (R Z6877 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4156 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5148 u78 78),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,(R Z7065 u16 16),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z146,Z3488,(R Z7338 u16 16),Z146⟩,⟨(R u84 Z971 84),Z4586,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1863 u40 40),(R (R Z5423 u23 23) u87 87),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2553 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z315,Z3680,(R (R (R Z7651 u64 64) u92 92) u128 128),Z315⟩,⟨Z1201,(R Z4908 u78 78),Z1201,Z1201⟩,⟨Z2048,(R (R Z5550 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2746,Z6690,Z2746,Z2746⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨Z1372,Z5046,Z1372,Z1372⟩,⟨(R u107 Z2232 107),Z5770,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z6917 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1611 93),(R Z5172 u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2334 45),Z6086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z7155,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3322,(R Z7192 u92 92),(R u65 Z29 65)⟩,⟨Z809,(R (R Z4372 u23 23) u87 87),Z809,Z809⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5219,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6152,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u84 Z186 84),Z3555,(R Z7379 u16 16),(R u84 Z186 84)⟩,⟨Z1042,Z4739,Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z5475,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3759,(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z377 u16 16) u40 40)⟩,⟨Z1254,(R (R Z4952 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u104 Z2095 104),(R (R Z5583 u23 23) u87 87),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2789,Z6736,Z2789,Z2789⟩⟩,⟨⟨(R u43 Z532 43),Z4048,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1417,(R Z5099 u78 78),Z1417,Z1417⟩,⟨(R u43 Z2252 43),Z5861,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2997 u126 126),(R (R Z6958 u64 64) u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7285,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4408 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5241,Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6206,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3614,Z7430,Z244⟩,⟨Z1102,Z4804,Z1102,Z1102⟩,⟨Z1975,Z5503,Z1975,Z1975⟩,⟨(R u84 Z2667 84),Z6488,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u104 Z394 104),Z3813,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1310,(R (R Z4974 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2176,Z5622,Z2176,Z2176⟩,⟨(R Z2838 u87 87),Z6779,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4104,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1510 93),(R Z5121 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2304 45),Z6002,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u107 Z3044 107),(R (R Z7033 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3437,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u84 Z923 84),Z4500,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u107 Z1828 107),Z5291,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6264 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3653,(R Z7528 u92 92),Z289⟩,⟨Z1127,Z4835,Z1127,Z1127⟩,⟨Z2015,(R (R Z5526 u23 23) u87 87),Z2015,Z2015⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z470,Z3860,Z470,Z470⟩,⟨Z1343,Z4999,Z1343,Z1343⟩,⟨(R u43 Z2217 43),Z5674,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2878 104),(R Z6885 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4170 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1578,(R Z5152 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6044,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3102 u92 92),Z7075,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z156,Z3495,(R (R (R Z7342 u16 16) u64 64) u128 128),Z156⟩,⟨(R u84 Z1016 84),Z4604,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z1874 104),(R (R Z5427 u23 23) u87 87),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2557 113),Z6304,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z3686,(R (R Z7681 u64 64) u128 128),Z331⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z4913 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u104 Z2079 104),(R (R Z5560 u23 23) u87 87),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u62 Z2754 62),(R (R Z6698 u64 64) u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z501,Z3884,Z501,Z501⟩,⟨Z1383,(R Z5060 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2236 107),Z5779,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2958 62),(R (R Z6922 u16 16) u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4252,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R Z5179 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7165,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3235 u64 64),(R (R Z7171 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z752,Z4321,Z752,Z752⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5189 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6106 u16 16),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u84 Z173 84),Z3503,(R (R Z7354 u16 16) u92 92),(R u84 Z173 84)⟩,⟨(R u84 Z1025 84),Z4636,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u104 Z1881 104),Z5439,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2578 49),Z6342,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z348,Z3712,(R (R (R Z7696 u64 64) u92 92) u128 128),Z348⟩,⟨(R u84 Z1238 84),(R Z4920 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2084 104),(R (R Z5567 u23 23) u87 87),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2772,(R (R Z6710 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z510 u78 78),Z3934,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1399,(R Z5067 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2241 107),Z5803,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R Z6930 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z7227,Z35⟩,⟨Z820,(R (R Z4382 u23 23) u87 87),Z820,Z820⟩,⟨Z1742,(R (R Z5226 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u104 Z2476 104),Z6162,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R Z7389 u16 16),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),(R Z4756 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,Z5487,Z1949,Z1949⟩,⟨Z2639,Z6444,Z2639,Z2639⟩⟩,⟨⟨Z382,Z3764,(R (R Z7816 u64 64) u128 128),Z382⟩,⟨Z1283,Z4959,Z1283,Z1283⟩,⟨(R u104 Z2100 104),Z5594,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2815,(R (R Z6763 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z551 107),Z4062,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1426,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1426,Z1426⟩,⟨(R u107 Z2273 107),Z5956,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),Z6978,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3394,(R Z7293 u16 16),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4431,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5252,Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z6222,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z3620,(R Z7451 u92 92),Z261⟩,⟨Z1107,(R (R Z4813 u23 23) u87 87),Z1107,Z1107⟩,⟨(R u104 Z1983 104),(R (R Z5512 u23 23) u87 87),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u84 Z2673 84),(R Z6540 u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z406,Z3828,Z406,Z406⟩,⟨(R u30 Z1318 30),Z4981,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2199,Z5642,Z2199,Z2199⟩,⟨Z2847,Z6826,Z2847,Z2847⟩⟩,⟨⟨Z602,(R (R (R Z4134 u23 23) u78 78) u87 87),Z602,Z602⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5129 u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2310 45),Z6022,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,(R Z7053 u16 16),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R Z7327 u16 16),(R u65 Z125 65)⟩,⟨Z934,Z4562,Z934,Z934⟩,⟨Z1841,Z5304,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z6280 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3670,(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z297 u78 78)⟩,⟨Z1137,Z4878,Z1137,Z1137⟩,⟨(R u104 Z2025 104),(R (R Z5542 u23 23) u87 87),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u113 Z2726 113),Z6674,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨(R Z1358 u94 94),Z5016,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2224 43),Z5701,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2916,(R (R Z6900 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R u109 Z659 109),Z4196,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1599 93),(R Z5160 u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2327 109),Z6058,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7113,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3260 u128 128),(R Z7177 u16 16),(R u65 Z22 65)⟩,⟨Z767,Z4348,Z767,Z767⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5210,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6122,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3519,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z178⟩,⟨(R u84 Z1034 84),Z4692,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 Z1892 45),Z5446,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6362 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3718,(R Z7743 u92 92),(R Z352 u87 87)⟩,⟨Z1242,Z4925,Z1242,Z1242⟩,⟨(R u104 Z2088 104),(R (R Z5573 u23 23) u87 87),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R Z2781 u126 126),Z6716,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4004,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1408 u92 92),(R Z5072 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2245 43),Z5839,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2987,Z6934,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7246,(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R Z4388 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1754,(R (R Z5231 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R Z6172 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3585,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z225 65)⟩,⟨Z1095,(R Z4767 u78 78),Z1095,Z1095⟩,⟨(R Z1965 u40 40),Z5494,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2651 u20 20),(R Z6454 u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z387,Z3773,(R (R Z7831 u64 64) u128 128),Z387⟩,⟨(R u93 Z1292 93),Z4963,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5609,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,(R (R Z6769 u16 16) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z558 107),Z4072,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1435 u20 20),(R (R (R Z5111 u23 23) u78 78) u87 87),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u107 Z2277 107),(R Z5966 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3028 107),Z7012,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,(R Z7299 u16 16),(R u65 Z71 65)⟩,⟨(R Z905 u20 20),Z4468,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1784,Z5268,Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z6234 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z268,Z3637,Z7484,Z268⟩,⟨(R u30 Z1112 30),(R (R Z4820 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1988,(R (R Z5516 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z6562 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,Z4988,Z1323,Z1323⟩,⟨Z2204,Z5651,Z2204,Z2204⟩,⟨(R (R Z2865 u40 40) u64 64),Z6859,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z613,(R Z4144 u78 78),Z613,Z613⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z5133 u78 78),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 Z2314 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3077 u64 64),(R Z7060 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R (R Z7333 u16 16) u92 92),(R u65 Z130 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4572,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1859 u40 40),(R (R Z5419 u23 23) u87 87),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2550 113),(R Z6286 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3675,(R (R Z7632 u64 64) u128 128),Z302⟩,⟨(R Z1145 u94 94),(R Z4904 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u104 Z2032 104),(R (R Z5546 u23 23) u87 87),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2737,Z6682,Z2737,Z2737⟩⟩,⟨⟨Z484,Z3875,Z484,Z484⟩,⟨Z1362,Z5042,Z1362,Z1362⟩,⟨(R u107 Z2228 107),Z5767,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z6913,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u30 Z677 30),Z4208,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1605,(R Z5167 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2331 45),Z6076,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7148,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7186 u16 16),(R u65 Z26 65)⟩,⟨Z775,(R (R Z4369 u23 23) u87 87),Z775,Z775⟩,⟨Z1678,Z5216,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6132 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3547,(R Z7374 u16 16),(R u84 Z183 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4733 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1913,Z5450,Z1913,Z1913⟩,⟨(R u113 Z2612 113),Z6386,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3735,(R (R (R Z7762 u64 64) u92 92) u128 128),Z359⟩,⟨(R u84 Z1246 84),Z4932,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u104 Z2092 104),(R (R Z5578 u23 23) u87 87),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2785 u126 126),(R Z6732 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z528 43),Z4020,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1412,(R Z5095 u78 78),Z1412,Z1412⟩,⟨(R u43 Z2249 43),Z5854,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2994 u126 126),Z6943,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R (R Z7271 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z828,(R (R Z4399 u23 23) u87 87),Z828,Z828⟩,⟨Z1770,Z5237,Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6186,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3608,Z7411,(R u65 Z232 65)⟩,⟨Z1099,(R (R Z4799 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u104 Z1970 104),Z5499,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u84 Z2663 84),Z6480,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z391,Z3800,(R (R Z7850 u64 64) u128 128),Z391⟩,⟨Z1307,(R (R Z4969 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5614,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2835 u87 87),(R Z6776 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,⟨(R u93 Z1506 93),(R Z5117 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2300 45),Z5982,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7027,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3433,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u84 Z920 84),Z4484,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u107 Z1818 107),Z5273,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R (R Z6253 u16 16) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3649,(R (R Z7500 u64 64) u128 128),Z276⟩,⟨Z1122,Z4826,Z1122,Z1122⟩,⟨Z2008,(R (R Z5522 u23 23) u87 87),Z2008,Z2008⟩,⟨(R u113 Z2708 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨Z1327,Z4996,Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z5668,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2870,(R (R Z6880 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R Z617 u92 92),(R Z4160 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R Z5149 u78 78),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2318 109),Z6036,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u128 128),(R Z7066 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3489,(R Z7339 u16 16),Z148⟩,⟨(R u84 Z972 84),Z4588,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u104 Z1864 104),(R (R Z5424 u23 23) u87 87),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2554 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z318,Z3682,(R (R Z7666 u64 64) u128 128),Z318⟩,⟨Z1216,(R Z4909 u78 78),Z1216,Z1216⟩,⟨(R u104 Z2076 104),(R (R Z5553 u23 23) u87 87),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u62 Z2748 62),Z6692,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨Z1378,Z5048,Z1378,Z1378⟩,⟨(R u107 Z2233 107),Z5774,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2947 62),(R Z6918 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z724,Z4224,Z724,Z724⟩,⟨(R u93 Z1614 93),(R Z5175 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6088,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R (R Z7157 u64 64) u128 128),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3323,Z7200,(R u65 Z30 65)⟩,⟨Z810,(R (R Z4373 u23 23) u87 87),Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5221,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6154,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u84 Z187 84),Z3557,(R Z7380 u16 16),(R u84 Z187 84)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4743,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 Z1930 109),Z5477,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),Z6404,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3760,(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1275 u29 29),Z4953,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u104 Z2096 104),(R (R Z5585 u23 23) u87 87),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2792,Z6745,Z2792,Z2792⟩⟩,⟨⟨(R u107 Z542 107),(R Z4050 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1419,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1419,Z1419⟩,⟨(R u107 Z2269 107),Z5867,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2998 u126 126),Z6959,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R (R Z7286 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4412 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z5242,Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6208,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3616,(R (R Z7433 u64 64) u128 128),Z247⟩,⟨(R u30 Z1103 30),Z4808,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1979,Z5505,Z1979,Z1979⟩,⟨(R u84 Z2669 84),(R (R Z6490 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u104 Z395 104),Z3817,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u30 Z1312 30),(R (R Z4975 u23 23) u87 87),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2177,Z5624,Z2177,Z2177⟩,⟨(R Z2839 u87 87),Z6786,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4108,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5122 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2306 45),Z6012,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R (R Z7035 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3439,(R Z7320 u16 16),(R u65 Z115 65)⟩,⟨(R u84 Z924 84),Z4512,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u107 Z1830 107),Z5292,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z6266 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3654,(R (R Z7563 u64 64) u128 128),Z292⟩,⟨Z1128,Z4837,Z1128,Z1128⟩,⟨(R Z2017 u40 40),(R (R Z5527 u23 23) u87 87),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u113 Z2718 113),Z6646,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z471,Z3861,Z471,Z471⟩,⟨Z1353,Z5001,Z1353,Z1353⟩,⟨(R u43 Z2219 43),Z5687,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u104 Z2882 104),Z6886,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4172 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1579,(R Z5154 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z6046,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7079,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3496,(R (R Z7343 u16 16) u92 92),Z159⟩,⟨(R u84 Z1018 84),Z4608,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u104 Z1875 104),(R (R Z5428 u23 23) u87 87),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2558 113),(R Z6310 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z335,Z3688,Z7683,Z335⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z4914 u78 78),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u104 Z2080 104),(R (R Z5561 u23 23) u87 87),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2757,(R (R Z6700 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z505,Z3885,Z505,Z505⟩,⟨Z1384,(R Z5061 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2237 107),Z5780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2959 62),(R Z6924 u16 16),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4313 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1626 30),(R Z5180 u78 78),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6096,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3211,(R (R Z7166 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35871 ok35871)
