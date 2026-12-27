import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 417827) (lf 9297870661063897497616) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 123156577386536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057873069) (lf 104464745218086) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 79791760605869320014209030) (lf 107212047613968) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124898317) (lf 8855148807692109463576) (lf 33538124898317) (lf 33538124898317)) (node (lf 1008921229322158224) (lf 139650862661696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528306159701) (lf 130857453863016) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113810124955783) (lf 756691603313459230) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437260579666500304918) (lf 927828389891653660) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1663131) (lf 9372063014101892137072) (lf 1663131) (lf 1663131)) (lf 17114833147)) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 7822176178857304195102) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 130851279847436) (lf 16040927463) (lf 16040927463)) (lf 3293461))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 9297933711458680799248) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 7379562415175108132908) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211047) (lf 129753513033766) (lf 7584211047) (lf 7584211047))) (node (node (lf 6198790635083801870468) (lf 89620398440472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763625100) (lf 7822194189957278826520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653250196) (lf 9298276011418640646208) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980582645) (lf 127555966140476) (lf 16980582645) (lf 16980582645))) (node (node (lf 79724190736521) (lf 1135014319085289502) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279021593) (lf 900814488306286620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401323098192) (lf 8781388844198808289288) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14020088513050138345532)) (node (node (lf 7969822186296669536392) (lf 1117009268907638868) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 7600923336363444011038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528037642281) (lf 114358739402766) (lf 66528037642281) (lf 66528037642281)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 138548129792016) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920480632667160590) (lf 131952938975276) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144046262788374734) (lf 134151828045866) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 9298059816646293913624) (lf 12685090995) (lf 12685090995)) (node (lf 6510288981) (lf 116562057658446) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 130857453863016) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 1008900880973791267) (lf 12013707411) (lf 12013707411)) (node (lf 12685041835) (lf 1080973869248479260) (lf 12685041835) (lf 12685041835)) (node (lf 1925351) (lf 103363220307976) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 10478164998020038606860) (lf 1135043453861691427) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940559313576148996) (lf 136350046027806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899561) (lf 127553281785876) (lf 136904835899561) (lf 136904835899561)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 900803493189877784) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 9372026947921477763116) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057856721) (lf 134153036005436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 94567664820362) (lf 1597468) (lf 94567664820362) (lf 94567664820362)) (node (lf 12684927125) (lf 9371900836136794882072) (lf 12684927125) (lf 12684927125)) (node (lf 15101272217) (lf 139654083887216) (lf 15101272217) (lf 15101272217)) (lf 136905775456441)) (node (node (lf 117108257235077) (lf 954870336271843392) (lf 117108257235077) (lf 117108257235077)) (node (lf 68723570745373) (lf 1135023662652096540) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 15100797081) (lf 774698303697944592) (lf 15100797081) (lf 15100797081)) (node (lf 15503794375) (lf 9372080983420424912926) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 104464611000356) (lf 16040960235) (lf 16040960235)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 110514274869385) (lf 139649252048936) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 130853024677926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 92919001325703) (lf 774708755769425936) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477723173) (lf 7084306412609045069848) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 9371873836529263165504) (lf 1744981) (lf 1744981)) (node (lf 66528306045013) (lf 1933420) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 927828394321764490) (lf 878307491057238046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544570589206) (lf 1116979577059786780) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 10330573028832560988168) (lf 14228676692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 69823350956063) (lf 9297915704756752678942) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577847527) (lf 101164465455116) (lf 16577847527) (lf 16577847527)) (lf 3473689))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 319495) (lf 7600923328666862616592) (lf 319495) (lf 319495)) (node (lf 7181295691) (lf 8265006130714777223212) (lf 7181295691) (lf 7181295691)) (node (lf 8523735143) (lf 104465013653546) (lf 8523735143) (lf 8523735143))) (node (node (lf 7379454317793767399558) (lf 774702701744513048) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7449436175) (lf 9297933715856727310360) (lf 7449436175) (lf 7449436175)) (node (lf 974919) (lf 116561655005256) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 7674728344649111994430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059465) (lf 878307491728326696) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 1080958476085461020) (lf 16711688377) (lf 16711688377)) (node (lf 15101305049) (lf 93467615510536) (lf 15101305049) (lf 15101305049)) (lf 1139548161054703836)) (node (node (lf 1946378251) (lf 1117015863829921888) (lf 1946378251) (lf 1946378251)) (node (lf 175926223011896) (lf 9150449838557864919070) (lf 175926223011896) (lf 175926223011896)) (node (lf 108807751488355205487591464) (lf 103363622961166) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3228021) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 9298167898639304491024) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 9150512896649229615148) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 103366441533496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 1144021517937393688) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685041829) (lf 123155503644696) (lf 12685041829) (lf 12685041829)) (node (lf 6510288969) (lf 139651802185806) (lf 6510288969) (lf 6510288969)) (lf 1144050661371822310)) (node (node (lf 15944596496403) (lf 1116987273641295907) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819194011) (lf 14227767324) (lf 12819194011) (lf 12819194011)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315)) (lf 140204243271870)) (node (node (lf 1288063580369010710) (lf 5829855753602429288464) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 117111478853765) (lf 8265096195010743402526) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 104463537258516) (lf 132506789159081) (lf 132506789159081)) (lf 3244349))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1008889885857382424) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843385361) (lf 7600959383852160712768) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507124990160) (lf 134153170223166) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1140973579) (lf 123156241842204) (lf 1140973579) (lf 1140973579)) (node (lf 846777896962130068) (lf 9371954879332323426328) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9150593986187708924056) (lf 9298167932724164952142) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1121531563521933528)) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 1135030259721961500) (lf 1581245) (lf 1581245)) (node (lf 15638241445) (lf 91268860657676) (lf 15638241445) (lf 15638241445)) (lf 3326217)) (node (node (lf 12953264273) (lf 1080943082922541072) (lf 12953264273) (lf 12953264273)) (node (lf 15503777927) (lf 7600923341861002149928) (lf 15503777927) (lf 15503777927)) (node (lf 16846282987) (lf 129753378816036) (lf 16846282987) (lf 16846282987)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 9297915697060171284496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 9298167911833444024360) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 7010609516003201613862) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110510650499205) (lf 900827137522073616) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 8264898033328603856920) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544200349672429617172) (lf 9371900858127027437632) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139104933028083) (lf 103366441533496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 927831144039825438) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543129) (lf 900812289282998300) (lf 4362543129) (lf 4362543129)) (node (lf 6241820701) (lf 81372987424776) (lf 6241820701) (lf 6241820701)) (lf 2056427)) (node (node (lf 12416393367) (lf 16644333688) (lf 12416393367) (lf 12416393367)) (node (lf 8523341855) (lf 7822194193255813709854) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 129751768203276) (lf 15503777959) (lf 15503777959)) (lf 3391773))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 126455112851618) (lf 9371810759746200797200) (lf 126455112851618) (lf 126455112851618)) (node (lf 15772246155) (lf 8265042159511796252716) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735783) (lf 129753781469226) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5033271307) (lf 878307490654584856) (lf 5033271307) (lf 5033271307)) (node (lf 1360121175145234446) (lf 7600923333064909127704) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 1777863) (lf 139651399532616) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 127556100358206) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940557) (lf 1080971124227833896) (lf 14026940557) (lf 14026940557)) (node (lf 106115288604825) (lf 927847081589604380) (lf 106115288604825) (lf 106115288604825)) (node (lf 843877) (lf 104462731952136) (lf 843877) (lf 843877)) (lf 9335178535360133824700)) (node (node (lf 10671579275) (lf 1135030259721961539) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304824) (lf 8855337962174994251806) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789404841) (lf 130851414065166) (lf 132506789404841) (lf 132506789404841)) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 9372026932528314974224) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071971074416656526) (lf 9298113870836938735660) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992464) (lf 129754720993336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 107213658325020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443138213) (lf 139648178307096) (lf 16443138213) (lf 16443138213)) (node (lf 5973286937) (lf 138552693194836) (lf 5973286937) (lf 5973286937)) (lf 13872496543863466164312)) (node (node (lf 46731190542357) (lf 900827140743299136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004373065187482) (lf 16912449564) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1597603) (lf 129751499767816) (lf 1597603) (lf 1597603)) (lf 3227907)) (node (node (lf 10671579279) (lf 83572547584016) (lf 10671579279) (lf 10671579279)) (node (lf 954873085387358340) (lf 9150593953745941037086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8855486620552901755048) (lf 8560036937906308562980) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 1143997876691763224) (lf 11611234443) (lf 11611234443)) (node (lf 114912858284177) (lf 9150485886046581620800) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 129755526299716) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 136352529055772) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675118133396) (lf 9298275989428408090648) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1007691) (lf 9372062998708729348180) (lf 1007691) (lf 1007691)) (lf 1121531562716496056)) (node (node (lf 253975) (lf 1135012670153392192) (lf 253975) (lf 253975)) (node (lf 2072765) (lf 1144046255204073500) (lf 2072765) (lf 2072765)) (node (lf 16443547845) (lf 8707628891700623392780) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 105563720712336) (lf 6198817656675055681552) (lf 105563720712336) (lf 105563720712336)) (node (lf 40136939708425) (lf 9150449844055423057960) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 8707709969688055742500) (lf 15772246187) (lf 15772246187)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906121) (lf 9372026945722454507560) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 9002866883166711824422) (lf 1957999) (lf 1957999))) (node (node (lf 92919001391241) (lf 1080953530431176720) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877763674276) (lf 9371702677753190219800) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269854716100) (lf 9371954901322555981888) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16980549875) (lf 130854232637496) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224988445433233416) (lf 1080950779504255006) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639513) (lf 1080956277062172700) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 9002677715489687502856) (lf 16980353237) (lf 16980353237)) (lf 68727329366077)) (node (node (lf 14563877013) (lf 17047249022) (lf 14563877013) (lf 14563877013)) (node (lf 17114325151) (lf 9297933719155262193694) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755017) (lf 91268994875406) (lf 66527500755017) (lf 66527500755017)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 116557896908816) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551622) (lf 9371846803936382615596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203773452495) (lf 8707709972986590625834) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624254603) (lf 1008913529116033048) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161560985618) (lf 9298023787849274884120) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1630359) (lf 9298239987019668127816) (lf 1630359) (lf 1630359)) (node (lf 8121147495) (lf 130855037943876) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422740499) (lf 900814494413422636) (lf 3422740499) (lf 3422740499)) (node (lf 1116998273120665752) (lf 1144019866924613660) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (lf 1720444884832141374)) (node (node (lf 33537050976269) (lf 1135039055815114787) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 113260301500446) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 93468420816916) (lf 136905372803301) (lf 136905372803301)) (lf 3277107))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 711652306021744664) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 9298167914032467279916) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792527921232) (lf 114361826410556) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95117487743109) (lf 109964249595932) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443220153) (lf 9298086838244058185752) (lf 16443220153) (lf 16443220153)) (node (lf 16711885013) (lf 138553498501216) (lf 16711885013) (lf 16711885013)) (lf 13872496543862660726840)) (node (node (lf 10182981046450943836164) (lf 13087801408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548349) (lf 1135020364117164060) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 78074720927756) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 12819095695) (lf 9297843639466133225488) (lf 12819095695) (lf 12819095695)) (node (lf 5302198343) (lf 9298239963929923944478) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 6936741473815424745508) (lf 1925227) (lf 1925227)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 123158187999296) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 130855843250256) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 138551552344092) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228325415) (lf 774706000279355420) (lf 4228325415) (lf 4228325415)) (node (lf 1810635) (lf 9298276029010826690656) (lf 1810635) (lf 1810635)) (lf 8389615731)) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 7084306415907579953182) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (lf 3358995)) (node (node (lf 123158188458128) (lf 86871082516496) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120437257) (lf 8265042157312772997160) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 130852890460196) (lf 68727060930661) (lf 68727060930661)) (lf 3490127))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 9371657637358869921808) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 131952670539816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 139104127639725) (lf 114360350015526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79791760605869320014209028) (lf 734173610343907344) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59927477723179) (lf 9150296712871999160344) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080978823360086160) (lf 8265069192104676802624) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 68727329415253) (lf 1900648) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 711647915559436422) (lf 774708756708950046) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437512784544570687526) (lf 954849988058529820) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 2056347) (lf 9372081028500401651824) (lf 2056347) (lf 2056347)) (lf 16980599027)) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 8264898036627138740254) (lf 8523358271) (lf 8523358271)) (node (lf 16577798375) (lf 134149814779916) (lf 16577798375) (lf 16577798375)) (lf 3375385))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 9371720687753653223440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 105564659515436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826572574799) (lf 134151559610406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379382255801213173892) (lf 107212584484888) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228210727) (lf 8264916047727113371672) (lf 4228210727) (lf 4228210727)) (node (lf 729159) (lf 9372062987713613070400) (lf 729159) (lf 729159)) (node (lf 136905641205973) (lf 129754989428796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956877) (lf 1144021518340046878) (lf 9731956877) (lf 9731956877)) (node (lf 11511308769138242289688) (lf 11543085084) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 193520556802136) (lf 91268592222216) (lf 193520556802136) (lf 193520556802136)) (lf 14020088509751603462204)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 7822284265248361283614) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129453998121) (lf 127552879132686) (lf 62129453998121) (lf 62129453998121)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 139647641436176) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 136350985551916) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788341966) (lf 104465550524466) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7453250302387237781643) (lf 1134996726496591896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606373) (lf 9371846792941266337816) (lf 12416606373) (lf 12416606373)) (node (lf 5973385289) (lf 123159127523406) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 134155988795496) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 12684976283) (lf 1135017065582231580) (lf 12684976283) (lf 12684976283)) (node (lf 1990887) (lf 7231979435594699227144) (lf 1990887) (lf 1990887)) (lf 140204511772910)) (node (node (lf 10478164998020038557708) (lf 1135043453861691459) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 97926681115941660810297348) (lf 138549069316126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 129752305074196) (lf 128108474212521) (lf 128108474212521)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 10200776728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 9298276000423524368428) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 1540156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 94567463469188) (lf 113254932701212) (lf 94567463469188) (lf 94567463469188)) (node (lf 16443220133) (lf 8855446045267516456984) (lf 16443220133) (lf 16443220133)) (node (lf 16711885001) (lf 138555109113976) (lf 16711885001) (lf 16711885001)) (lf 136905641238745)) (node (node (lf 14295441557) (lf 1008911880586788928) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465900) (lf 1144030862041055260) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15906709733) (lf 6936714439023520940044) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 12953313425) (lf 900799095143366672) (lf 12953313425) (lf 12953313425)) (node (lf 13490512007) (lf 94569274638376) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 107763145932836) (lf 16846266603) (lf 16846266603)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 8264898028930557345808) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 8265096200508301541416) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 1359910) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110511187370119) (lf 878296495001272336) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 7379454317788934766616) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 8265096213702441074752) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300565) (lf 1949806) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 927828394321764486) (lf 900809546275553310) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544167936022) (lf 1134993975837704220) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 8389402717) (lf 78074452492296) (lf 8389402717) (lf 8389402717)) (lf 17114816747)) (node (node (lf 10330573028832560971784) (lf 15033983072) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516127) (lf 9371702681051725103134) (lf 516127) (lf 516127)) (node (lf 16040911047) (lf 8707709956493916209164) (lf 16040911047) (lf 16040911047)) (lf 3490073))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 843815) (lf 8265006115321614434320) (lf 843815) (lf 843815)) (node (lf 5302214667) (lf 9150449846254446313516) (lf 5302214667) (lf 5302214667)) (node (lf 8523735119) (lf 107763548586026) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767399556) (lf 774702703288090648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449600039) (lf 9371720692151699734552) (lf 7449600039) (lf 7449600039)) (node (lf 581655) (lf 123158724870216) (lf 581655) (lf 581655)) (node (lf 16980549861) (lf 8560172060188781084734) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940559) (lf 900827139132686376) (lf 14026940559) (lf 14026940559)) (node (lf 12416524441) (lf 1116987273641295900) (lf 12416524441) (lf 12416524441)) (node (lf 15101305041) (lf 7231889363602151653384) (lf 15101305041) (lf 15101305041)) (lf 1139548161054703804)) (node (node (lf 2080595987) (lf 1117015865977405536) (lf 2080595987) (lf 2080595987)) (node (lf 12953575613) (lf 9298023791147809767454) (lf 12953575613) (lf 12953575613)) (node (lf 108807751488355205353373736) (lf 8781505941087655018510) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 9371954874934276915216) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 9371873825534146887724) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 104465953177656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24740957921293) (lf 89620801110044) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685041813) (lf 131951596797976) (lf 12685041813) (lf 12685041813)) (node (lf 8120967257) (lf 123159530176596) (lf 8120967257) (lf 8120967257)) (lf 2039929)) (node (node (lf 46730922074131) (lf 1116987273641484332) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845889707) (lf 15033171996) (lf 16845889707) (lf 16845889707)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283)) (lf 1148555360443678910)) (node (node (lf 1288063580369010702) (lf 6198790635077291409424) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 125907571875973) (lf 9150539910550412492830) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835670185) (lf 130851816718356) (lf 136904835670185) (lf 136904835670185)) (lf 3277117))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962468488) (lf 1080947480969052184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192721) (lf 7822320312737077985344) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957392) (lf 1556542) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1140973575) (lf 123158389325852) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675520901284) (lf 9150666008041444212760) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 761931) (lf 9371954909019137376334) (lf 761931) (lf 761931)) (lf 1121531563521933496)) (node (node (lf 2080579607) (lf 1080969471201927232) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 1144037459110920220) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 91268860657676) (lf 16443613413) (lf 16443613413)) (lf 3244301)) (node (node (lf 15100747921) (lf 1116971880478375952) (lf 15100747921) (lf 15100747921)) (node (lf 8486430125394151096454) (lf 7822284270745919422504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 130852890460196) (lf 16040943819) (lf 16040943819)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 9371702673355143708688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668906181) (lf 9371954888128416448552) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135039063399415980) (lf 8560136018197622521894) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 92919001325701) (lf 13087408144) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125901) (lf 8855193843688383250456) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262711230484) (lf 8855446067257749012544) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905641320661) (lf 104465953177656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361898509) (lf 1008895937332641822) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120705081) (lf 11274616860) (lf 8120705081) (lf 8120705081)) (node (lf 8389369885) (lf 6567707497755597504520) (lf 8389369885) (lf 8389369885)) (lf 2072701)) (node (node (lf 101715094462601) (lf 16644595832) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266164902) (lf 130851279847436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 1035920284480454790) (lf 109960827043856) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053955576127045770) (lf 8855337969871575646252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192058063) (lf 134151828045866) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 1360147564766511118) (lf 8265006119719660945432) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 2023641) (lf 9298167929425630068808) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 134153170223166) (lf 2023543) (lf 2023543))) (node (node (lf 14026940553) (lf 1134999473396146216) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184553) (lf 1080969471201902620) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 107761266884616) (lf 942181) (lf 942181)) (lf 1139544861982818492)) (node (node (lf 1302683) (lf 1135030264486920288) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 9150485867354883948574) (lf 565315) (lf 565315)) (node (lf 136904835915977) (lf 134149948997646) (lf 136904835915977) (lf 136904835915977)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 9298275985030361579536) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071971074416623758) (lf 9371900847131911159852) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1657386792662171752) (lf 1507384) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605194) (lf 107213926793244) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16443138197) (lf 7822347312344609701912) (lf 16443138197) (lf 16443138197)) (node (lf 8120901657) (lf 139652204838996) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466164280)) (node (node (lf 46730922074117) (lf 12885426211) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004373065121946) (lf 17046683676) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8929278100447367282850) (lf 130851011411976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 12819095707) (lf 8264825971336519286800) (lf 12819095707) (lf 12819095707)) (node (lf 1026930679425286276) (lf 9298167906335885885470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150634525732254580904) (lf 8781397866791225835556) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408193))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772000427) (lf 6198817661073102192664) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 9298059838636526469184) (lf 132506252353743) (lf 132506252353743)) (node (lf 13651140118578579005490) (lf 1605700) (lf 13651140118578579005490) (lf 13651140118578579005490))) (node (node (lf 5301854223) (lf 138546786885660) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675520786580) (lf 9372062965723380514840) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 614427) (lf 9150666047623862812768) (lf 614427) (lf 614427)) (lf 1121530463204868280)) (node (node (lf 10268893331) (lf 1135012667535679552) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 1135043453861691420) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 93467883945996) (lf 16443547813) (lf 16443547813)) (lf 3440913)) (node (node (lf 123155906756752) (lf 6346391609265000529936) (lf 123155906756752) (lf 123155906756752)) (node (lf 44535120453641) (lf 9298023796645367906344) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 103365099356196) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 11342749829) (lf 8264916043329066860560) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 9298275998224501112872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574827) (lf 8560172046994641551398) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 110511187435657) (lf 1080971122617221136) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062944631225090188) (lf 7084324427007554584600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573102740) (lf 9150666030031676768320) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16443662549) (lf 104466221613116) (lf 16443662549) (lf 16443662549))) (node (node (lf 1225023080250851340) (lf 1134993975837745182) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953443865) (lf 1116985074618007580) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553499295956) (lf 81372987424776) (lf 138553499295956) (lf 138553499295956)) (lf 14020088513050675347548)) (node (node (lf 12416393353) (lf 1008919572671742019) (lf 12416393353) (lf 12416393353)) (node (lf 139650863194270) (lf 9371720695450234617886) (lf 139650863194270) (lf 139650863194270)) (node (lf 66527500754985) (lf 103363622961166) (lf 66527500754985) (lf 66527500754985)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 123154966773776) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322785372643846045710) (lf 113261241024556) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9372026984762366017742) (lf 103365502009386) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11476787339) (lf 1080947480969109528) (lf 11476787339) (lf 11476787339)) (node (lf 1466515) (lf 9371810764144247308312) (lf 1466515) (lf 1466515)) (node (lf 2023575) (lf 9372026963314640552008) (lf 2023575) (lf 2023575)) (node (lf 991351) (lf 9003083079038570184784) (lf 991351) (lf 991351))) (node (node (lf 3422773267) (lf 900827139401121836) (lf 3422773267) (lf 3422773267)) (node (lf 12819341491) (lf 13422362652) (lf 12819341491) (lf 12819341491)) (node (lf 1990885) (lf 130851011411976) (lf 1990885) (lf 1990885)) (lf 1720444884832075838)) (node (node (lf 10478020865789331144716) (lf 1135039055815114819) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 116558836432926) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 103364025614356) (lf 132506789388489) (lf 132506789388489)) (lf 3326259))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 756688302966538264) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 9371954890327439704108) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 127555966140476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 774698310208405636) (lf 286748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416491669) (lf 8265096191712208519192) (lf 12416491669) (lf 12416491669)) (node (lf 14564368537) (lf 139653010145376) (lf 14564368537) (lf 14564368537)) (lf 13872496542763149099064)) (node (node (lf 10268876947) (lf 927847087293972544) (lf 10268876947) (lf 10268876947)) (node (lf 35738221912093) (lf 1144027563506122780) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 855771350710796430) (lf 9371630615761105649680) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4899528711) (lf 9372026940224896368670) (lf 4899528711) (lf 4899528711)) (node (lf 8255299691) (lf 8707628904894762926116) (lf 8255299691) (lf 8255299691)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 734170311808974864) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 86871619387416) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085524113) (lf 131954281152576) (lf 123709085524113) (lf 123709085524113)) (node (lf 1126035163149394098) (lf 134154378182736) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 113809185431687) (lf 139646432731164) (lf 113809185431687) (lf 113809185431687)) (node (lf 7986470969) (lf 864777994168942620) (lf 7986470969) (lf 7986470969)) (node (lf 2056413) (lf 9372063005305799114848) (lf 2056413) (lf 2056413)) (lf 8389615723)) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 7379454321087469649950) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 114358605185036) (lf 7047274567) (lf 7047274567)) (lf 3391763)) (node (node (lf 303139) (lf 8264852992934283558928) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 9298059825442386935848) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 93469628776486) (lf 68727060930605) (lf 68727060930605)) (lf 3539279))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 7084306408210998558736) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 136350717116456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091621) (lf 127554489745446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 9297870665461944008728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670224) (lf 8855365002464456196160) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 68727597867109) (lf 130857722298476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7600770206283894702214) (lf 878296495940796446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544570687510) (lf 1008893184392282140) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 137453719077018) (lf 9372081032898448162936) (lf 137453719077018) (lf 137453719077018)) (lf 16980599019)) (node (node (lf 10330573011789929414664) (lf 13826023502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 8855193846986918133790) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 1146892) (lf 15638257863) (lf 15638257863)) (lf 3408153))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 7600923344060025405484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523751535) (lf 101166478721066) (lf 8523751535) (lf 8523751535))) (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2886000655) (lf 8855211858086892765208) (lf 2886000655) (lf 2886000655)) (node (lf 974937) (lf 9372081002112122585152) (lf 974937) (lf 974937)) (node (lf 16712114405) (lf 130854501072956) (lf 16712114405) (lf 16712114405))) (node (node (lf 114908697059469) (lf 864783491727163427) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526441) (lf 927836086473162780) (lf 12953526441) (lf 12953526441)) (node (lf 193520556802128) (lf 6789149491433807593480) (lf 193520556802128) (lf 193520556802128)) (lf 139105067245805)) (node (node (lf 2080612379) (lf 1144030866671910996) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028284) (lf 8265006123018195828766) (lf 175926223028284) (lf 175926223028284)) (node (lf 66527500509225) (lf 129751902421006) (lf 66527500509225) (lf 66527500509225)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 8855446040869469945872) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 138550008840236) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983758) (lf 114361155321906) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1135014318682636312) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 113259898847256) (lf 12416606357) (lf 12416606357)) (node (lf 8120901717) (lf 131955220676686) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 134156257230956) (lf 17114783987) (lf 17114783987))) (node (node (lf 801725406134829203) (lf 1008900880973979692) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16845873323) (lf 1144024264971190300) (lf 16845873323) (lf 16845873323)) (node (lf 1892547) (lf 8560145008904202862600) (lf 1892547) (lf 1892547)) (lf 140204511772862)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 139648580960286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803273) (lf 1212436) (lf 136905372803273) (lf 136905372803273)) (lf 3178809))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 927825091356753944) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 9372062976718496792620) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990184) (lf 127556100358206) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 94567664820356) (lf 116559171977244) (lf 94567664820356) (lf 94567664820356)) (node (lf 16443220117) (lf 9150593950447406153752) (lf 16443220117) (lf 16443220117)) (node (lf 14564270233) (lf 139654620758136) (lf 14564270233) (lf 14564270233)) (lf 136905641238713)) (node (node (lf 14295408773) (lf 1008913531800387648) (lf 14295408773) (lf 14295408773)) (node (lf 11658900736126696652828) (lf 1080987063388209180) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16443580645) (lf 8707601870102859120652) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 15100797073) (lf 9663905808) (lf 15100797073) (lf 15100797073)) (node (lf 15503843527) (lf 7379562412976084877352) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 114360215797796) (lf 15906726091) (lf 15906726091)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 10773348923201055662114) (lf 8855193839290336739344) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 119311039013061) (lf 8855446054063609479208) (lf 119311039013061) (lf 119311039013061)) (node (lf 1135039063399416036) (lf 7010591501604692099110) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110512261111943) (lf 864780748316999696) (lf 110512261111943) (lf 110512261111943)) (node (lf 59927477723149) (lf 92369177608216) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 1998964) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 927828394254614662) (lf 10940039198) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515577) (lf 1144001175226662940) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 78074452492296) (lf 6510321693) (lf 6510321693)) (lf 2089211)) (node (node (lf 10268893333) (lf 16107044899) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 7379472335485979164702) (lf 1040447) (lf 1040447)) (node (lf 16040911015) (lf 103363488743436) (lf 16040911015) (lf 16040911015)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774343) (lf 8855301925681393827856) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 9371810775139363586092) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 114360618450986) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1138699) (lf 878296495538143256) (lf 1138699) (lf 1138699)) (node (lf 7449403407) (lf 7379562404179991855128) (lf 7449403407) (lf 7449403407)) (node (lf 974871) (lf 131954818023496) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 8560226103384309628990) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731940489) (lf 954870334661230632) (lf 9731940489) (lf 9731940489)) (node (lf 16711622825) (lf 1144008871808172060) (lf 16711622825) (lf 16711622825)) (node (lf 15101272273) (lf 101164197019656) (lf 15101272273) (lf 15101272273)) (lf 1139548161054572732)) (node (node (lf 2080595979) (lf 1135030259721961507) (lf 2080595979) (lf 2080595979)) (node (lf 12953575609) (lf 9371810767442782191646) (lf 12953575609) (lf 12953575609)) (node (lf 136905372803303) (lf 104463134605326) (lf 136905372803303) (lf 136905372803303)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 9150666003643397701648) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071971074416656582) (lf 8265096202707324796972) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913489) (lf 114361557975096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 80999653353768227677749252) (lf 107212987154460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16443220147) (lf 136349643374616) (lf 16443220147) (lf 16443220147)) (node (lf 6510288921) (lf 131955623329876) (lf 6510288921) (lf 6510288921)) (lf 66528440295481)) (node (node (lf 46731190509587) (lf 1144008874291871788) (lf 46731190509587) (lf 46731190509587)) (node (lf 855787295240175770) (lf 16107044892) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 1288063580368977934) (lf 6346364587667236257808) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377182341) (lf 9298113863140357341214) (lf 125908377182341) (lf 125908377182341)) (node (lf 9150666052579048063176) (lf 6272640672762163413028) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 1116976278524887064) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506990739664) (lf 114362363281476) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 2080514063) (lf 131952334995484) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520901268) (lf 9298239960631389061144) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709)) (lf 1121531563521802424)) (node (node (lf 204823) (lf 1080971125838446656) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 1117024657037197340) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 93467883945996) (lf 15906676933) (lf 15906676933)) (lf 3293453)) (node (node (lf 15101075609) (lf 1134986279256293392) (lf 15101075609) (lf 15101075609)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1343524) (lf 16040943787) (lf 16040943787)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 11611218085) (lf 7379472327789397770256) (lf 11611218085) (lf 11611218085)) (node (lf 128106595131529) (lf 9150666016837537234984) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 103365233573926) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 110511187370117) (lf 1008913528579162128) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 9150341748868272947224) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206597) (lf 9150593972437638709312) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114419) (lf 107764488110136) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 927833887449874460) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 6789068426640514777096) (lf 15101305045) (lf 15101305045)) (lf 68727732084845)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (node (lf 17114341567) (lf 8855211861385427648542) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 81373390077966) (lf 1908841) (lf 1908841)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1035920284480454790) (lf 9371846788543219826704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 9150485875051465343020) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 1392682) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403029131) (lf 13087473688) (lf 10403029131) (lf 10403029131)) (node (lf 1360147564766478350) (lf 8855301930079440338968) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1777815) (lf 9371954905720602493000) (lf 1777815) (lf 1777815)) (node (lf 8121147507) (lf 8781587035567761784900) (lf 8121147507) (lf 8121147507))) (node (node (lf 936828446616682632) (lf 1135014319756378152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136902151184537) (lf 1116998268757737500) (lf 136902151184537) (lf 136902151184537)) (node (lf 106994141370981130044981282) (lf 114358336749576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 1269907) (lf 1144037463741677664) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 9298059819944828796958) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 90169885884436) (lf 136904835915945) (lf 136904835915945)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 9372062961325334003728) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071970524325265550) (lf 8855446056262632734764) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657386792662171728) (lf 104466221613116) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9887652997286160605188) (lf 107215269134364) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12685090981) (lf 8855364980474223640600) (lf 12685090981) (lf 12685090981)) (node (lf 15101272277) (lf 131956428636256) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466033208)) (node (node (lf 46731190509573) (lf 12886237248) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126003272882405530) (lf 1008919572671741980) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 10671546511) (lf 8855121781696298680336) (lf 10671546511) (lf 10671546511)) (node (lf 1026937276495052932) (lf 9371954882630858309662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579047833768) (lf 91270471270436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440961))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (node (lf 15771984011) (lf 6346391613663047041048) (lf 15771984011) (lf 15771984011)) (node (lf 123709085573265) (lf 113262583201856) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 127557308317776) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 138549404860444) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228325427) (lf 9372080980121890029592) (lf 4228325427) (lf 4228325427)) (node (lf 1007643) (lf 9298240000213807661152) (lf 1007643) (lf 1007643)) (lf 2056315)) (node (node (lf 10671562903) (lf 1135014321366990912) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 1144050653250650140) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 123158188507288) (lf 7084261372214724771856) (lf 123158188507288) (lf 123158188507288)) (node (lf 57729259986953) (lf 9371810772940340330536) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 8781695104366632828964) (lf 1941613) (lf 1941613)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 15369314469) (lf 8855211853688846254096) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 9372062974519473537064) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584211051) (lf 114360350015526) (lf 7584211051) (lf 7584211051))) (node (node (lf 110512261177481) (lf 1144003925214478352) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763674252) (lf 7379472332187444281368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098999269854716052) (lf 9298239982621621616704) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104933028069) (lf 107764756545596) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1225023080250851336) (lf 1134996726899245086) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524816023593) (lf 1134999473395925020) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 90169080578056) (lf 1843297) (lf 1843297)) (lf 14020088513050675347516)) (node (node (lf 14563877001) (lf 1008922877850550356) (lf 14563877001) (lf 14563877001)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 104463134605326) (lf 66528037642341) (lf 66528037642341)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 131951059927056) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920481182758551566) (lf 116559775957036) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144046262788374758) (lf 114360618450986) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13624270987) (lf 1080947480969371672) (lf 13624270987) (lf 13624270987)) (node (lf 1990835) (lf 8855337958876459368472) (lf 1990835) (lf 1990835)) (node (lf 135254427353238) (lf 9298276015816687157320) (lf 135254427353238) (lf 135254427353238)) (node (lf 1040503) (lf 130855843250256) (lf 1040503) (lf 1040503))) (node (node (lf 10109040946669330530323) (lf 11544059948) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 12819341483) (lf 954873077803057180) (lf 12819341483) (lf 12819341483)) (node (lf 1876163) (lf 1114120) (lf 1876163) (lf 1876163)) (lf 1720444884563640382)) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 123155906297886) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 104463537258516) (lf 132506789388457) (lf 132506789388457)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 774702701744455704) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523123217) (lf 9150666019036560490540) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107217) (lf 129754989428796) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79174300680324) (lf 1335324) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187365) (lf 8855392002071987912728) (lf 16443187365) (lf 16443187365)) (node (lf 15101272265) (lf 136355548954736) (lf 15101272265) (lf 15101272265)) (lf 136905775554793)) (node (node (lf 14295408787) (lf 927847081589628992) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311917) (lf 1008922871206674460) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 10671562897) (lf 711647907975233552) (lf 10671562897) (lf 10671562897)) (node (lf 98531217785703672605851654) (lf 9298275992726942973982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 101166076067876) (lf 7449960523) (lf 7449960523)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 878285499884830736) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 7822131139562495524888) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 136352327729216) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007157) (lf 1704016) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 139651063988252) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228276263) (lf 900806791724777500) (lf 4228276263) (lf 4228276263)) (node (lf 1810587) (lf 9372081019704308629600) (lf 1810587) (lf 1810587)) (lf 8523833459)) (node (node (lf 711652314142883974) (lf 954873085252239432) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 92369580261406) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535)) (lf 3178773)) (node (node (lf 319523) (lf 8855148803294062952464) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 101166210285606) (lf 68726792429613) (lf 68726792429613)) (lf 3375445))))) (node (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 7379454313390888255504) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 138549740404776) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823917) (lf 129753513033766) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110510650499207) (lf 878294295977984016) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124849165) (lf 9371657641756916432920) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898621072) (lf 9298086860234290741312) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 68727597867093) (lf 134156257230956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927820697673220230) (lf 864780749256523806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512781245633052694) (lf 1080950779503951900) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 10330573028832560988180) (lf 14228414548) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8523358271) (lf 9150341752166807830558) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 97865930522636) (lf 15638257831) (lf 15638257831)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335911) (lf 105562780467216) (lf 335911) (lf 335911)) (node (lf 1663051) (lf 7822284272944942678060) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 103365502009386) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793297612932) (lf 878294296514854936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449436199) (lf 9150359763266782461976) (lf 7449436199) (lf 7449436199)) (node (lf 729111) (lf 113263120072776) (lf 729111) (lf 729111)) (node (lf 16712114389) (lf 134153036005436) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956873) (lf 864783491928686632) (lf 9731956873) (lf 9731956873)) (node (lf 12953526425) (lf 1008900880973791260) (lf 12953526425) (lf 12953526425)) (node (lf 193520556769360) (lf 8781397851398063046664) (lf 193520556769360) (lf 193520556769360)) (lf 139104664527069)) (node (node (lf 1946378259) (lf 1080987068958376032) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 8855301933377975222302) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807456308923179341512744) (lf 1163278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 9150593946049359642640) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967695) (lf 139649520484396) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1458226) (lf 1974385) (lf 1974385))) (node (node (lf 24740957888523) (lf 1144003925751349272) (lf 24740957888523) (lf 24740957888523)) (node (lf 16443187379) (lf 116558433779736) (lf 16443187379) (lf 16443187379)) (node (lf 5973385241) (lf 138552290541646) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 134156391448686) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 13825064988) (lf 12819259563) (lf 12819259563)) (node (lf 1990891) (lf 104462731952136) (lf 1990891) (lf 1990891)) (lf 140204511707326)) (node (node (lf 1288046537603203086) (lf 684626310076760080) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125908377215173) (lf 9150512888952648220702) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 101165002326036) (lf 136905372803241) (lf 136905372803241)) (lf 3195197))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 954846689523630104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750363153) (lf 109964048269376) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367919587536) (lf 129755123646526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 116561319460892) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 9298167903037351002136) (lf 16443023509) (lf 16443023509)) (node (lf 16711884953) (lf 139654889193596) (lf 16711884953) (lf 16711884953)) (lf 136905641107641)) (node (node (lf 954846693886673028) (lf 1080969471201902627) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423205656064000028) (lf 1117015860944044060) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3293449)) (node (node (lf 15101075615) (lf 1008885487810871312) (lf 15101075615) (lf 15101075615)) (node (lf 13893165191) (lf 105564391079976) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 127554355527716) (lf 15906726059) (lf 15906726059)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9150341744470226436112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 9150593959243499175976) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167084) (lf 101166210285606) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 92918464454789) (lf 878307490117713936) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 7600815246673852039192) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262711230532) (lf 9298113881832055013440) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13724936101522781798484) (lf 7010609525898806263864) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 864783491727163420) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 6051198663690790535176) (lf 8389369941) (lf 8389369941)) (lf 2056435)) (node (node (lf 10268893321) (lf 16107724912) (lf 10268893321) (lf 10268893321)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 16577781927) (lf 104463000387596) (lf 16577781927) (lf 16577781927)) (lf 3375389))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 92370185240710) (lf 9298023783451228373008) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893197963) (lf 109962706092076) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 127554758180906) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 7449600015) (lf 105563317338136) (lf 7449600015) (lf 7449600015)) (node (lf 1540295949652901910) (lf 138551887888456) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 16443547861) (lf 114361960628286) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697043081) (lf 1008913530189774888) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 12885426204) (lf 16711622809) (lf 16711622809)) (node (lf 123709823844560) (lf 103363220307976) (lf 123709823844560) (lf 123709823844560)) (lf 1139548160517701820)) (node (node (lf 10671579283) (lf 1135030262339436640) (lf 10671579283) (lf 10671579283)) (node (lf 12953559225) (lf 7822320294045380313118) (lf 12953559225) (lf 12953559225)) (node (lf 132506789404873) (lf 129751902421006) (lf 132506789404873) (lf 132506789404873)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 9298239956233342550032) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 936862535504150670) (lf 9150539918246993887276) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129722695761) (lf 127555697705016) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887580933094851559428) (lf 92369915805724) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12013838485) (lf 138548666662936) (lf 12013838485) (lf 12013838485)) (node (lf 8120901705) (lf 136353669906516) (lf 8120901705) (lf 8120901705)) (lf 66528306077753)) (node (node (lf 15944596496389) (lf 1144021519279570988) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004373065187498) (lf 16643981340) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 8781695088973470040072) (lf 1990819) (lf 1990819)) (lf 3195139)) (node (node (lf 10551816850382935736334) (lf 7084234350616960499728) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026937276696404162) (lf 8855446048566051340318) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150666052579048063144) (lf 91270471270436) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1134990677302804504) (lf 1400875) (lf 1400875)) (node (lf 132505178595529) (lf 8855337980866691924032) (lf 132505178595529) (lf 132505178595529)) (node (lf 8255348851) (lf 127556503011396) (lf 8255348851) (lf 8255348851))) (node (node (lf 43432789811215) (lf 131954482479132) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098979476094877844) (lf 9372026936926361485336) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 761883) (lf 9371954912317672259668) (lf 761883) (lf 761883)) (lf 9187586568371679461560)) (node (node (lf 188435) (lf 1116999922857476160) (lf 188435) (lf 188435)) (node (lf 1548461) (lf 1135039055815114780) (lf 1548461) (lf 1548461)) (node (lf 15906676901) (lf 6936741460621285212172) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 15101075601) (lf 1143993478645252112) (lf 15101075601) (lf 15101075601)) (node (lf 57729259987013) (lf 8855301938875533361192) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 101166076067876) (lf 16846250155) (lf 16846250155)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 94567664025616) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 9298239969427482083368) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135039063399366828) (lf 8781505954281794551846) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 110512261111941) (lf 1080943082922598416) (lf 110512261111941) (lf 110512261111941)) (node (lf 846771849111306380) (lf 9297915701458217795608) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 9298167925027583557696) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 127555697705016) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 1080950779503992862) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 1008898681950502940) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 8559955857719852957704) (lf 16980386013) (lf 16980386013)) (lf 68727732084797)) (node (node (lf 12416393365) (lf 17046986878) (lf 12416393365) (lf 12416393365)) (node (lf 140200686117023) (lf 9150359766565317345310) (lf 140200686117023) (lf 140200686117023)) (node (lf 66528037642343) (lf 90169483231246) (lf 66528037642343) (lf 66528037642343)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 113259361976336) (lf 126455045701766) (lf 126455045701766)) (node (lf 61028197523471) (lf 9298059827641410191404) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485263) (lf 101166478721066) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476770955) (lf 954870333587488792) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9150449835259330035736) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 9150666034429723279432) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 129755526299716) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 900814488306286627) (lf 3422724115) (lf 3422724115)) (node (lf 136901614182553) (lf 1135012667535654940) (lf 136901614182553) (lf 136901614182553)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (lf 1720444884832141422)) (node (node (lf 1269899) (lf 1117024662070427760) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 9371846796239801221150) (lf 1614019) (lf 1614019)) (node (lf 128108608430249) (lf 91269397528596) (lf 128108608430249) (lf 128108608430249)) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 9372080975723843518480) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 9150593961442522431532) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 107764756545596) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 95117487743115) (lf 109955994902556) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685090965) (lf 9150512885654113337368) (lf 12685090965) (lf 12685090965)) (node (lf 14564368585) (lf 136354475212896) (lf 14564368585) (lf 14564368585)) (lf 113643491687329514818043960)) (node (node (lf 10182981044251920580612) (lf 12885450816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004372394033306) (lf 1117005965339246620) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 12819095703) (lf 9150269686876188377104) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 9150666011339979096094) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 93469494558756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 7084261376612771282968) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595473) (lf 116561118134336) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 129756331606096) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431691) (lf 138546787147804) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825623079) (lf 756691601501437980) (lf 3825623079) (lf 3825623079)) (node (lf 1558312547454107674) (lf 9372026976508780085344) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 8523849851)) (node (node (lf 10268893319) (lf 1144019869408149568) (lf 10268893319) (lf 10268893319)) (node (lf 16980123837) (lf 1144052852273938460) (lf 16980123837) (lf 16980123837)) (node (lf 9003074085041038983332) (lf 103363488743436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522833)) (node (node (lf 123158188507280) (lf 7379409277394614468624) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729796874309) (lf 109962437656616) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 129753378816036) (lf 68727060930667) (lf 68727060930667)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 9150359758868735950864) (lf 11611185285) (lf 11611185285)) (node (lf 8560226109437932765320) (lf 9372080988917983051816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574823) (lf 8781695105466144456742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 110512261243017) (lf 1144021517400522768) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098997070629994644) (lf 9372026958916594040896) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104933028053) (lf 114361826410556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1225023080250834952) (lf 1134993975838007326) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524816023577) (lf 1144006672784883740) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585320401323098192) (lf 6789140484234552836104) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14020088513050675216444)) (node (node (lf 119309428007049) (lf 1080980471888609364) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047702584) (lf 105563719991326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528037642313) (lf 107761669537806) (lf 66528037642313) (lf 66528037642313)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 136349106503696) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920481182758518798) (lf 123156845821996) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080995317913796814) (lf 129753781469226) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476885643) (lf 1080971123154092056) (lf 11476885643) (lf 11476885643)) (node (lf 16308920467) (lf 9150485864056349065240) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 9372062992111659581512) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 129757942218856) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 13087637548) (lf 10403094675) (lf 10403094675)) (node (lf 12819341467) (lf 1008916274136809500) (lf 12819341467) (lf 12819341467)) (node (lf 1876131) (lf 6789203534629336137736) (lf 1876131) (lf 1876131)) (lf 14093884496544902529086)) (node (node (lf 10478164998020038606868) (lf 1144046259834699888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55531042054213) (lf 131951999451166) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 864774695634042904) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 9298239971626505338924) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 130854501072956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 774698310208405636) (lf 548892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443187349) (lf 9150539907251877609496) (lf 16443187349) (lf 16443187349)) (node (lf 16711950553) (lf 138554572243056) (lf 16711950553) (lf 16711950553)) (lf 136905775554745)) (node (node (lf 10268876933) (lf 954868685058244672) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311901) (lf 1080980466318344220) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 12953313433) (lf 756683904920027152) (lf 12953313433) (lf 12953313433)) (node (lf 13893181639) (lf 9372062969021915398174) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261412394) (lf 103365099356196) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 89619861569552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 8264852997332330070040) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 138551351017536) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867123) (lf 129757942218856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124955787) (lf 756691601501478942) (lf 113810124955787) (lf 113810124955787)) (node (lf 3422871575) (lf 10603446300) (lf 3422871575) (lf 3422871575)) (node (lf 2056395) (lf 9298276037806919712880) (lf 2056395) (lf 2056395)) (lf 8523833451)) (node (node (lf 1253401) (lf 1008916274136809539) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 7600815249972386922526) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 129751768203276) (lf 6912794663) (lf 6912794663)) (lf 3277077)) (node (node (lf 352291) (lf 9150296708473952649232) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 116559507521576) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104396091627) (lf 103365233573926) (lf 139104396091627) (lf 139104396091627)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p36989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412e2cf86d89f730e447dc451f8992119428f50499d9a009a823c47708a5405e1b69016a08b01e40c24fdf8d7a40c27b8c1bf1ee23f7a821c6f72043408476950418992119c290503f8a32127281ec86f10da3f1281dc50d1f7d40e63e887d910de207c3cd881d1fe2072281bc3890c4a0e943e8886f0f3621b40e484ad0e7940d63128656a0673efc0b5882103921e963ee87a4a0630e3439c502f8a061cb2816c79f060a40ae42b87bea05314342668fbf030e409e40c902590ae1e1a811c6c30d7e154a810c34f1f853dfe7bf81c8a03f219c4328720a03b1bdc1af8fbaa0370dc439650198a2e405e383872ca02b12bc3c1886f100d404e3e887d910de207c3cd881d0392404627785229f770e0c7dd8fc49ef73dec4364849909e21227edc50d1fb5403e31a844c9fc73f8c3cd500d8e161c242a9500b803a038a7ebc7090cf51e8e3d18fd70749402638683990e95401e3ec8f890395401640f881ca007116473e4f458bc2196c7a24fdb899a3f6c291500182da061a7ffc1bf1ffb1e443c24f75834a05ac7ba81c89dcb3b940c34ffb86220e8a7fcc17b01570f8c25e40a98152002c0554ff78a2e1cb27c8c5b91f213fd618883a68ebb16042b1875c9fe703b40e64ff1894e148a7f7c16d1f453fb634a86a50aa53fae36086910d3a1c047f4479382a21e4a7f4c7431fcf18b431885529fcb3b5440a886f0f363b4a7f1c86f10293f86291881510de3f7e3cd886d1f393e7e2898f9e9f47131c7d147c38fba1f0a7eeced51fb70e8c7ecc81d1faf207c3ec4fd5828e0ba27e9c4e30b8a1bc27d2cfa50ffd3f4640a8fcf90de21b27e6c6f71daa20547e5c86f10da3f0a7e4c11103793f1e37b8fc58d7a0e0c39c4fc38d7a0e3c39c4f9f87123e7a7e0c5c50cd53efe26685229f7b1ce47ddc86d10de1f441d14fb98c4a1cea7dbc50b1eee3e9c43284a510ce205c2914fb58d7a0e0c7d34fb387be108a7d8c86710c93ebe40b8ed49f5b3be476a480190ae20027d5c4c11f53124c2d58ed49f4f1bdc7bb873910ca3e9643388709f47124c0c38fa18ffe219c3c24f9f8dee3ddc43288670f3a21c47cecef103913e6e3cd886f102a148a7ccc70d0d823e5e1ca87449f2b1ffc433879c8f27124c40088570f2606fa7c9c5810e853be677c88649f231b042d685530e1618b43a14f8f81de04727c6c67d0e3d3e2e348869d0aa53e2640f87a28f23219c3c84f8789761bb27c2c07102393e0e40e881f10b53e061c08edd1eff0e8c7bec79b1ef721bc3e84f798d821d127bbc6f70e3d3dd60df8f738f363dc6437878e886310c42824f6f8d823db635384d90dd9083e01d820e9ed70c7c26981889ed310bc7764f67816e185a2c8c5910b1e12f27b2c5ed0c7908d6102859104693d8e42d8f61903e1e2a7afc0b701b53d763db87a69eb7158c2e74f598aca173a209c5670826174a7a2c5630c2103962c38f4481c3038400680e49e5316342f68f29046d3c2e25884b31e151f2e41a87ca9eaf160431e4f558a2a12727a9c4e30b961bba7a8c0bb04ed0f161d983c49e9f3b3407147e590261f927a6c1fb0abe08327a5c6470c193d2632385ce909b135c25e475d8cb6174211ac06d0469125e02684968de71d7442646eb8dd612cc3794f47836e06d40134f4580ce08da3a6c74d00113d0e03382770a8208da7a0c1b506a11d3e3a780089e7f0ecc2ae848d07893cf626b849c8f6f217c3db484b83121d863b0878c8eb31a3c0ac875910951cae39584fb0e650f561db83d49e7701b425e4f398b02174279bc5810b9d3cd60338232905714d43ae882a9e670ee4034844b0b160faa798c60d1e5f178c2f285048f73179c13b47558eaa1ee2796c3b7009e15d41e9478189b2127a3acc7590f013cae2f386109e53005413b476d90261db23f0c76b109e1f82412c203009e15d411147a9909e1ea23a9c753104a14d230bc5ed04ed184e30985390c2d3c9e3b78f2590de1e6a791c5670b993c862b68728821712bc3cf8857101104260848015021528ce7918f2114653c8e5198cad08c6329a790c46908ba331278fcf1f1d8528ce51b8a3d08b628ca78fcec50c923b1a78ec26b04c615a42e64f1b8182141278cc6770aca1ac278bc5530c66184278ac0bd0a093c4e2f086449e231adc36c8f0f874e3c3642a88570fa93c2e296874309fe11322ebc83d0fdd17562eb85370ba9373626a84bc83ff07f40fd81ff1b99104e209840709793c262f6863e8bdf17bc13b4f0786aa3c16388870f0aa53b8677081db0362009a212c3e107c608da20fc4250962107a24bc3b7092e15c41ea45e98bd617a42824f03885a14142f484549e0313940d045ab902e16a643387fe8a6316ac29885a89dff06c40614efd837a200442b87929df714340de85210f223be643388168ff310bc22a475f8ebe1fe277bc4dd08da3bb477ac4f90a5d3bce195816303413bc625687389ddf0f7c2294eed87be11b42274eeb8e1a1d1a321cd231a5a090c69b46418c8615043204ee989a605ac18f81cd1dcf0624772c79b10de1e0a771c739069f1e8c40f8876869b0d3c281834c9dc305e40d781da9dbf15942e64edd834a3b5a76dc6030c16154a76cc4d306321b5276bc3811da53b5626085090a453b4e0b881c89da311ac26685269d9f133428f4ecd816a02e42824ecb83f6083a764c04501b9) (ReplayFast.packedGroup 6 0x129484d4a9d8d422a6e19786ea92771aec36c493989b64302213ca9b0a2e062c213479ba1ae0ea2213c93917c6308c3cd9101084e2a6c28b81c521fe13742ea8a9d186a31742d1893a953b24e454d8427038a145c611879b21fe137454e50ff97c614bc0f8813308f6175454e8aa7186a317403e85a31a6d2a762ea8be3220243e461985a512770ce4727493997c6308c3cd9101084e2a6c28b81c50e0e41cc88284b309aa2a741b8872d0e5e19f434c86ab21fe441c3a183390cb6393c2d2893b12723f9a883caab213a314a54eca9b084e071428b879b220a135425f907317c6308c8808707153a43fc33e901a953b0e2478890bb0b4a2a72882c52f220711fc0f85101863a0c6c55350ff954e427462750fd8a2243ee0a88fa28f372a6c28b818b0f353b5e25686d898931e443e9479b884e308c0d28be30f36129c252830f1dae0e043dfc79f10ae1efc85b479b9536138428b852f08ae07ac2138c23034a1c1c5f190fb143e0c3c76b83810f3621bc3e8876f0ffa0e7c1ac872d0cfa1ab46278511092606e408d811f01de01ec624846d186943ee54d81eb17c6308c213831d01c243ea6e0cdc11afa06e472d50fb832e36140dc8f80a1f31684741410b82e2042a87bc3d9080943d632c885510ae20e2876c147207f136481f50e7870243ba7a2cf450e552a6e2138a9b034a2f8c7cdc30f185b3b5c1c090909857080c1754c278a1a06946134c298d821bb2613cf9b1dad2a6e6158427034a1c1c614850d184e2a6c7df8c2d1029309e2138c291856069438384e7184e30b6437879b1859309e286878f102a3b54613869f21cd30b68728ed3185a0df47bc50df85d6437c1764c2b884e2f8c61590ed18ae0e140d290f4a1770e2435b831d02d6429685d90a4a1eb0c748488ed68eaf00244098756a1e70c3c1d350eda1da310a878c81510de1e6c76e50ef8a1a069481950c18d5a430230bc2070c2d41de28c9076a1db109c6158be3063a0e1485a50eb8cb61caa874c0770311439e28c872d093a0d640a381bea1cb0e3c76950e3828e124a615cc2b1851437e0258222a0eb1aec18b86d8985730ac2138f298a1a069482c8d278996148a690c3df201d065e6e281971ca5109e7948427171d200e40f88028eef1f743bb44278a2e062c2134c25a04a1dca610cd4f1a4208fc69347f190de1fc2213c42717c60c3c0f083391ca51ef635b90de8f73081c3dc4427884e30ac3c6c51703171c1c350901a8307062c2538182884f06cc28b870717c6078454d84d306421ef483a8c2d0e8a1d1c25984bb0c3214bc0ed850502da115c22380e7084e3084612878d087a1f743fd507586e241d2870c38d216d41d60f08a9b0642134c383907510b6207c3c5816d184141d635b851720e91ef60f08a9b0642134c1be8399185a1adc0b6822706121ef443787831841437e31286570e7a3f3c41b4f2986e23ca286ec6e91fae3e4286dd0850fa1436627a84ed037d435e0c390d5a04a1f52869c4a7094a0c22866c31d219943462d284cf00f60f6422e8404a19f1f6c1d450cda0aa432e40e881f0fb20ea241dc83d10753e1e25a8f86a1931b0c2d686e89fe305b48144f299fe23ca45c750c78b421b6279ec23d1a593ca679e870707323de40d9835104120d4c863833917c60c3c1bf82271c1a3ca477550c78e0e0e640d9835104120d4c0ba81db01763d0c8634f3d8e0e0e647bc8c2918562f8c26590c9062e2a6c0b68c210f0e215c40c903a9843061c0c4814702a201f46138c210a321ab479e50c98732077438381b306a605d40ed80bb06a208245f18f43062e2f8c1138dfd1bfe065c6db81b901c235a27f8cff1188d431e5f1837f21793fc67f88c22a18b0e1c1d350bf865e1a8439590bf0dd940fe34f903e9fe330fc5f1850d061e0e0c7f850c3a10a205282ec4c720b90ab61568da6a18314648274ff18d7a089c1d387d10fb221bc40f87bd103a3fc41844643871a42f2126ce05049a190a85fc6050bfe408a85ec2271c0142ee43790b98fa20e9a85bc227061142d67ec9054a16721d43dac83d0f6942c60b68307048a0622432c6b70dee0e1c7de485390a62192803c0ed200e0e92850c4d3214142be269851302a21a1c856c49321121b52855c151212d42a60b2815d004d429e28c8730a0a3142c37b9050a14b1e6c43681c9214713d439c47ff8a1e1ffa850c1871ec61b52429c86710a5427e3cb881f10d51ffe37b86b7098a1a1c3ff509d8a2205440b58fa2a1373b8c0e4509989f613f41a850978d0e124a84ac51309a61a1c3c95093839242467be83a6a11f111c084508d9ef60e923ffc4930ffe200c433881f10a621c4435908b8da21cdc324871aa11316a442950878d6e3e9a842c86f0f79420e42986d4a1033f3c428480790de201c257507f8d8a1b1c2a9507d8e5a1cbc2f0856b0c2141ee15b83049fb33f641d3507989ea3f0a83bc4db093941d6396867d0da941ce23c907189ba14ba3edc7dd0fb541be43a87f7907a1fda836c1510d0e3e8a835c67d202d41a63808744a0cf01e40c4506586ee418e35685190e5941861bf83a2a0bf145c80b505b834a416a82ec151030d410e1c79042a0b714342919059902a21bc3cd905787163b4a82ac4cb20a7143429150518e723f442914fdf90de21b47ef413986060c2409c82b8a09f058c24e504d899e)) (q (ReplayFast.packedGroup 6 0x1241e8521989ce171c19b86f0a42f03ec013521580ce08da909c5a520e9484636086f08f171b043c5520f8246113a906c5f50cb1482e7f18520a4131c04903c6c10e85481625884b90341480e35e9174a40317042a951ff89ce0cdc0d0516387b2458a8fec57507a947ee1748f1905e547e63fb881aa3ef12ac21d51f58b2a1b428f9c4f3038d47c61de8490a3df178430851ed80c209928f5c16d228d47a63c881bca3cf01e48ca515182da45428f2c5c70dd5478e2c0863ea3c319f424951df80920f4a8eec16b01de06148edd0250fe9476605980dea3af11bc8cc51d58b8e0cb437551d387b203bc8e887f4a27b44f424951d18fda10128d1d1a320b9473e3838728a39b017405151cb8b3e46aa8e4c3992389471e353832d0dd947163868744a3871fdc3d040ab80ca02aa8e0c7070a09438e33e90e290c3124c0c2867d095621828dfc6f70e6d46f625686d4a217442c0df51bb8a2e14ba8dcc7f11f9e10e48dbc4f10e6d46d61e4841ca3673c947e79079a0f243928d8c553235f10b4317844ca35b1bdc35b87369dc703b41c88ee3039946ae8ca8f63127546a601f80a2a0631e0c7e79030a34f05448d2c3192105468e3b08878a343150c35851438176185a3fac79f0fea450a8cfd1951ec63b62200c4ab0801467635b8738a33718ac39e51138cfa444a224c5e9089210ca49dc319127546661ef844ea32f4324887872ca32b05b418c8188a3271adc82851918972113a8c7c0b301c546367c481cca2f745ec3fe518b89be14ba8c4c4b10a5d3bf628981511dfa42aa8c3c39121dd46160b581a5038d460e0d981daa3031bdc38d517f8a121a1c76a85ab091d45f62868523034a20548bdcf25038d1d7e3af883ea2e345c43a551798632061a0bcc179004d45de35b91758dee1ce28b9d0d90e3d45c630c843e9e2f138c2e58f17084145be434871ea2db16a425783f1092145ae0388184a2d3165437751678ae20f4a8b2c3d9087d458e313843ea107131c343850f09263e8c2d484ad210545862ad8ecaa2bf14842d58492a2bb05e40a2515b8b1a08da8acc4a11e5a0bca8abc7010e8d1d5e3ab8808a2ab446c7c4887722a7189439e43dd87ba20228a8c31920b9453e1fa8806a29b159c1e9514789a60544855913d9f4206121ffc3ff0da144ce28a84d50a5d438633e8ed8a1631a1c76c4fab9f06149a1ffc4a907fd3e7e38087429e8744cc3a14ecf8a1a3b3a78bc4b70ddd3bce24c849d02ca0f4a690c30d200121be02683d28e9f1d3c06848678c4a0e3439e4861a28e101242fc6f71f711d462b383ce843b087410d83d48e9f1d443b5414b805a052c03f874f0ec9215e1ef841a90ab0c5489e484f8ada0f4a422c03f0086126a421c063097921063138654907b19f40a3849e906b0c5485848338bc23c5a3f7c4e70fdd1e4e288879290631af487048298a123eaa413c35f1f3d208e2378d20841f1584107481f840e3d0a409c4db1de50ae610082b887830ecc1e043c387660f0a106c1fb0419084e0fd8212842307ec108477b903e1dea3cbc81f0f2d1d4642787508e9f21843a747c790c21f1a3bac83d0ee91ec641e87b0895f215c257480f90ae2152406c86710191fa643387e88eb7219c3ad47eb90de203a2efc86f0bbd1f3e43787ea827b21bc09e47b390de1eca3bcc7cf0ef120463e788308fcf1f3c3f343dd90260f723b3c8130ecd1dfe41a877e9017217c405474d90be1d32339c8450ce5203e4208672901b210c33945df9066177a29ac8270a69202e4118534901320a429a44f7902213da3f5c80d09ed1fa640784f6895f2024257477b901612ba1eec7e907b91de63f583dc827b1de409e475b8ef604f2004c75b00111d463a880089db31aec76c4f3f80723cfa072c20501c93d461038f509e6b081479a4f67840e3d9a212c2050849452e2c68f088bdf081c2f743cf876e0f3a111c203044508de1028236846708141194231840a08c2117c205045d10ce1dd843287a30edc1e843d3876e0f4a1f5c3b907d509de1038276a2931c047bc4fd78d8a3f5a8a3c5950dd545161f084bca287071c8a0c4f3087544fe1ef8471084544f60b684cd0312409c767484b9096208289dc4e3227317143745137a1021b52692c2271a4944d60b683089f271b1c7c951338d521a5c7f344038b4a100a898c5ff20fd1cce30286ab0e653fbe18a8feea25f0544891c3151fe13b5e401886a903b15a42e847ef8d820cbc3c5c6ed0de21a547c847879f7e207440c881f10ae216c3c38ed68f13134c34390ab21121b6a201c07d09a60c8489184ad095206243c4878b107a207c3f7885b08061b6c1de867d093144b62d09074a157134c28990aa9daf134c190807d0b4a3b5a895c1a520ad44a618b86bb0da9449e429871ea24b3ffc0c1512389a60c842d291230db212ac42c885b107a207c3f7878b0806060c1de81470935448e269832100fa16940c491219ec61b6288fc1a5208544761c69050a23705ac0e4511988ca195a88bc6a10dd944567bd83a6a227051c24e51118b4a1b62887c7050e06154a886c2271bf91fb642b87eca1d743ac37551098c0a44223eec78710ae1f541d147998fba1e62885c3590e593b5e76b8188a21317fc2a9510786fe0e9a880c51720e543fe36c885110db21bc4368738a1af0c3c1d450c19f061b627f0cfe1094e) (q (ReplayFast.packedGroup 6 0x287a339cc230df22a8c5c98c5722a21e0c7b08f251f9e216c83c893b18b6168492186728df33b5440c880f102a3f3c7928c230df229d455386bb20f22aac339874f861a0c9486346f99daa20648128c2302a205b4814830d0c3617e4339c36d0c3f0e541d8461b9daa054481488151f9e3c9418c9079172d17e68a88c648b3b1a84375459786da0f7417dc5630e5506fe8a483ad07561bac39585630e561c0436091ef0e8506a661180731646491c0d481e3187e14443238ed5102e16a40df8493028e0ddc350832905e61cac2b783dc837f19f454f85791daa205c2d4851102a2124440d883b103240943c8881502da448c3bc905d030a2f8c0df830d23e20d6437582fb0e561654235920c8af30e5c8a443dd8e0e0db40d9839306a63cac39541a9835230fa17acf9918b506a65c78ed5102a04f47e78f2520f2499c3608aaa827b3b5440b87910a2205440b590ef205248841be830d255501ce9238b23184604f417a80731722313c62681e3143211ac9238c510a26148c40c880f154248f435d83191db224ec5f1867d0b2a078c50c816d1032409492a8369249501ce6118073154601d662c91a718ad01ce76a8819204a01cc3a78aa880e73b5440c880f102e3ec42d488151f9e144403988a9115629d4553868722fe422c35d849315561b440aa83970e1a0da42cf859d0b2e06cc1a882b700ea1be437d880880eb1c6c3f585f7101101ce76a881b1076206481288170b521e4440a851102a242ac2498491172e25244a586830d16078c0b68a1f030a11ac03a807900e606a40df87190e2e0f0432a86590f9e1f7c2ee8579101506a60d381a900121f9c1e042f598460bd46268c51248e3e6488e8c5285eb491c61182f515462aa47cc911d15550bd609e92471646308c49b8b9318b2078c50d816d128a25040a88511248e3e6462d86f70d7a0ca450a8c310cfa124c89e87fd1002200c03c80731f9e201c43487390e6e1c6c17a861f0c36188c2fc867307b928569238a1498630c545f18a1b02da3f7c3c187fd030a01e48f88c30942b1af437b816d2062061a49bc1510a22308c81d8817103216a481284930cfa49d449b8a2102da448c814818517c60c3403c91f1186d24de6118f990a22054481d88170b52124c34187910ef206f40df871902a2144481d88170b52124401a84930aba0ecc33e881b10762064812881502da448c814818517c60c348f882fb08d601e432a8c39126e0f0430f861b10161f7a3bcc1a9034e13d40a885112076205c2d484910766124c33e8819204a20547e7816d224640a40c28be3061a00c48f882fb00f201cc61c893700121af439b88070c3e188c3bc42fb94460bec50a52758a22054481d88170b52124c33e84911032409440a81e302da40a40c29123061a2f8c7cc91f117362e3417dc6bd07e2201a09ed247164607140f982fb027a2a840d292a7189904f60878a9f02a204f462c91a518ad04f60b581510a220694877903b2052205440b88191e4a1e442d49025038e06f42488185015e00c402a813d0e9f4544631413d87660544855894905ea04f43a742fb9646308c17d8aa1189a43bc7cc839118a50bee591924718460bec551927515514aae1ac83b085f7308c7cc927302d6054462d9029061a0bea954c1a5254f415c7928815207549ce0d29043071e43bc62c42fb82d6054428881c518b643bc81d902922460bec40a881710322f8c40385a9204a124c24881850cfa0fc48f89272a54b1e0c792926aa547470c21f52a186ee0ec294fd25507613fae3808feb0d8245243a183ad075643aa430c817103216a43f6902510c143a619090e8a4ab0c34192925503114a7633e880f1db14a6e05b8276a5333b5494bd1b310294a568428782a527119c617529180860f52947c3bb0a094a361b483b0a51703cc0e352899f063b52943c8210eee04727f9c3911fe54a162848520a5073f8c76a5281869e1cf283ec701075a0ebc83e8746a4b31c0436091490e860eb41d58c290de21cbc34e86910b02496293fc16b0dee1adc771527d8dee1af4771527b8b821baa93cc687233d49de076811ca23b1af488e52759f9a3e645555273971a30dc7e68c38a4e31604806526f8976076a8e5c079239549b63a2874918521bc438587090b0215942a9526b87163fca934d00d0e85499e83c8aab072a41a2863d0c717c549962f880c104ed42c676a8819101e42c2931c7c120563e24930c87320f1497e2db85c30aa5497662990791721496e2b592598bc2154a92bcf831db1495603b8be2901320243f283c0a4a71c341a8508b8dee1adc84551f381de47cc21e52518b961bc2927c1c503e5493607781c6a3e301c40c091f11e2d492e40c9025102a42140b681870312051c03882ed04d60adc1128306a4930e2c7495247a48e2a842668c4ca48f131c2608aa2a48b44b45f15243864a2f8a920c07710a948fe3f387aea47b28645508c51189a01dc2858854a47739cc2468dc4a47318e431b8552a4631d0c3a2861906fa48c421f5237834a439291ac1a5039148ce1f584bca113422436852318ff61e940e551f7a3ee071a917c5c908f2108a916c7a510b948ae42d9229a00a148a913c4b7084548961ef844ca447443c39451738f223ec48b943ff901e1fb41ff5221834a06fa90fd0050a494876044817723fd44c63029130a437) (ReplayFast.packedGroup 6 0x132c56d4c518c120a62627c16b1dca446a626c07923b931062768522986f1cf47e88520986b05c40b68a8295b713142698ada986716142c184bc986314242494b9195be133467642fb8aca0bea554c27b1c690f761ee852095473b5c7bb4aa18dee44dc39c4a218daa286e7c185209433003413b4a1585261ee24a7c4ef09da426a4a6c2730aa51f0e3e1887892831aec857493787be11bc211490388d61492455c4cb1df522261c0817120260e8a40fd2570a4501ce0398c3c900717141948fd30fd71bac25b86a508461be6948841a8ce71d143a386c522623f9c30dc6ab0e5501ce0398a9e80eb05c49354073984601d40f381ef164601cc30d867303ce2e3c455851703ce07bc3f58b8f034a05ac49b86f88fd7145c0f386cb09be462c4a08889111619f486487eb0dd630a42dc8661129a253c91147eb875a0ebc8a4872b0e5a25344a78605221d19ce61186730fd6285426f8803065219f440f8b9b120624143c5481f9116207a3f5c1510fd528566328b97143e0e5477586350212250e1c580ed1b59200e26f83291852311a30dc1e703de28745ca888b0cfa186c82f8c5e8c37222c33e81a51006317426f83291852410c630407580ea2a7a1eec86d102906a62d686ea827b3f8c942407580ea2c8c09e81a9187e308c1ee861b06ee24f61c983b08c370c342fcc16d0af10f7661183dd02da186a2bcc15120510f762fc816d0d421bac2e38be3062a15e482e41a9827a2c8c03a924700e6308c62a815102da06a462e8319205106a60d485f9246e2e5435083dc8bf305b4186833320ba2f8c2bcc783210a20c20d4c16d02a214443ce879f1e4a16a481288150922124c82e81850a4219f4186831507f21bac5f185cb186504f6591807500e6308c62081a902a2144409e89471286315c62d816d06321aec8a887011f461e0c33e908506ee1cac302913120d21d0c1be8fe7060a0adc7eb413d827a15e495083970bf2409440c8ed48af30c341d683af02da15e2430d1f9087d15e60a885111f4619f42bc872a827b04f45c74579988e24f449f913120d106a6611807300ea31040d4894712863fac62d41a998462c8c039924700ea31040a88511035228540f185791446218461c85c50b3928566118b2300ea01cc620813d12832e6c48189051fd506a61d69149188d01d69238b2300e6308c03a81a91546447455445ab8d0e1b520d4d247035216aa430c0792082119c430486989c6171420d41a9a48e06a49238a1524e62e4c3efc3290e9f0e4c94645ab98aa16ac19481510a223b5440b85a9092619f42488819204a20540b686bd224640a440381850e9e2f8a03ad247184601d45518aa915563e6455386871daa206440783950d760da436a830d076101d6591924700e601d461142f58b0e08da03ac15105ea01d476a8819204a17e409e886903c60e5c3ef8ed5103240940b68369253d16ae2d58c5c85eb250417a8a1582a2144476a88170b52124c33e816d224640a45f1830d23c925067cc8c608b5731542d58c5e835325040b683190351250662b911d18c521a64348b968e9f0fc48f88c328b573b542d590aa83530544841902918b101ce5918c2300e606a455089410e9d252e35b8949872245524a0c51703ce2e44323878d189e250462992370f3e203c8709016928341f418c89408e9f079c5c8874f18a606948218c508e9f2a840f38b9103de28647cc874f189d251600680a28e9f05ac18c86bb0e9e25061ca92488e9f134c3a78f6324a906a6611807303522c8a49bd06b111705ac0d284c702a2144489e84930ffa201479287991f92071a0dfd2371f1221dc1c786bd22a506a60d481bf153d1be60a885110df21f7c5118fa30f0a1c0444541bf898e054428b851103ce191c0df88ab0d7a1e345cb8319126d22ae26381510a2e14440d290e50f3a16a48f09016837f131c0a885170a22079c0df8903120a2e6c4558b9706321aec49bd06b215922ae28b88aa837f06fc38381a50a2e131c0a885110632454435d90ad0f0a222e33e8791221506fe621816b034a131c0a88511188e45240df837d0cfa07247ca84929113145c0f788891116287c51188ab89be49620d4c1a9153d22a67d8871e903f3e6451141a982a2079c0f781a90fd71fac40f8869a34a2e6240fc16b254a4542401c16b034a3bf48559147022245ea3f5c6cb14421be484141a983ce06a4339cb8f0b2f06948218c448353310c7cc8c4680e72c8c61180730352491c626850d0b2e313c2918819101e2a8418c8ed90d7624ec33e85950b422f8c1bb874f2495165e626850d248e191c29188151e4a3f3c7cc925d0d420ca41eec5970dd506a60d48073248e2c8c33983dd153d1f3e05d80268ef3023401343dd8a221c4c611815107ba315c0b6915106323d847d1885b06ee24ec2d08be3064a371c74883630e0e06cc1c983510f920b3c3d48f4d1bdd0f760a881e30a22191c76a8815102e20642d490250926124433e83bd06da1de42fc87cf0fbe200c395816d0632448c35e8185100e2f8c038807907ae0e4c2cb83dd186a10842b784b50fd609a2401ced5103240940a8836d0a22205c2d484930cfa061c0b4870703660e4c1a981db1ea2179c39547eb8e0e06cc1a981db0176207a3efd151143d1f3e76a8819204a34823bcced506da054440c9025072e34841d846f98632)))) (q (q (ReplayFast.packedGroup 6 0x161c1195329826619aa993c94f15ed4c961c6838b17154c8e1a7873e96ff03c40768b7ea6431324635476b8ed6033298fc50d09924ab298ec6f71fc14c6e2c68232a6331adc8dc5317821e042298ac39d07354c4e08780dca623191c97a530f8de21bb42d68feca50b1304942530d8d7a1304828530b8b1a3cd2984c0bb00ce0432181c4e70de10c0618184ad06014c1e1258d2c819f00d41e087e1019d4c160368067089d4c0e2088f2ca60300b41fc8f3f00fe1da63f38768a5ff18ac39d52fd87b2116421d4cb78996132465b52bd807a048495e52fb995a116466252f98aca16042f68edf0d26154a97bc45b1955329e22f8465194d4bd62f0860ca5e7136428c869f09314bc631983e508994bbe07f8efea5db158c2b586e8a5d7132422c8520a5d3132429351b989920f6422c862b0a4e46e440a52d980ce4aba860c4c908ca0f726efcd771bbe0a2c72e4e478b821bba706c6ef034237660218567082a0f4a498c5e70ade0a44308492d851e011c07147a9844e0e3470642fd8e020db417e872f0e560ec4163909885fb391c17e85191bb21ea40098549004214f41b6839d125a038c03992d904ee088c62b492d85fa14646ec87a90a2e141c00d836d20d21b1c35987010e8e452430483b1061a0c941198e1b132624b44d3892f0b42089c702492d925a267c45f88ef225e24c2496d0c1125a23442fc88a69c8f0db419383b085fb0db4380872d05fa0ec41638e46a5cf134c288815120be124a972c83b10354b6e28c83d4a59f004400f80e29c730fb42e64dd9840e0db4104834c9bab15b42b8872a96832d042d08b109adf2c642cf8b109a474b3c125823f1a451ea6380836d1ade14e43a390690d8a1b1c1d88dd9064a1ea425b84bb0d561cb439584f909fa145c76d91310c7e0c9c6ea8e3925b63d9c970d2e11cc54b3e9678d1ca5c70a1c11f8d68a5c337b41438d849c7307cc96e81db01fe09da3d4c6c70d8a0b7439585e11db61ea26f8ce5b1bce09ec7174ddb9cb635f41438de69bb30db46c5c70120c535c631a84810cd935be1b690690e021d1c970907e9ac735c46c58d6f04fe358a6c5c2851bb135c66c58df104fa38e26b2cd6505020a1c6ed4d659ae209ec6b252e18bc217b4935872ea5bf15bc39552dd81c2315a96dcc570262483a951c00d003a059a90ac00b002e059a790c23f1bbd386e32d8f5a9c27008400980e29bab0e741d8832700e50bf615b836d0e020bf46e8d0990e5d0bf638087470bc20db415b82fd25451ea62b7921504450bfe2b7822285fb0db483486c70d8a1c048a492db0e5e1cb4304867d0d5a4b7496b8f5b1e42081c76d83b1061a0c9c3d482fd05fe39946e8892d114e43f44684dd1847e37823d4d0690d8a1b1c1b6870125b61cbc96b92df229218247ad872d25ba182c35687470bc248541ea82790e260e746ea8e1b1c26374401d85610f520d8a6eac70106da4b6c396872f1e420ec416f90690d8e1b1414992d725be4b7413c8713073a375497087ab0f960d8c70a52e18ab6084c01b80331ab54b7e102823300363b6a3d4c7c90f52084a96ec2dd07614b6e1b682b72131457e260915ea5b30db496bc32507614b563bb8820827b130409e52d3862e4302790c2b706da0d326ecc28b1bb11aa628c86a91e42126250dca1b0db14b460448026a59f09146e750c1899616848608522a42b0044009907e8387163490a41bb837613bc0e152cd8b061b22965c9d108d62b2a964c5190c0a1aa439452c7887a13ac29052c58e8e1d24363900ca587172449b40ad815a009a960c10101fe009a95fc049257b02cc06e52bb816e037295cc4cd08ce01e4293902723294ade33684470cc94ad6025804f09354ace2a285490c7d4ac629c863ea55f08dc363858d0e95253e0b886bb09960e3c4a792ada52e148a7a1c72f1e861cb2955ce7d02623612889c37d21dd412e407902522253eae26584651f56412a0fec1fd04020c1a953c83b0ca94a961b081c0a5470d341a881b704ed4a7e2858520a5130824103834ca5071e7c1ec84aea3d347a43ce528189a6061a8e5c4d32395444e26991131db149d62788438a227444c0c35273836607ca935c4fb09fa0d4a933c38f250248da92ec47d0b92108a92ccf89246d420637b86d521021cda92ac00b01b949262c88236a48f05b435d84d307b240546905243885e009a91ec45308a212e4917c50103b5488e26b8422a41b09dc2f685e70cd147c602280490935479e887872e9e871c048988f42a3c3023c0428026a3bb02cc0834f978e1a3e5a8d2c1a522f7416476a515d82e206941c79283039145562e4866aa26f0e4c0d98350a2173c9489550fb896a12e421050e19db23e0c81d50c787ce03ec227508ba5123b6283ec5710841317604e8c5ca0f31af48284fa98a123ea20d7c1af22b941ae1c58efca0bf20143b09150a063169c03f882f8ece20ba7f5c03d01b93f7e33e90a09fa318243974fc989ba48ba7d1c0ed023505e60bd81789dfb05442638efb834a313a772c4dd08f6108a76bc47b013a13742114e338a2205b487d4dc7834a446a690c4d323cd318e7c487c098bf4a8c0e74c4d87b231323b5c7a90ed531762e4847d083d316630482a098af315c62c8e27050e35b262cc27b04fa35da62bcddf1ac20a046eb4c5584f609fc72e4c539cc2360c1408e3295b7) (q (ReplayFast.packedGroup 6 0x3c3e78786d49e371c3478d83530be317c421953d586264f52a34c59f12753d5626a8f54a8cf13741ef846d0839519610a8338a8c70fd425754618ada0a627e4c3d71f91510e88794429eff1adc7bf46f988da0f7c26e86f9279d517e2b68563083551763ea83a6a8b7165413454599e4e046a8b5c14722d53c2e31a84731e1614baa2bd2390e85515635d83130da9514e2b185cca8a3051c9c0544f85e615ac9d3544d8d0e1c7a80fc7d309ea407aa25c39b06a55126363874aa88f0e448bb53c99e4a3f3c9e454458e023f42a21c72f0e5a1a5c76d5441813a108aa1fc07d031150f611b83e50b1a1152a1dc58d04d550e629e85450b9d502e29b940aa86f15142a686c91add50d661985cca867098c072826c9c3f15141dc85490776387a856c4c5215950c602e8102a3fb013c8fe4c25984a0472a17c5390a82173aa16c4170ba950ae04e826aa853051ca13c21505e550960598102811b47b4046826c8f7b167c3de54238cf21b22a10c22f046201ac2c8541f882221141e9541d90a2506e7e78866a8330f8c42654178406081c14b54158d5a456276fc26d04c6161c76f51ab80ee16848d554138b421962a08c21505414536207914ca12f131484b540f8ada179430643c3807615841e187e50f5a0842a06c5e70c19502e2a0860ca1430c64850540981de10eaa03c05d01414ffe37b93fea80b0a543095403842a01ca9efc26527be09b2a00c16b24994ffe9cc9176830f0e3c0c352178d760c640b890a081ef03dc90b53fd84e20d4a9fdc38b1b594fe67928074a7ef0c1418482b90afe0202930c79f24c14fd618c86bb101e40ac76c83050cfa0adc17653f3871639aa9f8c7010e5d4fbe1ef884ca7db0e5477553eb90622e228f6d1ed04d94fa61f08592a7cf18042a953e5a78208548f6d1ed014535c62b38d710cc94f8e31a87010e8644c4397537b87be4dea9f0c2af02353c6e3868f1b06a5456624e84d722b14f7e0308236a7bb080c17453db89a6062436c80710b2a09aa9ecc4f503954f5e1c3911522ed4f560b89090a7a71adc312935b870e4d6a9e8c00b001a040a9e7c4dd08da3eca848c0ed070a42440e650f5a1ea1b629e5c3a721b60c127e5cf251f9e4f2a7bfc3891efe13d47de418782da061c627878309ea3f2a852c6b7071242929e6d25f0ef3137423683df0836108c0218778a7970e249e4d19d09ea446a429c4d3063e1b6238dc8530e3531566f48c551c6135be1dc84bc96832d042d28d6ea78f035c06c8026843b08741364e619eb6158c9a44d83857624826adcd83091a356a6ddc5390a82174a490c17302891d5672b8e61091a36ea36dc423083a14d62b383d481072394473802681031d5429a40018102000404146d38da6129436d491d923a248401353c58d6e0e247d3519988e246629e1c21504cd4b4e35d92d2a1031adc84050e989a643a28cfc4d3233d46ae26991aa817b13e405e5007870a401a36bc4d30dad4f061929388a5f7329c97d52f788be4bda9dfc37525ad4c1e124930690cf1af4433515f8a12457a5c8cadb17214a8619492a0a2ff13048bf493b89a624ea8cac4d32329471e26c91c6a44314349104827834a209a9dec3772741386e2c08e1aa5df10bc977492d816e24b29ddc4df1851083e0fd820ea7731ff4792911aa6ef13549bb53b78a2e462a9dac70727670dc483153b1857a3f5a836c51320d94ebe1898f80a4eb188c93a873a9fc31bdc1c48fe0a487114c22883e724854eb628f84652757206c41d8658a7531b1c362900d1fce1d1a21cc45907b210e2224c505017b02f422453a785e60ba433b86b08daf1aec18c86d6a74b01e408e53a38772139c36084bca7431a84395493f927e26529cfc0990ba124fe4c785fb127d4e664388fb10e35374e26a85150931353e1dd85490772151423a93989843353c61082450496374a9cec3b72737136c0b1849aa73318f42264e1f8c7a1152281c5030e5d37d6313862b137d353e6a78e1f047a37d29cbc4ad0391082e1058d63051235929cac3490a094e4e383872ea723261422c897aa71f11dc1dd83b9201d4e36304837b0e554e2e6918d371bce08f47024869876e0ee4434413d827a07229c4c21504d94e1e0b382eca70b05f425e53838d42139c1978c28a7030c7c940537f86de4df610a82eaa6f703dc217844ea5eb4bd430685e30e85215e2378856a6f318642ca8664a6ef145424d526d81962e3a900c5b524011e4e26387928e47137c360926c8e3b1c742768722a6eb1434956531d834a4c729b9c5251fc6072a94bd2970a494dc63d2887923354dbe27684f520654db63d288790e754dae8428306a6d301249b3c56d07a94d965f88beb0d0e2fca9b1c071023d4d861678350a6bf09dc1aa4a158412081c1aa4947816e2852482c67b0aa522b646988ad120a43bc4a3535d8a8209da9adc3a71ef61cf29acd013074d4d5e2b7861485ff011c17f53558ad24d4e0238222a6770b5499d53518ce20ae29a1c03326854d3e4a788c88f5f1bcc3d7534d8ad2097c996c0410445096612c932ca69701fc3b3c7670f594d262a08610a68f27744f589ef129e279a9a2c033015e4d0e3b58212a6830c5477e533f8066084a99ec58d04614cee1618350a6730af433d53378b0e08c299ac067045d4cce0308232a6630184117532f85860d52996c0612657) (ReplayFast.packedGroup 6 0x35fc1438ddeaacf0a241458d76aacb37a46b0828d1bbd48ce2c89232aac71c047fb55618d7a0c229d0c37b274147de3f88f2523ed557e28c87010e5155761c39152a74b11a49d2555b813e4f3aaa4c467274910f621f843d095246da9adc62b26b552ee18f90c489d71184a5d88152a9213aa837c1cd039612ac25684f309ea1104837873e9c2f0e341138e168e871c343a1425184a208ba90fd21f10cd31b60878a2d18da11a464955598a321a7c80b5557870655568468fc6aaa70e04aa8c171034a1e8aaa7c6c12431553686589029ea3179c7a8554b82a23dd2a7fc5bf0b664032a77c1cd0396129ca7754bb8fe23c94a7f52c78f424b1c3fb84a3087d13ae292852709d652ea8f9c50b0a4945060778f250fe245041be87490c3247caa04d141102a5022aa2c019003e040a05ec501017930c62608c30aa131304a84544188fa5102825c3192095200e27188029fc3142c7f052f9840e4be293cc4c524f10ffe26783fea27b131c89e55418a1641029ecc39127b13d962c68f64a7b33c949ec9540a81303bc23095450a4e13bc27584a30396470ca0454bb894e52ea9ecc0ed27b155262778524a97703bca5d843caa8f119c974554588c214948a08814a9e703cca795397a40209a2454c8a90fa5404e2e386f090db21b43e84ef19e4a3f3c39d873d09ea4e5a620c3890fa21f648098fcf200a310477855438b464eb2aa0cfcf1e4a0e447788ff2aa7f1b0c378553d902a14927f1c0751fc61492a9dc6f70e4147e61c891f8aa73426c68254a786ba0e9297fd4a70d1949d639e84a924e947e637b92ff231a21dc2539005291d46368c692fe911313341888888a31b21dc079918c887747e421d553787ca113aa9ac315106154ce900826caa5b01dca96553188d649029b7c877200a3e247df84ef2235426e266816b071e1af4956936f09de426aa97c5fb0e41487e90f887690ab01f442a552d862a0622a95c39125fd54a600d80210772040c22755278b721baa8a0c7f11e4a03bc0e681cb09564502a92c16b0399548e266948eaa430ca41d850fb813e43eaa4ad36f02d6132c35b93c929291d963e38764aa0b0caca8246c98b121b22a8fc32b013e172487d537b88e24deaa8cc5bb2a313d7e0238f5ea1f7139487d81a0aa3b0854174551b988e085460455198b5e154aa8bc31307020e9aa8ac16b2919544e1408e34a8d70c74a35551188d6149aa87c0c526c531a6512846118d128b65168a2508d631baa86c46708b228a2516c46708ca28b2406c80d0ead4f7610493dcaa17022c7804ef99df21c823f1c77f0fc55426284848eaa0f0d741d45505813e3c02a81c5c90835540605485d527153f7e0a38fdea9ff03bc8f9d1f3095610faa7ec0ed274953ee2d08da2a9f31a1c36854f7a5e253c2a7ad3f9102953ce3a187450c320df496381cb09de13cc29091f9087953c67828504a9df13bc29051f781de47da963c7a11e4a1fdc40a92c6a01f11dc80754ed87ca411aa75c46529d3069428690590a4142268448492a09305dc82454e7869e073aa72cc330b9d538e35d8317298953860a88492a9bf1434969512189a60c842d0912120b9537618c904b24c1536e2659374a84f0deca1354d9838609aa964c70125924ea2a6ac4af1031518e24e84a109ae3cb29d4d3a90e894ad62328c66a4573ef4a6a83a2a233167c88c51678936459c24e50ffa4521f627e5c6b71f961b64276922a9f971adc87f4f6b863e05ac26786b71f960e24428878322361b647b594630f3d06d60ad81b49b07132c6c1416189ca058495a4d838fa21f647e790051b05535e1958268a9ab1f4c3c890d8a9a73f8c82a52e5a5ca195aa68c6ad1ea9533e33e8f54951f03cc54754cd9baa0f52853c6ad214d505628c9414a9970e440e554c9862e168435d907510a24214a6254c7a5a62f9aa62c171071642daa61c56d0ad612623dfc17107161efc82b54c1899652fe82c948e8ebf116c1ec80f30ebd52f60228166a9771fec3d281c6a88312dc25985c9288152e635d8faaa96f132ca4794b5a2162052a59c873101e1b42510c6bb14413e968bb8fa5212d52c63138c5e9dcf05ac77381c6843b02742e4821d18b940ce28590328b5713142d55213899e484aa57c4c5295b1a1c8944c49874a31240e04d83988246720dac1b51b0552ae136826302ee0bd2a54c4eb0381529e4058846a1e343c482a5459a8b2072aa52c7831ed5528e2658313070205c49ac54a1898a527e3439454a00f06941af90068ebf189c3af549d8ac2084aa4dd0d50751526606581c09d9b3b3421951f1a3e2037295ac3c9108a47c495a80508f471e8c0e454979e1618d423984f909f6113425b8742a92b2054808909aa927132ca4750978a1e425a656d493195a169460154938b42167c5fb4c4f863e313aa48d0390749523e28585229443132c510475f8cae1d7c21f548d870a424a867d0cf10b946f625391bca9170e140e5548988fa19b2a43c1a5200d4ebe1af93aea90b132c1898888a9070c5c5f254818656509aa3fc177283151f678d8504a8f7361469e81111b4d4b0e04f92c2a8f312b478750a582e242927afc28f1ebd41f6272809f0656085490293a705e647ec83e54778ada0f3aa3ac6ab0d32154aa39c473226551c62ca867d0da151be26e946d88da14baa30cf2d28c20f4aa35c5a10da5))) (q (ReplayFast.packedGroup 6 0x313e1c28c4e90af0dfc8258ad116a60c7c85a8cdb10ae339caa687d5204a05b49c0554da0962b4418f83a6a19b1f543f69025080b1014833504b96a60784b168cda90af2d4c825885715a1412e8668cdb063e0d7c0b6906d19a6135428a904b27df1f54ade50cd8e260e7486648578e261b2c1ce93af178a078466d8ce7190233945a9835f10ae415460488210fb64334568832b06263a44a83836f188d43366738c8116a60d7c18f8fdb06fe320242bcce719022d4c42b8bc5034a0d7c28694911902215c1c28bc4a197209424f485796a63204673835f10ae290c0ee8ad120760c6c86548579902339c1af90cd19ca0c3c1af850d1332265caa683a919c21f64802948f2076551c76a85252aee12fc5688cb119a6115c66481750b8a0f7c42b93ef235e0f1c81156479962116466456458cfa413ab21c1631ea94e0618f905d2702334cb20c14729a158fe0b6904a887b1e9443c87a10fee03bc311843c9f73582c1a78fb8a47f13742368ef52449083e91f820eac7b12940c4563b86f23f42b1cc1f903ee05d48c1563787020c4477e563582f212f23b9c46924ee03b43b787731e4a1fb420281ccabe70e24af95633a7b21dbc93b563187b2117421f50dd8d8243728dbc6bd236d58be81590d29b07360c1d34aa1898a1a1c35b8aa0a4af495c69351b7a5d618ac40a87f11f9e46dc21c562d86260dfc85a562b86b60e82b14c1510921589e1c490eeac4b1a1c7d455ff8d824712a70c51509aa1a9c6e995ff1de545be28894e09003200427a916eac4743540c1562186be0ea2a36c51509aa51b2b0fc03d0146587600a80dcac3714440a881bcac33172cafe56178a3214127f0c1a51fc15856273832f0341584e3598ddeac2303c4ab7560f8d861afc76d560d81260682b05c0ed29955826353904eac0f0e4491a5605a5aa149283ec36f20f94a9606592a4abaf0854aeb56038196047ab00c099034151767fc80268bd7203c2d544338bd610caa2bd02528b930a619484e30d8230a437886a50d2a53fca2b5569aad21842affc5670dd157f62718422a9cb15a4a7255fb83661c341cc8352abf31adc39e55f7896e12c419786f0a89308c499e94489d4b158c30647098e12198a71dcea51c7638561538e14abeb143c3439086abe71bdc1ae908d233957c61bb86ad0a3253446e9872b0e5a05942b687052be157be1b687072bdd57c61e990730c2157be1ce906300e557b635091d4a0330dc480c55eb834a30b2af4c3131f75579e05a80dcabcb08241038356abc71c6432c4ecd9d9a1412af0c2851bad41260b99048abbf1bdc1af8fbc8e670dc439955dd89b21464ad455dba8423852367cea70d9e3a82aecc39505f9575e9e0826500c24aba9fec08b012a49460138f4727f9186e302861aa26318bc9124c5f87b211740778c5ea1ef139c19b92509fd3133c22e87ed204a43dc36690668e671c0428b95630e5e1ccc34c91311fd157562669050aba70c5c3df552f8a260d84a9755d187221deaa4ac3912929573eae18522ab9b137c194851706ee4ef43508d652b51572e2c0863d0a72173aae4c3790761286e2d284591435571e1c18313216942fe27390beab8b40ecae1d41b1029545e1cc9148a7430d64ade51938c124e823bdc4cb2325187626485f7a1fe0e922efc3852b8106ae0b584d3063e0e0435d9517185a3c3c3e887d909e613d40d586850cfe3c94842877b27ee0734184861d0bee0a942ef55c1834a0d7c3d155bf86be56f61899060ab770d7cadcc6f72b4d56de1899106ab6b0c7c9e955b380da08caad8c6c123913df61bf839f1efa5662ad7c6c10e851c267c88709240d56b63ed9106ab570cdc7a950a39e0e09cc7f64c418fa2310481c8fcf094a428a778c6251de156a639686eb0dda160c887517982da45e2ad3c3111f75569635b831f1f79568e7518df304fe38eaad0c5172b3f182479fc70706e61cba79ac84522cd359635285630dd520261d988089ac71b043a44d5f8b0e3cd23f3c40f079d1f9613c86108fc706943df4675802a00340524419802a003405041fb9ac6359414682831abd067e33a867905e1031e0cf84190151002624681fb0aba0ecc3f28213018e00243f38f3e818f031c3f181588fcb1eb43f28f3e82af04dc0ab559d8abe00dc108476780621d9c03f559ba57e4af420e4f7587123dd2800c3112001566607981710399565e23d9070a0cf13448334c31828e30c2acac39705f9564e02e91dc8fc71f8c1e25591847a382a06fc0210026037aac7c57123bd5636428908529c5562e1508f5ba8163d6aac4c5090a1a2d22ac3c1a51fc9561635d87be8ecf1d9c10755838a26336250dc4cb14355606265917ca6e706949b952d5a5aa046a7c6cf8d1ea955fe1cc81b3238a3bac25d914303b51da63b483c0aafb132c2cf851f1f061b42abdce830d9e3a32abcce830c9a39f2abbc46123e542a68548f54aaeb01740519565801a041a143c2872ac951f61cc81b30e1a51f2937c44924dd101625384ab08094d861709360aae74abc96c817b03b5413e26d904e90db07b403944ad8dee0e240d2835f0f460e94256886caae3132c293556f8fe23f3c21e556d89a60c7c36a54cf828e533aab5c2270569549e36186bf0aa63e2ca9355698bce178c1a95567889a11441f381029bbf139c376425380c2094c0534287aace) (q (ReplayFast.packedGroup 6 0xe9407881b9023554f6b5f88fd134a2324b5984c70622400481287d52c425aec4e250b9862242e2959d2b329e7082c4c552b383ce256221cc20b03ca262a105c993041610e4959498faade54f221cc439130a117c9c896c7131d10e621c9409ab62266221cc9852812263cb63897b0872078c4ac4439a5d220543f88fcf0c5610e2a04d21f0a0e142cb5c8994a567264ca04890f130a263c22f86272dfa4acc4cc80f30d821d241be92c72b3150261058993130a5b1c9c894f3121e5c0c26496fd28115c0eb6395af2dfa260aa79c90f2d8e25ec2649391130a15242a294090e6a1912a04c9990d821c34a79420b93262614449820b281218644c284eb121d5026b8194092b5e248ab81c4612dfa243ab08c65d1cf9082e4c995b11332264cb8183b725e65624449898508c2149440a820b2c215c0e4c989950fbe25644c288930a161184ad88525102a3f3cb81570589c61082b81cfc713315c061b59520adff0da4a9056fd81e618ac1c892c720dd5bee2649078a81311841c59408a3370e0c8cd47178e2e4362b7cc37d24695bde07994caa5174a2c4644439887213c47e2528b82d6069494556f586be5ad618896b4ade718ac1c68daaa87313941db83b90836107404f9438ade345444c456ef89ae5b9628c83b72dc95bb64d2868713895bae3438980add30c4c1d356e788c2117c44d56e58d5a1262b71c3b70d5a374ab70c31120cd5b7e077889eadab37dc6c8827d1c7d36ce0778db2914f5b5445345eb8bd61e7ab6ec1511b295b6e9bb82e71ba55b6628e81f4aa070edc1dc84dd08f2540ab6bc0f102395b5603c807712555b4e08381daada301c41868f16ad670edc0a381512d662692b67c545003608da448c4591121082e315898483f7082c0fd520ba41648d2b61c50b2d855b361208e0aad9725640f78892873f0c3c1cf56c38a1a1424b6153a382ea4e8a434c47910d15b2628b84df22095b1e23e8868ad8b0edc4d292f3138926761db89b325e62672b61c3b700260094010801b01064bcc47c56c18cfa0c349dd56bf876e5af63538dd2ad77145cb5cc7072d5d5ade0a89000ad6b0dfc7ed56b389b21a9c24f4d6fa39235bab58c6a72d195abe0d9928eac4b132c0a39624ad5b132cb1256ab8a2a4e72a08c37528215aa633e968d89b65a32b53c4cd22394c761c8931cad4b4b54290450389fa140a6e8c7071ba15a8e3138c889e1705ac78556a182620382b4fc0cb14854f9e30393e6ad3b137c37454f98986167ca7c5255816649548ee556580165592b4dc16d06324a048138d26a14305b435e90a09bab37541db92f2ace3523c25291749bab13646ea52df86fa41e286fc2dd25be088a615cc2b21bd5456a0e912c85eb098c17a826c9e3b08dc78e4c258622441a592c5c70cd92c86af881e5153f57c46228b2103c22a7c3c681e718460784592816d276a406433e90fd18792e663ea910696433114af881c516422e646114b2196422782594c16d2a292c961888313154d2c860f0878d16562974189816d164a2ca48808c2516422cb41c19670964b1e3459581e114ba145c8e58b2109ba14bc2368b2506fe03c473581d91b4d5a660b49182abe33114b4c81ef03da57c2b4ccb8f188a308c591968b0f1a310a2ebc3110bad59c61d390d520cd545603c84d10622515c0c44b9983da2e6285cc38324ea42e22ebc1a52a29101603c859f08d2413442c885b0bae3d8420255f183e257c4b3856978476393ab4ac0f11ab15a4e1a7960aad231904745568fa2de58a497fc55d25fd453e0b686bb1276453c8ca568d82c6127ab45c3132bd55a269698be2a9bb05aca6e5687a9ea3b52b42c0ed22f958ce2349632a027137c80956838d4e3d5293acfcf0fe2188c2319274ad030d7c622567f8dee57a2b3ec3812cf705c4ae05679a11a1cea805c0452016059ab3bc31f128159d631291ac9733079caf78b98ace74884375567183e20e7403947eb89be41cc23c85c51fa614543f5504589a241129d2c3851df9476e077845d07b205ac8ed9066839f05ac07693a5039d3c2e268807923a5309628b8f0b164a440459089e108ba297418f816d18494a462b89290a36312dc35f91b0a4673cec919566f8dd605948a6566d862238ca949c1a50f2548868998f551ba601348a64a17a526285a34ec5c50d393dce0d292211ee6072234ec4e7060612dc375841b08461a7c34e9290acd71b0c2d686f0a4b71b0c35f925a9c9b39346f2823b1c05496e336925b0cd559a626c9420aa6b05b4a9a566781663b229d2cf2727495996815830a9ffb3ff482e56638c5a17caaafc6ad2abd5986abf83712bf535be00d802502fa35ba938c38b2b31358e3608d6324e21d12b2fd0730a2a01caa96c4cd232f05b4a964dd5a5e61a7c28c8dd5232d318e0b6953518c63fcab2ec231267a163c3a4565b88de4892b2cc5650d62595e2a185d2aa971444aa55103a20644cab2ac4cf25053d0e28c87011e85594e23c9132984b01e483380f1184959463498fe6ac9f3c2c31a964d89f6481a617cc2f08b230fab25d027200159262b1865b0c1d559eab38108aa9b01247a748119022169a0c9c05f03260282a54c13726a14e061688354a3ef28fc0658b4ea16b09e40704759826e19c43ac485790ae2d4a825c0ef034a032c08d876f0ee247dc3c894a890af0c4c42b95eb1789) (ReplayFast.packedGroup 6 0x18ee4be8efd11650cfe311849b08fe46ec259851703d6082c0eb88e122021c1c62f8713038a004c010801b20d20c4c086833f06923f44af88e1306b604d462b80a704b63922311c98b03ae528c10544eb8632427224dc20b03ae126c27586230626317c0d18c2c8c475a2c475449b89362562275c1d70416126c275896d21e223ba275c49b03ae082c265898508be528ca7488d48937075c10589850c4613ac31d849b11dd18ee26581a520a6205479296f689d7082c0eb8623099657644c288fd20a6205479284eb03d24a2a275c62303ae576427589848237032c08d46238a921514aec863b06da1c1c0eb889b0c4626d428b81ed03de23f439696e31192227c33e888b1349226e4d3851703da07bc39696e3117e23bc44d867d1116267a311c1d7038a261400980250042006c311898b03da07bcb71810502ce36c46e580ef10fa22040a88a3889d7254444f8df509d52546b7396fc91cf05ac453c0f32b01126e22f96fc83af126c0eb898a903f0c6487e45278d0e42020ebc9850416243c29381d7103d224676393231d7120f69bb82df1ba5075e25d81690366317c0f381d7107a471444888c511921aec45183130706577a448c3b7063e22444e293771ba61aec7ef48918d6e0c7c9ad483d83ce06cc62f83b7116225d446a86bb063241b44b093771fbe374a40fc90f0042006c40f839923060794083481f921e06cc62f852704161b2ca1b84dd09aa207c0f281e7111e22c44ba896112a2235403c91ea903f082c365890f286e135426e81e50a5a149c009801b01460e7448781b318be082c4e2854d0d9614f43588985076e15242a286450c56354c7638ebd1d720fe49594527921e082c36581750a4e207c2709436903f126c4c54527aa06243a24dc90f107a077c40f820b0996147436589850042006c1c981e3093613a44488527103240940839183114e502425d867d06d24c64473820b1ade5bb2473c5450a92008400d8107230612ec8e48645130a22440d9851d0e0e12041a98ebd04ee4e346fa489188c22242453c8e70937078c1c981b3103e082c4c283b70042006c0839183096a0da492088a72d5e126424d870d0cfa428445986bb23722322453c0130036028c28e83b721324e442408d4d114e0b1c162849e914f006c2a282370026028c72682f5114d490684584fb21324d84168849ea1171264173849a903f078c40f4e9593121a1c4ca48d1876e0ee420d81290841207e45a881f0cfa082c2658985076e234426b849f0932051c2838e950a42206481284cb22f123464c288d11d2b118444948d1916a207c00980250042006c84580830416132c4408527103240941db8509063249048bc88d1091a0c9474a508b916a40ec40c90252de2082a40fc8e7116a082c26b83930366132c1db908b2142207c24d50a186d2051c16983510e1a438485088fca117135c26583b70932207e283881e91cf082c45a88e72116082a473d0e111cd3ea60a88fa8907b20f448754a18a325ae241ec959107a082c4cc95c711c127164bc89a5138a23f4b3b88c8a64712346e552b3add625f241ec70d2d5e141c10584cb076e148c40a88190fe2203c81294f326464acc46a883d28aa5aa445153238e1a5abc283820b0996148ca798819101e4c8c00980250042006c46a88f92942020aa79d53d2aaa4c8c1cc81b30042006ca7988c4aaab082ca9e83990366008400d95550e1a5abc28384cb0a4620843ed95beaa7b54f438696af0a0e082c265852310421f6c40c9025101e20543f89323076e55bc959883d9db220f48bc52b3873206cc25984b509ae40240ed861901ce4acaab7c9a32b7e2582a9ec70d2d5e141c10584cb0a4620648129151073206cc010801b2a7a5556a7988b0aa7b1c34b5785070416132c2918819101e4c8ca81949f1189540e1cc81b30042006ca79c17503ba5b4aa04c97d11b2454445953238e1a0e640d991c90976076cb5785070416132c2918819204a1464010801b11c226248a888b503ba041a959c985272210fc1ec897aa4eb0db439551c1870e57d2825c5490a8a18fc9f6486989ba0edc00983b90036540c23c841d03de07b4050420b841621a44874fb586be3ed2453c8a7110d21a6825886912b1412e4c994f32d7e262447094f31326006c105802103de04144c2904b03de07b443e815100260094b5f816701e63652825c01329e6264c0f680252d7e059c00d820b004207bc082898501de5b7445a4c5f877624d628b91c0839706940e5492b86b6412a434c8e1130a03cc1c08171073a069476e87a11e4a1e943da87d110f224d41af8fc721ae26644c994f309be26142a485450d821d0c6b786190c7e48640f58869110e317c4954935932653cc26f820b0a92151493a92b30d821d0c6b786190c7e4864ab58934a567008400d810d130a15242a2864507365bcc4e25275a9e61e344c951a38dee26f61c786bd264648da4c0c38306be555221cc7db0749082e105898b2566264c4c284392812078445a88e12d7e0c440b68981133e41743c18fcf1f8e5aec4de4981ad7e21a44c4816d06221af4263905d0f063f3c4038fc707b25aec4c0443993260784b5f92b3087226142a485450c8e56c431d953d0c4649d451c887d11020e0c35e831102da468c39e52758c46004c0f0802502ce118c6e590b911460e0c93a87d10ede))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2ca938ddeabc314642504f57ad3a37b26b6c5e10cb63d5a13fd6d504fe0a2caf0427f9ac209fc6b64e299c523782b55c09f0b9609b2b54cc330ba55a7671a827d1b09399e744828b1b0938a6733827f1c515a5e2d68f8aa50f03846c451a18a6e46822e7cf99072a173c79b86c70e91269e0b584cd134d3b4623592871da159de3128c12a5ab11ac96a8ed0ace311ac32c566380ba042408381df083159260d9835297032e2c5c28b890ffe2e02b14c6bd2c1b1bdc435c1711dc51e5e4358797037558065c1839118252826504846b180557d63d2887910cd57c61c58b82abbf0c9c19280a8aa1705dca8555bf8e1a3e4aaccc38d0ef5563638693a8ab07139489f54e7889a113c30c80e729ce1cfaab7c00b064a086c17a55559032203c40b85a9099254241fd86d0aa7b47fc0ba81f6a8530deca1455298e1a0d5a893c50f0dee0c7c35b8687224e16aaa81c3a50fa21f647e790052ce14f2e1bf93ca9c0740947018147209553ce2cf84690cad526618990cf0db1522e83682eaa81309dc93281b70a0950161879348a7ef0cacb0651718d6612a48b8513989c61b0489c53f5a3ca496c37851738a2645ca437cdd310de3d525ccc311200240945cc53a5a936062288bc4e7065e445a620c39918814e5605d8106a6934d24544831315294d26188831917e147767e984e305b21ba2765c55b04963b2a482c53726911a46348867a8dc7081c1a389048dbb1cac36e86e309792e46357849c95b72e4456d84c1098e2b92713ce270ba947668ec800b23b94e461dc81051c9a45e431a845490ab563483a456788b2215224cc5670aca12629c7c4c929d54dce792881520a54d3e2348cb2a32346440ed5323801e029298cc50d20814afe28689a393460e927edc3111fb54ace36084df27761594378528b8b160faa92ec067249122a645483a88eb3565c0f8402d805a1d62723c32d1c8d1f9e2b387e6a4a71edca54524186de308a91dc26504da01848ad42138abe084a911c6472809485e09394069c63010c9b34e278ace1072142ce31050a35b41418d76850b0a341428e269c6335fc71882811cb9482e2678f0e9f4f0d7c7d34fb9834a1bdc7dc51fb8372124a8f5c6252cf146e68b78c80a31b3c9c93b4ec39c463b0c1228d54a2f3006c01081028e8312dc3a0844ca2df215c67251318176040a39dc3a71ef61cea878d497073542861f6884ea1130d2c9ca50818056045c03f506d8282059a6adcd5b1af131060d99252806f0e246204009806e00227e5c4cb1f953ea62608fa8a097134c8bc4fdf838a5b6224dc4d109353f4638596628ac3131cb1443c58ac20f127b9c6c12d393dae2f09648824b049495f4f1b898e45ba74ac42d2261031e13080c684a701041294e4f8a1a560a6acc3bb1ab1387e70f81049a9f353c08242ff852a0bfa2f8c0c10be139369c781049c0b12ac9fb4e0382da4fd26fac4f91e3536ce2629088811b002c0464d6f8d6e201a6acd5290209317e04e925c989f145c7e843c580760f12626c2650336099a4e2c6c30b0e0c0a4d3c50d241526960d292a493471f648028902933f0d6ca4c498582e23dca4bec03d23b125ee17190ca92a301249b49223109d24be91d8e8c91cf380c6f2823f1ce90936473824d1bfa239e4738d2d048a393a473c243048234da124c24911ce37741218de68493373c6fe82491c09239e11f969691634b2c56448a7844e305a449c50d26e505561ad83a48193144406481550379075e10a832b04c504160eb81710209082e079948a820b261410581d711c2229c082433f86565802082c20b03ae0cfc4708893034a041445a88b112ea231418f88e7274a268a473c8c509a60edc9bb8147189d22c610581d711c2224c08288b5076e239c458892f26ee374c0a3867d242d24be458896109d71a1c27548e78416075c9d788e0916b07140fa41058416075c19f88e1112604144b293af136504164c2820b03ae0cfc4708893038a1b2c2a680210a7a006cb5586b103d6041445a897512c2223c3438db2916b4ebc4ca489391ce224c0eb88e1034a0cfc105898502e222d4497894f2dbe560245ac1e9116924ae33e86872d1a28e2473c20b11c2239c82a88151e4a44ac0eb48e7916a07a40eb8893072a07144c280210036041444a80ef27f522d64c2820b03ae0cfc4708893034a22d449588e7125f26cc82189b492574d3c45c48ef8722463245ac9850416075c4708893116a0e540d28f970d660da4473831925ae1efc49748b5917205c445348b3842a47ea449c1ef0a9a0cfc29e820b0d9623bc35896ab03ae2614459904b11c2075c0d2833f0416261445a816b112649343d289951bea266443c91ac91670edc9bb814710d222d426988b291df082c0eb833f11c207b41db8dd31d2a0e7447788b511165b2a477c3b71ba62622459c893116a25ec24dc45d18990cfe24d833f03ae082c4c589592bb2253c4cc449b867e126c311c1ef12b1126e0eb81c509360cfc10589850042006c08288e12b42384c0e287132be222cc31180ef1ab1188e28b888f03da405cb71887d0cfa4b9c51c433f89361c4c0eb81c5130a0e7431188e1067e226c22b95a12be224ac44948b38196224a44dd1bb0c7713840f8433f8416075c24d862311c2317c0d1910108fe07ac899833f10ae0e2444d88b3063e18ea44dcf6b1169) (ReplayFast.packedGroup 6 0x4d434b82551abd1a5e142941523fa196c59285ff269a080c17d84a118a65a5ca3a85af09d216c4111800b001e05f461944a19cc636141408e2d1a5237ec7158e251b72090402b9300854f09640f1839d0e262c8403982a707620df445682a704060bec831941502ca443c2d88222854f146412e82db104a0b7425042598d2e096409e83ad266e0a9a34bc259027a095c1d682a79c6a382c1518e6a84b304f41538c570e262c841ce83b103c601cc1be88ad0a321a5c11d8be315c2049c12c8e351b4e0a94705423b9bda2d5c12c8e530476382a5e4cbe3175f37b45abcd3d048e394a570c2fb0b62098c102910923cd0a9e09e82a71553398c5548dec854f0e74153869700e50a9e5708713164206a42ff865b259e2c9417d813d0aa616142c38123208e0a9a592c3b9077611340824ae1827a1cac56f839d0d5a01ca0d4c13103512b7ead18adf1bd20a0c6eb4adfab460a2462a4ad384ba4d520d4c661027a0a141ce96cb00e504f60d4813d06da07bc0f1872b2bb24e4c28c8bc8934339246ba828d1ca104f69da85ff027a26841b683b104ee003400e8167068e1c1c06080bf15be0bb24d0c13d0bfe576430281a9073a0c344a3827706da1c1c0f18015001a007405f81ef075a0d44163872d0a320c940398167045e088c50c89a11bb6198409e85ff04ee0034302836d0e0e007405f83ad06a20b1c3968519064a088c1ce8073128e06a4aec81e303de059c00a822f061a28644d08ddb017610dc1038135014e0af4a8c4a19abe2302a4d0ca1925c626846da4a199e4237fa4d0d2e31ac206e45b58b050722378245bc2bb1e8110de1dc83bb020a11dc38241a986da28643958ad309f204f410388b72bb21474569851914324ef456d872b0cfa268428681a9027a0e7422b847700e604cc0988521050e206421b880f15a2199435e91f51599286650c8ad30e4e17fc28c813d15c20ec413b8347003a4e1a570c947027a2b4c28c839d00e61d961d6876525c128662ff813d14312b4e383872f027a17fca0449a18352298a382c3f308990d26811913a835357641a481e303521b5e57f894f16a50fce8a19265089d06a61b68349040e1c140d48b4f1baa200a0d4c70507e617fcaec860506da0d2410386d711c22d3c5a396bf20460ca435081a92672442236bc16d099a2d3c59d8b531baa116436b4705abb20d240b6836d099a081c22b847d08ee2d1c5a78b3b16a6375436bc3d90d7a5624a6a85208b3b0ca42ce43f386da0d24266813d0e5619f41f9845708ee04c40998b23020a0a1c21b86650b2a1a644d087050e5e141c2908819101e1b5c9de8b4e93431cac2b982070aa616c4469ca19044510de39582d10bda576439585731ba209dc1d6800d2876088a1f9c13d040e0e74334866d185e17b48a182fb1ece04d49a6828700e6234c34b855286930db421b870707e611dc33085f113422b4c1d886eb06922b7e393850495a70ca44d0c4370bfe0fcc23e93b5099a143422b85211032409440788170b5220540f1813d15a60eb409889a08ecb1c1c3b24ad39e4a13341d8837d04ee0d1c6e3800d003a059c176867d1e362ebc8a78bca87e74ed41f94a7d8b62154a1f9c13d086e17fc53e8ad3134209dc006801d02ce09dc05d83ad068e078c28682ed0cfa0fcc5dd49a18e0e0e744d04ad3928e10da53ec437128e1c1c09e839d222626861d8807325c21d9616e82c321321cb221bc13d040e10dcb65836d27261cac27c8765116f19a461785ed22865a74a3a476586da1cac1ce8457134e0df46e882d102620a1c0394437ad9649d428684cd0cfa10dc2f686690cca115c2ca8521102e20642d4880f1e36078c36b93bd179510de21b81e3177510de33e815122be115c334813d228614341f9c15102da44f4038929b026904f6103839d0e2609e430483790e5619f40f195a12bb23cfc13984f90a0e14645e4813d099a10dc0b688b71776054478d8e331fde457c89e87fd100a0c3418c84570f320ec4334837d0c320fcc5c58b2517bd0fce7e7815102da1af439f880709ea436402c83f32c360d8c3b29080916f0de4304872b0cfa1b746699257071e269c22b8c2f23262684a3a46dd82d6427478d830d0ffa0ec479296f8886f18241bc872b027a2d4c1bc86090e5619f492b843723262c2221bc72b0cfa495c0b684370cd219b46178645218e51d41dc802511e205f436e4437871e19f492b86bd099a115c23b8521020a20547928fcf21ca549427a88070e7e186421b86652d2e2d5a09ec13d14e2228c52c894f14da5a5c336845708ee5bf4532413d827a2b8453e88b7129e2b7cb4b866d08ae11dcb7e8ad2827b130409e8a87119253a422b8c2f28e904f653d894f02e206941c7813d08ae30bc9de88c128e92f2633e8c3b159219f46778bc9160a38cc18c93bd17a133be33e8b4b02d6581c3ce85a91e36332a61dcbd519de2ba45b581a507164ee478d4c0b98162e0c58b8efd152130be33485810cd91a5e28c87030d2e1cb2153c1052a3230bc71e8ebd054e3872617cc2f18755b4e6ff827b1bf55a761dc969d02095b2e28c939386da4e4a011c0110046059c9ee4ffd834a05ac7fe961a9f2b3c6c7ca8dc683531a840d4543b8bda197ca1d8644ad7f13fc978910ead67375c1538dcea56f15a42b792b6ad5f14e4322569d88ee113a7c5c4e72cd6)) (q (ReplayFast.packedGroup 6 0x79c63b95bb19a626244c381d917fe32a426e847920e613ec3a293a9096e16eca2f866c97ff200c5dd81d903c22b1c21e8cd11692079c63b95bb19a6525c08783ed00f255d41bf8d469007373c63b880303da2b1a401c8031472373c0f78c76830f0c640c34803969210f46688513100633340b58dcf18ee26244c38fb901da3154669918519521e743cf87a10f2240943ba89a5187a34bc5ff90e900ee333c93b8c2908c63302697c395277d200e0b5817f1b9e31dc21e8cd11312261c4018cc1292e11cc6698dd51952134403c927f199e137c8c58b490a0e06940768ff31dce1e743cf87a1061a1e448128775134a411403983751a5e37ee2e393f49a5f043c0548119037234ba6eac43d19a2200c660949719a61bdc91f8b490c3226f2401cdcf18ee05ac0bf843d19a203bc6ea8ca908f241cc2838b49230a1e743cf8791204a2694b2f83751006333c26990e917fe0c942e482150cda4f048b5944e9bab03bc0b584d100f211741ec87f51baa333c7f484ae9bab05ac268845d00f2474c2ca91db061a03bc26f86f116921acc9419184887b26244c38dfb1776373c63b843d2b9a333a21ecdfb1776373c63b843d199a44046548db5158e145c6ea4e25834a582a6eac13d147201e480b867d233d10f66fd8bbb1b9e31dc21e81ef147110f66fd8bbb1b6a2b1c6ea8cd3087a32a403c9632887b36d45638dfb177605ac6ea8cd30a2e1374a3791bb1692330422b81a5087a49326fdcdb5158e3754669851703ca079c51c8c77070637ec66690b919822ca4a378ca89bf737546698dfb199e079c63b86bd1b6a2b1c0b6831103ca28e49db910108e632a466084d120ce0f6480a4dfb9b6a2b1c6ea8cd31bf633340f29101147232a40f38c771c3b0e0c5944e1583ca28e26fdcdd519a636d456381e72b6a31da6dac1e103da2d245dd8db518ed3756aec87010a2e31dc6ea8bbb1be706cc1cc91c924de3baa6edc51d1be6376c6674df3ac5a332a6f2c8211bc71f6cadb4ddb999614346ea8bbb1bb6334c1c18de319a237941ad8c3d23263334605921f158e11ac0ee8a389bcb0e0c6ea8bbb1bca07747ed8ac69bcb0dc451c8de5187a03840658d8c9bcb464c95f8ccc9bc7332c1c1835f2a05376e6ea95b11775375e04d95829bab2d246dacd7519a61af46da92670c4a33326dacdcf199635d46698fe119a2589c5638989130e253c6678371217d35d66da8dd51aea2b1a6eacdcf1abe332a6e7cdcf1b6b36d46674dcf9baa373c6694dd596920694821878d19a1373e5a48edd1e4a1f441c0817121e62ffc19693bb0d4257046684db5862657ac5a44d75969259f49c18cd09ac30c4c8524d5f82fe0e747ef4d41870e1bdc694cfc506224452677c079219a588262ac46901da53f4793918498a30a8414b94c3281930ee2f8908898573cb48454343868a0d0c1e2c5f10a09083e10783c4981740ec41087db1fe92fde31994ec96af35046f9824b1d412b8611d82488d2f1c1c456901684f7089c18042599c5a379413d8e58827b07a409e41a98a76595a09fc23b17c504f609f813d06f21824395850318a21c1c9c0413f86da06a409f8259008e186c1118131025a011c335832501c609ac00a915a854b0c9417f4259835204fc12c82a5026219ac096938b0b1a302a152c13d15c206a409f82590d2e2b7c3028df1025a3474152847d23be2fdc6f142a595c206a409f8259027a375c33581231b2e0a9499e8dce95c306a409e813f04b21a5c6f88adf0c0a2b840968ad316ae11f48ef8c2b17ef0fec5fb4c2b9cae09ec7154b57827a06a409f82590d2e04b4569802f1be22b842ad8adf0c0a191c087866b16ae15f499e96d2981708cc5e5c00b002a038a5abc3ed07fa0fec8ef8e6c8afb015c2be903095c308fc12596d326622b4e697827b1a511a5e5f18ded1d0608fc1258e0b1a7a04bc030915b0cd509660d4832504a104fe09e813f18ae57ba128c26504da01848ad9328827f04fc2b982d104a2080c0d4813d073a0c9410d86ad0d3201cc14285ff0e4a09641358127010a0d54280969d1e8d0966b678553045a3d1c1aa413f84a206a4395813f009e213c23e809d22aa0c94a6c8134827f04f412c82cf00964ed40b3813f094113a6abd8e5289431c1c1aa42fb9cc6544c6c2425984a2317439582030352578419286eb03de078c27482592d9e0bec1168ae085f704f48ad82370cd6163c23b8707202e13f491983550287050c0be425984a2080c0d4826b024e0bb412c82a787765a7212cc127027a0aec8f09017018713e427e80c284a306a41ce88250c36088c005800d00260104025825905f62f8c12882a685f7186c101813d021e0a142ff865d026a078c98582fb221e51d439684fd18a64cbc25042fb8c66043212cc61b0446002c117825884a30e74128941500e509660d4861b0446012c0208825073a09645f182a7849a0b74af0807284b304f471a8d850502385472f41a9827a0bec0d4825904064d340f182a70d2e2b4c12e8135050a088c32d832905ba002c0068013021a5afc39684f925e248942e946978352096410182fb027a1a5c17382cf0e5630ac32d85b1164a443c39688ad89fa0d5234bc25904060bec09e869726aa011c70985b101c602d4456872b15c30bb415e9108915b080c88793808d2f06a412c81ef054e078c9a6813d021e) (q (ReplayFast.packedGroup 6 0x196c95287ef0406081c489836f027e4b3c13f491385322b7c09f490b89ce1b0419783031fa659ac6ef86a50d2a242a488c0dd014a09fc14d8bc892171b04ad791c90c6a18b432f92a50aa6244c488900312154afe330865b2c9a462a95dc381061e3f72952c3bb2721435e31a8104a00340045dcd0d521ad24360a887dc8ebf48cc3af890d177248149c1948706be337a902c1e1177d2ee60f58a3c921b48cc3af84e703c24e0c19792b327761a5436086f10b2a07ac902890d0e861864aff837d1dba3c943e887a1107605c4ae0865721e611a465790f7180d243636087432bfe0df45e1861906be0e943eb883b0cae115c2318d59121a48e45dc520583d64e0c4fc967d1481403680692069f27051c0dc93632c293cee91c810885f3392472a82f91bfd1d7e3af95b11e430e740fb42b581e2118c15a811d0cae0894038945a8ebf1d7c790923303ba13042888523102a3c9476e8bbe9e431d7c91981dd179e0e149c1967b19e91d7e919875f0982144429188210fb61b048e2837d0e86186438681dd103620ec40b85a9102a3c94273832f222e3cec378867d0d4a16547c988292a123c840a383bd034248140b4923524a6195c1af845708ca10745da4f3b83ba1304288852310421f6c40a8f251e76494c1af837f1dba43cc5c44f3b8d82139c197809924a60d641ad835f188a08540eb82f305ea063479d4b93844e382a3afd23309ce1b0419786ed0d4a1bc40ee870d1f263c8436091c506fa1d0c273832f0de2165437686950d4a445c5c9835f17a626bc4d992392bd633a4187875f182243dc6594b938c32445c5c9955317a52e4e1d287d710761f4c7d884e7065e1bb433e917322be051c0d081692b822e4c94dc36f1cc5457e2fd871d22be194a941d09f0e3948ce919839d24ff56c40f852778622526c8005233ab6248ca87ec35f02a2131c288816d0622400487e87850f223ec438b8720a47b146c2245233a46648f49db847b249948f693b8a7b098e054491e8bbca4ef45241be81a52c6e3f945645233a46629ecb3e8acea4df1304291925790421f6c929c37f0749309e2608c26a467131c0a8963717860d7c919524d8a2e482438086a127763dcc394832d0eb948f6b25903a9733131c0a88b98a46757fc1be87dd86221f748004fd1a0fe09cc7e84b298c0e16f433648118e265684590422b89a60c7c1bf816d0d762ca41d393cb1e1e1f443ea9085101e409418488532002465c1158557102252a2918c63508ee03f491e467386e219ca8fad03b1032409440788151f9e421435b84d3071a05b418c90e11276412c8ce83051ade19c42ab81490dfe3812408c8110f75479e0789630a3a7039cb1c51d1a8e209b28c2c1a51fb30e447ec5175873258e2665c7070a2e37ca4cfc86719211d8e2898ccb133d08a618f84d302da1aec883837f0fa21f547879499210a40942d0859f06120c1482591950452053c03f92530ec545ae0e281f0a2d30dbca8e5163885a17ca8afc67d22d144f625491d0a22b0df47785113a2161e3a87fc5c7042a4f7a70cc2271c31439604f82f4a19b4aec14c50c7a1020bd285cc41b07c21912852c2c305314206005961ca08f1b0497692f4a06313fc2808350a02b13e427f872c9feb465c94a95349fe70abc32a4fef81de0f6422e92309fd306944a44fe39f9e511a7efd60b069e511a7ecd69322a53ee671384228f7b11a43de48038996200a7a0c46b1fc5240e28689029e4f032c6244f2181364e7a778c37507613b9e07991629d430cac10d809304c53966195836f042a075c6268195116539461bf8e3d844e0c3c87987d10fb2421480290d30a4538b62f6858b0c8938566468c551921376e9708dd5928e2aa26e7c455020936d606596049aeb089c18b8e0e9a8f196438c86d099df496c37547378dee45d439b82ab1c15334e286931c99a309ac99d8266999f1aec18c93da999b4a94665c4f52a5d3306a0d886299530dfc1824c7790ce3232605c3831815261e1c184cd0746261cad34c5588d6487a61ed02309f213ec9788fed2672154a5ddd57f2bf52b1e1c58efa8e8b0e44778469d8c4a499a21ec74519a610f466586bd071a2d246ed8c770d3a2eec0d9839303be2b1caea8cd10e0e0db41a882b702da10f46658ddb18ee1d14669838d0d7a40ec40a9085060a0c64a908cce8d3b10f46658b491bb631dc3a28cd30d7a06948218cd10d3a04f40f48ccd12922b1a34ec43d19962d246ed8c770e8a334c4a78ccf034a410c66892370f4a21e47928815038a562451c81f326320cd4654874519a610f4665852510ce115c34e8ccc930f13b487f4745887a332c3a28bbb1aea31dcaec8cd11f32333ca4988151e4a44ac5a448039fb254423a2cb49087a1d14aca851b18511d1621e8ccb1bb631da21ec43d19a2200c5dd87450a5636d4563898718ee2d24add8cd318531c346f94745887a33443a28ccd130e31dc6da8ac710062eec5a481e5147230a429784df09ba333c654831f0b3e11a46774c299cfa36d4563898718ee200c5dd843d19a22d2418881e5147205b43a28ccd06be0ea43ea902520ce32a427c846319823bb45ffc1d913130dfc73549879006079c5dd474590062eec70a874510062eec0f08ac7087a33445a481e718ee56ec6699497198203c41bf83991b591d164018bbb03c22b1c21e8cd11692) (ReplayFast.packedGroup 6 0x1bbc13480dd0d86005411b50a3811e0bd2803c13f200e3c0c4338877200a3b54564500797322b42793c8671ef6494a54fc10f034a0e2454f4c279736309c62d498782be261a348c7070d7e0af4348498786f6087c179472186f64df234ec311130d176e86c8fc4895b176c66f813f095a1c842ed8ce703c21af434e8bc2953f4fd47938a9e908f06fc5004801842a4dfc2eed0e305d1176e2ee813f0bb612b43908981147a07848038bda8bbb43f42ee4793a23e27c239fc4bd0b2256ca2eec13f0bb612b43908a4303c2401c1ce839b06be0dfc92987d30ec64d8c5cd457f8a221e4a27bc4c707061af49c8816d062259b43c18785204a3e848428fcf100e16a42ae83052ac204ee2bf8671098e1444b47868d0dfe211c39f87b70bba0ae409d84f68e431c844008acea07b0e0c9fa8a9f074a3c9c81ac7d109ea40f2400c721027e2004781c38327220c44a2b4cb9863601dcb1183a8906f0614073969890032e6457a4721827e0d7c390955706be4cbc577472186be3b9c390479781961e5ca974721895a176c09f837f06be20dc1d287d30ec6137c288932f15560dbc400832d1d361c7e10a836f06be0e943e98fb10e42051c17982e90cfa0d1c38e871f0bea13d414f80c518911c8610a836f1f621e448b990d9037619f439080c526fe17d41a3829e900350ec54c47938f26200478d490d863601dcb119620906f0d7c99789da895b4a9c09f85db0a220e7492b930d106e33d44dd89b9149e130476a84ad07061af440a8817104224347e785a90fb61ddc0ba8fc50e7a43cc0aa86ff0dfa305c622836f042a17dc3148ce9028e54148fd8467197133a676a88170b5213046744837a54e0cbc986813f0bb6495c2449429106e3b54235881510363f3c41d955d206a1acc2ca830299d320a497f8490906f0e740fb8383135e26cc0da832f09ce06cc0ba941b0fa21dbc41b815521e60e946228c1106b24e0410a862510ce21d43da82b519d24d3cafb83030dd6428c3618fed243a009c07f851b1e054d3e2ca85cb269e40d2851c32f06061bac36186a505a6428aa14ca492b863b52986c13f24ae04fc67351fb865e1444a9e82f300e219f48fd811ea4af0d7caab835f24ae336a953c5db26013eee813939095470c3c5c44715861e3eea249caa30925042e35e810b246d176e38a81eb027e1c54953930d0e2a176c576963703ca2f622edc6bd0e2a079434e85daa723131cb5b45db8d7a0e0c288891b123e2a14263816d2cda5adc18887830f0a42147e788070b52558418287390e7a15fc33885db2d1d4c365cc81eb15e94a9e38a8981254d43f637b835f21f94a9e09f967d03ca2f1238ac13f0e2a0d7c8f5926f09823b5440a88191e4a3f3c81292a703ba3b74433890ca54f0e0c35e96b70e7a1894576526f99ea1af4433862510f2499c3ed8bd3220e07741888ae6a3d733f42608ed5102a206479290251dba5adc5f081dd15e91c56aa98714895b06941c08fe519ee12b467a47158e2a1444486926f07062f1c5e986f723d549be9378bd4921b2f3c5ed890d17b13b9e31283870dee59e2486c38326191c560ee87151219268e1b78c44921b0dfc4868aed1dce2b8a486c151098e1f7238ac9a324ae1c5448684c715cd268e4d19257a4ae3b524d1c9a321fb18941c39678921b1c5467e8ae70706243238ac6f715d243f438a966c9dcf130483c8fdd06222bba5e3c4c10bed268e5cc8ae893230dfc4d146ab859209fa09fd391178e04fca1493f50d561c041b88c4f19b91aae9c88bc7027e3b9c27091bb03c250a49fa87010a2e0dc439790190d56115c2fa8bc11322264c76e92f50f421864953542986e2398a5e3c13f178e4fde1af8ce2978f04fc9fb9391178e554c92987d30f223ec41bf8ee709c20dbca148b872877089caed542986de04fc5ee8ee70a2212241958215287613d486c8c49028e0314174944f285150ee10a832b06de1c8438f85f50cfa4dfc179814703760314a14c29f068e3a6aa0ad55317814fde77381e127212f1e9c893f51dce04fc9fb949703d60384aa981e1021227fc5cb8bc701965a529fbd3911dce04fc0f093f527ee554c5eb53f7a7ea07acaa98b9717ba27fc92987630fa54fd61ad835f16413f469d4837b0e024a94a2286090c3613e44898fe71fa21d0a9cfd1d9274d4e4609f89890a224e7c9c84fd585420a6406283471faa06f29edc37f21e54ee619582150132075c17a822d1db60a8414c80c504e606f4a3a9428a7531a649d8539f8982148c40a8f251dba2f0286bc381034a0d6c79346738ce6435c8ab5391827e335a9c3c4b32701476629b85bd27bd35ce0658399179255fc31a91d91b1e35cc1518d6aa703057c9fb498987322622773c13f17322b3222dc45b1dcd4d8e1b78e9aa67718643af47638f223ec43b1530ba3924c2c5e4532f82a2131c93b531dac6e2f72339c70d0ce53e86288905d1f42158298cc0fd26171b1c7845301873a07e23afc75f20113cde2c092b11e6d4bd67cf860320fd4b8e03793c6a4670dbcafd5003a0fe40225e4c3991dd524468e4875f873212ec8c14357873206cc1ab413f8ebe48cc488813e8ceb00f433a80dc9223593c08281eb2a9e1b0419787ef0fd60c0c00c801f0022080c10392bf1221244e2818a1492172d5c5f1413f8ebe48cc48581c50d820cbc181954f2b5e)))) (q (q (ReplayFast.packedGroup 6 0xecc21c498d887204ec07f83b303ca2a0a4c3cc450196294a45ec4fd205d04ee21c88bd027603fc2609375178123069ba886717ad04ee21c8987117a04ec46083591382270c76a88210fb6205c3c888151f9e03fc09f85111f8a4f6c27a8a170656263250bc0ff180926363048175036a1c1c0d98a15042a285c14c8c5903b609c4a19819d007a0174a1b8026918310e445e8ed5102a3f3c07f886719b904ee21c8987117a27043838359036628541c38ed510421f6c09d830d074d04ee21c8987117a270c4e08a1d08720e1c45e8ed510421f6c40b85a9102a3f3c260898706be0d6407f8511073a1af409d93db0e7a466c4608a950c322b5c10a8349057631640fc81230262263250ec439130e22f41af8ed5102a3f3c07f813b10ce2baa4e1c35b01fe310a4e0ced510421f6c40a8fcf06be0d6407f851109120ac44e089c30d7a0e0c09d8fc50e7a2bc437f86fd10ce4f6c3148cff183633a41958215028e4e7a50bc2151fa928262378e9525e251d24ccc195286517762ee82ea931b03649214987917a10e42608511070617da45ec0ff19ad200627292c2887304fc07f916e873f438c4104155813611f4afe40ff8872261c0aa80ff100222f40c58511073e0d7c4c68edd0f3e40ac35e8c07061e53121cfc18b0a22447c4c683891dba3c943e8839f180d263619784e72cd607ac0c590ff188a435c52048bd83162f0c28888bd203a0c3c5be48bd865e404c8f286b30cfa0e1c7d3480182aa3c8407f8439031605544c3898d05620d7c45e880122ba069460886bd061e1efa4c6c8bd0712554245ec18b065e0e744c6835f17a63b5440b88210b521f6c45e8998931b0e1c0c5832f073a26345e98ed51fba205c55185a911792636197898d09823edc828867d2c2526669ed8b8890030cbc2e38800931b062c4c08bd2930f10e40aa80ff027e261c0c5c7070d420cbc88b8a9d06e2062c2dc90eb0e5613f42ff8661142a2c948114987978a59f46734923a0464c3a45ed21923ca12ec33e8c3109ce0cfc0fb480181324e22256c6c30d7e4f9a21cc0ff02aa12b41ce96c903e90d261b7880082ab03fc1a48155153a0cbc350870703660dc4875872b142a198459290be82ab0d240f0813f087222ec07f83491daa20547e788210fb63f1c1c1815521e6301a0aac32f02ea139c0aa48bb93023362417c383189240d41d24715870e0e920aac5c707060554622821504ca164487f469d87061af4846919a8873336c673837f0871176e36190fe887313041af948f08722082298c299068e2002000c531105e000227bc22718250d261a4878d095b12b407f84f70bb62b3c546835f0dee1c522edc51123aa19f47da8ace89ef12b409f8ad0895b22ec07f813f095a0eceadd813b898e59b40b6939106221af41c18fa10f061e148128807076615748428fcf0b5255840fe813b060912b6673835f23aa131c0a8900118110d2607f84ad027e13dc34e8ac91daa20547e788170f2206cc3838489073a1a848c9837123aa186c50a872b084e17fc1ad8ea70bb6123474e83b706920f3a34ec4ad027e03fc34e84f6917719f4b36469d81fe0e74350919323aa109c1ad869d06b630049c88383204a1f541cf44f783661c1c1b88a1515a214442638cdb1f76148422b86a106e21cac2ff861b031626648118c3d2276591a256d301027e03fc27b86bd070612b44c08ae71daa20544108fcf0fb6466c39e93db15b2186454b847701fa11442e3832d17ee10b433390ff26ae4f7a256c16d095913de8f5835f265e2b42256d5bb062215e44d889ad09ed0ac61ad968081ff03fc3c684ac81ff22ec158813f01fe33842608511255a2efa45dc8bb065e12b4350813f01fe33841588ed5102a3f3c1c386bd0e7a18a47e286fd0dfe20843ed93db02ea1ddc2608511073a07742fb835b117a051c4919427141a28247c94923828e28742138f932a0a285a45eced5102e16a426087130a2212441d9898d19d122ee158813f095a03fc6708ed510421f6c40c9025102a3f3c26083870e26144435e939127b63f1439e88bd11762a4c37f86fd0c521a841968ce9028e509c552835b0bed0ac666a80ff856203fc76a88151f9e401c256813f10ce0e7476a88210fb60dfc0aa8c2703ee3b5441087db102e1e4440a8f250a220dc41ce839b25121a44383832f1dba4f6c4918b8b01324ee410a9533034609cca2542b181fe3b5440a8fcf10ce401c0ee817501fe3b544108777098204fc288837f0bee290c2358f931ca203fc288813f095a401c383837103ba0cbc76a88210fb61ddc65586a1148611ac260837f0bee261c348881b1076205c2d488150f6612441de8999036628540ee837f04f206d4197839d2a3630248fd82eb05620d1c0ec84e7032a3c5c86c84870c32189c9218cc8856306cc50a963906a60654073826f04e60ac4900822504d132ae1bf8155188d03fe09f80ff1955438e3ed93da9957336c31286bd24ce2ef2116c6bd24cd03fe80384ad027e336c793835b0c4a0e1c433887510f21dd43da883b0fb64f6c0ee839d187e28ec19786a1130e1c1c1b881b3142a077434881b509ce262c60094270e42085415a8cc321c608b406e801501fe02e4a1e819521b209a423485cb195508b6977829f004e180c76d8089045a4e5a871c26f068e474c15950d98caa195c2fa8595053e) (q (ReplayFast.packedGroup 6 0x43bc5ee4a7dabca33442de8a7c93530ecc5728cab17a203fc21e8439076626a44d582a306b20d7c7a18cf899570ecc5728311135226ac07f843d05461c341cc81b3259255cc67c835f073226061bf8e4b121b395470082d905aa0b0416b82271cd237847218dbd29523d74ace42a385460ecc66e42a3996e0a8c48680ff087a26046554cb78546243407f843d195603fc1d9843d1962143449c81dd1e4e0d7c62a8a5299630ecc6724cab876633ec793835f127233e262cccfb17a2447c67c49c387720eec6e742a381fe0ecc21e890d127230f4151898117ae59f467f49818a1a03fc1d9843d02c624e426d898106be0ac45ee8385034a3d0481c95eb14a6270c186833e9303143462481a513010cfe19f8215013252aa624c3b317810a8e28680ff076610f40b1893902ea0a8c67f8e5106be0dfc60a85f72a0a32da151c0ff076610f45e4891123921b1c0ee839912720a8c1ac835f2bf6294c1bf8f0908d6111c75742a3979224440e18399253639acabf8e350546382a623c6af079a5a3261ec3b319ad24361d98acd121a40ec618c821184b1f6c612490d921a0ecc57285d717a124361ce81f901fe10f49da83b316ae24346138af315e243f45754c278766302cb7a8d0497fb0dec76d90a696af1c348e4891117921b1c07c80fd0246049c31f8f090bc257ec919835705820b245d782f504fe2f8a486c3b315ca262407f83b3087a33ecadd93b519f10ece4868a410766242e28a96088767290448683b30d4e3d540b28dd30a2a137c1ce91330eb207c40988133229a30ac42786eb065a0b5c150828727ea242a51ec6a71eaa05946e98f73229a44ca51bd3b51481267636095af22721a8cb284997820a11dc59246a389b21a8c2dc86e88f1f0cbc353878e82ab17140aa49919e8e009c138952893030e14a48490d94821a9c48683b3073a07d2486c32f0f1f3e1c3c745db9fda475221cc3111f010ece1d9878d087110fe1c18d28887303fc2ed83b303c210f421f890d159e1a9c7aa8147126e4fd435e8383062205b41d387d1210a55841828439056e0cb49bf49378d7a0e0c188922a921b260421fc1e1087a10fc28a95b109be1a9c7aa8dd3028e059449b918b20e647548a68c2b01521bac16b890d15ea2a641af8b56921b339c1af890d24ee13445fe4937887e56c45688ce706221a9c7aa814719c20d7c65c83a918121f4c1968763188e1fce1b78e90876703fc1d98a1d08790ece07f843d0fe60eca45dc3872a050ece1d988bb126e302c567493793020eca3f9c1750f1f1a9c0b196b1065e58546ec86ea8d2318d4903461d89b21a9c0b196b1065e38321d9c0ff087a0ecca509517132e1a421d9c3b306be56c467343b381fe176c1d9843d0f1e10fc28695b109b21874673837f1ca2494c2fb8c090fb213242e39005196255dc04f893719911876ad896b515a110fead88a42876703fc2ed843d0766290c66d850d132233821d9c4d9073a1b048ba900901ce186430e83b302ea12f41eb844b0b163c24727843f1322337c662957708c2218221fccc319b23354231843f0fe61d8c9198c3e876718741ce917509b2393c1d996b513222b2a4ccc3c9093d0ece3609009038618641cc83b28c3b1b048048619073a45d407384d90c3a05d425e83d70896393c51e8a3b146e117c43085248c3b28ecb5a89d08bb707944cc80ff087a267450e81dd0c3a0ac41af8c270a1a0e1c2ed8e3d152d176e35384d9065a471c2ed82150d862bb49ef921f0b961194560461d984e07741c386a70a1a1364618830f151a0e1c8e395571e4e2bb4a20861d158130c635e850d0746407491587d10fb2051c7e79005093a466c39e852509f22b6430c845701fa1142613cc2706be07745734c2783ba555c5734ad786222a8e4338f7b220d26764cc8c0b13392876a508a1c87d716b41f5499d81fe266421e84d90d4e2a8c1af899d143a0c441af926f0562176c608953521b64312551c43d0d7a0e0c18895bb2456051c81f8cd8933307944cc4a9fa9863cc2520c0ff0879266607f95b113321c4cb62843d143b1c1c0d98371142a1a4628c81b30e0e141481f92f3009a1a7c26c83710d22473c0ae884f1e5e530c81185531ff216cc01386ef01820b1425049c1a1b6434a4ccd5b11331176e2e3832d0bb61bba4ccc1dd0f1e339cb7a8ad08f1f56c466d4439844e301a1d9cac919b23354188835f24a60dfc3e987d71f6220ec1d9832d217a30021d9ce8f22be0dbc61f413f878e127a09dc3111fe103fe09f8511143a04ec3c7843913822a7cad080ff045a189466e413f873a04fc50e81c50736144409d878f0872270454f836f01fe0e241d9848901da08b4af58625061a0c3c67f8c1b042a47646ce8999274d287e087903c943b03fc5e0813b03c20eca50bc147037527061af955708710ece21c83b3142d263625a91828f1f10e409d80ff0f1e0d7c9fa898d14a6568452689c113ae18940f0822d13fd263609d81eb131a04ec9fa835f143e568450e4a1f931a10e407f83b3045a18945754a1d838a03fc98e8af0931b04ec0f5898c938743cc60d478f887204ec07f8511138629040d28a1d206e29340d291b3223e1e3c52981c12b4247dc50f4a41938604ec07f8a1d03c227fa50ec1eb0275270e4e184390712552c50bc0ff1599270e09d80ff13822a0c0f289d69383) (ReplayFast.packedGroup 6 0x23141bf910727961f443ea81690f66203c8c186d9225a41340738595152e2b0415987790c4e2b624c0c70d073206ccab98001062626026b9c1e1185214ac1cc81b30e1a5794a4b81052b1a1c341cc81b32ae6244408780010766373c5948d731889373e1ce83391b7b0c4c7294cf199e233b26c5c36f27ce085413882989a63433c36a4cf18002131434389378d760c4c49b4ced887a0d0e9da834299d325341a94ce389aa1454b1f43a387463c34ab64cdf8a0237d2664cb25248533163528e4692271c1c4894cbd873a50124bdc2e112f532e6b16800086af1c341ab4cb7805e3b2a658c70f267125f6090897c8ac314442b04cafa0aa00021d9c6cb076532ae318862d0c6a04142a94c498952381261ec4d3229d30d619295d6985b4a249fe4abf8d3e577250fc32527c9269616a90de91531b0c8d84709964a1c223c4c3190f11219622e8f0a8e3f144c4d245d78a2a13541508299016e47c21a1c3430e3e07840f588a900020c4c43283430a2a413c33e85d690cb1c7c43283428baf00041c29091094e51e21a1c001068630b428a84d52c7e1f54a5d43438e3e175c616834317c2145426a80012c7e1e7c76e43438e3e175c0f28a57000230b455f834287070e0c00083130d6e4fd450f84ed1f7930b638f8ace957f191c115471f8bae00041af967f1481175e38f83432ca6525c2eb81e11786000435d8edd02e2331cb2a8cae8e3f0d0c2eb8515209e1abca4b81050d361354b29816322ce00447f38f350e3e0d7c005949718761d0c25d86c7034208dc16c8e3a8e3f525c082965309aa14545c89167002256321a1c34303c21c7c55f8bd9184f5a2c0004abf80021c7c9d7920506852a8ea2a885d142f1f6cade471f8686078438f80012d162f0a49bc37f1e1d22a6000968b140121960f08bc28e3f00041a181e10a2a2194827867d275e0dfc189851300020d7c1d488a90fa61f5427a8791101e0704a35926d16fa0dbc195871f1d1d21961a181e103d600049d789f8868700041a185d710ca24dc4d4c22b15d924de4328001126e2bd418993d30001177e28a85de90cb00041af89a910ca08ac00049a986be0004773885690cb59fc57743438002175c1a1886513b2293cada8a5690cb0d7c2eb83430002219400085d706862744ada8a4090cb27545288827863e21921a1d1330a2a13540f2959708ea04c461589a90c26209c590827f06860a1a413ca17177e209c520c8570001285e000839d0d96285c52049a98a2a13544d44a1780020c7c50b93d31789285e00086cb073a285c8dc4a4194f6209c8dc45d78a2a0e742eb8c2903e1175e00081e5062629040f285d6948324dcaf58a84926f0004427c51509aa177eb1f87d52b6d175e00093af14f600041af851509aa58fc9f74001800229021e3c171205a3b721d2c6af078e374a000d3b5074a00040f083b319c60ecc2eb8acd076656ec67245d7874a000421cc51518510b3616582cd1ea90e961d993f7074a521c62443a58766175c2ef83a51272275a1d2c3b30bbe10e452a85d700020c44a688147126e0e945518a4c8873175c21c80010a2a1c046f945df8002079421c45d7887200040f08439000214541d985d714a6275cadd8c2914a9175e0f28000887310e449c83b3000210e42ef839d2206213c2eb8aea909f0ecc00084390bbe554c1ac8d8b1dba1e9443c8c35034a5234433831115e5177e1ce910317ae2a0c18891070fa23f3c433884f17bd10e621c83b31892177cb3e8a528bbf07ac000443998920ecc0d2843906be32dc6164439876610e461a85de88730ecc5ee843915e128de16b8a368b9b12642e64a3785b23d52413c35f0a2606941c488270dee19f47aa81471ee1285e1af85131eea533c41349a986de31424c3c513130d263e13985f2930f1e447d88a171f19213e3568dd329a2059428b955f0eb2213a1d2c3a5000124368e1845a874b0d649fa8707189d0cfe31591e6854718bc139916281ff1184315898e8003290407f839d05460dbc0fb82a3000224e426d83b3067e50841d2835f17ba306c0d28f9a874b0ecc6ff9553044e2e1a19fc16309b60cac19f42a3800224e415883b328290466264948e81ff000408c80ff14820ecc49c82a306de07740b1850d02ea4a6c1af8a5306fe1af47288c1b06560854a828e6b05d232f40ec83470992119c6d38e35055230da151c1dd1272143415883b3105e555c4c340ff8766000407f8ced127233e41af9557023300041d980ff02320d7c1518cf112723412151c35f03660a8c1d9870d073257943398ce282330dfc658839926c600040ee839903661c340ba918301ce29040b184db076655cc1d287d70eea310c51f80cb023201c448681a080030ecc00089a9157e2b945418af31fc20e2451b8caa98174ed421e4abf957e302c61e4abf935200041d98bdf21ce33ea4d4c9a907662b324d4c9a900020a8c0d98c3d0e0e03fc1d9843d0a321ab41b891cf0bfe1824a04835306fa3f6c1ad8c0b18c926a60008c27076633ecadd8cf880030e740fa839d03f20a8c726837f1352143407f83b3087a1c341cc81b32ae657949648e010002148c2fb882106be1f6c65b83a68003043c32384cd09922afc1138a95013a172469880011cc929f61cc870d03665794726836f24663104138827305760af48f08a7c996f0c445784cab95e2))) (q (ReplayFast.packedGroup 6 0x89c58e4ecb87be566a757ca7100f22d1274ec2032046248c7f6867b858619ea74ac015001a029a58acb1515ed35be6b78b3682f305e40ed4e938b121912642c635020a18c4316907f0dc6563206ac5810ad2174a069cc8504d9000e069800301a93a3e8fe840f226539a61f683d29ccb043c081465f882e197a72cd06323f91dae017876b196d392e9da91fc903b2cec2328b4c8cbf197c40e4e4780ce4e52067c0af0226033a40ec58104be2072067c3f70ab2033a721c56d23bd38f65a380f315fd38ee57f80ef168d2c464ef8a5b00f22c42066c0af022203326f9c22717d935ce2238f0899d7145c9f84cc38c4a35ca556d2f719852a26312862719d5273e4e78aad00f62a22514cdf301da03cc5144df393ea03c45d04dcf96362a8458e4dbd96a22a845a74b1593be296c58a91db162135ce5b8862716b535be59a8d298d0e10f2674cb4d19732d442fd8b2298b7336462d8c3e995f0b8c1709462995300042898c7e880301e426887ed204a1002642c03d23d9316e2fd8cd4851709e46f68d8505163d5a502c2791409309e1c893712ded2f3656585fb159d0d6e1ad871e9733184c1434a258002032c5134a05850e315ca618f2a933700045cf49898722552a4bfd11f19e920c61c79020905f447c63f435ba13e0d6a415c82b140a01f4512482b80f201dc5f247f38c4a18ac64247bb9e0a33a23b1c00b042e428a200c40120891bce0008c7e8d1f0004250c1ed18450d6e2898f768613000463c42b190c63f3cb3a426f8a26421a114c001190105be557800180020e74137816f02fe07d2000c001045104eeafd92652c2d00060d98caf02760dc440c9025102a421400086bb061104ee09d816f05625ad2114c37f045204ec0b78001063e55fc1cc83572bf60b047494229836608a2145c7b905163a22114c16f00020c7c250835b075208a425043098e0e04ec000816f063e05b49c8837f087a0c14b0b82b724ca0d52114c00104de1aec0b787d5101e55b44298557204a1f4484287d306b6134c18f816d24ee4e441bf8309060a52a433887bb0de61a3cadd8cf70ec608a2184c64702de0004269835b24ee053c3ea9025232a05b4407956d10a6155c3e89085063e0dfc1158309044e15f41fa8d6f10ad1286000826f0d7604ec0b7831f18b60e1cadd816d1e06311421e87072c2e0dc493284a1056e0c1484287d129750ece35d816d195104ee1d9813a8f5f08541bd8bcc876705bc9da8b9908790d7e10c91d8827704ec1af835906fe05bc6578819204a00048ca807109a6203c398859502da1aec40a9085063e05fc1d9839d0612380c11293c306710d7e6f9813b827605bc000831f02fe09bc1d9839d0f5e0d641af87f3105635ccaf58bd2905705fc1ce8647045629240fa870d073206ccab98a7c8fe70dfc0bf839d0672304470187d527b51ebe0b7800107661ebc10a816d0d76134c18f95bd06fe1f441d187dd210a19f40a38305056e0dbc17847af82fe0e743f9413b800220ac94d83590d7608543d7800102de32bc40c880f2ada19f440a9085063e04ec0b6814706fe41ec17847af80020d7c11c826f04f205bc67e83871e06134c18f8d2907063c446f686fd0ab63d343d7868e90570ecc1ce826f02de00040bf833910560d641af882f195e20640b7800106fe380a417ce3b19f920ae1ce816f02fe0ecc00087f3863e0ce43f947318d760c4c36c44278cfa1a1c827843c87431dec5c5416f997205ba180c3872dd105be613826f177a26240b795c700010806112826482df26246e7816f03ba00041378313070e0d6c1d087d11f9e46742768e0d105d05be4c4816f1b9d03f608280fd054e387a0b7c16f065636f4000416f84de00041ce8e3b084e0dec000826f1c760e1c189800104de0e9c3e88fcf0d6e38f4000839d084e09bc3048c01074e1f5440792130fa23f3c8ce86fd0dfe1bd4afc8619210a1adc9ad86291062089c253816f237a0c04788867d0aae080415c87310f7613e4415897f2cb6266a71dc38706260e9c3e88fcf233a1bf437f95f922ee1f5440790850d6e30444d689b11062089c3148e3a9c7b557466a4e3ba1a604e48de8f110f76155c4154e0d819628ea702d4211c15290610a8c4c931326245204df58dee54ba6f9ccaf10421f6cade80009bc30c4c4014dcf997209bc5644d73922247245e49233263207e2678c91123922f2491980fd0d8e09cc31f4a17942e20823abc6890ead33b6b49919c9137144421e43c788e6226a1a1c4b70db509be000826f068610f4262901906fe0f1a5e6d48b284d26061b98f3f25123b6a339c3990ce50f1e33e83838d760c4c787426f984e26040f5826f070e26041e380010d6e0d0c1d981e1179a280448d891f098a0c4c1c183a71e1e1f443408689210a3f3c8ce95f90dfe18a441587bb027208941138e5917112b061158ace878f0004137834306be470421e426f930207ac000826f19e2260456081a519da144426283850d760c4c76e83c70f7e1e7479282b7142216a43e8832b2c560d245904ac1930233c413781e103d628024d4c47b083526066788acf173233b215ac627056909be613826e856717ec941871e84df33b45208cf1178635cc0d9870d073257940f0800113020d64afd8c4113520adc9fa827104de000426286bb06260aec15987b382da4f2a159c3130d76) (q (ReplayFast.packedGroup 6 0x60a0d3c1a70cfa06ee78d88050f32054400083590376289492041a782a232a4000835923aa02a441581a705720b2c170800110560544654800118fe3ffc7198d3f1a3e1a0c345818285733ffc68a41a782a20d6418682d705820b543708d171a32344c68785570ce2060e8928183034e1e1415c87910f6e06ec3d38a25267d198e09b843503ca137c23c87eb0b8a0cb416c91dd219212dc20d8423008638c47d383d50cc63bdcb574157826e1e345a98157165d17f623f85c723aa0cb492d90128aff0c5403e9535252a0622299c4df03ca07ac881847f0b8a477425b841b1dca38c4a44415782ae07ac1ac8b512b72298a249c47309be1fac2e2819b1f6510d651b82cd8d4e59ca13ec17f00ee2c420abc1570f1a04da0abcb5116a61bdc4f28b2f06b2055c53181e10df5055ead38b2e826f0da409b8157048f000463e413786e20da48dc8369026e0d640ab824704fa07ac21e913308ea0794166435b9dbe3f6a166c6f700022abc63a88ef173d09f6249815103d605ba123c6f302ad04de1b48157000204dc5134157969e0da41238157026e279459781eb06de1c4c80085fd02661e6a123c137048e0dc40f589ec848f055c1ac83711efe2cda0abc13703ca279209bc369026e31f434e8137886a32041b8827d06b644cc28a8489086a13846578a37059a058c9bb8b91283e05fc087836f184603845978a251ace35746848d891b0e00bc09b824702ae1df43bf87b70f560ae4299821086b710d413e8b2f06de308c1ac81e1087a31fc1ad8b9e886b215c13e8435127209f481681e106b21c545d5443590ae0dc41ac827d00022d4421e90210d0e4f140f08afe84fb09f463e827d155e09f4640836f04fa10d437b810f18460d64597857f144a10f44c391330ee221c422b91ad27c245da21ac27d080b0dc463f427d886a000413e86470d6909f621a83590d7210d413e800106b21fd428b8a63168e51bc2028b3a8feb000453795b516ed1aa61b88b50886b10d434ec001169d10d61ac84352cfe215a21ac371158109f61b8800104fa191c1b78cb90c263a2213ec37104f90d16354886e84fb0d6447d8001169e0dbc3e980010d3a0fb421a835915821fd48818caf146e06cc1a2827d0dee29c47579019165909f608780e100020c4caf48def1b1238dc13e8b2c968b08ac537469d80020d647be8f8f0d3a2d127c7c517000241cc34e8b709efb0d643e983d920e623ee28a87f580022d445a78a6316a6449c21e43d980022cea077c0ef07b2133c0b886bb095e1fd23b7d1410ede3e3a413c3111ef917f6899835906de10f434390352526209c2fe8b38904f209c47d50358afe2bec4138b0c99432dcc0008ca096b32d640008c86a05f32740008b6e97572eac0008b0a98731b0426f8f7305b21bc2202c07909a20c7c20245978b2e30e2432ca371edd1e5e37b879724811b361ec845d09a605ac07791db10ca1fd436684ae8d6b0d6435a8b74880b11a41d484050b3e44f43ea502d8dee0d64af450218a1e10f2051c4d5108a017e02f80a2a03f0b8c9a686ee80bf017c0318dcc904f1bdc000901f104e296280fc3892b4a40027bfcf7f14dd406618f90192a0d40768e68178a03343548ca500789aa58fa7ffc31517cd3f9e263815103093e3e2318f8e9fc725645d1c00111c12e764aa800111b92c0e5d18001160527d64fa800113b92bf65ce800115f93f862348c669dcf0c6455a41c1838206ec2888ee68e3f444c38f47f38fe65a8a477c16b11dd3f6e6e9826d04c6103c2c38f229e4f05ac0d2851102a23ffc82e4ee7ac8210f2698c38102e21e8a431c6bb22692026343867d00020e7457f843d2c8645aa3d1c5fb294e1e8c277901e8fa700045a646fb8e2a2bfa35cc0011dce2d4a1a2c34507891ad61ce8f271f69100e2018be68bfb17f437b84931fce05444318fe315f517f659b89891755124e26286870a1e124a0a9c31f2a0e1f54812880f0fa63ec42d484d30d0e143c84185ab1fce46f438e848f02a61ae435a86fb20ce17f4404479b83e200041ac90011efe209c5868b2d02d623ec5b1831f09a60d641d4879b0faa051c4078f550cfa0b8c16c86d31bba1654983826d1fb523ee00088fb063e420c0a9850f0d0e134c1d48fe11a621f4c3ea86b90d6a16a47d8880f091e3f9c369855907f61bec4044f7f863e00045bb8f7f161540060008a6f14e22964af98a5c822f045c6ab4f7f82d63dfa7fcc31726910d6e343835a9fcf143ca264715a7b21f4438a4fe189a60c7c0b593a49dd30e14774457f8d0e15fa7edc00103ca2c6c58f8b1d2be62bda7eac02f04960ff49a58cb69f8f09e48f74fbd8a6e3ef27e2c56f052a18527dec5410c293eee2f382910ade234a7dbc4b1096e4bb27dacc9b00022db2090c1212b25329e97d8cd4955b329c5564fa78152501c271804308353e86031841a8d27136434986e89f1b179c7c64945802a2512222c4450be13e6e2b185e7040e16b481185531fda32c27c6c70728111d06226874107ca49a2305c60b25e93e06091806703b250927bdc27904ed3dde0968fea9eeb0fb42434f71814e3d7602f88429e9b00045f34f43800229aa79ccc9300022d9279ac5691e713cbe34a8caa9e5708c411785370016088a790c22f046200549ae4f1189665082786c13109f614ba785c5ed23c53c0e26a8c2a9dbb) (ReplayFast.packedGroup 6 0x139c0b1897b05dd08f62858c23065e139c5d38afb16f217ec11e954315fa026c2d29421049916965bc82270abf4cdc3098e068a6713d47f2448389824c8221ac1631fca10f2202c3d3026e07dc16b83770d820cac20282e31bbd10161bb82d701321b041958ddf05ca487417a43578412081c1ab4403840e1f3c77042d786d20b5a1d5c5090bf63be476a42d7826e0f4c0fa42c18d821a9c26c86a31ede44e416b82c107550f4ead88376875f0c5488643ab893e0edc1e9801121b90e8e7d4843c86ef06ec9204375826e0e8a07ac375026e0ddc00086cb01ea0e8e1b78b268703135c1c0424f862e484c2d2807b10b21ec41274381813a317c2e4842527850dde36580f506ee268a1bdc36f14b90ddea4988210fb64e841bac6cb06d203d4920428b80022da20ddc3690376328407ac1bb06ea0a2c07a837b03ba0dda07ac36903760dd414580f5000204dc45a8b0a85170dd40dd828b06f6132c000835906262a8c1bf8fdd0cfa17dc5b08507209d0dee0dd8375000204dc5b4437780020d64a428b0a86eb06ec1adc36918fd0b2623096a483770b240dd8b4e868b119c63342cba926206440784cb293d0b26164949310421f6c0dd836906b256f459742c9837604dc5a541bb80020da40dd8c7c838304dc63c41bb84f206ec0e0817523922444abf84b306ae0b0416582c9034225f47ab41c186d20704794899a867b531c63d423d800208f20ddc369000204dc0dd81f9067a03d45d4433d800206ec1b48137156e4aa464a41bb86d2070419e83990e1a06ccab98001068a2aba07ac279122255fc09180f503760d5a1a2d05510324094407870d073206cc000893b232a16540388cd1067209345f3433d826e22d44cd428b86d204dc0fc423d974e054c4fa41c186d204dc18441bb85920a2a0a9c51302a5060e26b8998827f135c09f41539206205c3c88fb1199904de1b481c103d607040c181bb02a604dc1a2824718720cbc9dd82e305ca0cbc9dd869525661b040d284e1000225645ce823d067a48e43a1433d98ce289c2418c750a5e13ec7f7423d944e256463d832f0d82071487b85b32a162f9c7f6900d0c6e4cac63a81091452118c3b78d99047a365a0e0c13703820cf4432843c867b054c0c182468383054c0e08183000204dc1ac8247155e3c9cb609292838307041ba8152838345ac1a24183826e0d140e281c1087a145419e870112721d640c1433d8376054c36581c1087a44cc51b8515195e1354000833d03d6565c099835b155e100c633433d8376054c0e0843d068a07140f88515209e19f4000835918f60ddc63f41c182a60d140d2800106b20cf427083810e260dec8dd81eb1642115c51281c10f2a1dd47d18a2687030cf40a98345037600041ac8c7b18fe1a1c0f58377944e0acc920433d82a60d141ac837106790d160a9834506eb07944cd434582a6266c1b88153000249040dd813704f20384309957f0d560d5a0ddc3690376054c0009240867b06940008c7f212a2aba0ddc369067a054c0008137173a06ec63e8345155e469c21e85151852440a1a2c00103d60784513871f173d06ee09b9497020a137c0dd8c38867b0da40a9800108090b861878313163509f625b84b31f71060e26a86ad0689054e09b815303de07940f58183169e09f45a885170eb2493213ec153026e23744708183169e137c61c81bb169a07bc59781e515fe07ac531816b06b257fc1b7837d034f1e8c591418382a607ac0f281ef165e0d643548a6309a60c7c57f86bb07021f741d181470cfa1a1c7aa843c82a704dc0a9818303ce0dd41bb81ed075e0eac46e88e113ca2bfc5318723169e1b345a3949704f9060e0c181c502a60fb409b88dd11c207c427081a70d8249343f7832f1bbe411c39182e306de0cf4070827f1645069e1b88153169e133c0c181c5165e2d4440481a68307054c09b8aff03c2298c1b8818305b356c45a741bb8f163e4416c82c11fad060e2688137030606ec5a8415386d2054a13ec61319d23a220a9c13704fa30e40a981c50d8223744708b3b03e253fc2df832f1bbe481c34a9239021238f46d3427d82a62d3c4f293d5165d06ee34381a7965e0d645514153826e0d640a98c3910ca10f457f81e113ca2cec5978a630b96131c5898bb9232d054e09b815315fe060e21c843c82a72bfc09b835903c22d3c59d8b2f14c6131426e831f02a62d4428b870123764404a378457169a2d1c1d48aa30fae19f441d87290bea21020a9cb4f13ca236c1ac815306de2c8a0abc27d162201ec530413786d204dc3c68157000232040ab818303c217f20c1c15700022abc09b8157030610d40d380010376157c29986a705c117f6000882f173d157e00095970a2a14ce581911f191d06ee0ab818306b206ea21ac00106b2440c0f88533155e00040dd8b0318d6257c4b0816b246e13442fe879f17d6409416ac315287d06ee0008989173d060e0c181e5034f055c0008aaf02ae04dc0dd82d5034e10f4170c4df0a2a28dc77984990dd506ee33e86a7037610f216ac137034e10f48998a371ba6103c37542b9862a2fca0d3c15702a200041ac8a2718f61e5c63f418382ae000409b8663155e10d40f2843d195200040a881a703060b641729013015220ac15c418382a2000426f835923aa1bb4054882b061a0b5c16082d51a26343c68c86710abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c561b892d68d271afc349461b86e2186a0cfc371033d1bee09b8c4e85e30dc417842ed86e20bb2179c37105e50bae1b882ea85d30dc417446ed826e558a371c37127b91b861b8924a8d9b0ed462446b98bda1b8a35ac3711c051aae1b888b28bbb0dc42ee4333866637ea2bec2450af91a5e1b8944e803300649d34683826e3a6a32cc39d22d5194e1b686968ca304dc73142e180020b82245ccb124021bba243caf125a62a5a155d689154d0aa64eb92d3139503d607a82a905561f7c81d8819204a4ed421e915119b90aae1548aef03c60e341558393277e2a4c2af90bc8557275455280cb072603846c7427b862e09ea154c0f50552078c15593b50ca50aaeae28ce52076206c41d850d06e20ca42ce93bd1aca16542fa9671113e227455f816d087a15e49d68315146a172c50942a983c60aac56884cb0d6e143415442ab83c603d41558af313b616749de846b120616542fa93aa8557143415586250d4216749de85951ada17d476388b11d7a1944243840f107e4bcc75c9005087a122c2904653a076206481285fda2a210f22fbc46b0d450aae2868c5513ad0aa6312838d259630da07ac68301ea0aac5768d03055231121d1c32906e2051c0a883a305e50aa681d8815210a54d41548c16855703d434181e305550e8e353843c85572b2c266903b10324094b538c6114a2465c60c82a987264efa07ac68301ea31140f185f706e240ec40a88191042206c7e787771076194c23585fd064a4efc10a837d0d461aa4ae28da70552380c71a8d05068e0e8c17540f58d060dc40f186b52076206440d902510760aacb538659064a1aac2358393277e03d473190e12096380c38c81b91fe64b52355c32506e2288c52a93bf06fa380a32cd03b1032409428686592a5a302232cca5525a6284a155d03b103620ec1b8832907461bac7c3859507265a9c8c180e50d7211ac32b86591cc61aac38c82ab1d651ae651193bf075e284a35ac1e30d0614343ef83930d6a2bcc55592d3277e2a6235ac6250d7a46fc43b90052926240c4eb46ab8dd6388c2ca95e282f70e4c10a82f5286605ea354c0e71f0a50ca351c6570caa16542fa826d2a1e0a82345d0b32ad505ee0bd91828d070dc43ef86831cc60d8467f8aed1a0626ec4dc91f48d071f7c0f182790ce217dc81d88151f9e194c06585fd064a219c6828319250d19c61b8866386c2398a1d1c67d0d4e0e8a329c86714ad17de28685f68bfb14342fb903b102a3f3c4338a572a62307a2fbc9d918aa2bd22d2c2f90abf4cd44c694208a6719045778a9315aa18ac70b437186e2006221ac4c1099a299a1bac93919190da62e28a9c86b7454464d435982a2158440383f1030900de1c48036803300640dd8358805b4a048ca8ed500590d6600c835a85af0c5470741c1961605445424019838204dc00c82d706ea070416b8019026e0da464c41c186d20b5c1ac955703810dbe475800112c90b5e1b782d700320da41b78c8087a72c340008bac86df0d6445d836f06d2334c597436f86b222ec1b48b9f00320dbc1e9840580022d4a1e9c01906de0da4640436f86de0d6445d436f86d22cbc1b4836f18460f4c0ee80e1144a36121e9d6a706d22aba1d5c28b0879023e047956e86f7118463a43779cce37b21bac00116d50cee5d2800116090ac61588df4806f1f4401b8f251f9e13bc2768f9c85df32940008b7685cb0004ae28ab885c73d0c55a42d7800200645a9428b898244720b4ccc12a7503d65ba8c6502a6295200cc16901ea04dc145801881eb03d40b4801905ae000409b835911d223ac3f795b12b5e29a45828635104e2d5216bc2d7003200040b48375073a04dc1ac8f391a622c120d3c32d0d4a49ea0b4c0f5003200041ce813706b20b5c0b481a72a9e1e3c0fb8e4d0fde239446592bb119d069e16b801900020dbc5a8800106b20b041c28b4d0a1600042fb84a7034d0b060008afe82d30b5c07a801900020e741ac81692b5e57fc31a82c106fa0b8c5858a6f104e2d62171c00106b2142c1718bc714cd0b8e266948f10421f6c7fd41698032000416b835902d22c2c4448a6e82d3006416b800106b205a45358889160d05a617184cd291e20843ed816885c700041ac8a591a620dea16bd5b101e906ee0008b5082d30d64188906081eb006400081bb01ea0dbc595401986d205a416b813706ee0cbc3608ddf05ca00640fb8e4d12aa1fba00cc6c1065e3f4caa784e702ea4e8c0d087ef03ba006400880a482d303d409b8169192a0b5c2028bed05de1b0417142ef880a04dc0b48c9306de308c64b85fb1be6157a11ecdc31ce21234743416982d210145f983770d820b5c1718227266e382a0b4c36f18460ddc36082d7065e139c20283d306b208f40b486ef0cfa1a9c1718b0f07160bba171c4e7065e1bbc171942104910bbe0d282ef1fca3232177c5fb0e3a3eb421e416985ae0f4c20283770d820dbc11e8c23065e165499b81690d4e0b8c5708743161e186419d4169880a4cdc2ca82d707a60ddc360836f047a308c0b487490c323dac177833b161e0d061c590bc8677069419d917b19190cee2fd843d1daa206c41d865285df0dbc61184e712f616941a0838b1c5105a61b78c2306b20df419d85a502d22ccc21e8533075505a619784e7034a10d4177901f034205a491a8f25102a3b5421e45a5865e) (ReplayFast.packedGroup 6 0x1c34ab982f885cb48247a286ea81eb03d403982c905ca40ec40c902500024ed421e8151224645445f842e581ea545c1648073000240ec40a9085072e0b2481d88151f9e03d4a8b807300020b94164903b1032409440a8fcf01ea545c50e8073000205b418a905d133d0e5e64f953517dd0b964338bf4859301cc0b7424f8e024eca07ac0f5000201cc1278c9d07320ae61728ca481eb00040398c2306e203d41278bf30672157c1138e01071a32943868c412bf61b043a58f6705862e6207ac07301ea00041278bf30abe0ae4886424f80e600043388c2281eb00040398c2306e22ae455a83610bf6184c72e407386e201cc192893c80e703d403983710f2a093caca860923264e3433e86ad087a186c1648a9915e6089c18b83931ba20b1c6fe42c99e36417c672424f8f2a03d4039824f0a1a14740d983930592078c1cb8c1f0e1a1e5c3cdc911247a3baa1cbc39303c60dc41d8830d0a3a0e5c03b8ce718821e5c4888eeb058a10f431a81512cc634421cbc3932e020dc452b8a5318821e5c35d816d044e0adc21e905d252a0c1a164c3932e020dc457a839715e2078c11086070996244477589d90542039c31a80c505922b621cbcaf5118623141cb958c8f2b01cc07a83710f2a18249c683931ba20b1cae4461ba67a4cdc3324073849e03d4039861b188a2f8caca813d1556288c266903b204e465a30dc0730e9e093c07a837103660e4c5dd8ce7027a186c38393b501c25a7c1a88353087a0b1c162872b0f7200341ea8d5a80e7093c000879b188a4ed4039479b8e9e03d41b88795027a06cc1c9870701c20d4416192e08f2b1d3c194830d049e14341c9855f0fea13343cd86b71a4e205440c9085204a078c3ca816d03fa54b43d4479b83c61e6a3fac643152d1ea649991f48f37294c7fa8c1a8f2b54d450846cf862e1ea2351c6cf1d2116961cb83b0849f0dc41c992d70726157c12780f50a3a1694a498817103216a44079025215610f4351879503c61e5c39b8c088f2f0dc41c992890e1a3104afd861f1f2e3bac16382c50966321424f8607027e35c23cac819204a203c1c9855f06e21cdc3318be28e6f465449d82451c151a8e2d283930abe524c40a8fcf0d6e1cda2d2c0f507265bfc1b892890d461e540f18ce50e1a3104afd861f12223bac16182c70b491e561c9855f17763074632822706c237fa351d6a7049f0dc41c9928901ea093c0f1870d188257ec30f89111dd60b0c163957f0b4b18d464293950c0e420415042fd9f0616aa154c21523b20062127cad12b320e4cb7f8acc83032bcc1c9855f0c862a520bdc21b05e5047e15b82ec81eb03d41cb82fd023e05ec576839705fa3e6467f86bb063205b41b88c41056e13342868181064a229c18392290f8106061cb82fd1f3233fc35d831906e2310415b87f302da305c453830703c61f045278f612a5905ee08f80f506e20aa462082bb02f60c9416382c50f2a0c34afd839725123e6445f8aeb1526524c35d82271032398c127880f06c22af42d58aa515ba09cc13887f482f7047c07a81b30e1a3e64154810f072e55cc35185a502da1334386839706e24a247cc82fd207620648128799186a05ec3f98071136e06140a381808b4b1c341cb81b306e2310415e95fb25123e6417e88bf177630d413982710b4a05ea351c6a30f2b40ec40c90252a5a300a351caeb1aea2a4a154c11f01ea0dc462082b71f320aa40f18a4d0d460c943f946a382da2934506903b0d760c64113936b10290aa60f189d4823f03d41cb82fd06e20aa4235879b0f2a047c4048797042a240c410881b0eee20ec351479788d614343cb480988d614341928797890e3b3c40c90252a5a301a3c2d1a905e9047e3cd82a908d603d41b891f31042206c3bb883b023e0c9410a86a28b4b497c3cb8181a46609cc1b88c41057a497c10a82f30d561abc97c9002823f0dc407a8397055211ac8f98819204a20843bb878503021e5408f8c41058a206c41d880f1cc6301441380e725aa06e46e2411f80ee047c73141818f0a0aa43ca80f5072e202423591f3103240941b8881b107620843bb880f0b4a047c41380e725aa060482548278ebe186432a87191db120261b8846b23e620843bb8819204a169408f80771809047e266846b023e3b440dc88368f0b0aa43cd80f50f0a0854192846b23e6206c41d88210eee0dc4351c6a30d524cea157ce55055e366a3c2c0f50f2a1e141cb8a95100b089c2af8e0a8f0b14349698a8c85531e6c07a82a9072e4efa154c0f505521e6c0f1903b10324094407839706e214343c28a3f251248cc620827304e20aec969915120964384a348887087a051c33e8a070feb04fc0c184d720fe51723f9d03b099a1aec870867d0dc11f760b68cce8f630d8417c479b81ea1e661b88bba8f2b1e1407a42a981ea1e543c2839706e20aa4192821503c6275c43e887b099641540d992330e1a31040bd86bb103209cc1388c35057a203c92f85950da219f41798797807e4072154c0f50f0a1434154479581ea0e5c17e837103c6276433189cc8553078c1544785872e57fa0c0c18103723922370c819101e0c6449d85950dc103d628e80f48efb191c3f9477186e245623b7c3372d551ca618c88628e472ab4653471f8a2a3c0a066c02b01991c467478f2c85471c44151471d86e25202011c3710045)) (q (ReplayFast.packedGroup 6 0x91c5f99365124e24948bf96ad04521b4401c83bf029a166408d4247a0aa20643f6880f000215e407a817521a231fc114d6ad0b56051c1868f01290507f664394ad17d104e607a815f20aa206440784cb0afa077407f8579000211843ee843d190e1a1c8bf96ad22520ef40a3951f17d1046e97e84f1085210ac40640ff81fe15e4075851d01ea07748ba835706e206d462095fb057a2f2498581692472311c96040ff800215e463d80010af203ac28e80f503ba45d4073857d08d6020421e84c10a1a148441087770236308c1ab8371036a48cc09c80ff07be040427282730e1a0e640ba91c91792111ca1c8c2d080641fc1e5841c82f70b4c163950a827303ac1cc80010af2147407a81dd22ea039c0ba857d08d610f4260850d0a4220843bb811b184648cc0da881b107604e4080815f107e44644ac861908060cf49c3900882bf15e40408246827300042bc80eb0a3a03d40ee917501ce15f423584c10a1a148441087770236308c07fd30b246503c60af817a810302042bc80012b623202075c229010303d404089390e6a03a62bc800112aa07f2040c43d1daa206440788151f9e421426080e901d603d407f85790002254c4ab80f118f620045f3836918fa1adc417838d044e0c5c83a86810d12467409c859b0dfe0202078c2f90af903ae078857c81d303a4075893901e903ae39a80010af220fc26482b081d315e42be80f50002120c1a2837302ea460c1be883f0c7a20dc286852310421ddc40c880f102e16a43c8843d12a6255c35e83dd186e13d437f86fd0c5203244208c7d24262f9c195837b184620a4065960301d203ac4559555029a1d5a1bdc3710c120dea1b9c0010af215f41a2863d01ea187441b850d0906148c40c880f01ce20fc420882903661c1c1b98a150002256463e81b52582087c9098be70656024ca194841831603d241fc0010af2319a31ec57d0a1a15e40008c5518f515162a285490c7a2c9241bc5790002120c39a82b1856207f2414c50d000236d46114809877a43ea345c68b10cd18762bc850d0002319c8db8c748be716547e5457d81ea07742bc880883fb15e42be81fd237115f62bc800118fe07f4acc8579048d14c635d94f881e3143407882e38af2000463a41fd906e07f4171822886f7085429842298af208a203dc07b2dad0b8e07a832f06e2139c2bc81750a1a000407f81630c3a1a9cb589609104e15f4b0a813f2a0a1acc35f82f3076e209427c84fb09fa4f9c208902311521eec139837d0be6186439e8877200a0dec29240ff8af200041d58c7e81e303c407f41fd906e03d42bc878f0a1a00040fe84c11c2907f607a8837000215e43c7837102ea143429188151042206c7e78777107607f441f8c9f194a11ac7318f93105219f438c82e3153520fe88e8867205d20de00080f50af207743c78a39145e0a2c518482fa2522f9a413c163065e1a9cb588f2d05e520260008a268feb051c35593de8fbb543463447a997ce0c5c6338be718ea1aec50d479988be31d23cac20904060baa380d0cd05411a4e28f84650b464b9230dc6491cf115f636191448af3077c07a4397808e03721adc7dd044a1ca217cc50d18a90b26565845f1589053e2e5809d2c321094a15413b88fa171434993e70cd903d607a8073059240ec40c90250276053ca8b82f927520e640d983710e0e2854a50961717fa337c36386392011053e07a813b059240ec40c902500e6053c8c993b505f30ae421e41fd98ee32420a7c0f502760b2481d8819204a20547e780730002053c9da843d06b6219c0fe414f81ea04ec164903b102a3f3c0398001143a07f44338c7a827701cc28e81f9027601cc17c95b10c8e03d41b895fb04e6310415e82b70e1a06cc1cc957300020d5c164903b103240944078815210a13340878a7d1c9a0ce40b6839717e24d2449d904b232a1aec8708557029e0c1c61e857c872f05b418a818900e201f412685952a3241d463842f980e614740fc80f519e204ea171c5952ce10ac688e897083fb05b481d8819204a13340008c911f5205442bc867d224606141868bf500e2085417a921505e505be178946505d905a6000895881eb1e6407a8073059205a4605903b1032409415c41698002320426681692d4e40ec40a90850d7a05b418c81fd000225cc8fa4169a23a328207ac1b301ea01cc1b88001027657b43508707143a1cac50a85ff155e05a4648912f17e905a681d8815210a000435e81692a6a2faa0b4c16d2076206481288170b522054266800102a215e41ac9123061a24a45f295271fa504ee00080730592320400096a718fd03d60b48707036603d40398371000205bc4b382e312d63ed4773816d23ea15e464f813b087905be0b48707036603d40398371056257ec9329617087a3b5440c902502de0ae6000915118f90ac60398001276a10f40b7903b102a20647e7902522a2219c651416986e22eec03980f50002308c0b484cd057105a60008ab5156e2ae41588aba81eb05a4a8b8a1d0d4203d41968073000205bc266903b102a205c40c85a9204a0be464f8c8d02da1af40a88561030a0d641de80711e2e31ba17cc0012b8a32020b4d5b102d21334039800105730ae464f911d19390ae6039800118460dc47318361057105a60d980f5065a00040398c2306e2143455a8ab906c217ec0b48abb0732) (q (ReplayFast.packedGroup 6 0x46621b4d28924a10d160a7832506520dc428683452552198c0fe4345834a053c192832906e200c495483590e1a0d14a2485d505624e2c16d82dd0586426424e84bf297d0d161b884d7238a4fb409f84b70d8e0d121acc50d19a62a6457992d315dd04fe26b8329064a0dc42e78537093204fc1629098868b44fc211863f1e1204c42f0829c827f173c7ac813e867b52d47df42fd899a05ac4258fbe829f06940a7928d06fa0e548198cd329822bca13ac24706e24a240138f4706a20d4c15e827524bd0be61c590328563069428682b120b23efa164c297054209cc30642b1952a2a2c54984cb29d505961678f2d093d053e7cc816505620df40d2850d2066334c82b8aef1e4a205428f91f31586115c0a742b18e2a0596946837d00621a9c3ca8f9906e20ac417682eb02ca05747b686eb1f0e12dc36193370ad20aac1118f052046174413983551e8e021c03780e701ee069481982c911250ac61be8f9900620adc7b686b305610b8e18a87be856306948198cd320ae2a643cf822702e25992155ce1f02561512154c69b276108a616790ca81ff13340b5968480ff13242668a78806301fc018808f2bb200e45e24031887a130428680310a4620547928e25007200c4087851d01fe046e19381f281ff023c07f850d02361adc21e84c10a46206440788151f9e08a49c686092b9219f41be86d126f21cf2114c031021e00e493681cb81c2361208dc43d098214340188523102a3c94047811b007257640e5807517bd072e21e84c10a1a00c429188151e4a389408d80391781062e40a8f2502a505ee19382152a16439208dc08f0072147408d80fe82a703b40e5411b8316046a00bc017264505366ef960f0e5503fe03f808f2bb200c401c850d04522efa07ac14d0eb5023e21e84c10062023c01c850d05622f0a02cc0390a1a0ac402c408f82f60c9c1b8861f00fe023c0bd8327006210f426080390a1a148c40c8821101e1ddc07a911d17be5ab4343917f0d7644a40a383bd1716547c5db84672aaa580c1548b9a81eb10f426083270072139cb3580f52e0243fc1be823120f22e4c5c540f5887a13041b880390cc644745cd408f80fe10f4260850d006200e407a8f990a4620843bb8819101e05ec3868395064e023c5eb96ad0d0e45fc35d9129028e0ef43688b850b2a43ec61a8bb1172a119caaa9602811f10f4260850d006200e407a8f990a462064407817b064e023c07f8bc12d5a44b40a3907d16f903fe0a984c10a1a148c40c880f00720aac5cb96ad0d0e45fc35d8147077a03fa047c03102a610f4260850d00723e642918819101e1c341ca82e3011e14c45e0408f89822eccb56912d028e023c5bd42e3972e14c45c640f580fe03d2158d4f50a450aae28685231032203c01c8153248a2e5a07ac50d007210f4260803101ea08a662a8bc484370c5c72941fd85562a920bdc0310a3a00e408781f281eb44745ed405997b231545f04031887a46940bd803100b203d20b3c7bf152d057e3df8a9481eb01fc09e8371087a1304286815f072a4b5c30f8f97061a0c9c35980f50a460bf40fe415f827a07a40b3843d098200e407a86871f52057a0b3c03917be0eac5ee4031887a4694018408f8d5630d2018c43d00b200c40b3808f064e00e450183950e1a57647d785a9007227f44ff850d0d762804343957d13ee0dc484b81472a164abca6f89f120fa1ec44f9408fa34a00e404789fe82cf00c421e84c10072143439a8167030627f20b3c43d09821434ae741398436024c8e880f0811f00e409c89c880630164018843d234a07a421e80390a1a059c047830d064a07f416995d901ea143435d8039215e08a20b3cbd717b62a04aec90b117b1023e21e82b10072023c0b387f314f5059e21e84c1007214340008bdf15060e5438695d90a4605447d4824717ba205c33e81670f223ec417987172a5e500a158c0390a1a07f415880f52bb20b4e9698b8a856300e428686871f5208a20fec03903f900c6018915d0879091e1b888b6806307a40184229a5a629ca018c43d0982143429188151f9e00e40188867150103d601c80f483fb2e1c8978a8283833f4c2e28cee83074ab45284059887a01648d2817b807227e202cc43d234a016203fd1a5087901660f48f99087a00e453d8bc5006340ec40b85a90ac220648128151098205b40c2803122463ea42ae88150d7a0d6440380590ed201fa0afd11d150d04e618c85f8823704f40f940ff8da2165487d40f583822a145ee80e986323fc201cc0f5007203fc49c80e9023618d45e4411b8af200e407a893901d214740ee917506e257ec05d8175188206d400083570a1a04140af80810f52046c0bd9394823703d401c893901d207742bc83570a3a45d40738175073215f41718461036a0dc4afd80bb020a310415e81b302c6060c09f802728321b1c3dd88288103136c409938125a100e601c80ff01d6014e1ab8672807310f407a817501d215e428e81dd22ea00e407f8635201212cc1ab81b50e1a06cc28d928f25824e040af90551032203c265800118fe0004343882e807310f42bc851d01ea03a40ee917506e257ec9ca805d0272391c2be80e70072075c41440398af2147407a80e903ba45d402e8053027205d40af90551032203c40a87f1102e132c1b88c41056e15f4073870d0732020400081fd22e2) (ReplayFast.packedGroup 6 0x2d0469b4689a51214bc6ac84f909fa426493587bb05863c2422794311c4e4e2a340ca5b06830d0452c467393be0d044ee418193b606044ec4663950e2a145508a828c3b27b44f5859113dd166e6e78b1e8b3341fc8e2451f940628043ff89fe832750849c58193108602821b2c9db14720e3455042b1871638620c0c51f139104fe194813f03020ac40ef832506ca304467c8ae72a6a05b43e08f6121d2078c5244365864a0ac40c0813f0b320d941b58393061a05b435e859b085642bc1c6843d22ee21cc8158305056e426430e81e3141518768128d212c7e135c5fc459b856204fc0c083250c7a16661c9855f03be190c548413f830204fc66d43658562060409f832503be29a45b58b690c7a2c5a0c0c329056200e41c981df064a0dac1868279073a16642af818111e62dcc58e8edd14de23dc35d84cb071a54d4708908520560d9442888730f923b6436c919d0aae166c37f86fd0ea5060619282b1027e1664b5381df2b3206022ccc2b1007204fc1c98325100a2c7a2a2c6b70dee1a1c38d85aa856304fc19283270562151421483290c391516158813f064a0c3458b8b0516d2147c5b542b186521514193813f064a16642a28327027e0c3415884a50cc62a145ee891b123e47d2331c94f06f512962528be0856315140478327027e0c940a782b12d4e5664541454586520c9c09f83250a8a296c58f8b1b292a2bda2a2c13f064e1514243463daa6a0e343e192028c530f3458b44a5834a1efc89584a526e51876186861d17aa2f4453f859117a518762e7911f19f217e693194e28b9f0694ac28cfa8b3316645c38b8b14e623fc48091f48b33053c60f9187152d0ac62868bdf150e41543c38819176e203c81282b08a8b15145848b0d14b21646a9a838d205621cc8bb45458a161514ae8857da13629b22a2ca7116ea3efc86194e2890f2dcc5bb84871615147e37b8fc30d7a21cc81594c48a372c7c52d909b15ed127688f8bd08933134c7fa43cd879a2d9a243d49514dd10a66098b83162e447c60843dda64e2c7a1e6cb0516d20f745b5902b10e6511a17ecb0d223a2c2a13ec4cb0a46524c27784ed10622dda09fc32506d60e543868f9904fa0f2c17e81b3188210ac0f19573058e0b1416184290f2e04fc1e64429872a0bf40d9870d0f350bf61ca91c50d8e12dc259870d0e8e09f41b58f99064a5124214811b03d20bf409f8483090e4e2c6078b8716364aa454a4487824e04b409982971e12113c27c8c5089070b6c16e82c321321272214c3950e1a0c94a2491c50d6609f47cc830d0852118404787e317a111861a08b088857303c01c8b1a8853303c0188b1a8797008400a800d003a0da213ec3950e1a0f2c13e81b30f35100e113830684fb09f408d43dda9c62c1213ec3cb1f321c341ca832506d60c3419382fd07ba1d1c8e286b3080643e42ea85cf0ad23cdc70d8471054204b413e440388062f3c3f18b64880710f40188b6f216229aa1eec43d143200c452d90b116390f2e1b583950796310416382c50586078c8e284b3093e1e5cafd827104e90f361b5938b2bbe135c13a849e87970c9c192870d072a512417e813f079a0f2c5c98b8487970f2c87c8b82879b0e549f943cb87962bdc585850b25a50f2e28692d316f904fe7cc8395027e17521dfca6f15ce2bb4286848687572964b068a6e86f754e4578437396ea2c24536909b16cd0be60df8af2856747c4628427584d60f3402482c884d70374380856d059108a68bc8e1e83fb579c54f414f834a00c41b8814f064e03c41ac861f298206948218ce481e3053c193803106e21e3c30f80f10062058c38e867d042a05ec0f4832709b607f426594931032203c35d86d10b2a29049e093df031e16420fec1a502e2410c52a8cbf01da13248be40f18062053c0b1832701e21e3c1b8861f03d206940fe837d2982136ca1081a5007214348218ed314aa307479280ed044e20546ff8db71b3241040dc8109197e35a42378eca83fb053c1938ef081e3053c193803102c6136c1a2835903fa07a4114870d072a0c9c1ac81630dc6136c1b880f10d5e09ac0498089031e027c9579435189a0b4484c8351273a3d1a135c0f10e1a0dc440984bb02ee1d2417a82d1069a42642f6940881e31c340b1968d05e603c41db8f2d2a16027c957827504d508a601882290cfa52dc17c8be3141e30541b082b286b3058c26d86a7104e08a4a8284bb2b5508a6179822905d90d16018814f03fa1c341ca878f064e058c26d834502f61c7410a8c351dbe1abc0c79434868b07a4a5b80310f1e143417c8c151e82283a17cc3950e1a51241a041fd8062053c3c781a50a1a07a466994c11a023d0452a414f834a07f40a7830d064a0ca417c8395238a1acca5b815e85fb0dc41ca870d254a51248e293ed2512091c25d84b70d8e1b1465581f327ce08841508123025a4b8a17cc1a519a62a64ac28af2829f07f40a783710c3e069466988c720ae23247928815292647cca478af308ae13240e08ac285631cdc26b9420829f147401c814f03e507f60d282f8829f06940a78325065207f41be839520660d620fec14f06520c9418683710a1a0d1403882fd056207f41b08613179a3a8a158c32506521434186807105fa0d640d2803106e60ac48e286b30f7d0dce386824706e2135c0438091027e0da41dd810511a2)))) (q (q (ReplayFast.packedGroup 6 0x1b1417e81e703da01cc2cd86bd075618f46318b0a8b3729c45868227062a0e2c03a879f204a40ac869919685fb0bf40f9851f80de24f217ec1df0d8a01bc17e84e70a3e59ac1188b928a3f1b8c4f2851f160a2c2c583852d8a16315228fd62916de03b42cd42fd85fa0f362968b0885fb0f3426582fd0716147a371c53316ed169603785a48d8b01bc30f46c382d61e7c8128fe68d332ba40a78a868d1727744f689e713de27a41c8936f10bd1a26508879314251a064ed89c9223e2762339c317044e219c1c695152c5e21ca331c38d0c3b0e2c5ea459b871a189434544038d760c5c201453393de2dac586853316e116464f58b7316ce2db4299c50b1e8103c667d80f11a0914b65ba89eb2c522dca293c1a507b9147e314827d102a421435d8171062e42da283d51517b1120e583951516191186894922d1da50f7635d95d286d30dac1ca870d07950d967b48fea85672f4c0188b0a85571adc34394b322ed09d65ea808f1619068e548827515c9062626684d316cd060610f800d026e135428a82b2827f007c00880dd282d01ce4f689ef0c7a271a037c181064e068c03780730e0e5764192836b061a1ab4163913703de04fa0c0c32900e607bc0378073064e0c940d182c70d5a0b7416f86990cfa0c341d681e3087a04f438395d906d64264818834d048e3744155898105260624731818100620d94158933d266a08d41a0845515110d9667986bb0fc62f3a1a0cd930372372a0c0c1810562115c99a813483032b6c0c08b6b16ca54545b34181ab124a1440a8a210301068e1d681a284eb2b8ca8a8ae8834701bc950836b00de1cac80b926b0522426428c901500e604f4aec82ab03de07a40f192890e0e0c941868247057a0b1476d813f087a0aac0f7836b034606269988133024e06242ea88e72a6e1c8a0d1c2b1045e002c9b3892e83130244043836883032c245b6874516e9059e28d8b16827f28640b3851a823754545e7407386520c9c0378707064a0c340398517202e4ecc34c82df058e0b741d695a103ce57641148517202e19f479f870706d640c41a6835113020a4c0d1811b264a062474d8dc90372363a08dc5f5087a046c99e9335046a508422a84dd0a5a28cc73e411b8a2e540415884dd28de0f848dd864108ae50b42c986b30236226c09f8e33159904fe26286d5215a21640a8883b282614ca08dc4610ce60d0426286d502da3d8c874407386520c9c03787072bb20c941b5830d030201cc35682c7226e059c0af407380de4e340378181064e0c9408d95d9202e141c09f80731801064e16d946283030eb40c082c700de0c9c383836b24e60d420c0c3ad00de1c1c832806f0e0e0dac08d81b306a20b0c16283250abe10f40c0872a83132bdc58d8a5b163e252c58c4181856238c44974167887a00c45c18a912c023bf20afcb1b07ba2c5a09fc9df163e2c6462a8b1680ef1314293406f80de079c09f406f827e07bc19483ad064a01bc03b93251cd501de0af813f03da0c941d6836b00ee10f426a85152266120ca1090730bae02a4330938a80ef057c037813f03da0c941d6836b061a12240b3818905b60b7416191fd213241cc054818100ee35546a5848d1a35062609f806f02be12240f6832504ea0ac4118933d266e08bc2c7866b001614b40c941818c3a41ac5018a010b2227fa0b3c189061a04fc0f6806f06ca12240b380ed02be0c9413a8181266e4cd46d18d0b0496365a0c4c48903110d96543838d0cc509d60f683ad064a0dacaef841928623fac23c84dd04ea3bdc14b82a10cd609cc71890b8830304fc0af8181056334f4ac88dec84eb0dac944907310d216bc2dd84fd21320af43dd4181891207b41d6832506d6577c20c8feb20e60a8484c8e31058a0b1c497416793b20d944eb415f80de04fc0f68325061a059c21e815f264a166c0c081511dfa2e045c34181952a2a645508a9682bf04fc0f68167087a01bc186815f027e07b41928167087a0dac0c48181266208bc99a908128f5062616d82dd23fa24ba0c0ce0b1bda564411f8d3d1d0610647f5958a82bf06040af861c82cf0eb409f836b09aa145441e848304ea175c0db8a9e82bf05442638ac70a3e27f2037c13f03da0c941b583ad25120c3438691c50e8e51241e582470d661b1c362818900de4a94a4b958d0c5a4f9c08482210542175c06294bd1fd610f40af81671ffa2e1c4a08b8882cf29cc54793fa82bf348c9c595192cb20ac40af815100ee34420afca7b034a059c0af86871d190ac64e88ffd14021e244ff406f83120eb48e286c70d6612cc1b5870d07961d1c09f81ed064a0c34371806f151a0ac421e8515056651b438f42b1980a42bc603406fa38a12cc38687470d8e1b8c36284b70976091c1e5944925121a24847846d01521754037938b05b60b0c10f899101ba3704656899283130eb48e286c50d8e1acc25b84b3027e07b4192870d048e0dac1e594490e8e4a241868681254a525cac6862d27ce08842eb82a10e0210f4a5e8feb0092062458a8479083906269c595192cb20bc415b82b114c605b4263807703121e0c8428402856327ac4ee89ed0d0e0ac2340c3ad064a1a049f98af68d030dac1d6813f03da0c943868747238a1b1c37194490d0219cc36284b709660f2c23080770d1214aca3786c28dc73c2431f834d0bc24292361c0a90baa) (q (ReplayFast.packedGroup 6 0x1bc442888313ba053434f803085671ca4100c595040109f64f78031149507f65b88b65129e2db20cec17116ea2d9c35e81fd18a9060eafa8074830311aca7a957082a7132c0c1410b8216054c4a78a4282a7292c0df89e6821729540df89ea81eb576402c40d3aa8a45e479d40c989ea3f62056d18d00e90236a05818080e701bc96f83b080c30bf484b405f86f62f7202cc05f00b201cc10a806f00c2137c0ce4061882e017e0f680591f3201cc0da81df04fa08543b78827087a1444047817f0d96018411c806f073a32cc15989af149226cc4d689b119fa198c26181a502e244ac35e810b0f3a1e7c1ed87910b5240ac06485dd056e0c1418580f5064608943e28ea103ae1d3404480ac80b30d2402c8073042a0dc4037805f0c3e0d7c04680d309aa14540a9800b108a0bd21a4c1ed00b3105c03993bf00de077c13e8061043601641a4808f19b10d261b8813f042a136c0b1871d05d21a6c1a3829721020bd40c78feb286e49246c585b1148101661a4805919f22f4c67e8cf50d7646121a4ca53149228044a78a5684fb01845a840598a1a09f402c84cb19fe315468242c98d7a3fa213eca57108e293a0fec4ed1dc5054e8998515042a04dc83985d70cc2287a030c06100e601bc0a984df03da08540cec1fd21fe137c0fe93df0b9604dc0ce818083fb16d4a9f4181a7be1704164415380de018409b80730c3e054c10a805f0b360d7c04680d30a2a44cc239819d18760a5a069c349003102362e4827c80bf01cc10a806f03fa023426a85150302287c2e685830b0e017c131408d80e60854037835b2782023406991a90d2e50421adc2150d560d2690a878483fb01cc10a84dd0692060428a81370bae07f4628434980e6085409b806f0692085435585c325463b241644349a782025c9ef85372342522c00c427da0e6137423c851522aa19b437c923b0bc247f485c419dac3e431a0bdcf051e8e009c1a882bf0f75054e0f6806182f601cc037821500c2171c1d093c127be07cc0ce966a80c30e840f98073042a09f40bd8f9900c21e3c3b7843d00de144c1b581530cc6480c43b8f89246e2ef20a9c21517aa292c67b861d196a06940a980ed08d2130c3ce87a128b216a43ba80c506921aa414b83471b3909f60bd8061006200e43c781f282f70e840bd81f284cb1ad43cf417b84ca01cc030827d06b610ac039806104ca09f41ad837d042a0dc4289806f02f60d7c1e681630e3a0ba433e8347053217d49ff8cda879b0bf41e6417b80e60854037849909b6058c38e817b0d5e3b7c044818f249250d4520449980e60854030806f09320f3429b87f486b70df4018814f02c605ec1ad8bdf2df62eca24cc019028e0f34215c49d19f50f3621e8fa5212e09d488587fc86b71dec5e2427da77e01ca132cd2f00e504e69018873101e4094815835a80c301cc037813904360dc410a827d0b8e47949e082650d4e1a54030843d22b601bc8f2867d0b8e099409f86650cd617d422b83cd11d64f9c4e28417874207ca1e6c50f250a205c7d8918116a509f610d827d079a2dac5b386f714d201bc34043cd84fa086c039806f082e09ae5ba8a71099609aa13ec21b04fa279c5b58b670dee1adc0ef886b160909f60ef836904fa56641e6427d961a2dd4a7a827c882f56640c4ca6d071a062483c436993ba27bc4a789ea855f0bcc0a082ea84d7524c121c6bb10324a743704139874204e42998243160a2c1c29689dc848704e42998073048658a429983910dee279c4f4868b0a161af44e390c113c608543b74243827214cc1c886f70b22467443b90051f1201d4a4989e682733e64039806f06d60e543868139160a2c1c4ee8b090996524c23586bb1032208440d880f0eee20ec61a82150b2a17dc3548d47055d04e603981f30e1a0da41ca859102720e2c0768d9d25b250c40eb413980e61c341b4839506d601bc4f384cb29261aec40c880f186a085409c85950da209ac495407380e6090c60343a180de0e4c778424380e6090c0f681e70742086c2d243a193be296c57b816d0436105a121c06f0e9e090c03985f9043607cc24c8428848701cc2fc821b00de0e8412185790856304c37b8681871a190e8ce86b510e50e8603985f9043610a434493250c860e845c34643a23e05c40769581183917e6039806f13be2c5c10d8b1f0dee1af42fc81df14b64454aea45f98d7a21ac57b45a596fa447c6044417a4fa2c7a121c1df0af22a4210dc36b0d8901ce1b5821b03ce07b4039806f0b4a3e6412143aba8424432121c4df07561a0472994211c0a2b84b6682431a7a3a0c05484192862010420b8da701ba39f40898d848b4b086c039806f0c3e07b40f383ab0b4a2bd454285f915e1169672983171506447c57943ab862a394a10dc06f0756077c039857904363e641c9855f05ae0e4c32142d795d213dc16b43ab843607cc27383aa89331e3c018421b80e6086c24c806f0af20e4c0ef8ae50abe0eba24cc5a500e6086c2bc81df0d9e292467e849915cd1b8e67e8cf50b42189474b95cb1d311b3e2d2821b00e615e40ef806f0726157c36783210726157c2bc806f1bfa18f427b46cf8d9e2ba2339c67315c516962d2821a8b3701bc1d8421b8d8a01cc037859b043631622cdc07303e600c426d83ab844e3812078c0f1071a2f7a078c38f01e10bf60a3801880e7) (ReplayFast.packedGroup 6 0x9ac05880f52b320164015813d029e080454184cd01e241e207ac0b1071a03d2058c20100b200ac09e806f0162053c5ef8a8729260c2c0b690e1063220545c590290cfa42140a3811f080503d6100877b031103461c0821c81632c345ba81c914e102361b5851f00de0164015861f027a121a015c059011a03d40f181e9031608040a69559087a226c5648bbd0316054402c808d06f201bc07a83b106fa1b2c389810f04f20e740d28dc72a961b740a9879d06c604e42d487c90f9a00ac2b088490eda1574346866f0fd202c406840f5811a0de428f95d9031608040a6826b01ea33cc5728cfb05922f4207ac0f5276a023207ac26b011a0de428f818b0402053403780f5179e09f457140f5829a0234aec820100de01640c583790a3e09ac21e80f515b6046c3b187af0cfa06fc9738a7e81eb1aec5748cf717aa05ac89083191826427433e80f482371aec08d8fe90345046e08d8b82831708045a5814d811a0de428f814d0062556413582752bb20b4c0c584cd207620547e788c08317062c54142d38a1a2f7c19e8af284eb0534018808d0d5a14640378771028e09d41bc851f04d6253c0748a7a84eb02341bc851f2bb209ac0a6806f1e52143428e8bdb150e0c2c169414d85ae09d404683790a3e09ac1b4955902990da6046826b06f2147c13a8aff087a142421a92ac85af01640f182d686b7253c58342d784ea1cd436b4275811a57645a941bd95c24cc45d7408d86d601640f1808c827306948f48dc6811b0da41ad805903de07a409c8f9905ae01640f78369177a0d6c0d2813900b207a40f7836906e63e64727806f04ea44ac10a879d07461e440de80c5011a50421b9cf9906910da61ad805903d20da4567903b102a3f3c1b9837b10ce2f621bdc37306b601640f48369230e2b3a1b9c35b027201640f483691f320d121b4c3692d4e0d6c09c8f99029e2f121b4c35b00b207a40a78a7a86b70d6c02c81ef16950d6e02c81391f3207a419142d797a633d467e82c915cd09d602c81e903de0d24214827509b2508431e805903de07a403782d686930d2453f4275887a09d40d2904307160bf21a4d11f15d10d165f0838b15ea43bc5f0432396a62bfc84d8a6285fb2ba49a08c1284eb09d453f82f98c7a2e0a0a9c6c31b8d04e6135813902a6086c02c806f03de0be462c83b1099a0df402f907921de2f7a135c1e900b104e6100806f04360ec41be815300b207a4037826b02721aec13282fd0fe62f4a17ec1a521de33d44a48cfc84cb2b9c57a94db150904e602c81e900de0bf4132813906171fcc5ea426584ca371a17ec6990ef62b8c0df8a7e84d701640f4806f04d60efc17e842921de2e2217ec31909a61b8c8778507094909ae02c81e904d60bf4214877b068a2e2a17ec06f0642394a135c6990ef619cc21441538436054c100805903d20dca0a9c05903de054c10d805900de2dac5b481e907621bdc534837d0c85054e10d805900de14740f483b106fa054c24381670ef609aa0a9c37d00b207a4265806f090e120c3bd815314e10be65728af1068a2a0a13ec1a5045b0e2c1329056840307bc02c41c98716054e26586b50f3e20648088ed2829b15f4584410b93d600c452340c98a32510a02cc05901921e3406480592ab23e64085837900de05341d0813f082e054c5a581c90c322ef41168cda8393182433486650b8a12041518f8b22f2270a0a9c43d00623b5440a93f915fd05360648f9900b201bc3508795082e0164064837900de077c114814c82170164064878d021605fc0f989e5007228ea085c10b038a079c0ef82f88217032402c8f99021607b4ad081531391042e064810b13f60bf417c410b81920164aac8a390e0e3e641bc806f03921824acf891309f207cc13e810b006222541168f8b0c32263a0e4ca3904fa042c01881bf1489042e94c89e681eb085418c816d0d76509c3908147056e4a043c18761210a217418382011275032607a80c902160c2c0f38bc100de072402c81e70a2e567c54389c915020e3431287bd14f251bcb48430b8216105a17cc9c913a615e44e341c98632394a0cec31902e248d477e879f200e10f20c5caeb05f229b2064c18b02e2042c02c95d90e0e493c28b86fb202e19f40ce80c919ca1af40e4888b276610f20e4cb6d1dc613d44a440c995e61af4064419d93ae295452682c913d5062e08580f50d760164383818b249e145c37d90170cfa032476c93f910a103260b880c915a208b43128aca819329c453580c91dc5062e02c8707249e145c37d90170cfa054c76c88511e4a46cc82b81a513dd054e4ed89c7037e2752085c10b02a6077c0f68bbc82a7042c0f68cd702a6069407a81df021601640f6866302e207243d28879033a1464acf8cd50d76062a0cec153034a03d40ef810b00b207b4331817103921e7c35d843d098a12bc288880f0f3a16a41bc871304f20e740ce8647271a19f424784610da20fbc2bd85590b4e20b43e383631cc506760ef81ed0cc6335435d81a502e207243d288790317454c66d4153821607b45a5410b80b2042c49c80308217042c0ef8afe8217077c02c81ed01ea054c01885192b3e042c1bc859b06fa062c481905519b9054e07a81df00b207b41b481530e0e07f4b1d85192d0e10f20c0c4ed1061054e0c0819c82174d1c286810b02a6293217ec05906f2))) (q (ReplayFast.packedGroup 6 0x4141dd8549077214f40b484730e0a185406f821a82d3036c04189750056152429e860f127e037c0b440db84fa03f409b854d01b614f404186b10a9200844ac802b02ce09dc30a8ea71c820a0c76240fd81fa08a44ac427d81b634a44c942298002020c47c822d04520b2c21e4265870e45da116c0db132508a61b780fd845a23ac01585490a7a020c07e860f0056059c2a4802106e209dc0fd41698056059c2a480211b220dc4751828104ee38fa07ec0fd045a153429e855102d232ac9f64169887a0a2c47e40fd845a23e4041c0db01fa08a40008083135600c44b740838452000407e808302d209f41b7890912f241540d288151e4a1d149ec94cb12da099407382a684fb08a407e822d8062262a114c0fd010605a406d88fd11e223344a788ea81fb05a407e8d4f010608a207ec083174603f2041c083005600842a4836d0e0e08b2041c0832d760dba041c16900260094010801b007223f404180db007223c446a8ed510421f6c180416991c257640b442438a2e51ba116c277034f0e4cb2440fd820a11cc3118d5881b73f8c015802101b6152429e86111c26090a06dc0db020a39344cb82a708ee03f430c80e7045a07ac0f793b712b2000445188cd11fa23e41c486f7034d08b611680db12b200ac09e84370056152429e8e130c2a08c2116c0db2d8e000446c800101b6393447e8001073a036c72680fd06de1324b61822c84eb464c0b3426b87ee3512132c8810002223a06dc8e10002036c4ac4251851237b206dc2510a9200ac01082770a7a184401580130042036c11842518056004c01080db020a0eec2a483b904ee1f7c6ac917908aa1974118424384ee08c61b8821a845b4ab4466421d8a92008413b81e284370a1414e816684030d74aab41fb9cc638d41418e8883c70a7c0fd816683931144229842d096e0f947f6819c834f4db4a9241a3a3aa56bc0d38f2e82cf059c0d141c186e21a84172418b8e3236ba0b3c16716460004611818b038244cc19496830d4e59ba0e0c1672d7a062e59180010315059e0b381a3987e2c8c0e081a300722e3a0e0c00118464ed401841a38002308c0a78c4482cf2c8c0008c4302ce12240c5419d865a122a0c5c86d18450626a95834f20dd059e21e8167031207940f38c23000227820c4c43d02ce06244f98af903de00046114189887a059c0c58c2303de07b44e6816703de278428a8188831710f40b3800113c207ac52e884f0879059e0b3819d15f21a3c0c5419d83c2062e0c5816708722e3a0c5c167033a2e6c0f3818a833b06740b38b8e833b059c0ce8b2103ce308c18f93d6833b29d40ce81e7184506760008a5c8317308c0008b2c82cf059c9ea84a082cf062c0d2816709aa1454590911f155658fc3cf94011896067463084730a5d067628a84d52c7e1e7c0b38b21223e0694a008c4b0e26472ca3685968317059c26a851514ba53745964167a7aa059a0c4c38b0339059e611839527da135408785150a5e0714847894282cb31e40008b4a829b117c3cc813b80022d1a08fc969000223b208dc207129903d6abc8e8a81e30ab470540e181a239d473f864b1d010346068864f0c9a3a12068c61b1ced02c6015813d01c102361408db9091a38aa03fc28d1d1101ce05d92650bde1412037c2d102c9017e412908a80b313342648a608057017c02c802b027a08040398b6900de5bfc1be81e317a607a45738dc70f3e40940b589b3135e01fc659808f011a3042047c4d105a901be039820100be0164015813d07422f4c02f8059005604f4100807316d2069467c806f04d608b45734073811e02341b8806f00b2187c0f181e900e6017c10083490162447c17c40b186e201bc02c802b0c3e04f402f81e30402023421496ff06fa07a45ea82fd09ee0c5421e96691c1d023e039805f06e20804037861f074202c4068849d0cc6023a068cbd519f618740b88dc70d760c64269879f1df6173c815814718260c1415b9168811f1bdc8ce887310ee203c8158f891b8e023c17c40b187420dc4037861f00e6017c100826b069101ce1d08072811f0854047407380be080458280730402017c02c81e914d223a4475807f167e13440b8808d162e15fc10d8b6a811b01bc0158059042a171c04693c080e7080402f8b67160a0dc402c806f0c3e2dac1c7920310e6203c8158073167e484c58b8215011e07a4534408f856624ea039c37100de0164015861f00be080409e80d10c51017e1d08059005604f4037805f2dfe07a41be80730162023c3538f6d23aa1e5437586b30b72171456780f11786269c22b8459132a22a466340f1976a2fec0d282e281630164015813d00e6017c47c88f500fe2d0c1b881e914de1334585816b00de187c5bb857f0a3608542e38250811b48ec994407f80560164037847d038101ce037802b06e2016402f96ff06fa07a409e8073011e053c30f86a71eda1bac35985c5178a01fc828407386e201640f4806f0c3e02345868a59099a01ca046c02b00b2017cb7f837100de187c285837d03d20804046909b06e200ac02c81e900de228c4508073097e132421a966b02762982046ca7102e23efc40a8f25039a49c40738b5b17ee43fc11883af02cd017e1b8806f00b200ac30f80b1040204f40f4808d0a1a017c1a284cb04ca349c40a92ad0632090c0b6908527d502c61b8806f0c3e) (q (ReplayFast.packedGroup 6 0x2bb48768aea829f09e40b381490062147449c814f050a340c1a2c94f19fd09e60b3814901d62efa0b3c7d316660d140b38ba704f2072c0d2909b071e3f941ba8ab484f31f4c5998167174e0d1413c925910ed09e61a287d3193a1bdc3e98167174e3f0c1a241678fa62ccc07581ca80e709e4039405f84f2017a064c0c902cd046e08d8166838309e40e0417b82f6059a1afc35f02cd04fe09f816686b309e41ac459b8e02059a0ebc1d702cd0f2e1e58166805700ac0b3416f82de059a2ccc2791f79165e13c8f8c8b2309e4996458384f23c822bfc27920150a8e15181668afb4f0c0b3457b9fa2059a1d1c3a302cd0e861d081668af309e43dc455d84f2234a2a9cb2902cd154613c8f4e8a9b09e48c7454984f24b3a29ec27917950fce13c83f28a6709e4382452d84f2241228fc6ab02cd0dbe1b781668a3709e4b50450784f23d42281c2792cc113de13c954c89873cfc0b344c184f255fa256c27924c9129637d8166894351840b342d785ae059a24fc2791cc1127613c934c893309e49aa448b84f2450a243c2790c2d120e13c920c890309e47b3429d84f20a72230c60302cd0a5614a8166842f085c0b3421f843e059a147c28f02cd0a4e149816685230a440b3427384e6059a10ac21502cd088e13c822288b318040b3445584f2184a21cc2790c29038e13c80e285430a840b3429b8536059a10cc21902cd10de3038166844308840b34297852e059a06bc0d702cd036606c816684e309c40b344358b2a2022215ca0518a2059a1d7cb5f000232320e5c14903950d1664f800116e1072e3e98c7a82932d3466a83af0056059c0a480cb03de072a0a4c1ef112e293c44c8a5103da0d140f389d5149a05244fe43af99aa33840f3911f177d0a1619a802b06b210f41428031098214249568b70868300ac0b3849f086d0a165b2897f19ed09061bd86ee82bf00ac0b3969f16a5042e215836d076200ac21c8573044600349a9932d0d5a1a8416882e72bb20e4c79584550a064e4c10d84350a2e17b4731810b285e09340af8031068259dc606410b805610e42b9932d06da11549c9851726a6086c111800d0d5a1a841688503086a17b427c842b02ce26841d88f2b072657640058203027a19940818dbb075e0904085934700620c5c5054241848247dc06582848483341c6b48d5704822dfa22ac02b08720db42b98223001a4d4c0b387b905f510e6015882524ea15bc111804b2bc2003417f836d02ce10f43dc808c8423084473f4437887a08f611e8754886b1c1c015935e885700ac4d2802b05ba0db4006872b0f720b0c16e8652811b314c0468754847b08f41468d5a811b02346ad41a78e0e069a108c2831c5d00be017934b042107262f68288829306940b584d30d6e0c641c78831236649849318efb0dfe1bf44288149095e1b5436c85570d99004e00981c88193004c064411b8026046a0bdc01302f510a600992c0882f004c2cc4081802602020cec0130339100e0098f9a87df004c3a043db80263a721e6c013258905e60098178877f004c80643bb8026248a1dcc0130bb50ede009899c875f004c50443a3802612b21d0c0130c150cce0098332872b004c987438180263e2a1bdc01320450de600986b886e7004cac6436f80264f9a1b5c01322110da60098d6281ef004c07b434f802651d21a4c01320910d1600995cc867b004c399432380262afa185c01321510c2600995188603004ca7f42fd802653c217cc01329ed0b9600993e285c7004c3bc42d780264f1a16ac01327990b4e0099200859f004c7a342cb802648e2164c0130fdd0b06009910e8567004c3c542ad80263fb2153c0131f210a7e009907e853b004c419429980263c12145c0131e0d0a260098552804f004c01342858dae2d2a140ce7f1cb60a346be427d80564b840b341bd847206f213bc2c1173d08b662d8b4b00560c22114c3ed0ba1019600980651e8e3c54013421d802612f4b1a81d51dfd061e5168c6d145505a627386ee820b04dc7fb40fd8c12059a074c2070406505c62b816681bf0a6456f816681b700ac0b3820704062aa2041c537256100b600982070f9d00969de859d0ac600ac1b881670c22179c012802d03d24b72016c0130d420ca401282f3277a16742b1802b0c22179c32982bb06e21e5455f8167297a315a012c0130d424ef42ce8563005618442f3865306e222f419482e5004a1e5455f80311f0e4d3416796150645009601583932ad10086009872b1aca145c26f95a8803705b418c802c8027020c00d8519002600840098fe30036036c47595d911fa253c11640138106006c49c801b01060edc00981470d5a5782009c08300365bbc7f18025045a132caec801301d2414c06f8819137e260c464880f28d103a60128039045a03a445240df804a536c11640258106006c7f195d901b608b41db89b5004a245449c86ad2dca22e4af084bf028e061a012c0832942006a010d6b91199004e00d8013027a3f8a009c3710042152400982770106006c28c959e8027004c010801b01ba0094304821a804b004c01080dd05f6059a00dcba312b2006c01585490a7a1854709898b01060edc09b96db0439006e11684cb00260094010801b01be23e401c905b1239037e4708039029e243a06dd6e301072e8c04180db12ea03f40f7808301b625d401580fd026e) (ReplayFast.packedGroup 6 0x2fc30f834b07ea10e40a784318ac619aa1fac5170a090fbe0f7802b216a04dc17d43db826e0ec40f7802b216a14ac2398c3b05f50f360f7802b216a04dc0f3821b002e17c41d883cd0a5642221e6c669185e17b430f86448683179c1a0407f9cc601fc6c243818cc20a1a199c39106650cd619a838086674f6440a8d2709de13b467643058e5a0ccc395401b82da00041d383830fa21f543ec9085101e409480283050db2523c2ab801a83b71a4427f863508ee403c3848fb703b50f1e23e8fc087773794a49438982d60e241d390930fa21f5427a8fcf204a58f439c43b58a9e173a051c51501450d66385835884831e54120407b88ba01ea077c45d01dd023e0b6808e86d7143c2a242a38246599a01dc03b2939072610381c885371164151427f84fe0a6a1a0cf7b00550a86104867705110a5e29d83da84eb0d743d141db87de0f320ddccc301d506b6a3b91fd24360a1a08bc00114c6045c02d80011c3a2cea0a5c2fb052d045e0a581170376076c0d6414b873a016c0878117029607c20edc6f7000210fc532411783764404000843d168e124c08b41bb835a06ec0f086f70e6a00040ed818915fd06ee0008a630d7a0c449ad41ada20206ea0a5d07309f23bb403984fd09f604dc0ec8352820b04dc3508275020a42d4074405b800227940f5839d00b6137c0f29105029601cc39a8137073649aa0a5c73503ca076c23f93b703d6052c0dd86f7000206246a08a64831303cc315818880b7016c132814b873a079413b405b84ca1a7402d800103d6298a02dc17f0cb21adc1c493c910a2214c2ca831f02d61e0c94082a100e20e740e2817f220642ec000847f0cd61864afc887310ee3e242e6952522360f5c1da805b07ea06b477288d702962cf2082c4df026e041439590c906671c0c1b542a182d60e249e494a4850f0a1c1504315853210c4144430989f622b208bc001169e1cd41ce81e115fe0e24189811684df14fc101854b08722b7a0f6cad31a3904567fc8cbd022a4d220abc10f00d200040ab41a9821e559208ac315156d04465a1800118e501a641589ce802f04540d4811100d2005c0398473292e31f45cf8b2f1902462c0d286f7072213e4afb86bd02e2539a0d4c069078e01cc63f411580d20f1c0398c7f00d201cca4b8c81144e2e7c7ef81a5165d04460f88069802e11cc09b802b095a14cc25883e7237644c422885ed216a19b421c856f25c1005e2399497026e081c00b802b095a42d48998533087a12c41f383df237644c43a881ed0222114430c85ed090e4a8c4a280690682040c2b4855d0cfa4b5c199837d022a2794521802b06c21bdc4de826f13fd045650089ed0dba276200bc3c708e6525c09b801700d2045405d93d10b3635b42eb411580e6525c6408073173e01cc1e385c30c3231fc8d18b2e822311cca4b8d6d086501a628485a6802f01cc2398f5f002e12b424e853307ce44c408a401780d215a42398207042a06a40208111002e3bdc06a40179dde005c66441a99ebe01cc23981158206289a088c473040e137c0f884330bda0eea081c111022a3532034c21508e602ec0818069235e4f44a1882910ad2081c18481a9039219a20d4c5690a861c3c0d484df07b50c2626e830909821b6a2ebd56709f2174631d852e8b9f0ab465842bf857e051218ec2cf05f10c6e18e831b14d917360b584d3095d045608a8d0a8b8711cc2194217842e0a82039c073292e0e560ed93151cd5076e1ce8385070e0f4a039c47303b646ec2588073089e13fc25684a480e7145c0e880731021076e5ff81da84cb00044f241db837611cc132918b09f213f426f9497040e114422786190bda12e425b81db06fa00045a986f70e760c341ca426583c2170c1328001292e2dd437b843f14d909962e1949703ca00042e689c713de0c7c1c38265154221cc6718a388b9b170ca4b864706264f5c000822b14e1170e0f28001073a191c65089ed03c22d1208bcdbd2371044608881168b4f04dc85a82868b4b4edc334866b0a13179c2b1843887770cbc1dd44c183e2110e34d96428867114c22884b11de90e3e01c8b0e86eb0b3c1aa4367966a00e464a41c98b0207221b1c44308650d6e283813486b317a4903434587da029a08ac1131a0d044608a8110822f045c6d04327904613fc348428586ce00041b141119b4204446bd4279898257ea0fec25f0cd9077e0008039192d069e17382d1035d059e16d82c3035d053e2cc8f128293530c21c40eb82ce05240758b71029e10f40d381df25322c1a0d3c0eb02ce053c21e8b71029207f45b78fcd034e2c1a0fec167029203ac535816d029e10f42848b7106da00945b6831906b60e340fe88151a4d07f635e90851f9e0c148ce82b70dea44da0a7c0eb16e2059c0a4851d0056053c58381fd06520d6484d8a6a829f053c0d3c0eb02ce05245b78b7103be5a9c535414f82ce1ab428c83710056069c2cb91ce81d7059c0a4802b006203ac0a7836104f2245c48c8bdb17b2556449c8bd723ea2a0213cc1670056053c1b08149006209e449c83271a060d641a2427982ce0524015814f06c200c413c909b129e2bb4aac8aea84f3059c0a4802b029e0d84286803115de340c7df85192ab2205440c8d01101e4094b1f84d7187a32ea0a7c167029200c413c814f050a4aa45774285871e426c88f894f130a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc46ed42459aa23afc1228e2086b339f41aace7307f234f20f1ce7d1ce60fdc741405f84ca017c513412186e2048402e939503c50d2e14f900886930dc41398341188102260da8088850f0dc41434343a102456a1a0c5650541095679691fd04aa213219ac455087211fc2184333826214ba10dc371050e086c23f86690cda122c24e813481e342d41998371000203c46bb433386520d84379433183ee0dc41928175073257ec8c1848b1dd50ca6194850303ed0ca685a83710a2e4fc42cb82fa864b0dc413c81f0864703f402390b505fe080c30285c918ba027423e92db12a213dc1f082c086130dc4731425986e20962180c1771eba068217bc37103f50b9e1b8872a85a711dc24142d186e20a2c1a681b307350ace1b8807e854f1624a1142a59222070c5e4427d99aa00e4599426b84d63a0a13ac261014d09be2f6841684d73a243248e8a831314fc2a5860d0311095625992268483000408b8b52847f32c4144423da16a0dda111c2231a9a3aa41fd8eac8447088c6a183fd1d55088e1fc826a842f096c2c841f3847e381a0f7c28d1a0d05e609180d701b205e20c0d29709de06020f4ca5f00722aca0f3c29f0e95074e06c821683970dc4751419986e236320c6c69d18f90626101820701bd057e2f0829e827b0e440c441378cda035433440f1944a2cba071c0410152028423c84dd1f41036e27186e927d20ab2060c38f17d902ae23f866c804702ac06d80f10046137c09b80c101c613ec27e8f79240e1a5435282cb027a1b0414380df016e42041a38f092b62037476482e90b16003c1979384827b1b0416882dd0de23c2c1aa40e38182137c09b852f01c60a1c06f80b72b5e0d8c09e40e389be1b040af80e30de1057e06d86e501e215cc34a813709be02ac7cc80c10a5e0b9c0af95bf0511057e1b485410e160d641df81d30cbe072410d804703e20d240d0413f826e33aa09ed0892bfd04366ee8f3d1bf9038e16e80da8183137c06d80230d42411a055ca3d03de56c407880ab09be11d429784fb240e18e406d8637055902ae0f580ab04ee0004aff837d01b619f421e8f95155d02aeaff837d14c6137c01180e3026e2cbc0608277208e1b040b58b4d16a238f413a8da7024602ac10d82710219030613b80c12a4a2d3459d890d168d04463fb844081b71b0406d8742820b2e9c5658efd075d036e09b80f11ee64eec06d84df00461bb482381050222037c79a959705860c22088cf730b0204dc07893bb09be008c3769047020a1b040888f350ad20c041bc83688223137c01186ed01b6411c09b828702223c347bc41119ee603c409b84df00461bb406d9047050e02dc06281ef2776041499e9221061a0e640f58f77022200041588b12822309dc21e8aaf1ffa2cba082c6c104ba16d42e0870d2bfe037c1bc83be81b74eec7b980f1026e041412e85b50b820efc06d810b8bda178406f40db81e23dcc08285c106d24eec12e86ed0046137c09b82d31fae0d1c06d4105820a3dcc01181370e1a3de4903875d1e6a0a1c06f80b7068e3b2417841059ee603c49dd85bf06d20eb4197927e81e3008c26f81370406081c06d80e38d421bb206dd04701bd03060008e3c8047137c09b80e30412081c01180db0f1a0c2406081eb2209008e01181e703ca21fc000888c81c71b04ad786310c5a0ab41da82a71ee5008e071802300021e345a840e380460e7408787132b620302011d5b100461c4c0878f99018304dc0f882c9040e09bc09f4023ab62038c060810f292e137c09b810500460cbc16492110406081c95f80de804703c41948023056503c65d58c8f166e321c0888ab902a2126a071c10f0d8241cc7e984fb1ef20eb493f832f1fa5030636094e080370c7c265837f00350226044802681732c4c1878b2e811b07c476b81f480631984498402586e200ac05c80250056179c01881cb087100c61b6803107260ec40128765005500c6018808d00be24c2018c5e7004a00ac018836d087215bc0e0403181c603c42f3802b0ade10e4085813d03e624e496b8331040e0cd4aec8025018247dc0af8031268e2d2c1998afe806300ac0188e0c81830d1c1a080c1002a07cc6c48d8721121c9c176818d0332492417b8d6a827b179c0f4802b0fca04f421c41e9804a072e2b7802b03830dc497040f19262038e012827c81730bec012c02b004a02c609690b4804b00ac11e804705fe153401280b11f8a178428d866b04aa03c474540258056088c11e82ff0ade0dc422a852d1f8e00ac2a482c1004a42d40f7804701c602d405c854d125a07a429e93b30a3615fc22881c11f3e3c74259834283830b049d9843d1cb2070401881bb06ea0b4444841c181d62a2444882d10515009601590b503de011c07180b90a9a07a42a48323004a167435081c11cb210f42bf81cb0b96146c2288a890e463aec6df848d1d6908f64a3802b06e22aa2111c02b054a0dc46ea40bf8a8214dc26c8240809715bc0258222811b00ac09b92e1005607bc85a405f805604dc0f790b5017e017c16e92e080bf07bc01590b5017e023409b92e1005604dc02f843d23fa0c9408582db047a053e2f3856f0871017e01584d50a2a0c9402f408d826e052c10d856f05ba023428a907310dd02360a5802b087a47f416d808c817f0f3409b83b103ce07bc01583db07de005c2f885e70af2) (ReplayFast.packedGroup 6 0x16ec2de80df079a02dc0f682eb05e2011476481eb242a08cc13a82b083db02dc239913303da011476481eb20d907b601282f3067207ac0efc1e1002d075e197811c839b009459c80391931026e04d80a283970d740e541c783da063620f80a2830f14fc101854f0d6208220bcc09f014504f61c280f308be189c96381cd041653bc25584f30875044609e84f5022105a60d2850d258e071c25384ab10c21482088c0f3027a5bdc61384f10f4212a40884121826a4c240a5409189ae02448da411d804a0632077d225014503061a7830480f71c1c1d64069804a014c015899b004a00ac03d910303d601a203dc025292e00ac051807b00de31d4012805f004603bc63e407b804a014c015843d173e00940f5802318fa2e74557833d09d631fa037c025173d01a6a4b8c75004a008c63e80a301de017a029c025165d00ae0128053005601a413c881102c901a60158ccb00a601a416c80a319aa1aec189904d1bc62172015c05300d20b64000802b01462da40f289ed000207845378431056e09f43c190850181014e012806905b200ac051805300de40bc8e486b306263eaa037c05300d20b640518001005601bc03d89ec80df01a416c86cb00dd030618f83b280a701a416c86cb00a601bc02981dd08620adc03482d90146047418994b90182430c974411d80d2000440e40c186260ecc565405380d20b6405184cf0002014c06089e90b3e119497480f9823a2062060c0a300d20b6403dcde52a8d01a60128069144e07940b9406f81822442034c02b014601a40f0817280d30094087806903f20094087806f292e30a428b8ab9248e2d62037c0252b6232841b38329102101a6012839900de01a403d83672292077a03dc0250046332c650406f804a2ae466581e880d300948e5825919963272015c0f9005601ec0348265179203e4015807b00d2028c16c84cf0c3201bc2cf94f310720476407873080df03e4015807b00d2078416c839907de01bca4b837304f22444110843724aa0a1a037c22b159501a68e4802300d2009463e4069804a12ec1cc9183096649740f0802300de0f340348339022a02a4692406f87320fbc02c827904320db413984bb230612cc92e86c703c210c4037839907de016413c82190976460c363802306da0d242de94531e460a1c6e982a301cf24bc21e4081804a31ea037c02527be099c162807100de10f493c8aae80f70e6404091c91dd6009425d81f922ea12cc92e8331144e0db405d80e70146186408e810719060174b1881d70ff60f343bb807a823b009431a8447030e39f2040c0a305b2133c8e4802500020db48ba80bb08620adc1cc83ef0e1a12ec0fc837f2b6e0e0c3e88687210a2d7413d824701020f3207cd5b112222d5c060c39907de09e402c8123025610dc2a98137050d00ae0158b57004a1474015850b0146132401c839906da10c477591750c3217b407380f9145a289c12c929f0d262054410881b01821fc43bb883b22ca552488c8657166207a459a85950c720cdc36081690d4a0a8207cc3bb05b100ae012802b0146147438995b106da45d407380bb01f2289caa08025007220843bb8819101e119c59a851d07320fbc38682470d764ae490981e9018205d4040843d1ade555408e40f981f20c22015c50b0072028cad881dd00564bac53188151032208440790250fb6048416c80f9063e0ea2090c025007230f459a402b804a0e6491880391662077401c83992462299416c80f9142e00aa07cc0a305b205e4012835d0a3a133c365870d07320db421883ef0e9209cc123875f057a12cc25d86b30d8e0a7c1b781210442524c07c8429103207e44079381079a0b84888417985b2028c318863507320fbc090c02506ba0db421882bd023608841cc870d036655cc123851d06de05e407c812103f2524c0eb8819079a203c90940f981f20b5c1434179804a0e640d9917502f20a1a16cc00105b1028e1ec848680431a84196802080df135403785151eaa2e4416382a106960a7c2c080a304d1121e0128c668667009426a8515220607c4615833289070e1c6c1442b804a07e2199c4d50a2a0ccc21543cd804a3d34589427d82da5b820efc02503be2cda12cc02504f907b612c83cd07fa07b2181c025021e07e2137d1390c6218b41564173804a2cbc01c816482b705cc0ad81a0844b009495a846507b107ee112857c80ff0cbc181405997920e64137836c8057523c81d8058804b01fc015892d004a07ea015c02b08ef0d8c128c30904a23a221b8c499056501fe012807e83130dc40c441d386e2074a0f6c37103d911761b894cc82170dc4085438186e20e020d6c37103590c161b8830484f30dc413c402186e20082140c371050103a61b880e881930dc4064417b86e205ea220c3710b350f2e1b883ca887f0dc435142fb86e20bea215c371085510c61b88c40882f0dc4a3e43ef86e24a221f4c37114290f6e1b884a085cb0dc417243cd86e237c21dac37124d5052e1b8814a87630dc484c428b86e20a2a1d7c3711cad0eb61b8872e873b0dc472f40df86e2037a1a9c37106a50d461b88350869b0dc41a6439386e23a7a1c7c3711b5107be0f78d3880ff0dc403f802a83f70dc40fd802a80371aec00d4377800200e4641437582e6009a1b6c3712bf5082610482f08637000418d436987d212f4035859286c7)) (q (ReplayFast.packedGroup 6 0x7423983df09ba475ca33841b00ba010412f8231242e06d401640b3815214548fe84f90166475c95e9466816702cc49680a903ca13f427d949703d90376101834e8167011c85a80dd016611cc05484f9089e12e425884510c5e4bc427d8203003a19b41a7c56905120a5c2b482152d5100960128376864b009419242d1804a0b42078c02501e107a601281e8869300943794105804a0412046c025011902e601280b884ef009413b433b804a0cea08fc025023d0536012814c82cb00940b2416f804a05ba1a1c02507a50ae601282b8867b009445a4339804a2eaa198c0250ef90ca60128fe0863b00945ce4305804a28a217ec02514490be6012875885df00948dc42eb804a440a174c02522090b86012895c83ef00940fb42d9804a256a162c02517d90afe0128906854f00944b141f5804a07d20f8c02503e10a8e01288ae85430094640429d804a31d214cc02512ad0a2e012895284fb009463c427b804a289a13ac0251911099e0128ab084c700945d04259804a320a115c0251915082e0128c7e83a7009455941d1804a2aea0e3c0251665063e0128976830f009457d4157804a2e9208ac025174d04360128a7681f7009419c40e5804a0e6a06ac0251935031e0128c8c817b009464c40a9815202c600e84730cd902a6239918b20e602a4058842f017a017c063825f072e040a063c5690ba603542c28452817b02a4058850109fe41cc2b484732316525c0f28bf70ba6097c09a892d03d902c62399189089d02a6839856908e6462c101801d00a2035405e80a901f6048c118848b03a60c72054c47300a214bc27086330ad2009405e820303e2074417e405188e619a400ec025003a11cc058865b08660764878401d821a031c05480b10cb611cc27c844d07ce4bc428b84fd09f648fc89994770866158c07285c7030e045412e8353128e007405d805102f5045605880e50b8e0434063851709fa13ec23991330ac6006428f814f06a5039606380b10cb611cc27c92f1247e158c2e980c709f20fbc1da80b10cb611cc22684b725e2158c2f382ad01c9043605884730cb610cc15180e9018e13e422684b725e213f427d856306a6179c07282a10761039600e8cb1023502a6058865b08e613e422683e70a2e48fc2199133024e02a407281952351039612f826101ca0bca054c4730162196c21992bd024e13e422683e7247e0294054804103c2005c0a540e58b8e098412f8f1905d1031e23980b10cb648fc21985630a5e12c427091af01ca017409380a9018e46a42d8825f05e60a8417440e5804a02c432d84730a5e12c4226850109fe46bc270918b247e44cca3b84330ac60fbc1a98351128e096415d81570ba203dc02882c501ca098c1e681150219055e01280b10ac611cc29784b1235e09648c584e122660aec4a3865b247e51dc21981e50852017c02882c501ca098c0ab81151a5902c605884730cd6063c27c81c701864c148ad41c7831e13f4058822b08e619ac31985e10ade096414482bd0515063e012820b292e0e6c0c78473041602c40f281d900be040c85a8294831f11cc05893cf226651dc335852f0962082c2f085f50186071c07e8267128e063c99e4267a92e11cc0a58f81089e13fc28081ed03ca0d0a0e3c3f3038d08ae10282030185082e239866b0c66178405893cf226651dc105822b0a5e12c41f7836f05120fcc2b781c68457145c27e84fb041611cc335863307d20ed41b7814f06c5082e05893cf08e619ac2f0853b041608ac1da8947002e09640e18134845713f427d8473292e08ac79981d50a5212f435f82a706a108ae27e84f92321082e239866b0a5e12c425a820b045648bc227422b8a9e14ec23980bd03a20be2105c02508e614bc258854f0a7602c433586330ba20a641058501089e08ac15e834c845714ec2f082590387070c061420b88920d4c4a3813483db00941cd835281c7009416d82dd058624840b740c3a716099c1e640b18186038c0f680b10529038e0588436818717d4239820b045603f422c843722661be406180e30152063e0a5807308e619ac31980e92266525c1dc811d087a48ec186827481c711cc270852f0336065427c82f305d24bc415040c3845610dc23991330df238c4105820300820a44335863306de038c270852f031e0654061805d042a0292061c4fd09f2010410180c3089e0f9c15f802681c708540714275804a32041b58c7e845711cc13a822b040619ac2f08633053a09ec21c422b84ea09f42f0822b029509f6239866a84eb15bc1b1401d8bce3dec283800d003a3322105c20b0ade0d8c21b420b83d611cc89985f5292e082c101866b0bc218cc144827b048211cc33586330c3207940f5827484f7080c3818517069e406a13ac203051211cc8998071292e054c8c584df09f60a5a12cc291045707e421c420b88e644cc0f281eb00e217d4a4b81270b862fdc074814b0c32178403981f90872054c1d184df055a1ba2104c025155d07e607e85170b2d054e012843d023a054c1e982091755054e01281f904122cdc55c839102a5082635b86870a1e1bdc9cc91be83f300941778b39157605ae0b5914683db04b423991330df219ac0f6819b247619d20f6c47322661be4b0f40458a6e14e43228473226601142bb804907a20f7c26e8ef7257a1b6a022c5370a72191423991330b72) (q (ReplayFast.packedGroup 6 0x135c01881490aa107060ce812d0262065e20f80a3032e07040e38d3483830fdc1fe8d32832f107c0cb80a2833b048c02541979cea34dc1fc8e6e8277065c9bd814c808f011c23b412784420472091c0310b2e0bea03dc13b0539012e018807a808b118c0f48001053900c6022851908ee47f4018812303aa012c051828107ee07041d7404b806211dc28c91fd008a048c0ce804b09f2145c093845723320534336805e83ab011401884770a3247f4091819d025a012a0cec4570612107c05181ef125a07541084123808a146423b91fd0062127409180a3033a07be18481c107f207ba0e0cd79051a39c2091c4770096011428c91fd0062115c28b84f90382317402f814d244a46642458122838311dc02283708097011485a82b2808b146423b80310a2e1c9c0e08113216a085c051811323fa115c17d8931008a19ac2e4804b01cd011617d848b0089085e2338164838311dc393803103820bec4988221023a085c112849d04b613a2112c2fb08ae0d6a10bc4770382078e7dd82fa838311dc2b7851923fa00c428b84f9008e15340e083230146115c1aa849d03c5070622b805f1f8e11440a64197844a0592018c25900620314159403184b203143938197006207042b7849d05f6164410b893123ca13a408e419784b2031428c91fd038100c612c80c50382096473e80c51ce6065c01882fa832f09643938e7d018a145c28c82fb1d1a34f4741893107f60884051811d08fa55ec08982fd16920c0c246819684b34aac85a8d8484771b04164954f00fe0cbc101823b0799048e0918230849316540464247867e028a120c46d014508fe0f58112847b4f5408e4223a04a51440b742218d420b9c07e847704460bec17385ff0c0a080c1bd84030dd2139c89d8220844757b417f4221abda18142ff80fd0aba15e40fc8e950b06030a10fc221050d086e27280a2841709bc1e341fd8ace028a0fcc5630b5a07b6156837b047d07a62318b4683bf09b45d783cc83ab0ff41fb8d49050634aa0e5c2230319061e19c8361030d0726000817281275c140514089812602220e3ce6d07f639d20ddc1bb00020cc20dbc421014505360a68164836b09640008b54833f07a4086419d88ee24b417b414989f6178c160814883270b740c9414f829e0a420bec2870ad6057a0bdc47d014505ae0f8802b08560c94386843107320db41ab82bb057a0f2c13982d52615057e143940d0295054e1ef80a28287008c08e41378b2a167caad80a28227099413d41058bf6072a080d5b50239037626e80a281b704fc2fa86ed0cfa3c3c1d386b30faa1f5c7cf880f1076186436986550b3e115c059d071014502c61318001160102ae2e291390d82138ca10826f0d4a036c2a083be814f04fc376856b20d2057c8ab4097838e1ab4082408187161aec18c84d31e1d01ce1ee83cc80c71b0431b8639055a067202fcb4d00020202028ca6300020822022cd852c22044c6d3400f802e003c031805f008a0144945840b0155017e23f8017004638b433583c707d5014600784b103d6018c25b84b9002e0114945865b013a0f3439f8fbb01f6092200ecb5b000209d2007c01d08fe081c0f581e500a2137c1e385a50cd219ac1d185c7097a3d740078f7080a30074022c1e503d611fc03891330cd2014407e8017008a0472028c47f0cd2179c0fc8334803b005c2f8812d003a014410d8579036e1c341fa814f0381014623f801d2266008c08e81e503d601c400b8811008b10f413b80450412014c0b5820a808b09dc0008e3d1dd2298a016c11d06360c84104401d802e17b43228e9303ca186423f85f1185e17d400e8f7b102203940f281eb08fe01c40168529076212f47ae8142805b44cc8c5824102a5007613881b7126a166200bc01d005a011400b805f025a0a1a00bc0510146043c022802d003a11cc04b827f002e0784039409789ba0f7cacd836480e7043c022802d003a01cc20c8feb050d01ce02880a3021e0114016801d012e08f42204051814e01cc1f6810f00a205fc022802d003a587c143405187da043c022802d003a082402880b10cea077c13f40b181261102028c02d003a08f2022c05128e6029c039949708e6011425884df09c20fcc08e843d102202c42ca82ef0416408434386b7015101160538051003a00b414384810c5e204405b8045089612e405980a30c6651cc0398207292e11cc297866d09f6165406e80171d92460c1be834705e20ab408e843d099e0bbc155820a81bb00740538051005a0a1c24083e7040e525c0f282d701ca091a022c02d003a11cc14380450a5e13e49074045803a00b414380a7292e11cc028863307e609c476480170c5e14bc33684f9089e07540ec84bd0762067c1a08045039102cea39802d003a11cc1ef84dd28ce1b6c0248286815336cc104815100a501ae185806b0d923732053c02d003a037a020c34916a100b6053805f008200b40598473015213e497884fb0406007408182310cda19a495b80bb002e18bc245821f02020754214817b01ba069c2598378814f0104059801d08e6029c118813501760b4c10a40a7815213e4239802d01664bc427d801d046219b433481370ad2072431784df052d003e007817c808302a427c8473014e113c1f38040814f0174020c041005a007423981fd014e07ac052402d816602a428a91fd09f2) (ReplayFast.packedGroup 6 0xd0c0d183cc808b088402f400f808a0cf4022800f006204740108001022a0cec08680fd02464382022c00f00620084000804510220452022c00f006200841c58811000203ac02380970dd9003e0f880410a260474000800f067a067c19d84cd02da5a6c18c86bb207643840a38815103219f4842880f204a24ec8ca859500e205a40b782b7106a0c1c0fd83cc801f008402f8041023a0004007810d234e0bac21e400f823a0694039811d0042017c02080450146133c35d800f0b2a16f488588510da219f4343886f0879003e010805f00020104022806901ca005c23f8065001e19c410a8079024206b4102801708fe036472191df2b1e035c1ed86670a7638b403540798716072a007c253001d019633882150afa003e096800f029501162e4809d011a19c4212857c8043000404880790042011408e843d0d76131403280a90082469c34380c5021a05c489594c90f3e0f3440784af0a621b441eb82490145031604881eb00c902a60f5843d0a22047435d8001018a028c2cf80ed0dda19f405440ed823a000407840c58a2e0be2032c07900ca07c2056c11d234e0142032c113008a0474010843d00f2024403280a3018a039413b84e1098a144435d94c9079a44ac3ce879f0b52203c0768041027e46ec1218457015903b626280ec818b047421e84c50a221aec13b94c9079a44ac3ce879f0b52203c062804101db1a1c84b85ab091e1b440a3830d0869031600080c501a70c7405340c58a2e05aa032c091022601140108079018a042403240c5808a04742cf8021087a131435d80790122039413b912b0f3e203c29886d1008219f43764065823a167c21e84c50d7609dc2348511034a05c4076912b0ee61a0ca2c879d0f3e06e48b6404580f20244000802304ee01140328112808b01140f5809080cb060c15040458122008c01080790002011421e810d0686131c0b686bd10ce21c443985a9204a40ac25785612a6a0f5c1e6806501460fc47f3406590e216a42b083bd0a22137c0a885cb1352044a022c0790122008c0ce8001008a371c3d288790275011601180010189008603c809100020114051806501a604740118277004203160df81d0804305c40d28023033a00040e784d11b8e070408987a10f4a40943fb8879011e116c43383cd04ea063c01086a72d0611d40208dd3028e01340ae85130272061407b80c500e204d2069c065008a028c03c800101a603c6078912b021a0d0ca0e946881e31e7c3d2880f10f251a443381d081a70114032809100f2093c199406581221454485811d2736024411f8045077a028c03c809100020ca40328939008101962cf81e907fe1e7c0f1404581221454acb81e703aa01e4069870d06fa0244011811d0d76071c02084d50a2a000408980f104ee05c4895831d0f3e1e84407963f0eea1ed441d805102c2027c0f48045061a056c10a81632a0a0ad40328ef70539011607681a500021b4c36a813709460114a58829c83d3145421341e783aa01e40488023023a1aec1e683170fc609da069c07901a604261c5827681a7024403c81d501a61454acb40d3874a07c422181e92a8a0424069846d244a13fc21681e683d31454a378001060a36b20f1d12b04ed0756048851500f200040b541c78122145403c8001017e05aa0e0c79f10e644ac4338342833b0e341c5834282d7191cacb946f02120c1419886411b6102b601884610c8e09dc18e81a507ba02b41d083cd00e218fc2c68581042a535a05fc6ad0dd901e60488079008202fc3c6816b127201420b5c11d09aa145cb1f887310ce332c0dd40bf812201e40208517006206740b588670c4a21cc43a9025107607049db8457017d07062fe811c82d706ec0a4c16d0dda008c33e811d103e10f205fc6550bea130a03cc149022606740b6816b017e070405180790376219c43990251fce10f20e0c0bf02d60524089819d0376144c4338873204a10f415c815182a2131c0b6887110e616a48128f1b0922465c7f3905d0cfa0ef4b6883cc817f05ac0ce8149012206cc0e084d50a2a044c00083a50376219c1c6863d10e221cc43a83cd1f6258fc3ba87b5107637d408e82150d4e0cb42e5831d056a0abc7a980bf053a0b8c35f83148383044c00080a3239611a408e86a72d06374c0a383bd080221cc09d416b8292044c0ce817f0122191c011811d235605ac1e641bb80020a820cec09103c201420a4c1e5012104ee43382a0824719f41734091839200040a482770716061c2868f41271e048c87795870226028c8958f25102a4154292905300a20a7421e831d023a115c09d84bf07be024436084bd28fe0dd20c3c00104f905a60188001030e0c220a4c277000206fc150412388be189c0798168819300c406441038206035609a8112818306ec075404b8096010c060857112720f52060c04b05ce38c40ca90768097010c22e8519009601c48e7867d0d3e04748cf805080974ed4718404795960c4418c80d48063012c01890b5024500c6018804b0292011c074819d0182012c02381e308ed067602382fb033a24c402540478096011c72180a3025a04c41ac40c18bfe16c4060419d86c6012a023c04b0292011c2d985b70b5e127a023c1c1008e06720e0c04b0292158c160820308ed067601885508293012c0ce8131025a07047219369009215b44a883e10a92)))) (q (q (ReplayFast.packedGroup 6 0x3d62ba804f1cd202b4047802d23fa01d414a80f4829f085472591fd0aea013c7348075026a00b40ba815b00820f340b180fd02b24c0c0d0942105860c247618719048a0a540a7947b03b20d320acc02d01fa47f482784fb09f205d40b18575009e39a403a8e4b042a05640b084b70cf2028c0cd82ec82c3013c0aa809f034104d68fe878f005b014c0168e4b042a01041e6805102ca0e7ca91402d805a47f428a819305990386070813482bb17a42c48288805b47f42ba804f1cd2057410a8075079a00b41d583cc82bb085407d415b823a0f3402f94e521f10566101866d0cd60a540a7836f0b16162410e41578dde027425e415585ba19ea081c2310176040a07ac0f503b2040a07ac17503664d841a882c30341008607a805e801f003c0104151801e4d0a0a4c00f268902e600780b8828f003c71d413f801e1daa066c00f0199033e00780ce8277003c0ac4003801e000a097c00f16c5026604c80b1025d01de10c8286803f01dc00f4139802e017a045c429089d007e04580268023007c008931301d104de093809a80e301c4051413584d6199402f40f3890603ca029c00f00a5024604d809101f504ce05b931282633d741a240e18cd25392062c0e10cce017a059c0910189029601280b2813f3d7425e80a5013d031603880c4825f01ac096c153014502fe0518535017d02867ae80a0821f008c11e40a5821e0292095c10f1ee9028608780a08253043c2424107821e041a093c10f03ed044e08781f0815302a4089412382f6044a04bc0970225021e04381128137026c08941218256044a08fc1310225046623f8112822b04a408941118266044a086c12f022504260f28112810b021408940d781ae044a06cc0d9022503fe096811281fb077408940f780620e82079c857054103c6018845481db00c423040a587da0292075c3ed079d032e1f683d0818f0fb42ea40a38846028a062c41b014502fe20e80a2817b0f2405140b188de028a056c40f014502ae20880a2815311c4051409f8812028a04ec407014502662e280a2812f027405140958b6e028a048c5b30145023e20a80a2811b10340514087810e028a045c08b014501de04a80a280eb135c051407387c6028a038c3e1014501ae27180a28003099c0008a6480d3101415040618516000446d40478532000446f403985c20004471402b86ba0c22010cd09268a343200ec5cb01450066051847b0225003e000800f003a00840f58113003201a40119653023a078413b843d02e201d435d81a507ba13143cf83cd095e027c7e44019801e00840f08277003200740108001054218ac02389bc804b11e405140218042061c01c82768043000413e801901e605c400e800f00025604035811d04760a8200ec02100bd0066010805f0032028c038802b00c206d4012801d01624dd466984cb024e0102030c00f00e606940e28801079a0f74030811c80e7003c40083cd000207240ab8343033a018408e831703ee17cc6eb406187be05540fb402b80e2003c00c80a3000200ac1938823100213e41e6806102e604740008157057e132c82a82e51032010440794af2252591421e4061801e20041e683270a4e0472015c071001e00040da802505b202c4164912b29a6047200cc02100e6006401580eb002e0072015c01907da0084000806900bd0066039800f0042000403b8019099e132408e82a70592335200cc07300ee0fb4015800f0042000400c8157054e06d466a81a5059204741ee912b079a1e742d4808d008219c403040798132044a030c001054e0b2408e808d065601e410a804106be018411540198a1a01cc03b83ed0056003c01080010a46205440c8f25101e44ac08a80b1057e0b2408e9213079a05a4046832b00020afc164821506be006403cc16309b60cac1af82150c6a0a6c14f82a906020a2417a83e50132022403c94250ff10066020811d087a589400c408d806215ea03bc3ed0056000405e83430992416a015c00100560732039c07300ed01e610a808904e2052a03bc1c904ee4c7c0c3407380421cd40758071800201ca023c6f50dee010401884a4801f0084007807100ee011c0758acb00f2010405f814880f303ac011811d0056047c00091a7018e14541d2836d082e0aa413982cb0695011e0078071008e00ac01191012ca60104056843c808f011c0dd407780e2003c0f28113019600c40208361216a0662023c00f0392000402380210e6a03ac039c0170539011e023805080cb00c440840478c56008439a80eb0d7a0e3439e8873101e011c020803101fa088408e81231db1011e1c6862b0d7a1cf4439902b2a6a0f3443a87f700421cd4075800f00ca01c4023851509aa58fc08e40718392003a032c38d0c561af439e8873205654d41e688750fee0004032804702e5019608e843d063201da023c1e5065a044c3f58246801f008400780470046137c07582e90a2e0104032827680d718ac08840658002447c1504047801e008400080450082011c565819f03a60a8c1c5911f2256561c0e88f25087a20541db81190145011e02080210002011c66a82a702ae447c89580bd0f3e068c81282c50156023c05140478082008481d88151e4a011c089805f225613342898001057e44741a181db0346082c05881fd0799011e81d8819204a1334010800101fe045415f911d2a5a) (q (ReplayFast.packedGroup 6 0x189c00040458cae0002018d5b500010046008802d800202f40188053020a0102008c00108d6014c0b2801100a200b4011811d063e134c35d816d2b6e0dfc1c187b30faa19f415b8222805b0004008805100a601a4080800108d6059422b80690022014402993b7002f35040204011800211ac0b281e104ee00440c18068802300042358165021e014a000c0530022059402c806900ca0104022851522660294000802d008200ac00b402d870e374c33e86a7023a045c35b920a8003145409c8001005a0d74005939a808b0e1c09c800100b203240f08147262e03946d6401180b201c408e80450082020c0088215079a01c408e80450082142c728401180020164038811d008a01040418011011609c413980ad065e02240ef806f00ed02260008011011203da056c0010a3a0c0a045c0010022016428e8071023a0114020808301be022c074830300020164038811d008a0104041801101be030403f4083840201a2038c31301e6016618e80ad000224441b68bc900b209e4138808303524c4c03840ad815a049c00040ad80460474029827727aa0002036c06d22b5012602480cb1cd215c47aa40018002014a02fc03100560102000c0ad01fa017c08e8001294609da056c00100be047400d805080bf02b402880eb00d2000407580fd008a010408c80fd00020114020850b04ee01ec02f92ac823301a48fc827680bf132404d805e815b000428e8045008205fc26681f52b624474034405b80e608dc061400180a6059402d804f023a014c0b28065008208fc08482770272045c0568119000210f493886bb0bd5046621e8687010101c6038821e822f0c4c18c8208820f08d499981b682073a3418487191d1101de03b81ec81ef06f41e6404d8c8e013207ac64704510266323812a80bf026402f40f18c8e04a2076c6471c71031e32380c6814b029402f40eb8476017a074c1f900bd038e323817c81c3191c0af40cd8c8e062202dc05b00bd032608b805e81830e8c02f40bd8c8e03c2032c06500bd02d6323822c8167191c7b240b18c8e35ca056c2eb00bd02ae3238ea4813f191c7ad409d8c8e502a047c647281d023632389308117116402f40838c6a017a03bc5ad00bd01c621b805e80df16e402f40679a16367c1fd8da2809b481c0608e8a804b028c0388c2100e608ca010cf110e85003e03580b2801b19ac010400b801e002c0128019011a007c047800d0ada057c0249369262602d428a8a9e801b002c00f800f015602b401282410e26003437680c10c8234ec740839d1bd632dc021c7ab002b1f2c142400d801e002c00c808f01da145c0068241003e1c9400a8113029606cc1e2400d801e02b4055808d003e0034014c3cd28424e2a00ac049262602d4766400d8016003c00c8241004a02b4055808d003e0034195811d03c209a498b8147002a12ec0bb915b0e8603046d8401580be06840268497087e590c9b383d508ba020c020818b1e3d003601180c10c82078498b8147033a03946d5400b8052023c0078029015600549b49367001600340218e6528f5010e00a9367001e010c014808d079a019c0ba830280cf4e041814015801e02f40338029015a02ac00f806f018604949898015085e50f2037c00f017a019c058856d005202b4055808d003e052c074947b02be111422387072c2e032406182cf0b1e0da2033c00f015600a403780ad011a007c03b808b029602ec08380670185022e014801f001e023405580ad00de049403bd47b00ee005498940778186049c1818175249101be005800d00920272021c00f015a02ac00f938b001e023411c94208053007c08f800f024601bc09080a9015a02ac14380e90296030c8a580f701823b046a98df91b6203846c9400f803e010c08f82870ada03ac00793b500dd003e00f8043023e0a1c850856d01d612240268029001604840888381018608bc11c8ded1b0a3a0c2ad91610f561eb43bf876d001e04fc066800702763652021c08b01960124005808b0086027c00f812b0fce03ac29b843700ee038a045c043013e0c0c0938175003e136c07a800b009204ac1c092490185010e04f8303003e010c0ca819b01160bca071c0e3079903d6850808e81c708cc9c5408f803e023a070c0af027d027e00f809f011e047c143409f802e15b473480eb009a5342045c5711cd1005e045805f0232005c00f808f086e39a4005800d0092010c04ec10728f5023e14380df009204ca045c647003e022c2b6828701be012405b931300dd022e734804902bd01be08f82870ada057a027c02300d100b60f08147262e0e3a00fd1fd005a15d40278e69042a04d400f8515079a04740f0823f0e2244cc052824100be4c5c0a394fa803f04d47258215003e022c2ca83cd023a0104047827d00de132c42a408f811e0ceca7190db27b5023e26580f92925022e00f8135005a47f42ba804f1cd201d410a8203026e50841e68127049a064c0c8815b09f613f409180e304aa01c425b807302aa009c1b780d70205007e8fe802d02c615d40278e6900ea392c10a820302ea022c16e869b092a069c0d0801f01fa3764981809f03620574062866b1e61022e09a91fd005a08540ba81630aea013c73480750406413c27c84fb02b6053c04780ad013a30cc20981a10586059c07a8159259a03842a3808b0c8905667eb8cab0cd1) (ReplayFast.packedGroup 6 0x2f419683cd00e201ac002800b2842239a002c3cd00e201ac04e8107000e02240028015029500463c0843c8007000400780bd00820024008829301c215542b68019000e00140298e75061a000c03281651ba610f4343811d03ae0cb40118051079a01a4084807d071209da001cd7d000639ba00cc09d0002004405e829301c2155400380bd052600146be8e811bce02c40a48da28023052c0008053002200640cb801701fd006600b811e8023004405e800b0ada032c73c4011829602f4029801701ae0364000800f013a01040048457003215b49b490a1009e032c03a812500223ddc01283cc8033115c00c806502ca374c21e8687023a075c011809300a1006600b80ff03190056061810d11cd000605585e1003203a405e8007008202742b185e70bc6179400080ed001e0474342809f0472098412b80210cfe17640138deb1a760054704402783fe009c10696b2804f1e9c02c80c10072202a00ac057005d00060008015004302a407740198156179c00c809f0ac602f400480e105b6007c3c080e6803309740a54015865a03d2008c0dd002e006404b805b0145003e74680098cfa00240088565023a033400a825d01c6001c00780bd013a0a4c163832b05a20db4029827701020142007c011002a097412880e3047219f4186859500120474369885b200a159406c802101da39a48d0883d0912003c6fb820f1d6d0086008801504ba038c06c809501be02dc13080cd0cfa0c342ca8009023a1b4c42d900505be0b1c010800f1d1100862b2801901ba046c34d80bf097201cc01382cf0289005600480110aca031c03b83cd000e161c16e80910561004600a8007002215ac065811f0019004600a8007023e0044003801505ba00b406f80cd01b2035c19582c705be031401081f5035e009c04280c3054a02ca010c2dd0022001c00a80c505be008402480ff032d008604b80dd018601b4051401585ba038a008c011079a005416e938a802b19f41868041001204741e680ad0da621447e7801506fa45dc034933d00410056b2e8009023a0f340568eb10abe0672008c009033603ea007c041292602d2004c2dd065a1b9437380290d4a1a9c34a82dd065a1b9436f807f0dce4a44071803d0262028408680cd001a003c0858288800f005c0294005811a37b405e8293000a00446bd80070222341a003c0bd000a0a4c0088d7b001635e41fd824b0ece01540908d56800b02f42f380110b2a001c0028393032e34d42b68cb7014a1eac3898014800b02f400480bd000e002c0578033000a04846cf4033811a165411c824b27164cd46854005815e00142ca80bd000e002c019812100cd00ce05e87670242342a003c309011a02f4149800701c61c4c2f38045002200cc0578035008600ea019c0bd0013156c0a840078ab602f40a480110bce011401a855b000e04446d04007806602f41038115017639ec10981510f4e001400387b700ba00246df803f004e05049a88e44806b39b408a8d9e802300d402585e7002201147394011809602f4149808d0112115c2ca801101aa020c6c08deb1a7604fc0028fd4810702340e1404b81163a2201ac08b08ae00d402580d10916369406784811afd012e0088035011615641fb80031afe0a3c6f4845701a216541de818d010e025c1e6931b03e500d605e8293011a15641fb804a8007004401a8002809736146f680330022000e1e087e100050116025856d0149005e02280830046047400b93d504ed020e00b8277020201a200bc04503c2005a027c56d011e032c077401780a2020c00b804f0089005e0758016810703ac02080450106047403780dd0bbe044c35d8031063e0264343812f08620adc3d9409989a624da041c01100a2020c0208099023a0c7c26980d30d760392069c11d01a60c7c38c86d3184a2172069c65100890266022808300a2008c02080939a8201a2041c0450f1a014408e86bb023a0c7c42995ad10b9017e28b8023023a045c26980db06fa034a022c1650106017c1e6809301320474056804481331b2c18181d71ca6024e02f830f0799011607b837d0089017e0b2805f010639f2022d571103620ec40c880f0996011436c86190d661adc3a4806880bf0c0c093817502ca020c02f80f10132002c0a9821b02f2024c0db811d0b2a132c07c957081270cdc273801d02f247fc02f80930146063425b849702ad024e078800b02a6024a075c713014f043c053837f020a0472053c041021e029c00881272a2e01a40758a1d2b11043e0b280a7821e04a4011831d008209dc08e80a70a2e0784189837d00a2134c06d412980d2043c13b81e102460142087c10f008201a46b0804d8f1a0472000c04d000103d607a80008133026400040f181e20002076c0ed0001031e063800081b7036c00040e381c60002070c0e1000104960a6800082472b5c0004119827a0002082cde10001033606680008203060c00040bd817a000205ac0b5000103460688000816702cc00040b18162000207bc803000102ae055800081e706ac000409f813e0002075d21f0001027604e8000811f023c00040e9a4460002072d0f50001032e9888000811b023400040c9a1f20002060c621000102b62d08000814b3d2c000408b8c9e0002044c64d0001020e235800080ef3d2400040718b460002037c59f00010196232800080b3))) (q (ReplayFast.packedGroup 3 0x4b2002c001008209dc02894a327060472000c00504ee01840238053000e000402881f501e6050a000c007000a09dc0b88053070a0c7400b823f02ca0464a51807b023a00041e680b921e6089c4e0935880031b0427380170e2600040158079198a085403180e12866047c009400780a60e54002c053002e042407e816500a230c4a914001800201040048102800701940b24001801202f4001800500020b6c0034001800602f4000811d042a03241e64007803e0042002c01f05b624ba001c00300023a0a001c0030002003c0208005023a1a1c056806f000e37b41e18e72800f186405e800b0019001600180890002) (q (ReplayFast.packedGroup 2 0x29c001800501fa0142002c12300d2001c08e800500360592003c0010082545c00140058006000405381088007000c0008041002e059411f8051000a01a4018804c800b005c11f80510002017c020400384ee357c28e8005002e09dc028838500d2253c01b8181023a43cc22b8003024a139c1e6809b003a) (ReplayFast.packedGroup 0 0x530002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36989 : (runProg 6 (evenMask 217) (s36989,get4 s36989 0) p36989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h78 h87 h88 h90 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s36989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4782,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R (R Z5392 u38 38) u102 102),Z1859,Z1859⟩,⟨Z2764,(R (R Z7504 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z166,(R Z3980 u78 78),Z166,Z166⟩,⟨Z1103,Z4933,Z1103,Z1103⟩,⟨(R Z2097 u102 102),(R (R Z5767 u38 38) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2949,(R (R Z7679 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z344,Z4191,Z344,Z344⟩,⟨(R u27 Z1381 27),(R Z5066 u78 78),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u109 Z2326 109),Z5870,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨(R u27 Z1578 27),Z5202,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2602 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z927 90),Z4811,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1887,Z5464,Z1887,Z1887⟩,⟨(R u23 Z2794 23),(R (R Z7563 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z188,(R Z4050 u78 78),Z188,Z188⟩,⟨(R Z1147 u88 88),Z4960,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2206 u105 105),Z5786,(R Z2206 u105 105),(R Z2206 u105 105)⟩,⟨(R u90 Z2985 90),(R (R Z7790 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z380,Z4248,Z380,Z380⟩,⟨Z1433,(R Z5093 u78 78),Z1433,Z1433⟩,⟨(R (R Z2457 u16 16) u47 47),Z6790,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R Z3182 u64 64)⟩,⟨⟨Z615,Z4684,Z615,Z615⟩,⟨(R (R Z1647 u24 24) u64 64),Z5270,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2646,(R (R Z7112 u24 24) u88 88),Z2646,Z2646⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z4881 u38 38) u102 102),Z997,Z997⟩,⟨(R Z2022 u47 47),(R (R Z5484 u38 38) u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2837 u87 87),(R (R Z7632 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z5027,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2243 43),(R (R Z5817 u38 38) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),(R (R Z7847 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4349,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1497 93),(R Z5161 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨(R Z695 u16 16),Z4721,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1754 u38 38),(R (R Z5289 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2669,(R (R Z7233 u24 24) u88 88),Z2669,Z2669⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R Z4912 u78 78),Z1035,Z1035⟩,⟨Z2058,Z5505,Z2058,Z2058⟩,⟨Z2878,(R (R Z7658 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u90 Z1350 90),Z5046,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2275 107),(R (R Z5834 u38 38) u102 102),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3087⟩,⟨⟨Z500,Z4568,Z500,Z500⟩,⟨Z1539,(R Z5181 u78 78),Z1539,Z1539⟩,⟨(R u49 Z2532 49),(R (R Z6934 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩,⟨⟨(R u80 Z810 80),(R Z4753 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u107 Z1818 107),Z5312,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),(R (R Z7426 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4791 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1867,(R (R Z5396 u38 38) u102 102),Z1867,Z1867⟩,⟨Z2775,(R (R Z7509 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z175,Z3990,Z175,Z175⟩,⟨Z1113,Z4942,Z1113,Z1113⟩,⟨Z2155,Z5773,Z2155,Z2155⟩,⟨Z2960,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R Z350 u87 87),Z4216,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1385 27),(R Z5070 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2330 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z4628 u38 38) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1582,Z5206,Z1582,Z1582⟩,⟨(R u113 Z2612 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3436⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u27 (R u23 Z953 23) 27),Z4861,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u45 Z1904 45),Z5468,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u23 Z2805 23),(R (R Z7570 u24 24) u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z192,Z4061,Z192,Z192⟩,⟨(R u23 Z1164 23),Z4964,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2222 43),(R (R Z5790 u38 38) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,Z7797,Z2989,Z2989⟩⟩,⟨⟨Z386,Z4276,Z386,Z386⟩,⟨(R u90 Z1452 90),(R Z5098 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u80 Z2474 80),(R (R Z6806 u24 24) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u45 Z627 45),Z4698,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5274,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2653,(R (R Z7144 u64 64) u128 128),Z2653,Z2653⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,Z4896,Z1004,Z1004⟩,⟨Z2038,Z5491,Z2038,Z2038⟩,⟨Z2841,(R (R Z7643 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z258,Z4120,Z258,Z258⟩,⟨(R u90 Z1338 90),(R (R Z5031 u38 38) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2247 43),(R (R Z5822 u38 38) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3047 u91 91)⟩,⟨⟨Z460,Z4357,Z460,Z460⟩,⟨(R u93 Z1506 93),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2516 113),Z6865,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4734,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1772,Z5298,Z1772,Z1772⟩,⟨Z2673,(R (R Z7271 u64 64) u128 128),Z2673,Z2673⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,(R Z4916 u78 78),Z1039,Z1039⟩,⟨Z2068,Z5754,Z2068,Z2068⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7665 u24 24) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4170 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u90 Z1354 90),Z5050,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2294,Z5845,Z2294,Z2294⟩,(R Z3099 u128 128)⟩,⟨⟨Z512,Z4574,Z512,Z512⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z5185 u78 78),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2552 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩,⟨⟨(R u80 Z820 80),(R Z4764 u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1830 107),Z5375,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2718 113),(R (R Z7430 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u26 26),Z4797,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1876,Z5410,Z1876,Z1876⟩,⟨(R Z2783 u102 102),Z7531,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z180,Z4016,Z180,Z180⟩,⟨Z1128,Z4947,Z1128,Z1128⟩,⟨(R Z2177 u41 41),Z5778,(R Z2177 u41 41),(R Z2177 u41 41)⟩,⟨Z2973,(R (R Z7740 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z354,Z4226,Z354,Z354⟩,⟨(R u27 Z1419 27),(R Z5079 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2336 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z597 80),(R (R Z4638 u38 38) u102 102),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u23 Z1592 23),Z5216,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2617 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z984 u87 87) u91 91),Z4867,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1936 109),Z5476,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2818,(R (R Z7574 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z201 1),Z4084,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u23 Z1169 23) u24 24),Z5014,(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R u107 Z2228 107),(R (R Z5795 u38 38) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,(R (R Z7811 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z394 80),Z4300,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1456,(R Z5150 u78 78),Z1456,Z1456⟩,⟨(R u49 Z2490 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3209⟩,⟨⟨(R u109 Z659 109),Z4703,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5281,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2661,(R (R Z7171 u64 64) u128 128),Z2661,Z2661⟩,Z3512⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨Z1017,Z4900,Z1017,Z1017⟩,⟨(R Z2046 u111 111),Z5497,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2861 u64 64),(R (R Z7648 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4128 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 Z1342 90),(R (R Z5035 u38 38) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2251 43),(R (R Z5826 u38 38) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3073 u64 64)⟩,⟨⟨Z472,Z4556,Z472,Z472⟩,⟨(R u93 Z1515 93),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2520 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩,⟨⟨(R u80 Z752 80),(R (R Z4743 u38 38) u102 102),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1779 u102 102),Z5304,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2677,Z7406,Z2677,Z2677⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z4920 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2082,Z5758,Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R (R Z7669 u24 24) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4180 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1358 90),Z5054,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2309 45),Z5861,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4582,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z5189 u78 78),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2556 113),Z6967,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3393⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z4768,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1841,Z5379,Z1841,Z1841⟩,⟨(R u113 Z2726 113),Z7457,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z922,Z4807,Z922,Z922⟩,⟨Z1883,Z5414,Z1883,Z1883⟩,⟨Z2787,Z7544,Z2787,Z2787⟩⟩,⟨⟨Z184,Z4034,Z184,Z184⟩,⟨(R Z1143 u88 88),Z4951,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2202 u105 105),Z5782,(R Z2202 u105 105),(R Z2202 u105 105)⟩,⟨(R u90 Z2979 90),(R (R Z7767 u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4239,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1423 27),(R Z5084 u78 78),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2361 109),Z6762,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3176⟩,⟨⟨(R u80 Z604 80),(R (R Z4648 u38 38) u102 102),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u93 Z1614 93),Z5220,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2636,(R (R Z7083 u24 24) u88 88),Z2636,Z2636⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z4877 u38 38) u102 102),Z989,Z989⟩,⟨(R Z2017 u47 47),Z5480,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2830,Z7601,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1279 u26 26) u29 29),Z5019,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2239 107),Z5812,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3007 43),(R (R Z7831 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u1 Z420 1),Z4334,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1464 u91 91),(R Z5156 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u113 Z2507 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z688,Z4713,Z688,Z688⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5285 u38 38) u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2665,(R (R Z7215 u24 24) u88 88),Z2665,Z2665⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,(R Z4904 u78 78),Z1025,Z1025⟩,⟨Z2054,Z5501,Z2054,Z2054⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7654 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z285,(R Z4156 u78 78),Z285,Z285⟩,⟨(R u90 Z1346 90),Z5040,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2271 107),(R (R Z5830 u38 38) u102 102),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z484 u26 26),(R (R Z4560 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1519,(R Z5176 u78 78),Z1519,Z1519⟩,⟨(R u49 Z2525 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨(R u80 Z758 80),Z4749,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u43 Z1789 43),Z5308,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,Z7414,Z2681,Z2681⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨Z2092,(R (R Z5763 u38 38) u102 102),Z2092,Z2092⟩,⟨(R u113 Z2934 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,(R Z4184 u78 78),Z331,Z331⟩,⟨(R u27 Z1365 27),(R Z5058 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2315 109),Z5866,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u107 Z551 107),Z4588,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1560,Z5198,Z1560,Z1560⟩,⟨(R u49 Z2576 49),(R (R Z6975 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3401⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R (R Z4776 u38 38) u102 102),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1850,Z5385,Z1850,Z1850⟩,⟨Z2745,(R (R Z7487 u64 64) u128 128),Z2745,Z2745⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4783,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,(R (R Z5393 u38 38) u102 102),Z1861,Z1861⟩,⟨Z2769,(R (R Z7506 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z167,Z3982,Z167,Z167⟩,⟨Z1104,Z4934,Z1104,Z1104⟩,⟨(R Z2098 u102 102),Z5769,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2952,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z347 u87 87),Z4194,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1382 27),(R Z5067 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u109 Z2327 109),Z5871,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1579 27),Z5203,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2603 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4812,Z932,Z932⟩,⟨Z1888,(R (R Z5465 u38 38) u102 102),Z1888,Z1888⟩,⟨Z2795,(R (R Z7566 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z189,(R Z4052 u78 78),Z189,Z189⟩,⟨(R u23 Z1159 23),Z4961,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2212 43),Z5787,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2986,(R (R Z7793 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z381 80),Z4252,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1439 u26 26),(R (R (R Z5094 u38 38) u78 78) u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6794 u24 24) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R Z3184 u64 64)⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨(R (R Z1648 u16 16) u64 64),Z5271,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2647,(R (R Z7113 u24 24) u88 88),Z2647,Z2647⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z4882 u38 38) u102 102),Z998,Z998⟩,⟨Z2025,(R (R Z5485 u38 38) u102 102),Z2025,Z2025⟩,⟨(R Z2838 u87 87),(R (R Z7635 u24 24) u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z244,Z4114,Z244,Z244⟩,⟨(R u90 Z1335 90),Z5028,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2244 43),(R (R Z5818 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),(R (R Z7848 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1500 93),(R Z5163 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z697 u16 16),Z4723,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1755,(R (R Z5290 u38 38) u102 102),Z1755,Z1755⟩,⟨Z2670,(R (R Z7234 u24 24) u88 88),Z2670,Z2670⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4913 u38 38) u78 78) u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2059,Z5506,Z2059,Z2059⟩,⟨(R Z2887 u128 128),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4163 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u90 Z1351 90),Z5047,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2276 107),(R (R Z5835 u38 38) u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3092⟩,⟨⟨(R u90 Z501 90),Z4570,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z5182 u78 78),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2549 113),Z6937,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩,⟨⟨(R u80 Z811 80),(R Z4759 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1819 107),(R (R Z5319 u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R (R Z7427 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4794,Z883,Z883⟩,⟨Z1873,Z5403,Z1873,Z1873⟩,⟨Z2778,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z176,Z3992,Z176,Z176⟩,⟨Z1114,Z4943,Z1114,Z1114⟩,⟨Z2169,Z5774,Z2169,Z2169⟩,⟨Z2963,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R Z351 u87 87),Z4218,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1386 27),(R Z5071 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2332 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z591 u16 16),(R (R Z4632 u38 38) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5207,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2613 113),Z7005,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 (R u23 Z954 23) 27),Z4863,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u45 Z1905 45),Z5470,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u23 Z2807 23),(R (R Z7571 u24 24) u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z193,Z4063,Z193,Z193⟩,⟨(R u23 Z1166 23),Z4965,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2223 43),(R (R Z5791 u38 38) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u90 Z2990 90),Z7798,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u80 Z388 80),Z4280,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u90 Z1453 90),(R Z5099 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u80 Z2476 80),Z6811,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 Z631 45),Z4700,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u80 Z1654 80),Z5275,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2654,Z7149,Z2654,Z2654⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,Z4897,Z1005,Z1005⟩,⟨Z2041,Z5493,Z2041,Z2041⟩,⟨Z2843,(R (R Z7644 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z261,(R Z4122 u78 78),Z261,Z261⟩,⟨(R u90 Z1339 90),(R (R Z5032 u38 38) u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2248 43),(R (R Z5823 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3052⟩,⟨⟨Z463,Z4359,Z463,Z463⟩,⟨(R u93 Z1507 93),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2517 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4735,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1773,Z5300,Z1773,Z1773⟩,⟨Z2674,(R (R Z7291 u64 64) u128 128),Z2674,Z2674⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),(R Z4917 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2069,Z5755,Z2069,Z2069⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4172 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u90 Z1355 90),Z5051,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 Z2299 45),Z5846,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u43 Z519 43),Z4575,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1547 93),(R Z5186 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2553 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩,⟨⟨(R u80 Z821 80),(R Z4765 u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1833,Z5376,Z1833,Z1833⟩,⟨(R u113 Z2719 113),(R (R Z7431 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u26 26),Z4798,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1877,Z5411,Z1877,Z1877⟩,⟨(R Z2784 u102 102),Z7534,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z181,(R (R Z4020 u38 38) u102 102),Z181,Z181⟩,⟨Z1131,Z4948,Z1131,Z1131⟩,⟨(R Z2178 u41 41),Z5779,(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨Z2975,(R (R Z7747 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z357,Z4234,Z357,Z357⟩,⟨(R u27 Z1420 27),(R (R (R Z5080 u38 38) u78 78) u102 102),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2339 45),Z6753,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3158⟩,⟨⟨Z599,(R (R Z4640 u38 38) u102 102),Z599,Z599⟩,⟨(R u93 Z1601 93),Z5217,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2626,(R (R Z7035 u64 64) u128 128),Z2626,Z2626⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u87 87),(R (R Z4868 u38 38) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1939 u102 102),Z5477,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2819,(R (R Z7576 u24 24) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z221 65),Z4088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5016,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u107 Z2229 107),Z5809,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R (R Z7817 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z397 80),Z4307,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1457,(R Z5153 u78 78),Z1457,Z1457⟩,⟨(R u49 Z2492 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4704,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5282,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2662,(R (R Z7172 u64 64) u128 128),Z2662,Z2662⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1018,Z4901,Z1018,Z1018⟩,⟨(R Z2047 u111 111),Z5498,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4132 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u90 Z1343 90),Z5036,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2252 43),(R (R Z5827 u38 38) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z474,(R (R Z4557 u38 38) u102 102),Z474,Z474⟩,⟨(R u93 Z1516 93),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2521 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩,⟨⟨(R u80 Z753 80),Z4746,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1780 u102 102),Z5305,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2678,Z7408,Z2678,Z2678⟩,Z3615⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R u93 Z1077 93),Z4921,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R Z2916 u41 41),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R Z2916 u41 41),(R Z2916 u41 41)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4181 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1359 90),Z5055,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2310 45),Z5863,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u107 Z542 107),Z4583,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1554 93),(R Z5190 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2557 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3394⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z4769,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1844,Z5380,Z1844,Z1844⟩,⟨Z2731,(R (R Z7460 u64 64) u128 128),Z2731,Z2731⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z923 90),Z4808,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,Z5415,Z1884,Z1884⟩,⟨Z2789,Z7547,Z2789,Z2789⟩⟩,⟨⟨Z185,Z4036,Z185,Z185⟩,⟨(R Z1144 u88 88),Z4956,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2203 u105 105),Z5783,(R Z2203 u105 105),(R Z2203 u105 105)⟩,⟨(R u90 Z2982 90),(R (R Z7775 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4245,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1430,(R Z5085 u78 78),Z1430,Z1430⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6763 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z608 80),Z4655,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5221,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2637,(R (R Z7109 u24 24) u88 88),Z2637,Z2637⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R (R Z4878 u38 38) u102 102),Z991,Z991⟩,⟨(R Z2018 u47 47),(R (R Z5481 u38 38) u102 102),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2834,(R (R Z7604 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5020,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2240 107),Z5813,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7840,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u1 Z423 1),Z4336,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1493 93),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z692 u16 16),Z4715,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5286 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2666,(R (R Z7229 u24 24) u88 88),Z2666,Z2666⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R Z4905 u78 78),Z1029,Z1029⟩,⟨Z2055,Z5502,Z2055,Z2055⟩,⟨Z2867,(R (R Z7655 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4157 u38 38) u78 78) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1347 90),Z5042,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2272 107),(R (R Z5831 u38 38) u102 102),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u90 Z488 90),Z4562,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1533,(R Z5177 u78 78),Z1533,Z1533⟩,⟨(R u49 Z2526 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩,⟨⟨(R Z776 u111 111),Z4750,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1793 43),Z5309,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2692 49),Z7419,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z3974,Z160,Z160⟩,⟨Z1100,(R (R Z4929 u38 38) u102 102),Z1100,Z1100⟩,⟨Z2093,(R (R Z5764 u38 38) u102 102),Z2093,Z2093⟩,⟨(R Z2942 u105 105),(R (R Z7676 u24 24) u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z333,(R Z4185 u78 78),Z333,Z333⟩,⟨(R u27 Z1367 27),(R Z5063 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 Z2316 109),Z5867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z4592 u38 38) u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1563 90),Z5199,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2578 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3403⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4779,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z5388,Z1853,Z1853⟩,⟨Z2749,(R (R Z7489 u24 24) u88 88),Z2749,Z2749⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4789,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R (R Z5394 u38 38) u102 102),Z1862,Z1862⟩,⟨Z2771,(R (R Z7507 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z173,Z3984,Z173,Z173⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨(R Z2099 u102 102),Z5770,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2957,(R (R Z7682 u24 24) u88 88),Z2957,Z2957⟩⟩,⟨⟨Z348,Z4196,Z348,Z348⟩,⟨(R u27 Z1383 27),(R Z5068 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z5872,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z587 u16 16),(R (R Z4624 u38 38) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u23 Z1580 23),Z5204,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z4859,Z936,Z936⟩,⟨Z1889,Z5466,Z1889,Z1889⟩,⟨(R u23 Z2796 23),(R (R Z7568 u24 24) u88 88),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,⟨(R u23 Z1160 23),Z4962,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2213 43),Z5788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u90 Z2987 90),(R (R Z7795 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z383,Z4273,Z383,Z383⟩,⟨(R u90 Z1450 90),(R Z5095 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6796,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3189⟩,⟨⟨(R u45 Z622 45),Z4692,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5272,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨Z2648,(R (R Z7114 u24 24) u88 88),Z2648,Z2648⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z4894,Z999,Z999⟩,⟨Z2026,(R (R Z5486 u38 38) u102 102),Z2026,Z2026⟩,⟨(R Z2839 u87 87),(R (R Z7637 u24 24) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u90 Z1336 90),(R (R Z5029 u38 38) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2245 43),(R (R Z5819 u38 38) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),(R (R Z7851 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z455 u105 105),Z4351,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u93 Z1501 93),(R Z5164 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2513 113),Z6858,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R Z1756 u38 38),(R (R Z5291 u38 38) u102 102),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2671,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2671,Z2671⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),(R Z4914 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2066,Z5507,Z2066,Z2066⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7662 u24 24) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4166 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1352 90),Z5048,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2277 107),(R (R Z5836 u38 38) u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3093⟩,⟨⟨(R u90 Z505 90),Z4572,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1543 u29 29),(R Z5183 u78 78),(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R u113 Z2550 113),Z6942,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩,⟨⟨(R u80 Z812 80),(R (R (R Z4760 u38 38) u78 78) u102 102),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1827 107),Z5373,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u26 26),Z4795,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1874,Z5408,Z1874,Z1874⟩,⟨(R Z2781 u102 102),Z7523,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z177,Z4010,Z177,Z177⟩,⟨Z1115,(R (R Z4944 u38 38) u102 102),Z1115,Z1115⟩,⟨Z2175,Z5775,Z2175,Z2175⟩,⟨(R Z2968 u26 26),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4222 u38 38) u102 102),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1413,(R Z5072 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2333 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z592 80),(R (R Z4633 u38 38) u102 102),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5213,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2614 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,Z4864,Z972,Z972⟩,⟨(R u109 Z1930 109),Z5472,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,(R (R Z7572 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z194,Z4064,Z194,Z194⟩,⟨(R u23 Z1167 23),Z5012,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2224 43),(R (R Z5792 u38 38) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2991 90),Z7803,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u80 Z390 80),Z4292,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u90 Z1454 90),(R Z5101 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u80 Z2479 80),(R (R Z6819 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u45 Z633 45),Z4701,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u80 Z1657 80),Z5276,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2659,(R (R Z7151 u64 64) u128 128),Z2659,Z2659⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z4898,Z1009,Z1009⟩,⟨(R Z2043 u111 111),Z5494,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2846,(R (R Z7646 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z268,(R Z4124 u78 78),Z268,Z268⟩,⟨(R u90 Z1340 90),(R (R Z5033 u38 38) u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2249 43),(R (R Z5824 u38 38) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3061⟩,⟨⟨Z466,Z4366,Z466,Z466⟩,⟨(R u93 Z1513 93),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u113 Z2518 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4736,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1777,Z5301,Z1777,Z1777⟩,⟨Z2675,Z7398,Z2675,Z2675⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),(R Z4918 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7667 u24 24) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4174 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1356 90),Z5052,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2300 45),Z5854,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4576,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1549 93),(R Z5187 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2554 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3378⟩,⟨⟨(R u80 Z822 80),(R Z4766 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1837,Z5377,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z920 90),Z4804,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1879,Z5412,Z1879,Z1879⟩,⟨(R Z2785 u102 102),(R (R Z7538 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z182,Z4032,Z182,Z182⟩,⟨Z1140,Z4949,Z1140,Z1140⟩,⟨Z2198,Z5780,Z2198,Z2198⟩,⟨(R u90 Z2976 90),(R (R Z7753 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R u27 Z1421 27),(R Z5081 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2356 109),Z6754,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3163⟩,⟨⟨(R u80 Z602 80),(R (R Z4644 u38 38) u102 102),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u93 Z1602 93),Z5218,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2628,(R (R Z7052 u64 64) u128 128),Z2628,Z2628⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u91 91),Z4875,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1996,Z5478,Z1996,Z1996⟩,⟨Z2821,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4092 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5017,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u107 Z2230 107),Z5810,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3002 43),Z7820,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z402 u88 88),Z4308,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1458,(R Z5154 u78 78),Z1458,Z1458⟩,⟨(R u49 Z2505 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4708,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5283,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2663,(R (R Z7190 u24 24) u88 88),Z2663,Z2663⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z4902,Z1019,Z1019⟩,⟨(R Z2048 u111 111),Z5499,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7652 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4152 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u90 Z1344 90),Z5038,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2269 107),(R (R Z5828 u38 38) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z477,(R (R Z4558 u38 38) u102 102),Z477,Z477⟩,⟨(R u93 Z1517 93),(R Z5173 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2522,(R (R Z6883 u64 64) u128 128),Z2522,Z2522⟩,Z3324⟩,⟨⟨(R u80 Z755 80),Z4747,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1782 u102 102),Z5306,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2679,(R (R Z7410 u64 64) u128 128),Z2679,Z2679⟩,Z3616⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,⟨(R u93 Z1088 93),Z4922,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2084,(R (R Z5761 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,(R Z4182 u78 78),Z328,Z328⟩,⟨(R u27 Z1361 27),Z5056,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2311 45),Z5864,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3105⟩,⟨⟨(R u107 Z545 107),Z4584,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1556 90),(R Z5191 u78 78),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2558 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4774,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1847,Z5381,Z1847,Z1847⟩,⟨Z2734,Z7480,Z2734,Z2734⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z924 90),Z4809,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,Z5416,Z1885,Z1885⟩,⟨(R u23 Z2791 23),(R (R Z7556 u64 64) u128 128),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨Z186,Z4046,Z186,Z186⟩,⟨(R Z1145 u88 88),Z4957,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2204 u105 105),Z5784,(R Z2204 u105 105),(R Z2204 u105 105)⟩,⟨Z2983,(R (R Z7781 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4246,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1431,(R Z5086 u78 78),Z1431,Z1431⟩,⟨Z2435,(R (R Z6781 u24 24) u88 88),Z2435,Z2435⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z609 80),Z4676,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨Z2639,(R (R Z7110 u24 24) u88 88),Z2639,Z2639⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R (R Z4879 u38 38) u102 102),Z992,Z992⟩,⟨(R Z2020 u47 47),(R (R Z5482 u38 38) u102 102),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2835 u87 87),(R (R Z7622 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z4107,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5025,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z5814,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7841 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z429 u41 41),(R (R Z4338 u38 38) u102 102),(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R u93 Z1494 93),(R Z5159 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1731,(R (R Z5287 u38 38) u102 102),Z1731,Z1731⟩,⟨Z2667,(R (R Z7230 u24 24) u88 88),Z2667,Z2667⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R Z4906 u78 78),Z1030,Z1030⟩,⟨Z2056,Z5503,Z2056,Z2056⟩,⟨Z2869,(R (R Z7656 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4158 u38 38) u78 78) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1348 90),Z5043,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2273 107),(R (R Z5832 u38 38) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3080⟩,⟨⟨(R u90 Z495 90),Z4563,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1534,(R Z5178 u78 78),Z1534,Z1534⟩,⟨(R u49 Z2530 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩,⟨⟨(R u80 Z808 80),(R Z4751 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1807,Z5310,Z1807,Z1807⟩,⟨(R u49 Z2693 49),(R (R Z7424 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z3976,Z161,Z161⟩,⟨Z1101,Z4931,Z1101,Z1101⟩,⟨Z2094,(R (R Z5765 u38 38) u102 102),Z2094,Z2094⟩,⟨Z2946,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z335,(R Z4188 u78 78),Z335,Z335⟩,⟨(R u27 Z1371 27),(R Z5064 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2317 109),Z5868,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z559 u91 91),Z4600,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1572,(R (R Z5200 u38 38) u102 102),Z1572,Z1572⟩,⟨(R u49 Z2579 49),(R (R Z6977 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4780,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨Z2752,(R (R Z7502 u24 24) u88 88),Z2752,Z2752⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4790,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,(R (R Z5395 u38 38) u102 102),Z1866,Z1866⟩,⟨Z2773,(R (R Z7508 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z174,Z3988,Z174,Z174⟩,⟨Z1112,Z4936,Z1112,Z1112⟩,⟨(R Z2101 u102 102),Z5772,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2958,(R (R Z7683 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨(R Z349 u87 87),Z4214,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1384 27),(R Z5069 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2329,(R (R Z6719 u24 24) u88 88),Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z588 u16 16),(R (R Z4626 u38 38) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1581 23),Z5205,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2605 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z4860 u38 38) u102 102),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1890,Z5467,Z1890,Z1890⟩,⟨(R u23 Z2797 23),(R (R Z7569 u24 24) u88 88),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z191,Z4060,Z191,Z191⟩,⟨(R u23 Z1161 23),Z4963,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2214 43),(R (R Z5789 u38 38) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2988 90),(R (R Z7796 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u80 Z384 80),Z4275,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u90 Z1451 90),(R Z5097 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6803,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3201⟩,⟨⟨(R u45 Z625 45),Z4696,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5273,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2651,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2651,Z2651⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z4895,Z1003,Z1003⟩,⟨Z2032,(R (R Z5487 u38 38) u102 102),Z2032,Z2032⟩,⟨Z2840,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z255,Z4118,Z255,Z255⟩,⟨(R u90 Z1337 90),(R (R Z5030 u38 38) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2246 43),(R (R Z5821 u38 38) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),(R (R Z7852 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R u93 Z1503 93),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2515 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4733 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1771,Z5295,Z1771,Z1771⟩,⟨Z2672,(R (R Z7256 u64 64) u128 128),Z2672,Z2672⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R Z4915 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2067,(R (R Z5753 u38 38) u102 102),Z2067,Z2067⟩,⟨(R Z2889 u88 88),(R (R Z7663 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨(R u90 Z1353 90),Z5049,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2278 107),(R (R Z5837 u38 38) u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3094⟩,⟨⟨(R Z507 u78 78),Z4573,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1544 u26 26) u29 29),(R Z5184 u78 78),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2551 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩,⟨⟨(R u80 Z813 80),(R Z4763 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u107 Z1828 107),(R (R Z5374 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z4796,Z906,Z906⟩,⟨Z1875,Z5409,Z1875,Z1875⟩,⟨Z2782,(R (R Z7530 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z179,Z4012,Z179,Z179⟩,⟨Z1127,Z4945,Z1127,Z1127⟩,⟨(R Z2176 u41 41),Z5777,(R Z2176 u41 41),(R Z2176 u41 41)⟩,⟨(R Z2971 u26 26),Z7733,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z353,(R (R Z4224 u38 38) u102 102),Z353,Z353⟩,⟨(R u27 Z1418 27),(R Z5078 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2335 45),Z6749,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z596 80),(R (R Z4636 u38 38) u102 102),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1591 27),(R (R Z5214 u38 38) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2616 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z983 u87 87) u91 91),Z4866,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 Z1931 109),(R (R Z5473 u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,(R (R Z7573 u24 24) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z195 1),Z4082,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1168 23),(R (R Z5013 u38 38) u102 102),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z5794 u38 38) u102 102),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨(R u90 Z2992 90),(R (R Z7807 u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z392,Z4296,Z392,Z392⟩,⟨(R u90 Z1455 90),(R (R (R Z5149 u38 38) u78 78) u102 102),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6820 u24 24) u88 88),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4702,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u80 Z1663 80),Z5279,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨Z2660,(R (R Z7169 u64 64) u128 128),Z2660,Z2660⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),Z4899,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z2044 u111 111),Z5496,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2852,(R (R Z7647 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z269 u38 38),(R Z4126 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1341 90),(R (R Z5034 u38 38) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2250 43),(R (R Z5825 u38 38) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3067⟩,⟨⟨Z470,Z4368,Z470,Z470⟩,⟨(R u93 Z1514 93),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u113 Z2519 113),Z6875,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩,⟨⟨(R Z750 u47 47),Z4741,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1778 u102 102),Z5303,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2676,(R (R Z7399 u24 24) u88 88),Z2676,Z2676⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z1042,(R Z4919 u78 78),Z1042,Z1042⟩,⟨Z2081,Z5757,Z2081,Z2081⟩,⟨(R u49 Z2898 49),(R (R Z7668 u24 24) u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z309,(R Z4176 u78 78),Z309,Z309⟩,⟨(R u90 Z1357 90),Z5053,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2301 45),Z5856,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3102⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4580,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R Z5188 u78 78),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u113 Z2555 113),Z6962,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3392⟩,⟨⟨(R u80 Z823 80),(R Z4767 u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1840,Z5378,Z1840,Z1840⟩,⟨(R u113 Z2725 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,(R (R Z4805 u38 38) u102 102),Z921,Z921⟩,⟨Z1882,Z5413,Z1882,Z1882⟩,⟨(R Z2786 u102 102),Z7543,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z183,Z4033,Z183,Z183⟩,⟨(R Z1142 u88 88),Z4950,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2201,Z5781,Z2201,Z2201⟩,⟨Z2978,(R (R Z7762 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z366,Z4237,Z366,Z366⟩,⟨(R u27 Z1422 27),(R Z5083 u78 78),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2358 109),Z6759,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3165⟩,⟨⟨(R u80 Z603 80),(R (R Z4646 u38 38) u102 102),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1608,Z5219,Z1608,Z1608⟩,⟨Z2633,(R (R Z7070 u24 24) u88 88),Z2633,Z2633⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4876 u38 38) u102 102),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2015,Z5479,Z2015,Z2015⟩,⟨Z2827,(R (R Z7596 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5018,Z1254,Z1254⟩,⟨(R u107 Z2238 107),Z5811,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),(R (R Z7829 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z414 1),Z4333,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1459,(R Z5155 u78 78),Z1459,Z1459⟩,⟨(R u113 Z2506 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4712,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5284,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2664,(R (R Z7203 u24 24) u88 88),Z2664,Z2664⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,Z4903,Z1024,Z1024⟩,⟨Z2049,Z5500,Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7653 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z276,(R Z4153 u78 78),Z276,Z276⟩,⟨(R u90 Z1345 90),Z5039,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2270 107),(R (R Z5829 u38 38) u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3076⟩,⟨⟨(R Z483 u26 26),(R (R Z4559 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1518 93),(R Z5175 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2524 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R u80 Z756 80),Z4748,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1784,Z5307,Z1784,Z1784⟩,⟨Z2680,(R (R Z7411 u24 24) u88 88),Z2680,Z2680⟩,Z3617⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨(R Z1091 u87 87),Z4927,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2085,(R (R Z5762 u38 38) u102 102),Z2085,Z2085⟩,⟨(R u113 Z2928 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z330,(R Z4183 u78 78),Z330,Z330⟩,⟨(R u27 Z1362 27),(R Z5057 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z5865,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z547 107),Z4586,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1558 90),(R Z5192 u78 78),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨Z2574,(R (R Z6973 u24 24) u88 88),Z2574,Z2574⟩,Z3399⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4775,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1849,(R (R Z5382 u38 38) u102 102),Z1849,Z1849⟩,⟨Z2736,(R (R Z7485 u64 64) u128 128),Z2736,Z2736⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z926 90),Z4810,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1886,Z5417,Z1886,Z1886⟩,⟨Z2792,Z7558,Z2792,Z2792⟩⟩,⟨⟨Z187,Z4048,Z187,Z187⟩,⟨Z1146,(R (R Z4958 u38 38) u102 102),Z1146,Z1146⟩,⟨(R Z2205 u105 105),Z5785,(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨Z2984,(R (R Z7786 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4247,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1432,(R Z5087 u78 78),Z1432,Z1432⟩,⟨(R (R Z2456 u47 47) u64 64),Z6783,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨Z611,Z4680,Z611,Z611⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z5269 u38 38) u102 102),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨Z2645,(R (R Z7111 u24 24) u88 88),Z2645,Z2645⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z4880 u38 38) u102 102),Z993,Z993⟩,⟨(R Z2021 u47 47),(R (R Z5483 u38 38) u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2836 u87 87),(R (R Z7629 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u93 Z1299 93),Z5026,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,Z5815,Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R (R Z7845 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4340 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1495 93),(R Z5160 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z6829,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z694 u16 16),Z4720,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1745,(R (R Z5288 u38 38) u102 102),Z1745,Z1745⟩,⟨Z2668,(R (R Z7232 u24 24) u88 88),Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R Z4911 u78 78),Z1031,Z1031⟩,⟨Z2057,Z5504,Z2057,Z2057⟩,⟨Z2872,(R (R Z7657 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4159 u38 38) u78 78) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1349 90),Z5044,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2274 107),(R (R Z5833 u38 38) u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3082⟩,⟨⟨(R u90 Z499 90),Z4566,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1535,(R Z5179 u78 78),Z1535,Z1535⟩,⟨(R u49 Z2531 49),Z6933,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3337⟩,⟨⟨(R u80 Z809 80),(R Z4752 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u107 Z1815 107),Z5311,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2705,(R (R Z7425 u24 24) u88 88),Z2705,Z2705⟩,Z3632⟩⟩,⟨⟨⟨Z164,(R Z3978 u78 78),Z164,Z164⟩,⟨Z1102,Z4932,Z1102,Z1102⟩,⟨Z2095,(R (R Z5766 u38 38) u102 102),Z2095,Z2095⟩,⟨Z2947,(R (R Z7678 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨Z341,Z4189,Z341,Z341⟩,⟨(R u27 Z1374 27),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u109 Z2325 109),Z5869,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z565,Z4603,Z565,Z565⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5201,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2591 49),(R (R Z6978 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4781,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R (R Z5391 u38 38) u102 102),Z1858,Z1858⟩,⟨Z2762,(R (R Z7503 u24 24) u88 88),Z2762,Z2762⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36989 ok36989)
