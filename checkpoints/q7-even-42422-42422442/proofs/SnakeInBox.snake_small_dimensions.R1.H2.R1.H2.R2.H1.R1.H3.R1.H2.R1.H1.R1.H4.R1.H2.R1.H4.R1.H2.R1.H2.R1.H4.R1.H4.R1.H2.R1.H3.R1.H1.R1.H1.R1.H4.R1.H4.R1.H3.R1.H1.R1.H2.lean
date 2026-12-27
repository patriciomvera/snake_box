import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s38998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443416757) (lf 6272640660667535507470) (lf 57349)) (node (lf 2080595987) (lf 878304192522305566) (lf 2080595987) (lf 2080595987)) (node (lf 855786745484361882) (lf 8265096191712208519192) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023647) (lf 1080980472626577486) (lf 2023647) (lf 2023647))) (node (node (lf 9740205138888510980100) (lf 3293449) (lf 1071954578587369522) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1004396184921784334) (lf 1843423) (lf 1843423))) (node (node (lf 43432789794827) (lf 3522881) (lf 43432789794827) (lf 43432789794827)) (node (lf 792728653582860428) (lf 131956429054048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8560262142083443753096) (lf 837768495193604148) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 950356289538883622) (lf 16040911047) (lf 16040911047))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 9298023783451228373008) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535388905489) (lf 8265006138411358617658) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007367613317292) (lf 720652915320127496) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1335443) (lf 2007273) (lf 801728704534691860) (lf 1335443)) (node (lf 10551960982613777367054) (lf 1135014319085289502) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1024065) (lf 8264916051025648255006) (lf 1024065) (lf 1024065)) (node (lf 14564368537) (lf 138554572259452) (lf 14564368537) (lf 14564368537))) (node (node (lf 13490069641) (lf 3440925) (lf 7674611236765148987428) (lf 13490069641)) (node (lf 15637815461) (lf 1135009369000722467) (lf 15637815461) (lf 15637815461)) (node (lf 125908377215173) (lf 7084387488397454164012) (lf 125908377215173) (lf 125908377215173)) (node (lf 942187) (lf 1004396185324437524) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 3440975) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2886000655) (lf 138549404876924) (lf 2886000655) (lf 2886000655)) (node (lf 59928820162573) (lf 8265096207105371308084) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908965) (lf 1044951123436044330) (lf 1908965) (lf 1908965))) (node (node (lf 117110136283269) (lf 878288798419763216) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517749035156) (lf 7084261376612771282968) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085556881) (lf 1080987068354265146) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 7674638242969750470664) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074084997) (lf 8389615733) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 123708011454623) (lf 864790095440904244) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705591) (lf 1080963976730689566) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 950340894631034892) (lf 1810635) (lf 1810635))) (node (node (lf 13624500363) (lf 3211559) (lf 8781451913285289263146) (lf 13624500363)) (node (lf 1053944578930204834) (lf 1135012667535654947) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 8265042159511796252716) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 122606687879206) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605734408) (lf 3375457) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 9297870661063897497616) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 7379562420672666271798) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 1044957720908464176) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691175943) (lf 1134986279256350736) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730988573316399126) (lf 1080962876816392216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728659) (lf 1080976073640476736) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 87970325921804) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 10134560903) (lf 1974497) (lf 855777398426681386) (lf 10134560903)) (node (lf 1368227) (lf 107214464335924) (lf 1368227) (lf 1368227)) (node (lf 105015844192414) (lf 864777998329970718) (lf 105015844192414) (lf 105015844192414)) (node (lf 794717) (lf 1004417075508805644) (lf 794717) (lf 794717))) (node (node (lf 112709673787525) (lf 3359031) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315267629) (lf 131955087138892) (lf 7315267629) (lf 7315267629)) (node (lf 99135754527527676485877768) (lf 9298167914032467279916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 130856044986478) (lf 15906676933) (lf 15906676933))) (node (node (lf 114909770817673) (lf 3178861) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816619602099) (lf 810727106220032016) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 9298086854736732602422) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 134155384815672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573028832560988180) (lf 1008895936929988632) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1405158271937331252) (lf 7527136356769936703512) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 729111) (lf 131954281267264) (lf 729111) (lf 729111)) (node (lf 68727329300565) (lf 8707718963693170966540) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 1106053) (lf 9298262528114529304756) (lf 6567833601843698991118) (lf 1106053)) (node (lf 12550660251) (lf 918841536971112478) (lf 12550660251) (lf 12550660251)) (node (lf 1126002723126591642) (lf 1080987066072563736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2023575) (lf 9298167932724164952142) (lf 2023575) (lf 2023575))) (node (node (lf 84122371432583) (lf 3293453) (lf 129753110380600) (lf 84122371432583)) (node (lf 12282290311) (lf 864793393975787578) (lf 12282290311) (lf 12282290311)) (node (lf 46734412161093) (lf 1080962878158569516) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 116008006647822) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365067) (lf 3260741) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062946280693858444) (lf 1135030262339436640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 99740291179273090748661770) (lf 7822284277342989189172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841))) (node (node (lf 3556974613) (lf 3416479) (lf 3556974613) (lf 3556974613)) (node (lf 3825639461) (lf 9298086833846011674640) (lf 3825639461) (lf 3825639461)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438291535) (lf 7010429355525432049672) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 872488965) (lf 8523849851) (lf 1071944682177413140) (lf 872488965)) (node (lf 105014166282383) (lf 864785697394393132) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126495391788) (lf 6715425577628246376478) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 1777865) (lf 122606285029384) (lf 1777865) (lf 1777865))) (node (node (lf 1006739467) (lf 3408159) (lf 801730897383931940) (lf 1006739467)) (node (lf 127555161342116) (lf 107214866989114) (lf 127555161342116) (lf 127555161342116)) (node (lf 125908377182341) (lf 9297996777246626889772) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 116008409301012) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3375445) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449436175) (lf 6346364587667236257808) (lf 7449436175) (lf 7449436175)) (node (lf 100344827885064449117683724) (lf 1080987067951611956) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908937) (lf 1071972721200316458) (lf 1908937) (lf 1908937))) (node (node (lf 7822230218758660702340) (lf 878301992559493136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 711652312464211992) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132506252353681) (lf 131953878614074) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194345) (lf 7674728314962298044424) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13221601413) (lf 16980549869) (lf 801730904363253796) (lf 13221601413)) (node (lf 123708011454609) (lf 927848737702264884) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228309023) (lf 7822257243650597011486) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 950349690724188172) (lf 2056415) (lf 2056415))) (node (node (lf 3020005387) (lf 3244331) (lf 8707800044979138199594) (lf 3020005387)) (node (lf 1417261) (lf 105564056043584) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 7600977387255553949740) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 122607358967856) (lf 7047258149) (lf 7047258149))) (node (node (lf 114908697059469) (lf 3490145) (lf 114908697059469) (lf 114908697059469)) (node (lf 132504104607917) (lf 7084324422609508073488) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 8265006136212335362102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1071979318672736304) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282175639) (lf 79173293465616) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 7822239225953552613400) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 8265069192104676802624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 1062937482385784844) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 1071950180540858410) (lf 11208351879)) (node (lf 10773132750418740527108) (lf 864791188510081078) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356228145) (lf 8265096195010743402526) (lf 35738356228145) (lf 35738356228145)) (node (lf 761933) (lf 1071972719187050508) (lf 761933) (lf 761933))) (node (node (lf 918813498284261508) (lf 3211577) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 1008919579315667022) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 6863008549512073887796) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 950352990869733412) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674638247921714299016) (lf 3309933) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213615283) (lf 1080963975791165456) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 9298113876334496874550) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091597) (lf 1044957721847988286) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 88520954912905) (lf 131951596429336) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341811) (lf 1080969473886257176) (lf 4228341811) (lf 4228341811)) (node (lf 581655) (lf 1080987069293789256) (lf 581655) (lf 581655)) (node (lf 112434676543674628493180980) (lf 720657313769357326) (lf 112434676543674628493180980) (lf 112434676543674628493180980))))) (node (node (node (node (lf 1597573) (lf 8523800631) (lf 8781451897892126474254) (lf 1597573)) (node (lf 221205) (lf 1008913529518686238) (lf 221205) (lf 221205)) (node (lf 483373) (lf 131951596912664) (lf 483373) (lf 483373)) (node (lf 5973385289) (lf 9298167936022699835476) (lf 5973385289) (lf 5973385289))) (node (node (lf 110511187370119) (lf 3358995) (lf 936856485370658884) (lf 110511187370119)) (node (lf 1035927981061849222) (lf 918841538850160698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 7084369473998944649260) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 1004417075643023374) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 113810124972175) (lf 3293511) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449485355) (lf 123158389571680) (lf 7449485355) (lf 7449485355)) (node (lf 15772278987) (lf 864790092957876276) (lf 15772278987) (lf 15772278987)) (node (lf 197919140266056) (lf 116009885696042) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 5704687637) (lf 3408255) (lf 5704687637) (lf 5704687637)) (node (lf 64325255864357) (lf 9298167898639304491024) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573321) (lf 9298077849736501100602) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 936836692550746120) (lf 132507192090831) (lf 132507192090831)))) (node (node (node (lf 1409392645) (lf 8523833403) (lf 8781415872393642328084) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 1008900885470511148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592311) (lf 8264952079822667284510) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 950356287525617672) (lf 1007709) (lf 1007709))) (node (node (lf 9597722763) (lf 3522847) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 127555161325704) (lf 927847087293972544) (lf 127555161325704) (lf 127555161325704)) (node (lf 8412670170696942895236) (lf 7600923344060025405484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 1044951121959649300) (lf 1925351) (lf 1925351))) (node (node (lf 26939175837705) (lf 3539285) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449600015) (lf 1080947483116503056) (lf 7449600015) (lf 7449600015)) (node (lf 130305886871749) (lf 131953475960884) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1004400585250062384) (lf 7315742763) (lf 7315742763))) (node (node (lf 1677910035) (lf 864770297789153296) (lf 1677910035) (lf 1677910035)) (node (lf 31339772796967) (lf 7822194189957278826520) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855446076609906933904) (lf 7822320312737077985344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 9002947931467330224136) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 7231862348606289805445) (lf 14093884496544365527102) (lf 1098968479770247204) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 131953476263988) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691405495) (lf 837756400565698590) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1004396184787566604) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3178801) (lf 8781505959779352690736) (lf 42334217707533)) (node (lf 59926672416811) (lf 954873085252239432) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 8265069181109560524844) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 116011631378500) (lf 7852564549) (lf 7852564549))) (node (node (lf 114909770817679) (lf 3195235) (lf 114909770817679) (lf 114909770817679)) (node (lf 16174686353) (lf 8264916043329066860560) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 7822320307239519846454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590604) (lf 122608297689144) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12282224791) (lf 878300893584719896) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161174) (lf 819738703521300504) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134705007206549) (lf 8265096213702441074752) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846332147) (lf 8707601870102859120652) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 855780696961564720) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 927848737836482614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575601) (lf 1080987066475216926) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 950340894765252622) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3359035) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577771) (lf 1008922877850550356) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502109321) (lf 1080963978207084596) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 122606552809508) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 9297996761853464100880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 1008906380545622070) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1099000917376532542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972865490711134356) (lf 1134990677303123992) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124557991190806554) (lf 1080973871932833816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827033) (lf 1135017065716875336) (lf 1827033) (lf 1827033)) (node (lf 16443662517) (lf 855771899660582926) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597575) (lf 16577880247) (lf 8781587005880947834894) (lf 1597575)) (node (lf 1302559) (lf 131954482855966) (lf 1302559) (lf 1302559)) (node (lf 532533) (lf 6862963501421172195358) (lf 532533) (lf 532533)) (node (lf 5973286937) (lf 1135023662786642004) (lf 5973286937) (lf 5973286937))) (node (node (lf 10268778629) (lf 3408153) (lf 1098992669026058320) (lf 10268778629)) (node (lf 11879637129) (lf 1008913531397734458) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 8264961094718503436332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 116009215361044) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3342667) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228259855) (lf 138554572824700) (lf 4228259855) (lf 4228259855)) (node (lf 1679437) (lf 9298077846437966217268) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 950367284923760682) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 6346391613663047041048) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 8265096210403906191418) (lf 132505178595473) (lf 132505178595473)) (node (lf 1080995317913796814) (lf 8707601867903835865096) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 4630683653) (lf 16846315707) (lf 936830091722686484) (lf 4630683653)) (node (lf 106113677910169) (lf 1135014320024813612) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 6863008537417445982238) (lf 8523358271) (lf 8523358271)) (node (lf 1007643) (lf 1004417075240370184) (lf 1007643) (lf 1007643))) (node (node (lf 10403045515) (lf 3260709) (lf 8781451911086266007590) (lf 10403045515)) (node (lf 102815948431499) (lf 1008911880586788928) (lf 102815948431499) (lf 102815948431499)) (node (lf 6912811079) (lf 9298023798844391161900) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 1098994317488193556) (lf 1925315) (lf 1925315))) (node (node (lf 10035244958226898321416) (lf 3359067) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1450033) (lf 6641539514444890226704) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 8264979114614571089974) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1004407182319927344) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563219) (lf 1008885487811190800) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730989123407855654) (lf 6862999526919656341528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 900825487046672448) (lf 679955) (lf 679955)) (node (lf 16175177905) (lf 738678309214519308) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4764803079) (lf 2072801) (lf 1071947981517602854) (lf 4764803079)) (node (lf 319523) (lf 1135006073083625524) (lf 319523) (lf 319523)) (node (lf 105565935583414) (lf 7822284265248361283614) (lf 105565935583414) (lf 105565935583414)) (node (lf 9224371956932425629850) (lf 950363984375562252) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95117487743115) (lf 3195187) (lf 8781587032269226901566) (lf 95117487743115)) (node (lf 59926403964941) (lf 109964250038344) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 1080980470344876076) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 127557510103144) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697043081) (lf 3178857) (lf 114908697043081) (lf 114908697043081)) (node (lf 92484965266054652776169490) (lf 6862999522521609830416) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 1080976072969388086) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944442740780) (lf 129756532932664) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 31337759301641) (lf 878307490654584856) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 1080966175351324696) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406036) (lf 1080987068756918336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 8707628891700623392780) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13745036271621) (lf 3326211) (lf 97867272749106) (lf 13745036271621)) (node (lf 12148056197) (lf 131953609588771) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 131951999565854) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 950349690858405902) (lf 794719) (lf 794719))) (node (node (lf 2080514063) (lf 3350935) (lf 2080514063) (lf 2080514063)) (node (lf 97318390243469) (lf 1135023662652096579) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 7822257255745224917044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 1071972720797663268) (lf 16577798375) (lf 16577798375))) (node (node (lf 82814444134824463330082835) (lf 3228021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 7600923328666862616592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167084) (lf 1071979320820219984) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 253979) (lf 810737553727979550) (lf 253979) (lf 253979)) (node (lf 105015911211163) (lf 9298077831044803428376) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728711) (lf 9298167931624653324364) (lf 1728711) (lf 1728711)) (node (lf 16980549845) (lf 6125057700878335901710) (lf 16980549845) (lf 16980549845)))))) (node (node (node (node (node (lf 155653) (lf 139104664461525) (lf 8781397854696597929998) (lf 155653)) (node (lf 3959676955) (lf 864780749256523806) (lf 3959676955) (lf 3959676955)) (node (lf 1126004372998078634) (lf 1080980469002698776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826967) (lf 9298113889528636407886) (lf 1826967) (lf 1826967))) (node (node (lf 9740205143286557491204) (lf 3326217) (lf 1098976176351641650) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1135014320695902262) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 950356287928270862) (lf 1827023) (lf 1827023))) (node (node (lf 2080497671) (lf 3547567) (lf 2080497671) (lf 2080497671)) (node (lf 1062946280693907620) (lf 131956428505155) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1004399485067329574) (lf 16040911015) (lf 16040911015))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 3557187621) (lf 864770301748576272) (lf 3557187621) (lf 3557187621)) (node (lf 53331750395921) (lf 1080969476167958586) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 7674476113383164837896) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 2007257) (lf 87970862792724) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 107212987940894) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 434221) (lf 1080958479172468766) (lf 434221) (lf 434221)) (node (lf 15101272265) (lf 1004379691844468744) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490135177) (lf 3473693) (lf 8560054952304818077732) (lf 13490135177)) (node (lf 15637717129) (lf 1135009371618508858) (lf 15637717129) (lf 15637717129)) (node (lf 117111478853765) (lf 7822257251347178405932) (lf 117111478853765) (lf 117111478853765)) (node (lf 942147) (lf 950356288330924052) (lf 942147) (lf 942147))) (node (node (lf 1187857) (lf 3457359) (lf 1187857) (lf 1187857)) (node (lf 7449436199) (lf 138546921832515) (lf 7449436199) (lf 7449436199)) (node (lf 59928551661581) (lf 1080980470881746996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 1044957720505810986) (lf 16175145161) (lf 16175145161))) (node (node (lf 810731505810817156) (lf 810737552788455440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134152566751396) (lf 7822131139562495524888) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178579089) (lf 9298167921729048674362) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 7674647250169005228040) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 13221568645) (lf 8389615725) (lf 8781532965983954173972) (lf 13221568645)) (node (lf 106113677861009) (lf 878307492533633076) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 9297978755151535980574) (lf 4228341791) (lf 4228341791)) (node (lf 2056413) (lf 1004384090159480844) (lf 2056413) (lf 2056413))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 1071950177184972842) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 1135012670153392192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 1080973873275011116) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 116009886548010) (lf 7315726437) (lf 7315726437))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 711647914417700880) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1062965522348212272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 1134996725959720976) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 9297969744653746339864) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9298077853035035983936) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 882793497290637324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 1974465) (lf 882798996190953514) (lf 11208302727)) (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 1080973872335487006) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1044957718492545036) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 1135019269370642508) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 1135039059036438572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 130856850292846) (lf 15906676901) (lf 15906676901))) (node (node (lf 114910844690577) (lf 3195245) (lf 114910844690577) (lf 114910844690577)) (node (lf 100617462112403) (lf 6863008529720864587792) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 927841587252805686) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 950367286265937982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560988168) (lf 1008913529116033048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617616408) (lf 7600923333064909127704) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974931) (lf 1135012667670364224) (lf 974931) (lf 974931)) (node (lf 68727329169461) (lf 8707800028486463782924) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1138821) (lf 2023543) (lf 792711603501269006) (lf 1138821)) (node (lf 12550627475) (lf 927848736225869854) (lf 12550627475) (lf 12550627475)) (node (lf 532539) (lf 9298167903037351002136) (lf 532539) (lf 532539)) (node (lf 9076798002143725928598) (lf 1135039061318139982) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 9731907719) (lf 3375377) (lf 130852622024760) (lf 9731907719)) (node (lf 15503646887) (lf 864793387533336634) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 9297969755648862617644) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 122605076414478) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431691) (lf 3293509) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686631) (lf 1135030259721961539) (lf 3288686631) (lf 3288686631)) (node (lf 13893214411) (lf 8265006135112823734324) (lf 13893214411) (lf 13893214411)) (node (lf 197919140266084) (lf 950356289807319082) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 5704458261) (lf 3506557) (lf 5704458261) (lf 5704458261)) (node (lf 3825639445) (lf 1080980468465827856) (lf 3825639445) (lf 3825639445)) (node (lf 123709085573325) (lf 1080973874214535226) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 7674512142180183867400) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1409359877) (lf 8389615675) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 105014031999119) (lf 864785690951942188) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 6862999530218191224862) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1004393985495842824) (lf 14564270233) (lf 14564270233))) (node (node (lf 2885787659) (lf 3440927) (lf 9002812838871671652388) (lf 2885787659)) (node (lf 1044931881714614408) (lf 900825489529700416) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172896167502018) (lf 837764097147093036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 950363984912433172) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3391829) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228177935) (lf 6862873421732043227152) (lf 4228177935) (lf 4228177935)) (node (lf 100344827939109294114947084) (lf 9298167918430513791028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1071979318270083114) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 878304191582781456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566636692) (lf 6641602569237720039448) (lf 134152566636692) (lf 134152566636692)) (node (lf 8855446076609906966728) (lf 1135009369135480890) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 8560226073697495678984) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074183301) (lf 1139548161054703836) (lf 90170691354660) (lf 11074183301)) (node (lf 864779649745617040) (lf 1008905283517022260) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8523341879) (lf 8264979101420431556638) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 1004392886252634124) (lf 1826971) (lf 1826971))) (node (node (lf 1140957189) (lf 3309867) (lf 8707908131370195288106) (lf 1140957189)) (node (lf 26941055131685) (lf 107215269642304) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 1080976072298299436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 122607493185586) (lf 7852630117) (lf 7852630117))) (node (node (lf 88520417992841) (lf 3514795) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030833297) (lf 7379472327789397770256) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707800064226900869260) (lf 1080969475899523126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1098994319367241776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546515) (lf 107212048416784) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322663) (lf 8264961083723387158552) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 1080977173152120896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896947) (lf 6272631652368769122316) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 1098971778305130538) (lf 13355835527)) (node (lf 10773348927599370608674) (lf 878307492667850806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362543153) (lf 1080980469405351966) (lf 4362543153) (lf 4362543153)) (node (lf 1024093) (lf 1071979316256817164) (lf 1024093) (lf 1024093))) (node (node (lf 7527046280383705464964) (lf 3227961) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7315234829) (lf 131955221356622) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 7084369478396991160372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1004396186398179364) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850316) (lf 3342701) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133602810945683) (lf 9297978747454954586128) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 954863185017077814) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 1062972120357503038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119307817394325) (lf 131954482806808) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228341803) (lf 9298023787849274884120) (lf 4228341803) (lf 4228341803)) (node (lf 974871) (lf 9298167929425630068808) (lf 974871) (lf 974871)) (node (lf 13724936101521842143284) (lf 747685508603494414) (lf 13724936101521842143284) (lf 13724936101521842143284))))) (node (node (node (node (lf 1138823) (lf 2023667) (lf 936826793187803150) (lf 1138823)) (node (lf 221197) (lf 131951998820382) (lf 221197) (lf 221197)) (node (lf 8389091373) (lf 1134990677437808664) (lf 8389091373) (lf 8389091373)) (node (lf 5973385241) (lf 1008922873220038740) (lf 5973385241) (lf 5973385241))) (node (node (lf 13490004103) (lf 3391763) (lf 1062957274937262148) (lf 13490004103)) (node (lf 11879637157) (lf 927848738104918074) (lf 11879637157) (lf 11879637157)) (node (lf 46734412128261) (lf 7379517379178834346028) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101304993) (lf 1044957718626762766) (lf 15101304993) (lf 15101304993))) (node (node (lf 113810124955787) (lf 3408201) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228259879) (lf 138554572242979) (lf 4228259879) (lf 4228259879)) (node (lf 13893197963) (lf 1080973873811882036) (lf 13893197963) (lf 13893197963)) (node (lf 197919140249672) (lf 122606955462698) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 83418980840614172431630340) (lf 3441023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3557072917) (lf 1135039057157390352) (lf 3557072917) (lf 3557072917)) (node (lf 132505178595529) (lf 918836587021303866) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 1062937482117349384) (lf 132507192058063) (lf 132507192058063)))) (node (node (node (lf 2483134469) (lf 16980599027) (lf 8781442893991406600212) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 131952938418211) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 1080962877219045406) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 1004399483054063624) (lf 761883) (lf 761883))) (node (node (lf 10403029131) (lf 3178789) (lf 8781415882289246978086) (lf 10403029131)) (node (lf 1400875) (lf 927848738507571264) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 7822284272944942678060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 1062965520469164052) (lf 1990887) (lf 1990887))) (node (node (lf 44531361882121) (lf 3359063) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142112670088564097038) (lf 9297843639466133225488) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 112713566560397) (lf 1135006070600597556) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255299691) (lf 116010288349232) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080579607) (lf 878307490117713936) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930791) (lf 8264916047727113371672) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609772716176) (lf 8265042170506912530496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177961) (lf 8781289767206029213708) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1105927) (lf 14093884494345342271550) (lf 765703206855852070) (lf 1105927)) (node (lf 8265006124671624741008) (lf 131953475477556) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691405471) (lf 7379562407478526738462) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 950356287794053132) (lf 2056395) (lf 2056395))) (node (node (lf 5167489029) (lf 3211569) (lf 8781587024572645507120) (lf 5167489029)) (node (lf 3020251173) (lf 1008916280780783688) (lf 3020251173) (lf 3020251173)) (node (lf 57729259986953) (lf 9298086849239174463532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 122608701145156) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559503) (lf 3260771) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 1080958478232944656) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 1080973873946099766) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845590572) (lf 122608700391480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 12282159239) (lf 12282159239)) (node (lf 1107986125593821334) (lf 7084387477402337886232) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704470204565) (lf 1080980471687053376) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 6494019602851450667020) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1044931881311469616) (lf 1122313)) (node (lf 12148121765) (lf 954870335600754742) (lf 12148121765) (lf 12148121765)) (node (lf 12953575585) (lf 9298167906335885885470) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 1004384090293698574) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3244349) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 131955624009812) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 9297978767246163886132) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1004407181514620964) (lf 7449927719) (lf 7449927719))) (node (node (lf 3422724115) (lf 3424627) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 837748703984304144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523156041) (lf 1135039059707527222) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 1062965523690389572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972861642219094152) (lf 1135014318682636312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 9298059816646293913624) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777863) (lf 1080980472492359756) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 936836692953399310) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 1204363) (lf 16577781943) (lf 738678309751390228) (lf 1204363)) (node (lf 10551960965571011592206) (lf 1134993975837745182) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140533) (lf 7084324430306089467934) (lf 8389140533) (lf 8389140533)) (node (lf 15101272277) (lf 1135039062526099552) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187370117) (lf 3424537) (lf 1062977066146562152) (lf 110511187370117)) (node (lf 15637815463) (lf 131953878056995) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 1080963977670213676) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 950349691261059092) (lf 876645) (lf 876645))) (node (node (lf 927820697673220230) (lf 3391821) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449600049) (lf 16107462782) (lf 7449600049) (lf 7449600049)) (node (lf 42336231399437) (lf 7822347327737772490804) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908967) (lf 1004410480452206634) (lf 1908967) (lf 1908967))) (node (node (lf 99516071190661) (lf 107215269134371) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 6641539518842936737816) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1080980471284400186) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436268750) (lf 7674593206973476683784) (lf 131957436268750) (lf 131957436268750)))) (node (node (node (lf 4630814725) (lf 16846250171) (lf 1098959680723943444) (lf 4630814725)) (node (lf 123705863954585) (lf 107213927465004) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956063) (lf 7084369466302363254814) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1062972116733624328) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3309861) (lf 8781505954281794551846) (lf 11476787339)) (node (lf 129205167038635) (lf 1008913531800387648) (lf 129205167038635) (lf 129205167038635)) (node (lf 4899528711) (lf 864785694911365164) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 116009483894820) (lf 1925283) (lf 1925283))) (node (node (lf 10035389073414974177288) (lf 3391835) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 6715326490739862650896) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1080966177364590646) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 950367285326413872) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691175955) (lf 1008913528579162128) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 7084360455804573614104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 7600977398250670227520) (lf 1745107) (lf 1745107)) (node (lf 16175145169) (lf 747685508469276684) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1543626759) (lf 2072769) (lf 792727003643379754) (lf 1543626759)) (node (lf 352291) (lf 1135006070465912884) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 8265006123018195828766) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 1004407179904008204) (lf 6510321749) (lf 6510321749))) (node (node (lf 112709673787531) (lf 3227955) (lf 8560226106682844512324) (lf 112709673787531)) (node (lf 3288703013) (lf 927853686511222860) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874249) (lf 9298113870836938735660) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 127558315409512) (lf 15638241477) (lf 15638241477))) (node (node (lf 97317584773261) (lf 3211625) (lf 97317584773261) (lf 97317584773261)) (node (lf 92487031319406406334308386) (lf 7084360451406527102992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465358) (lf 9298077847537477845046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 129757338239032) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 31337759285257) (lf 900827138058944536) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 9297996766251510611992) (lf 35737953558553) (lf 35737953558553)) (node (lf 9002984002601856041108) (lf 9298167925027583557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 7674638245168773726220) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 855781796473192498) (lf 40133852209157)) (node (lf 15369412773) (lf 131953610481718) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 1134993975972691998) (lf 565315) (lf 565315)) (node (lf 778319) (lf 1004392886386851854) (lf 778319) (lf 778319))) (node (node (lf 43432789811215) (lf 3375425) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 1135023667417153620) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 8264979113515059462196) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 1071979317867429924) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7822284257551779889168) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 7527136375461634375738) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855504637150434525356) (lf 1062977070374420584) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 221203) (lf 878300893987373086) (lf 221203) (lf 221203)) (node (lf 138001528610987) (lf 7822347312344609701912) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023635) (lf 1135039061183922252) (lf 2023635) (lf 2023635)) (node (lf 16980549813) (lf 6272631653468280750094) (lf 16980549813) (lf 16980549813)))))) (node (node (node (node (node (lf 155655) (lf 139104664461493) (lf 8707628892800135020558) (lf 155655)) (node (lf 10671579283) (lf 878307491057238046) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078618) (lf 9298113859841822457880) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2023623) (lf 954876379156611150) (lf 2023623) (lf 2023623))) (node (node (lf 9740205143287027277830) (lf 3358987) (lf 104464342564920) (lf 9740205143287027277830)) (node (lf 6912663591) (lf 107214598553654) (lf 6912663591) (lf 6912663591)) (node (lf 1663171) (lf 7527082324569524437036) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 1004399483456716814) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794823) (lf 3178821) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062946280693907596) (lf 131956429316192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231115) (lf 7527136372163099492404) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1004407181648838694) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677893651) (lf 3219847) (lf 1677893651) (lf 1677893651)) (node (lf 3557187605) (lf 1080973871395962896) (lf 3557187605) (lf 3557187605)) (node (lf 53331750363153) (lf 9298023806540972556346) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324303) (lf 7674485120582419595272) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 7158066364012550996100) (lf 135256306680024) (lf 936836693356052500) (lf 7158066364012550996100)) (node (lf 88521357615247) (lf 878304193461829676) (lf 88521357615247) (lf 88521357615247)) (node (lf 1024053) (lf 9297933719155262193694) (lf 1024053) (lf 1024053)) (node (lf 1843417) (lf 1004380791356112904) (lf 1843417) (lf 1843417))) (node (node (lf 7379382255801213173892) (lf 3522845) (lf 8707628904894762926116) (lf 7379382255801213173892)) (node (lf 15637815433) (lf 1135009369000796218) (lf 15637815433) (lf 15637815433)) (node (lf 125908377247941) (lf 8264979109117012951084) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1004399483859370004) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9346855575561) (lf 3539279) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228210703) (lf 138551552360572) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947140) (lf 9298113875234985246772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974505) (lf 1062965521945559082) (lf 1974505) (lf 1974505))) (node (node (lf 954846693886673028) (lf 878300893047848976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152566751380) (lf 1080950782188306456) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709085524113) (lf 1008908579568877626) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 936823494652919816) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000375941) (lf 8389566573) (lf 765702107344224292) (lf 10000375941)) (node (lf 123705863905425) (lf 900827139937992756) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 819742002056183838) (lf 8523341883) (lf 8523341883)) (node (lf 1810587) (lf 116009215295500) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3326247) (lf 8707718980185845383210) (lf 1155085)) (node (lf 8633913990596238000266) (lf 1135012667535679552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 9298059827641410191404) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 122606956314666) (lf 7852597349) (lf 7852597349))) (node (node (lf 88520417992845) (lf 3440993) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686381) (lf 6715389541134645952528) (lf 16174686381) (lf 16174686381)) (node (lf 130306960629901) (lf 7600923349557583544374) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1062972119417978928) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 1134986279256612880) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841239) (lf 810731504266543128) (lf 105015642841239) (lf 105015642841239)) (node (lf 64327135043605) (lf 918839885556187200) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 936836692819181580) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13355786375) (lf 1843393) (lf 1044928582776586282) (lf 13355786375)) (node (lf 1466531) (lf 864791188308672547) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 1080977170870419486) (lf 4362592313) (lf 4362592313)) (node (lf 8389369941) (lf 1062965519932293132) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 3020201997) (lf 112163273293900) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 131952939089964) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 134154579869812) (lf 16443547845) (lf 16443547845))) (node (node (lf 6493974569610265067656) (lf 3244397) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133602945179827) (lf 7084369458605781860368) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 8265096208204882935862) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1004417078864248894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560971784) (lf 131951596167192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1405158271937314840) (lf 7822284261949826400280) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778263) (lf 1080980472223924296) (lf 778263) (lf 778263)) (node (lf 64328208916533) (lf 8781587004781436207116) (lf 64328208916533) (lf 64328208916533))))) (node (node (node (node (lf 1204357) (lf 8523800691) (lf 7674638246268285353998) (lf 1204357)) (node (lf 12550627467) (lf 954870333990141982) (lf 12550627467) (lf 12550627467)) (node (lf 8389140539) (lf 1008889887871205400) (lf 8389140539) (lf 8389140539)) (node (lf 1777753) (lf 1135020364251758670) (lf 1777753) (lf 1777753))) (node (node (lf 110510650499207) (lf 3457297) (lf 134151156957240) (lf 110510650499207)) (node (lf 15503515783) (lf 878307492936286266) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 810742499382820908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348696) (lf 1004407180038225934) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365063) (lf 3342661) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259883) (lf 1135030264486920288) (lf 4228259883) (lf 4228259883)) (node (lf 15772262603) (lf 1080969475765305396) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 1004399485335765034) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852204085) (lf 9298113855443775946768) (lf 7852204085) (lf 7852204085)) (node (lf 132505178595533) (lf 9298059835337991585850) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 765699906710355976) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 2483101701) (lf 8523833459) (lf 738671706507608084) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 878307491996762156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 7084360459103108497438) (lf 4362592315) (lf 4362592315)) (node (lf 1777817) (lf 950352988990685192) (lf 1777817) (lf 1777817))) (node (node (lf 2885804043) (lf 3473695) (lf 1098968476816965668) (lf 2885804043)) (node (lf 127554490237064) (lf 900827140743299136) (lf 127554490237064) (lf 127554490237064)) (node (lf 7822338331541218279556) (lf 7379562415175108132908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 950367283447365652) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3424597) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449600039) (lf 7084234350616960499728) (lf 7449600039) (lf 7449600039)) (node (lf 100344827939109294114897932) (lf 1008905281033994292) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 1098994318964588586) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813060) (lf 864770297587589136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 6862963498122637312024) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 7527172407557188288576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194321) (lf 8707800026287440527368) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13221666949) (lf 14093884496544902529118) (lf 936838893184614436) (lf 13221666949)) (node (lf 1008894837821472912) (lf 1008913530995081268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216672799) (lf 1080966175753977886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 1004393985764278284) (lf 1728715) (lf 1728715))) (node (node (lf 3020038157) (lf 3359023) (lf 8781451916583824146480) (lf 3020038157)) (node (lf 3288703019) (lf 918844288233209928) (lf 3288703019) (lf 3288703019)) (node (lf 1646665) (lf 9298077842039919706156) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 14966587448) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 3539297) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 7527046280379342618640) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 9298023804341949300790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1099000916437008432) (lf 1941613) (lf 1941613))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 12282159251) (lf 12282159251)) (node (lf 855784546461073558) (lf 1080963976328036376) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704738771093) (lf 9298086860234290741312) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255332403) (lf 6493992581253686394892) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 801737501433020464) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 900827140072210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047669808) (lf 9298113863140357341214) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 1098994316951322636) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828891648401546) (lf 3277113) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292645) (lf 1135020368882270286) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 7822239241346715402292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 950356289404665892) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850312) (lf 3162479) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 102816619585683) (lf 7084387473004291375120) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 1080987068085829686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 1071972722542493758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 720660063086346376) (lf 1134990677302861848) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8254906427) (lf 864774699795087384) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038938879508502) (lf 1135039060915486792) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549875) (lf 765699907113009166) (lf 16980549875) (lf 16980549875))))) (node (node (node (node (lf 1204359) (lf 2023655) (lf 1071934784022183950) (lf 1204359)) (node (lf 172045) (lf 131952335372318) (lf 172045) (lf 172045)) (node (lf 1024059) (lf 6641602572536254922782) (lf 1024059) (lf 1024059)) (node (lf 6510288969) (lf 1135039061720793172) (lf 6510288969) (lf 6510288969))) (node (node (lf 84122371432581) (lf 3178773) (lf 1044949473497514064) (lf 84122371432581)) (node (lf 11208532105) (lf 954865386523361338) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 1062972117136277518) (lf 15101206689) (lf 15101206689))) (node (node (lf 113810124955783) (lf 3424585) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288653839) (lf 138554572562556) (lf 3288653839) (lf 3288653839)) (node (lf 15772246155) (lf 9298059832039456702516) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 950363986388828202) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 7852171301) (lf 131951060041744) (lf 7852171301) (lf 7852171301)) (node (lf 114912858284177) (lf 1080977172749467706) (lf 114912858284177) (lf 114912858284177)) (node (lf 1080995317913796814) (lf 6272631650169745866760) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 4630618117) (lf 16980599019) (lf 801722101290909716) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 131954482970668) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 9297969747952281223198) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007691) (lf 1004407179635572744) (lf 1007691) (lf 1007691))) (node (node (lf 11476770955) (lf 3195173) (lf 7674638259462424887334) (lf 11476770955)) (node (lf 3959791659) (lf 954868685058244672) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1062972117538930708) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398541) (lf 3424599) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328850567661928462) (lf 684626316653428752) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130305886871693) (lf 7084387493895012302902) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 122607358115888) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910023) (lf 900827137522073616) (lf 1677910023) (lf 1677910023)) (node (lf 34638307680279) (lf 1080958478769815576) (lf 34638307680279) (lf 34638307680279)) (node (lf 696403) (lf 1080973874617188416) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 720657313635139596) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 792724804620124198) (lf 1006706695)) (node (lf 1008911880453030032) (lf 131954483036212) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691372703) (lf 7527136360068471586846) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 1004399483322499084) (lf 1663131) (lf 1663131))) (node (node (lf 5167751181) (lf 3244337) (lf 1098976173398360114) (lf 5167751181)) (node (lf 3020251149) (lf 131954818703432) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874309) (lf 927836089694666796) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 114359947386960) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 3309923) (lf 88520417976457) (lf 88520417976457)) (node (lf 1080969475564863632) (lf 9297933711458680799248) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 44535523139599) (lf 9298059833138968330294) (lf 44535523139599) (lf 44535523139599)) (node (lf 13429720636300764741676) (lf 122609505796152) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6715326495144419672198) (lf 878304192119652376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 7822257240352062128152) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406084) (lf 9298113881832055013440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846348531) (lf 7010528436916257636364) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 1062946279820984368) (lf 13745036271623)) (node (lf 11611185285) (lf 1008906383028650038) (lf 11611185285) (lf 11611185285)) (node (lf 12953460897) (lf 1008893186406088734) (lf 12953460897) (lf 12953460897)) (node (lf 16980353229) (lf 116009215311886) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973579) (lf 3277117) (lf 1140973579) (lf 1140973579)) (node (lf 130303739125925) (lf 1135023662652096547) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 819754096684089396) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 1062965521542905892) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422740499) (lf 3178869) (lf 3422740499) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 7379562399781945344016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 131953610178614) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127393965) (lf 1062972120760156228) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 972865490711134344) (lf 107212585287704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276699) (lf 8265060162915189489688) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023641) (lf 9298113888429124780108) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 1062937482520002574) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1335435) (lf 2023669) (lf 765699907515662356) (lf 1335435)) (node (lf 10551960982613777399830) (lf 1134996726899245086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532525) (lf 7600833264370896437278) (lf 532525) (lf 532525)) (node (lf 14564368585) (lf 131956428750944) (lf 14564368585) (lf 14564368585))) (node (node (lf 10268844169) (lf 3375389) (lf 1071986464424575084) (lf 10268844169)) (node (lf 15637733513) (lf 131953878130746) (lf 15637733513) (lf 15637733513)) (node (lf 125907840344261) (lf 9297978762848117375020) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 950350790772703252) (lf 876647) (lf 876647))) (node (node (lf 927828394321764490) (lf 3457357) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485327) (lf 16107724926) (lf 7449485327) (lf 7449485327)) (node (lf 59928820162629) (lf 1080977172346814516) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 950373881993625642) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 878285499884830736) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 6715326495137909162008) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178579145) (lf 9298113878533520130106) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436235982) (lf 7674611221371986198536) (lf 131957436235982) (lf 131957436235982)))) (node (node (node (lf 9463472261) (lf 1135045111048913082) (lf 7674701299961603538964) (lf 9463472261)) (node (lf 106113677910161) (lf 819754099167117364) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341815) (lf 7600878300367170224158) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 1071979315988381704) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3326245) (lf 7674638261661448142890) (lf 13624270987)) (node (lf 129205167022219) (lf 131954281570368) (lf 129205167022219) (lf 129205167022219)) (node (lf 98531217785703672605851654) (lf 7527172396562072010796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 122606553661476) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3440987) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 6862900443329807499280) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323533) (lf 9297996782744185028662) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1004410480854859824) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563207) (lf 131951059296272) (lf 2080563207) (lf 2080563207)) (node (lf 93696104703966975552176150) (lf 7822230218754297856024) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728707) (lf 7822338327135587500096) (lf 1728707) (lf 1728707)) (node (lf 16175145137) (lf 765699906978791436) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 2617368583) (lf 16980517057) (lf 801734202898137130) (lf 2617368583)) (node (lf 417827) (lf 1135014320561684532) (lf 417827) (lf 417827)) (node (lf 105565935583390) (lf 1080969474288910366) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 950367282910494732) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835723) (lf 3277107) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 1008918479804039244) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 954857687458938924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 129756533358700) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559501) (lf 3309929) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 1080962876279521296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929432590) (lf 7822347328837284118582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 130856044576824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10330428896601853558792) (lf 927848735823216664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 837753102030815256) (lf 35737953542169) (lf 35737953542169)) (node (lf 729159) (lf 1008911878103760960) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 8707655913298387664908) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133852274697) (lf 3178761) (lf 936846589766008882) (lf 40133852274697)) (node (lf 99517413499013) (lf 131953609695286) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 6715425585324827770924) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 1004393985898496014) (lf 1040479) (lf 1040479))) (node (node (lf 5301739535) (lf 3408193) (lf 5301739535) (lf 5301739535)) (node (lf 130304007577741) (lf 116561319805012) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 1080966177230372916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 950352991003951142) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403094675) (lf 3342709) (lf 10403094675) (lf 10403094675)) (node (lf 3825639475) (lf 8265006115321614434320) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412305) (lf 7600923351756606799930) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368015970476) (lf 1099008065611399276) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 221195) (lf 819744752982736926) (lf 221195) (lf 221195)) (node (lf 102816351084699) (lf 1080977170467766296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728663) (lf 131955086573644) (lf 1728663) (lf 1728663)) (node (lf 16443547861) (lf 6493992582353198022670) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139104664330421) (lf 8781415869095107444750) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 900827138461597726) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998013082) (lf 954846692342661144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1630359) (lf 1080987069696442446) (lf 1630359) (lf 1630359))) (node (node (lf 9740205143287027277828) (lf 3244301) (lf 114359947362360) (lf 9740205143287027277828)) (node (lf 10847144912192639614982) (lf 864793387331960867) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1004400582968360974) (lf 1843297) (lf 1843297))) (node (node (lf 5301854223) (lf 3195205) (lf 5301854223) (lf 5301854223)) (node (lf 1062944631225090188) (lf 1135030259721961507) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 7600923348458071916596) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266164902) (lf 1044957720237375526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5704425491) (lf 3391869) (lf 5704425491) (lf 5704425491)) (node (lf 7852171315) (lf 9298077826646756917264) (lf 7852171315) (lf 7852171315)) (node (lf 12396576851988690042896) (lf 864793391492759610) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735147) (lf 720657313366704136) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1089541) (lf 2056315) (lf 1062937482922655764) (lf 1089541)) (node (lf 88521357582479) (lf 864785690750451747) (lf 88521357582479) (lf 88521357582479)) (node (lf 1024045) (lf 774706005782396958) (lf 1024045) (lf 1024045)) (node (lf 15101272217) (lf 116009215262728) (lf 15101272217) (lf 15101272217))) (node (node (lf 1138699) (lf 3359007) (lf 8707655926492527198244) (lf 1138699)) (node (lf 96768164659336) (lf 1135014320964337722) (lf 96768164659336) (lf 96768164659336)) (node (lf 117111747289221) (lf 1080966176693501996) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 950357387842568212) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3211601) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449600043) (lf 5829855753602429288464) (lf 7449600043) (lf 7449600043)) (node (lf 100344237589254090412032012) (lf 954862085505450036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 1062972119015325738) (lf 16175145161) (lf 16175145161))) (node (node (lf 954862087250813074) (lf 819734301515366416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 9297870665461944008728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178546321) (lf 1135039059975962682) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 7674701293364533772296) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074117765) (lf 14020088513050675347548) (lf 792723705108496420) (lf 11074117765)) (node (lf 123708011454617) (lf 918841538447507508) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823216705567) (lf 7084387480700872769566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 122606285062156) (lf 1827019) (lf 1827019))) (node (node (lf 1140957195) (lf 3162411) (lf 8781505956480817807402) (lf 1140957195)) (node (lf 1053944578863022218) (lf 1135014321366990912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 900814491930394668) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 116010289201200) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015053) (lf 3473761) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 6862963493724590800912) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 7822284278442500816950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 1071972721602969648) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 1135014318145765392) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 7084369463003828371480) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 7822347334334842257472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255348851) (lf 1044923083876270092) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 10134610055) (lf 138554573062336) (lf 1062942981286101034) (lf 10134610055)) (node (lf 1351717) (lf 864791194952532022) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 9298086841542593069086) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 1062972117002059788) (lf 761941) (lf 761941))) (node (node (lf 774698310208405636) (lf 3178809) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7315234853) (lf 954876383787122766) (lf 7315234853) (lf 7315234853)) (node (lf 110514274869385) (lf 1135001672554086444) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1004393987374891044) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674566190327676371080) (lf 3260781) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816485367955) (lf 8264961079325340647440) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 1080980471015964726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1044951124778221630) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954929301) (lf 131952335323160) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 8265006119719660945432) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 9298113886230101524552) (lf 974919) (lf 974919)) (node (lf 13724936101522781798452) (lf 9002947933666353479692) (lf 13724936101522781798452) (lf 13724936101522781798452))))) (node (node (node (node (lf 1335429) (lf 8523800679) (lf 8781442890692871716878) (lf 1335429)) (node (lf 837756402512576650) (lf 1008895937332641822) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 483381) (lf 1135039057694261272) (lf 483381) (lf 483381)) (node (lf 6510288981) (lf 1080987070099095636) (lf 6510288981) (lf 6510288981))) (node (node (lf 10268778631) (lf 3522833) (lf 1071961175657136190) (lf 10268778631)) (node (lf 127005875298439) (lf 900827140340645946) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734143692805) (lf 6863008545114027376684) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 950373880114577422) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113809185431687) (lf 3162439) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288686607) (lf 123156242088032) (lf 3288686607) (lf 3288686607)) (node (lf 13758980235) (lf 9298023803242437673012) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 950357389318963242) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5704425477) (lf 3383707) (lf 5704425477) (lf 5704425477)) (node (lf 31339638464533) (lf 1080987065535692816) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 1080976073237823546) (lf 114912858316945) (lf 114912858316945)) (node (lf 13503584176538450182222) (lf 792721504474628104) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 4630585349) (lf 8523833451) (lf 9002749779680795328532) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 918828892922937388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244511) (lf 7822230222052832739358) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 1004396184519131144) (lf 761931) (lf 761931))) (node (node (lf 80396297311661228071944203) (lf 3490079) (lf 8707800041680603316260) (lf 80396297311661228071944203)) (node (lf 127555161342088) (lf 918841539252813888) (lf 127555161342088) (lf 127555161342088)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 950373880517230612) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398543) (lf 3490133) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449403407) (lf 8264825971336519286800) (lf 7449403407) (lf 7449403407)) (node (lf 114912724082885) (lf 1135039059573309492) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742795) (lf 1099000916034355242) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 864780748316999696) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 7084324427007554584600) (lf 34638441930803) (lf 34638441930803)) (node (lf 8855446076609906966672) (lf 7600959383852160712768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194289) (lf 8781587002582412951560) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 13221798021) (lf 14093884496544902398014) (lf 1062939682751217700) (lf 13221798021)) (node (lf 1008911880453079192) (lf 131953475354659) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 950352989259120652) (lf 2056403) (lf 2056403))) (node (node (lf 5167521805) (lf 3457327) (lf 1071953475719856176) (lf 5167521805)) (node (lf 26941055131661) (lf 927851487487967304) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259987013) (lf 918828890439909420) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 122608298491966) (lf 7315693605) (lf 7315693605))) (node (node (lf 97317584773263) (lf 3162467) (lf 97317584773263) (lf 97317584773263)) (node (lf 16174817457) (lf 7600833256674315042832) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 864791192469504054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 936846584598626354) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 10671546503) (lf 10671546503)) (node (lf 1107989974220161190) (lf 9297978751853001097240) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510330671253) (lf 927847084810944576) (lf 121510330671253) (lf 121510330671253)) (node (lf 111830139851395719213236274) (lf 7674584201973245181964) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 96767761121328) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 918841538581725238) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691323553) (lf 954849990877544478) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305037) (lf 1099000914021089292) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891447050372) (lf 3326265) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 113262784921678) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 8264961099116549947444) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 1004399484933111844) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213631667) (lf 1080966174814453776) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 9298167919530025418806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 1071979319612260414) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7969714099905612644488) (lf 1134996726496591896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840811) (lf 8265042148516679974936) (lf 3959840811) (lf 3959840811)) (node (lf 1777875) (lf 131954818138184) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 792721504877281294) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335431) (lf 2023607) (lf 8781505941087655018510) (lf 1335431)) (node (lf 1279072873453092876) (lf 131951999082526) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4362510381) (lf 6715389548831227346974) (lf 4362510381) (lf 4362510381)) (node (lf 6510288921) (lf 131955623444564) (lf 6510288921) (lf 6510288921))) (node (node (lf 9731907717) (lf 3375385) (lf 1071971071261786192) (lf 9731907717)) (node (lf 15637733541) (lf 954870335869190202) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115941660810297348) (lf 7822239236948668891180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 1071979316391034894) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 711647915559436422) (lf 3293515) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449485351) (lf 138554572243011) (lf 7449485351) (lf 7449485351)) (node (lf 8634004080183119200394) (lf 1080976072835170356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 1004407181917274154) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852171285) (lf 1134986279391297552) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573265) (lf 9298086856935755857978) (lf 123709085573265) (lf 123709085573265)) (node (lf 131957436268774) (lf 7674584199774221926408) (lf 131957436268774) (lf 131957436268774)))) (node (node (node (lf 2483200005) (lf 16980598971) (lf 855765297222058004) (lf 2483200005)) (node (lf 88521357598865) (lf 1135001675037114412) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592287) (lf 810734802801426462) (lf 4362592287) (lf 4362592287)) (node (lf 614427) (lf 950373879711924232) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3227941) (lf 8781442903887011250214) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 954870336271843392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 1080969475228434476) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 1071972719723921428) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 3490135) (lf 44533509398537) (lf 44533509398537)) (node (lf 11142328850567259275278) (lf 6346391609265000529936) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 121510062301381) (lf 7822257256844736544822) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960491) (lf 950363986791481392) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691192343) (lf 918841536031588368) (lf 3691192343) (lf 3691192343)) (node (lf 93694038668630720082395158) (lf 9297933715856727310360) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942163) (lf 9298059838636526469184) (lf 942163) (lf 942163)) (node (lf 16175177937) (lf 7010429357724455305228) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2617319431) (lf 2072817) (lf 1062940782262845478) (lf 2617319431)) (node (lf 303139) (lf 1135006070465789987) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 7600923336363444011038) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 122604942196748) (lf 2056347) (lf 2056347))) (node (node (lf 81000834017446539126980612) (lf 3162419) (lf 1062963868517138488) (lf 81000834017446539126980612)) (node (lf 7315234859) (lf 1135017070347386952) (lf 7315234859) (lf 7315234859)) (node (lf 44535120437257) (lf 8265096202707324796972) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 122609506451536) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316510998665) (lf 3342691) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 6715425569931664982032) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 8265060179407863906358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 127558314950712) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1253401) (lf 864780748853870616) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8264979098121896673304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 954868682575216704) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 40133852209159) (lf 3293443) (lf 1071953479075741744) (lf 40133852209159)) (node (lf 15369347237) (lf 1008913531129298998) (lf 15369347237) (lf 15369347237)) (node (lf 106115624206496) (lf 1135039058096914462) (lf 106115624206496) (lf 106115624206496)) (node (lf 1135030266232471756) (lf 122606285078542) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1140973575) (lf 3309885) (lf 1140973575) (lf 1140973575)) (node (lf 130303739125901) (lf 1135023665269669972) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 7084387492795500675124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 1062972118612672548) (lf 16040927463) (lf 16040927463))) (node (node (lf 3422773267) (lf 3195253) (lf 3422773267) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 7527136352371890192400) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 1135007170112225334) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298240007368016167116) (lf 1071972723750453328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 972865490711117960) (lf 878296495940796446) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138001528610995) (lf 1080976070956122136) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777815) (lf 1080987069562224716) (lf 1777815) (lf 1777815)) (node (lf 16980549861) (lf 1071944681774759950) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1597579) (lf 2023657) (lf 792721505279934484) (lf 1597579)) (node (lf 10551960982613777399822) (lf 1134993975838007326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140525) (lf 7822194193255813709854) (lf 8389140525) (lf 8389140525)) (node (lf 1777877) (lf 1135030259856408672) (lf 1777877) (lf 1777877))) (node (node (lf 110511187435657) (lf 3391773) (lf 6494019616045590200356) (lf 110511187435657)) (node (lf 11879620745) (lf 131954483085370) (lf 11879620745) (lf 11879620745)) (node (lf 112713432342661) (lf 819749698637578284) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 950352989795991572) (lf 942183) (lf 942183))) (node (node (lf 927828394321764486) (lf 3359055) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228210727) (lf 138546921832483) (lf 4228210727) (lf 4228210727)) (node (lf 44535388872717) (lf 9298086853637220974644) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 1004417077522071594) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136316053) (lf 711647910458277904) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 6862900447727854010392) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 954865384040333370) (lf 114912724066449) (lf 114912724066449)) (node (lf 131407344877774) (lf 8707628889501600137224) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 10000343173) (lf 2072701) (lf 8781505944386189901844) (lf 10000343173)) (node (lf 123705863954577) (lf 837768497676632116) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576148511) (lf 7822239229252087496734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 1004380791624548364) (lf 1810643) (lf 1810643))) (node (node (lf 11476885643) (lf 3162407) (lf 8707655929791062081578) (lf 11476885643)) (node (lf 837764100167843978) (lf 131954483134528) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 7600959372857044434988) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 116009618112550) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750792) (lf 3318163) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1369129474381414416) (lf 7084261372214724771856) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306960629957) (lf 837769594705231926) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1004417077924724784) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 131954482741264) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 8264952076524132401176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990867) (lf 8265060184905422045248) (lf 1990867) (lf 1990867)) (node (lf 16174948529) (lf 792721504743063564) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 9597689991) (lf 16980385985) (lf 93469226237994) (lf 9597689991)) (node (lf 1351843) (lf 98966986276916) (lf 1351843) (lf 1351843)) (node (lf 105565935550622) (lf 9298023791147809767454) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389402717) (lf 1004410478438940684) (lf 8389402717) (lf 8389402717))) (node (node (lf 95117487743109) (lf 3326259) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702989) (lf 131955086164003) (lf 3288702989) (lf 3288702989)) (node (lf 99135164195684672269221896) (lf 1080987067414741036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 129757338665068) (lf 16443613413) (lf 16443613413))) (node (node (lf 97317584773257) (lf 3342697) (lf 97317584773257) (lf 97317584773257)) (node (lf 92487031319405306755432466) (lf 9297969740255699828752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 1080977172481032246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 130856849883192) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573011789929414664) (lf 954870333587488792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511056563710617616408) (lf 7379562404179991855128) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 974937) (lf 1135039060378615872) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 7674701295563557027852) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 9739988966106397196292) (lf 3211529) (lf 1062947379332612146) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 131954483052598) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 6862999537914772619308) (lf 614467) (lf 614467)) (node (lf 778271) (lf 950352989393338382) (lf 778271) (lf 778271))) (node (node (lf 2080497675) (lf 3440961) (lf 2080497675) (lf 2080497675)) (node (lf 130303739076749) (lf 131956428505123) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 9297996781644673400884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 1004396186532397094) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 1080969473349386256) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1099008066416705644) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 483355) (lf 878301993499017246) (lf 483355) (lf 483355)) (node (lf 138001260109995) (lf 9298086838244058185752) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827015) (lf 1135019264740130892) (lf 1827015) (lf 1827015)) (node (lf 16443547829) (lf 8707601871202370748430) (lf 16443547829) (lf 16443547829)))))))
set_option maxRecDepth 524288 in
private def p38998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ce13b83f307fe0ff415c82bb10e61f4c43a487386f621cc43acfb1071a3e92439c25f21be05fc0258e371c720a3c24286590ba206aa147c6bf004a0a3c35f8025103621be0e983d490db006c15c83768ea3097c37387d3050200341ba46a387163e922a8c30d1f4d08ae7d285511f160e2c149822a8a031cfc16142ed863e1a8c7ce422b85da3e6c11585010ea23e723c7c87511b91d4612f8fa70d470cb4195914a8a0308ac7d3831f1f3508ae2a88f8b0456011c8af422b8ea23ec48a68fad04563e7416b87310dce3e6c12c85511f160bb47d2825f05020e6c7d1817307620fbc1ac88db10e6232464a82b684571d447d8914d0dce3e6c12c85511f160bb47d2825f0f1e0a04150839b1f563e8c0b983b10456029c05d80b51f0a3e0c02e80310a022304437886d11b2001c351835c84573e2c7d1817304b238dc71c82c3057e1ae43a4874507ce0fe47d7835911b221bc4608501065e014c7c280250302181c115856702411e3e7d6825f0016011c02782c31f063ea42a587450a460bac3c78faea29b3e6c3a88fb10dce0bb43dc884922991d467cd875105423eaa3a8c2ed0ea220fc4228fad0dc6454a3a8c6c50dde1d44385516d8902013c37484aea2d3120402786e909611d4636285511f16256c437896312ee1fac3f385c30b8a1a847d48481009e1ba4259851922d21d447d6516b87e61e728b4c54322bd459e4ac870aa2b3260c4634c858dde1c2a2a8c2ed04be012c2a88fad0dc60a0414982a106f60e641cf8f9b1f563e8c7d886c5190a20fc8a9c7b9229b1de439c873f1f5e0c8c7ce4551a29a1542642c7c904ba32147d245518aa23e0c02582ed05263e6c8a98f9d22b2039c8b2c15b1f214566058914ea2a70bb412f90e10aa23e0c05a82c28aa345341758550a29b3e941bd8399073e3e8c7d8884504ba1f243658c8585260a847cd8fab07621f9c4ba886b117e235c280800506b925e600982c28aa3031402582ed1f4a097c14086e90dce3ea47d8852312f1152e2a886410a9525e63a68845071a322c64286750aa10bb616482fb05f20bb47d68f831f3a1cc4055914d22a63ea4374915905260a847cd8fa51f561bbc8af8f8b22ca06ac36184810b86174c7d88845071a1fac4bb897910de21cc4ad89650e1e1d5c2668519095d459612d817102fe3e8c1f783b1056e23244bf837d11b60d628b1c50f0a99458631584fea2bf08547c1515d8452092a8acc2fb1f5a0be47c182ed1f3a02ac1649159199d222649f8888a2b7170c3f5515986f61cc412d8399073e3e8c7d883ef0d9621143e482b7118e21ac4ba87e6a2a70be47c182ed1f3a02ac17d8fad0e62096c16486cd0a46454c8ac8fa307de0adc463886b12c21d5c10a88451f160e7c7d851598732333a8a9c2f91f0600d417d8fad0a461b3423d82ed1f3a453439882c904be0a4c1508f9b1f4a3eac377915310d6239c482896109321d5c10a85c3084210947c583e503ae06b28a9cfad1f061b3423d80ab0e62096c463894f056e1a941f383ef0f863e8c1bb817f199d45360258ccf842a3e2a664c7d306ed32561918faf0f5e0c7c7d380ab1f060be40568f85028e28be1aa896d88de3e423c7ca2f06460cbc7ce8f850f1e02ec15f478f8e8a3ebc3a48e39057a454c3c78f9b229a0cb47d08fa707e63e8c8ac8c9512da333c035878d0ace33228acc3b11f49455e4b2915592fe22da4b6c45722aa045a3c7c7450e92454c15e8faf0e7e3eb439586b1145e01a414891571f4e0c6c7d0829305363e5c7d586cf0dda1d54665896106a20d3c435811b195e25b42a984390f1d455e034845108ae3e94657811708d63e848aac14f1f21454e7d78e390ad633243c68ccea2a30e347d8514f86423e128a6cf9b145e0ce489e8315062e452e7c28faf017645263a282c2a28f1bb438547818cda186c34b477d8efa1aa43c051459116450e4c788a6823f17b445589811269047608e8013023d450605d873f058d44fe38187390f3d44f67cd8fa106163e7289dc6810c46169434b51398d0216ec30d860aa26f03a43378250a2071a0c8815135816a0bbc07344ef89de139430551339e7a3cec3054e599cb2396c305513187e60de435b82c6a25f09941f983770d6e0b02896c747058544ae22f8ef2a2531024893c83b10721afa87ad0f5046a44961038024a247130426182908a031bbc14344fb8a0217cc27d51218902174c37284b2a23f1d0c3a08658a23b18ac0f9510ba216219a88dc62b03e944664a18713931224aa388c7130d321c4288bc2070185445633385c9042e24b44c088a0a227198410b868b2223227c4c48942a21f1414293510d8a2615ba885c60b0cb2205440988350d7d442612f82610559441e0cf81f28bcb17ac2f2884ea20b1a0c25f850b0b1215a2881c4bf0ad9440625f90ff8d0216442b450fd906e212a87dc50b0a8d1e763a282c68f371e74358879aa1f3229c4c78896a1ef18b40fa4927909e07de457894b132d07b60fb85f703d9100e4838985124d10062018657080143d60e58205046943ce3af876f0d7d43c6205841d194943ae33f81f921d543be3b087710d7d43b6104822ea1d710cc87350e98cf2183c32d868ca1cf06fc10e50e58cba160c29350e38cba19e42c186898c2e1a2205bc0b3016e1962870c6bb0d52012c14050df82fe0dd286ec25704d9) (ReplayFast.packedGroup 6 0x46ac22b824b1f2146ae7c891a9845211728d3c7c31f3a46947cd831f1f4e0d047c883211f0a08a422f51a59f4a08ac7cb919f1f060e2417e8fad0d9e1f0c7ce82c904ae09ac39582c904563e5c12b88b31306231c8d282b707ce468a8d2c8b5130a23a47d2822b1f2e0e243588265015a3e1403487e985220eb41e187e8a3471cac1158f9704ae0adc1f591a51f4d467e39587c31f3a0b247d2822b1f2e095c01980ab233e3eb439c8faf0712468c4598983118e0adc19383e706463e9c7cd91a5878644828d1c2c904563e5c8d0c25704d1467e3e1822b018a1d34183515d829e45728cec66d0bb1465e40b915b8c521ca441247c385de3e0c3e18cce92170bbc6678f828fd33e9c23283e11f491f0e7d2822b1f2e095c16482f11f5a1b3c1778f8300660e24138890b116e25fc4b282650f860e747d888450fd2456a898c26507860de489886b300260a428adc84502fe08ac7cb82570d9e00cc7d2838904e222e44b7897b22b606923f4c22b1f2e1b3c005804d1f52148c3ab872b058d1f0e0bf82c905e23eb41778f83121608ac7cb82570d9e00cc7d2838904e222e44b7897b04ca0ddc66486b70f863ec442287e90b8606a400582c6921708ac7cb82570d9e00cc7d2838904e222ec49f890b116e25fc47983e707e63e9c2328429108a08547d88f8b073a05fc0d181a7009a465a8cdc0bb0585466618f8fa6a32f3ea42e1847b0a4612628cac00922e745cc08b5193927e242a8c8c22b05ca3e5a8c7c83f0eee46363538796a31714d42a28658a313130427f42ed85da3e6a8c3c6ef0e1d45fe17282d305ce3e0c7ce8fad016a1cfc8bf5185816a0afa8c0c7310ead45fe17782c4a2e308ac7cb86d30f5e1ee48b8517d898600928b8cfaf1f5a21ae422886aa2df11ec2e28496a2d70c3c7ce512184ca1ac435b8291002a0de27d1c2650026006c14886b306f1235e7d082651f360c5489e831706263e147d78fa7017645aa259c6df04563e5c013803b006e00cc7d48f8b1f0612042e984b291a3095c369839504d521ae39687528d4718743054565809a174c0d545518e0a182a1e4c04d224108ae1e48f9d045645f443a8fa307de45fc11583c922fa21d47d18f9d075a3e9412d86a30aa21a841ad886b11ad15468bf83c922fa0eb42a88fa51f3a096c8b886a30aca0bfc7c180ab056e231c435c86b11ce0f822b2d17f07923e741158fa1061a3e9c2a882730d4623442b28cf691a345fc8b7917d05120a2c11583c910ea3e747d0830f1f0a0c347d3855104e609d413b86a304be114452188d10162460489448d187923e741158fa122de0a5c7d58fad0d8645fc12d91711f0602ac15b88c710d623444b0833f019e1d528bfc22b1f4211ac7d2497d8fce21ee43d897c8aa345bc2a8918522fe3e9a8bed16f07923e741158fa104be45f28c2c3c91f3a08ac1868fa08aa315441158fa11f4a11ac1e48f9d1f460fbc1868fa704f609e48b783c91f3a45c41158fa104be0c441878faf1f0a1c0c0348291230a1594650518588a228b48949183841a460610580248aa308ac7d0916f1f4a11ac1e48f9d22e21a8c12f8c810aa23e8c1f78c7f080211448be455184563e841e48f9d0aa245bc8bfc3c91f3a08ac7d0825f078645f6188830f1f5e45ee7c2870322eb01a4148516f879208ac89e48698d6e1e5a2e6c869000d0f261158fa11f4a11ac1e4917104563e8412f85cd1f4e45d47cd916f002602d405d8f8302d23e140938b49063a3ebc3a2870305821144148516f8b9a3e9c8ba8f9b052e0f248b8822b1f42097c15f82c30e7e1d147d787c1196e114418e88dd1f09291e2808fac91bb01a416186b1052117362e6822b1f4202ec46e45cd84563e842e6874506363eba2e6d16f07933e94351822b1f420bcc1398f8308d60f2405d85cc879308ac7d08fa508d60bcc7c182730d460f242e6cf8502d2049c5ad83191f4e15962398f90879308ac7d082f522ea3e6c14b86a305e609cc2e68fa508d609d413b825f1c6e38e403483c91f5e1f04686831b1f4e291c358829108aa1592523c25f22ea3e6c03486a304e608ac7d08fa508d60bd414b8e391c6e09dc13a82f30b9a0f243e08d0d1f5e0c6c7d382c708a6159608b847302dd0f2603487030e8a1e7414883c90d7e0dbc2b245cd9f063eb42408fa90a96148c52345658d7a20e401283cb841610121e4c0690e060a443ce874507e60fec1fc845107920f2c22b8a43022e048435f802502de15943ed81810c1617340f581aca2eb08ac14182af22ea1d148bcc6f70f521e5a8bbc25907620d6a8bac22b1f420c5c7d7517384523e428b8c2c904563e8412f82df059a0b847c18f9d1f5a02d4280516f84be0b0a8afc4810967150c259453f8a7e14c432c51539306235a8a8c7530d4a25844c1894ea29b1204259514b80de182a484c909225f25bc4bd50e18a3203a264ac98511a525ae7d78f8501761e724abc87b12d522fe4c188be90e71a9443d89568d471a8c7d1837d1f4917362e685d30c1613ec241806b0aca1c0426546a386f608ac7d0825f0d463e2c025817f10e6438414086ab21be21d4161912f01763e9c46ec3191f0921ce7d286a31f160dec12f887321be1f4c8a8487390e608ac43a48d98eee232639d873d0cb121d67ce8fa1227a0c341e18fa690e71a8c7c5817f06f6097c4398cc910e9)) (q (ReplayFast.packedGroup 6 0x16d44744fa1905243a45238f9d92823e6e4c7898c9f0b049410b4e39902e074471bc36107a1333e33e8811086a213a64ac94121d1291e33e8811089a213a517c45703a243b24c3c6170d1925b625f84fe92d726244c3442f8cfe10bc101821c925b033c03e8f80915f18b4457492b930224b2479c6670b6a183c2e5911921d123a62e581e111af24ac4c48898918f08742f5884e916f24ac4c488a8915f08e444fc1c503e121d60e481f08fef1fb43fb86be90d7252c45747e99312227a3e1c8a70f33263c47d4781914e263c44e4737838a43b234dc6810f01154625b84de8967081c117426d807609b2234c6710936175a1c8c0b522910c7e3a2879684d320542a840f1816a039a056c0f111ae02b40788265045609a47d383c322423e8c18f82c71f0a3e741948faf22f20ac218fc2cb05610b1639f80b505ee0b12134c0f11f4209a41868f9c85db325445a4269815a03c47d0826506360c644b540ad9f4a08ac7cb80f11f4209940568fa708d20e2416d8269116a2614474831306360c647cd8faf1f0a1c0c0348291075a0f82165c6fd22e909a67d2822b1f2e0e2425940ad87ce03c47d083f307ee0fd47ce80ad06223eba056cfa504563e5c1c480f11f423e74165846b096622dc4bf88f3085220fc45a898512b622cc4c188c71c6e38e4056872b0e623eb43d1918f04d2462c18040ad81e23e841158f971f3a0b2c1328257056e02b489e887522f509a6395869b0d3a1cc47d687790dae1c2c7d540f19f4a08ac7cb838904563e5c1768f83006603c418f825707220f9c1f991911f3a09a405588b3116e260c4bf88c7110e0adc39587310e6e3eb47d787a70f32146406b8123145d1e668c6877a87231e641c88f9c8f3303c418f8265057e0b0400d80bb0e8a44c47c28faf065e3e6a1c8c2650fd212cc45b897f12ca0bb47c1839122e225b47d8439181e211c418f83551f22053c7c2832106523e6c7d783c322421c0c3cb42ed84ca0bb43f48265063e0bb48c28f9d10d63eb407882650722051c3cc8faf06463e6c1e180690f851e660a380f1063e1e9c517439190d63eb41768391096622cc4c188c701e20c7c1328e391f0a02b41908f9b0786468c1948faf0e061e9c1488799002a01bc1bc85690d5614d43bd486b81e2099443580130162291a435c31f10d603c4667886b05da03c418f826506423e6c19483c31f5e1c0c148800901d60d3422c486b8e6208ac7cb86cf05da0e4425988b712fe259489b42ed81e20c7c7d2822b1f2e095c1f383f31f3a0e2416984b3116622dc4c1897f118e25941768fad0d9e1cc415b80a7015a3e1443591378a321d52667c86b1f090bb671c8e3701e20fdc1fa918b063e0bb2523cf8506520c847d78f9b0e060f0c148486b828e465407542eda2ca03b2078c2ed04563e5c1698f9d05da46447c1831f04ca08ac7cb80b505ce291a076c0ed001603c2176c86b05d925ee0d281d707c925e63d7835485db0bb47d3831f1f4a08ac7cb838908ca32041b08c91089632ea1e3c7030e8a25e414842ed9f4e0c7c7d28265045638e417682ad08ca1fa44358ca1145a0fac7ce82c1057e4484009800b0176110c1e390f5183521b639f82c085db0c7c132829b05d921ae23a8f908fd308ac8bf8f9687233e941158f97071e0e447c5890b1f610c7e1158f970fd23e741788fad0d9e21b47d7825705923e941c482ef1f0600cc13888b712fe259418f886b1f6125b64858cce863f3e943f48f9d05de3e0c18f8465042a3e9c7c583f3121709948d2431f8fa63e943f48f9d04563e5c12b82c907120bc47d686cf05de3e0c0198271116a2614474831f03ae09944bd486d9f4a1fa47ce822b1f2e095c164838905e23eb436782ef1f0600cc13888b5130a23a418f81d704ca1d14485896d1f621f4c43683f31f4e11944bdc2151f1605fc1ce837507c70eb41f1496d84563e5c12b8fa507121b3c0198271116e25fc4b288450ea5242e3f48f9d1f4a08ac7cb825705920e241788fad0d9e0bbc7c1803304e222e44b7897b1c721a843d7896d1f4e11944858fb1108a1f9a485c7e91f3a0bbc7c18fa504563e5c1c482151f223e2c23a839d1a1921b63e987e91f3a0994163886d073a242a4b6c74504ca0fcc16387970f3602ec06087010ad11fa63f48f9b06463ebc1a1834104561fa47cd919906423e141598e371c7246b439c830701623e44114845d022e0fd40049137223d1fa616483430fd21c0c8a78faf06523e123f4c31f03ae0b247d2822b1f2e0e2425988b5130a23a43f488b31306231c1a2834104ca095c14880691f0a02b41928fa706523ebc22c83e7056e1cac3cb47e99f4a08ac7cb8389075a0f0c1ef84651f4d1f0e8a78290863f09944b68f9b063e01a43e18f9d05923e941158f97071212cc45a898511d20d0c3f4914f80d23e941158f97071212cc4598983118e1acc14587031f5e1cdc1938fa7229e006c8b9514f84ca08ac7cb825706f20f9c15b80a722e50c7e4b68f9b063e1f0c7ce8f8506523ebc38183450f2d12ce1158f9704ae12ca4b6c7c31f3a46644b6914e896709ac46882690d9e3ec42598fac92db25b48ae8f90a35b45e415651ab817a158c08b80670c15469e45c842911eb25bc47a51a582fe0e74664519f916a2614474431f8f863e748cf8f83234a3e6c18f8fa7234e0c847c2814712da) (q (ReplayFast.packedGroup 6 0x19f442648558cfa21522afc67b0abd157633d855c8aaf19ec2ab455b8cf6156a137c25704dd224e4a5889290e325fc43848eb92fe23aa48bc985122d24e64c28976920f261448348b5930a22d248ec98512c5246e4b8891c911b25c444647cf93021f3a2f6c9810bd9243e4c4890e90f3262443c49119312246a47cc98f122105e64c78178815f263c05748f1931e23c2466c98f1199224647c8890926f23e44af490d91f22432284c93f0a11221649f8884910324fc44048ed92de23b249ac983126912f64c184bc8b9b260c2e647cf92e61f3a352c9530d4924d64a786a492332554352491792a21a9231dc93d0c75244649c863a921f24ec31d45ed926a17b2449c9370bd9142648b85089123246428444bd921e12f2442c911097905e6448817890f3224c0bc40af910a02ba003c879000d21c64388006850f1bbc12cc259050d49960df821d8cfe0872931c6170d1719e434545d58c3a19c42ea51af838a08ba429c67d10a5466e34091ae89671a1425947378d0a1cda165c26105954506131919a8723098c1c8512d84c64502664c26519911d461cd8750a2470984891510d84c644b27cbc68322191e76131879c8503097c14044ab890212aa258c48109611f6e2df87da830317040c0429184c20a4215fc263057d1a5e34086968baf16ec2eb45db8b76176a28bc4850a2d12b624084ac895f120425745698d0615a2265c48309950b1e13182c68583098c16042c384c60b0a2b5c6830ad5159e34185668adb1a0c2b6456f8d0615ba115c22b1f2d0dde132837686f309941bc437584ca0dd21b8c26506e10dce1328372a1bf099486f5261839243da119c685046508b6342822c845f1a1411742318d0a08c2922c623248947de22b91f6858b098c162525f8c521c8c41242358d0a08d292ec4c10c15496e10d86370ab1496625f859509fd1a2630b867903c6468c34452578a16153291ac5710b3a164c91a8caea4ab1a0c25f860aa4a71f7441252518e12138a927c44b079d49360f881f5032e477a7d2c6851f49492e22b81d107a149262e28f4aa48f48fc65c52458d0219bc2cd8696a4871124648524181e6033c09d523f884a320291ec1f9232924be497898aa39f184427084e3096a179c25b8489109a32c465787830b1a473a4c3c679130d48ee084810d0049229e4c788a723a11a3633c868ca473306c91bc1f923a148d68878cb0a467181c27f5231847628ba917c68104761cda8f5c19f23d548b62258c90a45719fc0d9821c8f331e642365229906a20cc35f52278cae212a48ac9811229240e8d181dc914b240c452498d931e19f44c6884e91b725fc46d522590b232d2911c8310cfa1104408884ea443103c640521f8cc2487641881ff088e3eae7d585e10bbe249a904d2091691463e34284bf0b2a463a8e5c621239547ce418867d23e5486e07080248b9316d42e448e9831623a23e1c67f0f854866326860a9117247c44551ef8cd247ba90bc183236b187c8da52158866483a909c25f0745484602581a490ef001c49f8876a41f19840fc91b18cfe46c28e5c807239545261319148a41b06cc0f045d98b7619cc2ec50e78cfe1134873520b8b6a060c2e55209995e03b406785831f89474633f91d0925f252c497488f9206223a48fc98f123d140641b915c83cb098c28041dd83ca17840ee520791c223ea902c59d0a9546d62dd91b4a40715f433086790a0a4804445888d131e25c448f89470ab2177434545d58b761752900c0cf0aee04f2234c5bb08d146d63fc91b4a3ab184c8ea51cb8b7619cc8e551ff838a1a1411b822d03ea07c4084819523bd47f62c99102919f25c446751fb8b76472a493c67d124d47e60d08199004947de34281d1041208d28fac83123e7111442751f18c0e18141e851ef819e085a8f6c50b0cb147363a6884a879f19e432f882923990f361e68609079d249e493821ca3d707248f4c62103e1479e32186450809479628585b2945f1a1451747c3843a1f0c23651e38ac204727d6c6450c7a3eb28f0c09f2235477e04a8089004947762da84890b8d23864c788e09267263c49985eca3b718e452345d98c421762480c903120147664ca892392e2248a8ebc07d03c5474e0fc867f23a547560c581e0a32b19fc2269194a3a719843468941131e229c8e8c44921cd473e2858566a39b213c7ce868ca397067c2ec51c986c20e928e3c36107a547162df8658a38716642b651c19052291a8dfc5e903bd46f603e81dea35b19f440891aca1db1a1487651bb840a00928cac829232a439a8dcc6150b0a1a2a8dbc6010c1243b622990eca36b19cc2ec49878cc2261a8d9c625233b16ec8ce51b1930e06cc4a6821d1163240c45851af8cde168434b51ad8896213a471c98111c546963308617130e07848d1c9451137260444d5199902a204c35f48c7931e231a8cac1f7148d46462f68897131e24ca3ccc799131944f689e88a6a31f04442b4518d8b7619c42ec51858b7617622eac49b0ba941c6842846b20e145fe2dd85d49293252c4a4517ba1f20782217c1b3085d45d633f80f9044145ce03e84dea2e31fc43ff86bea2cb0d84200515d86c210128a7c62d03e13eae33e8faaa27b263c4a048c78cfa231a89bc68508aa3eb60e8822e9f571a344a0898f118f229c4c688c69f4f18b443a4fa5840e042411648e98c26) (ReplayFast.packedGroup 6 0x6dc0d98c91183628bc65091f519751f169468cb50cb616d45d786170cf2421c03b807303b21a2c4a0894322861c4c2e585c9090e1b448898cad09a2136449990950f8a1c949498c1b10ce20fc8988c91145e328420787e707c221ec477529383f2253c10d80c501e6059a948c50b0acd4a3e659928d83162eba945c831087e249a944d0dd05db0bb419f52878a0a1562942c6370ab14a0e34591190b95421e03b9086a503072c0c0527f81e6156293ed16d07554936334818b23aa1224926527990ee246293bc5a7196d22164428918a4cf1b6c257526391ae077a437c28910dd441e88381e2a48f013c3748280a20f226c4a28690a02714142ab4f4f87320a5c1e94077a0263d3c809816302c2054403b9107175e1a1c33086172372093c4a189451222245444d924721b6077a923c61f175e060c0c4926d190219c44008caf0bb6121c8858cad22da138c38482b0a217169c88551b98cc2498a809d013237144561b083cca027441c8098077175e1a1c30b9263049e25044a2891f122a226c92381df0bd2445486d5247975e441c8099263128a245430b80770c3e060c0c4926d1902190433888010bb6121c87a8cad22da137c1d384b5096e02b4658814b0ad143d605089718e52499c27f407780ee25c47a7c695196925c6883807702c63d3c0a880730c3e2ebc34386610c2e498c1278941128a247c48a889b21ea436c0f089710e4a169c2cc82b1195a32c425b92791902200413d9225104a19143398609101632e411a8cbb08560f3a4b8cbaf0cc2498c4a18caf12221a1c30f91cd221649dc3909227236a19cc4b852278d0e219a912d17f230a0684257510b945228b42ca87291962141488551cd90021fe4923510b8c3e2094302881509fa219c24384a10ce6149491491cca1b72ebc2f481b7192247dc650840f082a320465c88010ce6465c86d8caca1eb441c03b81631e9e2ebc30b866124c6251444d89151282247c343824f0d0a054430f85bb145228b4338859f0b1e168c6568cb1096e436c64881b703c249e4640880122fe121c29c84a50a5e137438488250c121814885922710cd436e30f881723ee32842078c81100245fc81cc825090e1c2426e4f4f80e6187c5d78183031249b464086711002176c65b87250b4e43d203bcbaf234a32d430b807692e349ec8bf407780ee441c80980730c3e2ebc9318941123e489465b872506a225c40ec81b71922205c81c82b1104a012c40087fd050125c665b83510e4a441c03b8687049e2ebc80992631282247c9128945113601cc0f082b112e232b48b68f4f09a2134c86d4f4fa026498c4a0891f0cf2187c93c8c81100245fc41285db0ce6202c40b83991e9d25c630f8971197549ee02684aea4ef187c158916d22fe19cc433522580e6187c5d781830312320440085db196e1c941a882b1197625c48b64077a20e404c0398baf24de32b430c8076a02719ac3309225197101de8dc8baf220e01cc9378cad00f601dc338926d0a32048c5158a270d0e498c1278941123e49d493b81d9036e06c4648911523ee404c65081ff129e02a4438c87101ad49de883926f195a1a1c1279275175e498c4a2889b122a250448f867124da187c0f09279190220048bf848709ba32dc384835124ee0ac293cc3d9081e3244650911523ed49de33c861f10024634412839910ae202c40b8f4f997632e44998c91079e0ebc7a75275896a12dc658811124e7142c2b452718896214a937c49b222549b630f8183031226048c2524d91ae1722883d1b9220e2ebc659818b0cce184c3439263049e25044a2891f1136077c2f481b7192244548fb8ca1082a32e4895c857196d441e5d78cb30cce184c039912b195e49340b191070d1632d42d4c5a9196d441e6578baf1966062c333861312861c4c2e485cb220e12243ee8cad24d718a4394926989fa499e3028824a49b2ebc0c586670c2649342e489290e26450c4a1868b196a08fc60d81f90366496e10e844f197549362438489222632b2895d12b2387168c65b512ba25646e665a91a590c232da895c073175e32cc0c586670c2616d433c868724c6093c4a089430e2617242439113195a134489580c5028a253c0ff8ca123ee32440db89332263204465d512b975e062c309866724c6250c38985c900e6121c8898cad09a22ebc33392631282247c343824f222a05a41a88cb6a22b03cc0888cb10aba1e3465d51138e5213ea883ccb3175e121c2e4818d1902441c15887290db612aa883c27b04f24532438c871110d43d68b682b0931f205c4124989897e13da4c2c801247d260e8d1898693032004640497f807e010c2eb406580ca182a4bbc4a522fd25ce3ee874d108d25c627f84fb24b212d424d8cb1195e14142ba878d0aad25be0e6802492c719ec92d495f8c4249324aac6792349254e34290f492a316d488a494f8cf2444a4a5c685225524fe34191c2927b19e48dc426d8daa09b249dc3f32261237613188dc90db098c43643c784c60f1a33fc621220d087e33f821e8d2319e4348435d84ba0d721adc25d06b50d7e12e835e86b309741ac42b784b60ada24ac47b0929125e23d8496893311ec24c426b84ae09aa138c25704e1156633d85588b9716d42e545c78b6a171a347c6790d1d213e33e884e844719fc111421b8cfe086a110c67f0441214633e8850909b)))) (q (q (ReplayFast.packedGroup 6 0x32e443392db2372250c3898415031a172c6508c8125a6082460d928f25254b4e5d7807716924b4c656807d25264b5c60d52d38fba1c94951862925a64b5460d52dd809212ba497c92f108d224e33e81b71022224c4cb884ca5b715c495180771692197c2c285830afa32b46578cb1097e142c65d856710521e0c34689411f3621344288811089e11146488ca125b328bc60d4921836603ec0ef889b12414b5e33292a3175e1f743f0872510c232d465d868b128225147cd891511364b542fb8629045e32b494a84e2a5ab218465a929b104a10ac304822ea53b164c94e5293975e06cc1bd86650fc24b4c6568861196a32ec34586891f4225141f08915113623bc22784e3126e0f3c407870aa51f19945d78077169201f465692d3175e01dc5a4807d195a1c9c03988610c5232d434589411286247c38985c72526121c2c9859d09fa32c465780fb251d4b4e3ee8861232e32d464892d19f4232ea931d2630b9546fe48a84de89c7138c27085c5237d49d631486070c1213f493a8824831b19940c687e30b954b3e329854ea59b0a2c40d8706a59718743fe84a122fd4b2607e813aa58f03e410d52c58e52499a945c20325154b0e02f80a4a583248c456520b8fba482a95fc82910994af633487e91222085c31b8526a577011407352b98a1a1afa95bc81906ca1f6a95ac63510994ace8a18f9b23b7476c87352a3a34a4a8a958c6bf255f14443c88566a55b08241b091f7080a100441d9140a5571cb4361870d0eaa247648e895aa553082411a52a7807e02928a4c01b034541360e6904c92c702ec8a44921915624844b152a58b9a22ca951c07704a94a8630f91b50ff2060c8bf81df090e17a426f40eb807a03ac00980a4a53f1e34429529d897e15a2947c4b5097e4a3a94dc82510160f3c65d52758fba49d294cc50f0a914a5e25b8558a52b20a45158a2708560f3c428880f101a1e1c48bc70b122e256a949c629222613fc243860524a6171a947d28719614a3602184aca4ff1c8436f8824a4ef1b7c3bc5275890e171a92dc50d0cb125be0e9896ea44321ac1104077996e218403b51c3889e483a88cc1b303f2086a87cd14312821a3286dd1190b8d4256330868d03f21f164a09143043501de65b80770f03215c65c407780ee32d42b88baf0cbe436c3c08073014232b42bc857f196232bc28590990cbe185c91080f30222306c0d981f903be43e410d478180ee32dc1a887250ae22ebc0b7816d018a03cc3e28cb1212a04446568c1b0afe06cc657909903f2085c3c0821aa1eb028487a50db996a197c5d7861700ee15c43e28cb121b632dc3929095195a15fc657850b238601cc0a592218ad61e0c65d88290d1a25044a28f9b113647d642691cd8bd6077a8e1ccb50cbe1f146588077196e1c9484a8cad0afe32bc2858351175e185c2b88a29145a093c08881690ad215ac0708607098e1e0c4a98cbb085620a4428910b9f3a1a3287ac6290e52496286dc077175e32dc3929095195a15fc6579099831632cc338926ca12b028431492588f8b2ebc30b80770ae215e42ba8cad195e0284889926f090e32cc3e285c921231c4c83ec9430d191f1605080770ae249bc94745cfa3b2155a2d4c55d23b221421c0c5c90e26250c3454077870216a403b45ab83960092269c829109d01de5d78cb50c2e0e0403b8a29145a134c8dc8945113616ac039808b012e05340ef81af0366306c7d291bb045916ae65a84d3175e185c8dc8945122a01dc5148a2d0b9e32cc2d581af036e06cc6488c1b145e436c7d28ca1021a10542078cb9190247e48da45ab996a134c2e78cb3175e185c1c091b9128a226c4a189111282247c03b81e10f8a306c8e18caf20fa42448e6861f212a32e4339917f009a12bc42b86a70d521c842d58825022218243028797045a19542b75095995a32bc20a8ca1041242543928599104a32c430484b70a0a49fc1165095907e219a848ccb50cc247348855087845a082422c507d8c3e0e0403b8baf236a32e420a8ca1145e32441ec8c811002176c93b927c8f8b2ebc8dc8941228607e492d45cf975e185c1c091b912861c4c33085cb0fba1724243926b195a12248e18cae89a732d40c18baf0c2e0e048dc818b031225146598c81122a187c93688010ce2176c65b84870e4a169c2cc8351195a45b465882b1096e01cc26f4381a34a0e0225cc07303bd0e0625c8077204a1f146598baf196a185c5148a2d2372251444d83811f22077c04581af036e06cc6488c1b145e3e9465091f924410e065d78cb500ee421c3e28cb3097240948dc8945122a25048a1861f0c2e19e403981d92526306c2e786730ff245fc2699099009a32040d1838102fe41f22e7c077196a2ebc30b84b9210e1f14659902503b246e44a0914300e64a4c60d8945122a187c33c8cb9082a32845178c9107b2320440090f5195a134c2e7909109b2425476ac72510cd134e30f880121ea32b476a917f090e134c49984dd10161c2441244d3995a200430f84d324ea42543909224a09b0d8c0c044b980ee2ebc84381db03063e440508cad012e1f146598cb50c2e187c8da8cb90cbe1a2c4a2891524da06243388c811002176c243916d095e137c271904d0d8212e413588bd126e1c2a898c6e5095d1f1665a87c5251a196c5d786170cf201dc3458941128a3e6c44d81df0bd6) (q (ReplayFast.packedGroup 6 0x113c2228c38887b112421e844b18a14d3e3b58302a69b06cc8bd922aa69701348a6534980fa1a22490c07d12411bee318868c89eb214c7ce868a89d313d4274860a8df31bec37c860aa68f196c2e54bef8c1e184c3088beea67724442955083a676420a4c6c98d0d154cee1c3933aa68b1b8c17f8280a67b044411641e1836e0782841d33d21054d0e24485c8a6831f5c86f533f880a4434200533d8706414299dc39520914ce617b81e4a66f041c73b533586820c22999c2bb0d7d4cc625f859309fd4cb60e4911a976701dc5d9932ca65f06244aa532d90c63362988c18926214cae3b48a26a5df06fc9774bb380ee21945d9498d931a2502994d13d25f506b633a87690a8d069e0d6800d034d4c9e2c180cf129d48e60c589549f0b18a439184f699871bf41484bb380ee216c03b8bb319863e14239818b24714c562d18168a473199c4318cdf19c643a44a184250e26322420a85cb194e1f7498a4cc3976601dc6618f8590c62ed2661cf850cfa062c33385b510c6337c64d90e9036e20444a08943128a255449987131136172c2e481df0fba134491c8cc29f0b218c672493180160292452c1b303f2184c0c5866724c6172c4948931228622947c2821a916f087445b85caa64b1254991c90d000d4c8602380e6a63f02ec01248dd817623721dec47507794ab622a92ac914f229c4a0531d87d210a298dc44f1f554c662078ca8a62f035c44388eb07c14c5640b92d506c220941e69313852e0e8a988c3d903c14c3e874930da5662502985c58d0ad54c262c1858519794c1e021914ca60b121432c5303820e086a980c94921d14bfe0d783d0a5fb121c2a45175889e45d297dc65b0d154be68a1894112794bde89e90e8a5eb07dc429524f9022493a979c82923594bc637b86d90d7d4bbe2249174a5db1d2406082c2a5ab17dc2fa84511c6d4b4610191db8886087a472c8e511c621ac4c991da8a030824280521186c214041d283a302fa4842967c04705014afe36f92938e721afa91ac0fb246a156a945c6370a5548fe07d821aa47301cc0ed909924d50ef64a2889b128223840db81e103c6060c03983a5055e0d5c14183bca34b080c221922a97672ecc5d8861719ad2ece309860f176544ae37084aea1cf081c089822c997307e48734cb783f2087265ac4cb0c1532b60df928a945b4a4c10d498581f2087a03bd1a500ed133e15183aa80ef32dc42b898500ee133c3108cb51972197c8958cad0c2a1a344a09143145a07c40cf923ea2234444346512b930a32dc03b84cf0c421c9c05181ed2236181c30484fd0ba620924c2d12b130932ee05880e6930b261465c4a2da47201da4c2ccb5257e32b430a8cb700ee133c31087251976261451652bf80ee028c65b8727099e4b5433f923ea53712fc2b352958c6a14aa921c56f02a2159a920c9490d1d48b604781c725b5473e28288f8a2cf204c3ed44ad809212b287dc60903e1424632a854c99670124658c6e509612d2607d821e8f0312dc80944cf996e32d42678b490f0132be32d860f0afe12241c04ca1821e0092648d0910b95306e25886e10a992d2603b862d196643a44a187131966196c0c1860f0b961f743928cbb145b209494d88172459227e0348290899f44ac2678cb5196632e403b862d1f4e3244968889e899f32dc42b84ce945703f42ac4a29a59e212a513c58d21f5133e65c8cb5194232b465b8c1b1692161465990e9129a223c4a2891512861c4c4a08f9b0cb6183c33c8077145228b439282510d0a071496d8073011e026465d8829099e473c2e38cb10d8a4a54657924112a5133e342858521d2251448a89411f3619e441491cf105212342478077038a18b42c290e9129a223c4a08f9b1286196c30785b50cf228ac5148a27145a133c94a895301e604ec06392430fba209440588171266213464881c103761bb42e69166a4871c4c10a85ca9963137c25a85e7096e32c42c6850b0ace32ec3c192be983732cc8748941228601dc11b924318354bae89e868aa5d302740f6489f913e306a921c07703f2027492152e7813a07d2972c36f0fb54b8e2f9860703e5490e9218076a5c320442695243a4864b6a96fc7210d7d4b6e31681f2a5af1ba48a652d58c56181c0e284ff0b4e09424a3c923128d4a8e0e281f4a52717a42ac528f8aea404a650ccb5194232ca91cc1c9038a48e46485243835e0724921821c994301dc051865b0c1e1ca434689430e2632840c185cb0b9249d63ee848724d549b621f820324c948d631b821aa41312fc2d75099890e1722650d2752239320639c877a975f018c1544077996e218403b49818fd2085a03bd12b19722ebc03b8b49196a185c96d91b9128a226c9518981195a01f4640841503be32840db92d699032ebc03b8b49196a32b403e928f1966187c65b87252372253444792a3213206249368caf2412320432080cf0b5a200409d88250f5a03cc302856e93032ebc03b8b49196a185c96d91b9128a226c4a18911251e32cc91a92d5195e4b64243842513024a4a91ad28f1966187c65b8cb50cc24a8c03b8b49175e060c84c8189195e482464080cf100248d424385daa5b3033c95e52d5a51e32cc96a85d4a5af06cc96c8c90a5ab4a3c4c28cb2a51f44ac94752d3836607e49635293975e49ac8cb8073192206dc0ef528f975e062c65a86610c2e) (ReplayFast.packedGroup 6 0x1a7c3e587cd000a05d410082591e06501c7428927020e2bbc6b14efb86f63d14367826b117223d445991531e721a043428f4d1df63b24239845f15763c9a77dc6851df53d367a28f390d0a3d347bac3e71df53d3679c837b0d0a10a40fc866110863b247d584731b0e117c5658f27875a358a77dc45d1ca311cc7644d63816a098c1bd86010c060f9c1f98f3107a60e841ac8289008a05c40124c3d84e6192c324842b1ca2101c20283611df6395461e8f3507663c0ca0394291d0a0cc47a44c3d8d061a146b18c3d188a1e347a494271e4750a41544d638d061a142278d63020e3a14a0e8ec89df70bc41778efb1e46113c21b93351a9d3c8e77d8685188a4cd421c8c3a9df71a14225844908623c8a728c2731ca23bec17882ef1e4e3d347ba8437266a361a7bac44f1e9b3c9c3428c5108724cd46234f27888a110c342842d1e474cd46304efb9ca2395405a879d1e923ad61968f03280e0cc47424e5184e61a0c72883031e1a0c9ca058f489d4b095c2ff86010c0617c413691a111a244cc01b8f4d0a860f247524e5192960dec77d8e43117a24dc72883270d9e39bc8a38f229cdf0cb414d8efe9ca30c9c72882fd1e4d390e12b82c904da4684135802d006e1b2436986cf286638ec17e8e5f1c46390ca1a8e6e9c7738ec75a8f7f1eea50d62e984f29df71a0ca158efa8f4f1a0c3d3879aa8673dec17e8e62a85f1a0ca15c7af0f353bee34186851cd63cac1928e971dcf051c08e494b84e63b9ca158eeb12963bbca1786830f521e6a4a5cefb0686252a77dceeb0d061a14a198347069204743cd8e7b06523beaa19ceeb1dde0c0ca1794318d061e843cd542f86223bea4a5ceeb0d061a1408e8e7b064a3bcc4a59417a82e1172a15c2731dce3bac72586830d0a50aca18942f023a39ec75e8475061e3bbaa17c6030be2090c1a381f51dde050ca1754319dd61a043428ebd04a2056c0a28eef285f0c3c73d542b8d021a14a17942a98731a1461c542f9d7a1a04342824d06820554158542d8ec61afaa15c24f1d793b9e1398e4b05de3bbc77394071cf650a418e8efaa8531a0ca094ee785de1a0c3428ee71cf604740a28ebc9dcf3b9c18a8eeea8271d14a0954278d061d1437b879ea84b1eb43cd542383f2198410b54218c921a0430186850c7a17c4425839f08ea507e0f9824ea83b051408e541b92824beaa0bc64b0c92505aa0cc11d1d214f5640093d4a5f7183c97d541786c21022a0ac7fb1095504e381879ea8230c5477f48c58e1a24dc462540f80be0462a06c06907a5502e3d1879aa81300cc8d054078d061a14a02c0bb280701a40905401889e1e347b743b9888a113c60c43b7877217ac1db53ff80de01a42b451578e7e0bc48a050dd8d9e43748ab8754a7fb1bb4364937b21bb00cc86e53fba2da12bc02182b0a7f313b48b6469d8d321a743aa5035a7f240d41c990a8a7f30e141c1902ca7ef189c122919aa7eb1e3442853f3896e15e42ac53f18c3e19cc3fc917ea7df1e4c2628566a7db19c4285858d0eca12942a353eb8226445a279c4f30db6010c25853d58c5a067c8c693d50bb549a63149268a7d318542bc868aa7cf05f405c8024a7cb185434853e397be17545f053e18bba17a4345913d04394f7e0e88455047a08ca9eec995132e248c4a485570bba1a2a9edc621012a06740f753d985820b1c05a8308a7af1c8441253d5902e07249e9c82503e64f4602186db09e612ba9e7c73f0dc60bd43bd40ef85e6011c07753cd82aa05842a453cb801e007407353c9875605fc1bc53c7a78e0b5417290a4a78f3f641698fd0a78b002c00d81a4a787002400a81a4a18b089405c81169fc3007c00880ee9fab3f5486282d51fc13f5616b82eb1fa94a0e3079282a783223c4a653298c1e4ca29dfc0cf02814ef63a282c0a777006c0d553b9808a06aa44fc703113d4ede598858317ed4ed62ad93b38c5e1a2a9d8c72726614ebe0538024a75b197434553ab822a4ea60898024a74f012405880e8a74b02d407453a38096013c2eb530da61a1a329d0c42b241d4cee99d8942a73f1004202820d05854e761328263080228fa4c0c98111514e6e45480cf0cd226029cbd17f272e46129ccd18522fe05fc9cbc04d03454e563218645080d4bd622692f519714e4e2d393918e4e13fa9c7c26905214e36067858102754e2e2638568a713181c0e78569270f144c01244698c3a11a29c2c30f063a41a29c1c31520b148ee02280490bad173e3c684b70a0a173c42a5125a6e648ec9b982330462073c8925381812e022c0125345808e4d129bfc0b102354d262c29348a6fb185c346537b8e1a4de649b88bca6ef194c2a352f7841208c2932c5f70c0e13f2824d2f724c940860d99238821f131c0878568a03740841c2901aa04340841c99048a6eb20441e75373840a072c11747e38fc623ca648c65b19214a061029280a6e3072c876536f910225729b6c1b7265d4dae1028658a6d306dc4aa53678aea4d96282855aa6c7082c1ba53618fb20dd22d5c1cf0b5545ee0c5861303f245ea9afc78d1fed4d7613a802491d3199c0db88e8a6b707e491553598a2e196280dc383203545ee0df917b24c9248625b8920a6af0c0489683088ed71dac1845355a6aa0b6c16982e51fa54d569aa8fcd05aa427a9aac2cd05be3f2a9a9c04b26a31b9c1404c39887a))) (q (ReplayFast.packedGroup 6 0x398639f82650d021a1472f824f013a0a9c15886d70dfa1afc1b283691f460b1a4c5c2ab13153966a188f2285570aac18d8eb485570aac79c498b9d2e3dbc18c8f488ed739641398003018a398472f834306120c0439f82630ed6262c34186811b92377455d83a322e21c6c154828b0e06390ca004e7d8ff60e8a4c5c003018a09cc7308e5f06860c0413183090e7e3964341898b1b9e3a846f187751b8a197473e4ea19cb21a0c4c58dcf000603141398e611cbe0d0c180826306121cfc32f8e7d95960e841d181830fba20048b88dd70e364a0c1588579014236e24c5c003018a09cc7308e5f06860c243a68e590d0239f441f88290cbe219c3d983a305621f7440080a1108e262c4a4868d21d23a4e30a8db09cfb000c06282731cc2397c1a183091cb21a0c7498e7d1b9a21241d14e939cb209cc32d83a30ff620046ea4e7d800603141398e611cbe0d0c1848e5907420e8c0c187dd0ff6398c4008dd50eda4a0c2ba8dc28ed7000c06282731cc2397c1a183090e9a396434186810d0a318462d8c571cfa317c3b58c5c9cfb20a432f8e7d128625ac42387dd074539f634793e921d215c42ba8c5318b23154050926e9cc33964139800305920dec32586490d0a3af4a0488b911da23d47498e7d082a311c2028e43075a398273ece5906f60b2400182731d7a502445c88f51d26105473e86830c96192430086031b0e373c20484051c860f4c08394071ced3a4e76582c906f61a1498e84291d9e0f9c22e4e7d80060dec16482731d7a502445c821311da4654730c3e11d99396632586491cb2397c7308e43080a0d0c73e4e878f921f9a73ec0531cd73ce42358f509cc3180430183d10402396413986010c060e841d183d32852397c1398003018a0b24730830911a2398c3db876d0f660f2473e846b1de23d547ab8e6b1ea539f67778f3f1e823cf4735c4d527f9398e340884910cd3986178834b1879397e340868504a139661398003059218043018ebd1d9a11942358ecf1d92390c1e9820105e250a476f8c3d1dc61cb4726c7bf21ba148476b4e438d0a117a71ec11d1ced38ee764846b1d9938be3308615261938ae32586490c02180c342840507a6117a468c8d11e91388e4148faa92970654127434988ba0f42155c31d062e3a34a038f0484db110c2228c60826f1a1422e40538d0a10e421b842d18a1000e001805304da1a0c34282ab024604ac09b811d284a3a5a155c00300a609b4139834900e60ce44a59429284e0aaa6b1c05704b1252e164800300a609b41bd894b005a468445a88d311a20cfa61ec6490d0218f4a0a886686930ce418183010d061a141a480b10242047403481451d820c2c762426d80a6000c19c82730d061a14136830306020d240588175024238bc034830b1c550d2634182f7227e0d24740830b1cf90d26187941085ef3cac1878e9682eb1a0c342817484db014c001834905ee39ac71186830d0a44fc72683151c7e02ec136434980a6000c19c894b04e60b241bd8309016a095c45988bd116a22fc8a9893711a60d2471e82ef1d2e234418c8f6f0d061a1419f80f901fa315c46ac4731dc523462358f5e869302d4341868528520d2471583151c4a04740a28e2886931e743a286830f3e1baca14942705de0d247848f070d9e1c2a1a4c3e706f60c541898e8d07e63a1c1a48259000a0d621a4c3b11d150bbe341868504db017c09040538006252c164837b00a60d2446a82f71ac630f212bc25704da468413588d1006e1b2436782ee987b02d41bd8317063a30f471d8e251d2a00f4367872d067e09ac09188bd12ae43843aa4e3b8d061a1408e9407028638aa6b1c2f706f60d2416486830d0a0c5c18e8c3d1ac60474719c123067d358e01691a1117a255c34186811d2a1b3c396833f0eaa048c09b85190b5a16bc26687bb0f9a3a4a61ecc3d08d63a2a61ec6830d0a04740a294071d8104de3418685024604dca0c48d580061b0402947cd8d921bb49bd826a8d831a0c3428311062e0c7477f8e8100d202c4090434984ae0b2446a915504da4684135802d006e1b0436486d30d9e0bbc17b83111e363a8479785430ba64d2a177ce3b1ef5014e001833904e60c0418b831d1c9a501c71f4003929609cc164837b0bfe180434086030d0a17c461e80031c8622cc45e88bf12ae1f3417882ef1cce396436780531c9a50a4735872d08e2117c1e183a107460d2428ec7fb10cd0d2673386470c7a1efc3aa8e610a9a14741e48e5e80a70bbc341868500a638fc02e832f1cd6509c3cd8e6306920a1c1d6845e80a70bbc34186850176047409083470696014c22f879b075a39ac37982588f9b000c61e86830d0a1f2c72d8f17285e3dbc1948ee71d191f2e23882018d0a505c22f4003929609cc164837b0d061a1472a800306063c3475288bd126e08047a483291d0a02c4090806906463c0a100c6830d0a50c439c879b227e1e7c7a087a51e061bac364870d1e7e0c8426d8e851c6605d60a1811c800730f472a894b04e60b2417b837b1e8a1b3c13588bb110222cc8a98f390d0a05d40018f751ca21a146238a051e4e117a001c37b0d021a14231845f08ba0eb41f383f31e620d6400180051d920944127812302aa075c03f8e3282eb0dec7a286cf04d622cc8a988bf1e721a0c3428efb08c6117c22e83ad07ce0fcc798835b06b2) (q (ReplayFast.packedGroup 6 0x390c49d8e3b1caa1dac72b8c3d06a2117c10083610742011489a4e579276395471d8e4300aa118c65e83a306c2192c324868508be39bc2034e55927638ec23182a11cae32f472a8ec09caf24ec71d82931c86118c1cd8e2a92973b7c1738ebc9277395c4a586b91c86000c325864912760b0c204493b9cd624ec72184630d0a3b5a72bce6b1276015423180b50401252e4a58e6b1276390c745805508c61a0430186850be2395c0aa81451d9a0094022941e9d9b17fc301868500e20a2422f494b9c86118c32586810c061a141b3894b03013a2e32586491cfb099413184089cdf02d499c4e6b80aa056c72b4e639d9239dc1878ec49cb31b8c3bf4e4388c61a1422e8e42987b398c61e4e5788c6397a72ac6010be221244124e439c861dae3b58ece858b0b8416682c49c87015423186810d0a24ec0ad8250927724ec7354c39a2e22092162cf6b058a3c5a3e3c6850526395a02ac05518721f1c73b8ecf08c618043018685026e117c1b083d3280e08023e3cc3900aa118c3e38e431dfe084c735864b0c921a1472a8399026e1024a038e579cb2117a72ace610401390e745846b1d091f1e2318e5f18720154340814f1d1a1f1c1a88201113e39f44334c3980aa118c3b5893b1cbe053c2328e8a8c8f191c7234979829e0472468c8d11caa0b6c72548d185ca0b7c77747c79cbe057c1098399026e0a4c715445b8f061f02178c6810d0a1b0412842ef8d023b5202ac2f11cde118c02a82ef08b630e44688297065e3c0a22dce5f0d021a1422d42ef88c6397c340868505de116e36086010be2084c1cf882485df39bc2318c39063a2342109c6810c061a142f8941e80ab03cc17880551cde0bbc22d84631cbe1a043428e4312f23bc40198f3505be10ac231800306f61a043428c390f6623444338e63107e0e8c7b086d304e222e489783290fce1fac78987c70cce102c10983f3195632947d58c189c8703cc02a8e6f05de118c72f84630d021a142358e4312f21a143d98e6307460f0c22f4e4388c63c0c1548c39065e2342177c46305de3b6a22dce5708d63952177cc3d1cbe390c17787bb054605a2177cc3d1cbe180434086030d0a17c4791839b073e0f4c22d824f1e360bba721cc3d1cbe1a0430186850be2390c1e182971e121f040b08ecd1e4718042f888249e131a1478d845c9db7118c3428edb08c6397c61e8f0902c21a1422e8463187a3c6c3e0829d1c553c6e324864b081250a47154f0982d21eec1584e6f80aa118c7374e2985ca38a276dc1371daf0d8422f4e6f8d0239bc43383511cbd3b4e385937904dd39be3428e5f1cde0d4422f8c3d1cc639641e183a29cdf397c0af86010be250844248b298542209202ac0551cb6119472b405580aa24ec02a8e6a92f30ac4360c09d049d1a8635088ba80ab118c02a8e5e8d43220403f40559652058c0af812306f625e401986a10d823d9471a8f6900aa136ca048081110222ea360c4630d811a8605484630d0230e43de8867187a208436b883f0066048c001837b1da61b4c13888b3117222ec8ac912f11121f9c06b86a10a32102c15b877b0e7e3cac7378f169da73dc42328f6092f3118c30085f112f20d4461e4b2982be118c34086030d0a17c41728b29197a38a4766c39f283d38a61758ef6997b192431e884b1d812ca623186010be225e63dc8e63104a25e423282a11de525e61508ef085e3118c7238e3b05e23b344bc84651d9d25e600182e505d60b5475e8edf1d8a0a4c43683f31c55191e1728ebc85e325e471d80f31c8e118c3428ecd0c8e11947678201113e1174715829328523af41d18ee310920bc2323c0030c8e1a0431e88671c522ca47608cbd02ce15343ff8801260d3b0630086810be2219c3de88249c531a043df886696531a043dc886692f32ca47718e3b08c6000c4bc4b299c8e2ca417282df1d7a3b24149832f1d812ca672380031c762ca47844cbd9da6391c32385ff0c7a17c43de87b90f7e3b6c27b8edf0a9e3b5c26a852319792ca634086030d0a17c414f81f51c523b340928465166e2d449078b289e13118c0018ebd05e21ee41aa4f078d021a140aa824c91b7236c1ad4eff8296397a61cd4310f5230f221ec0fb1ced014e342843d1872014c6a74e598c02180c1ea83d3113e0802728cde30f1a3732198c3311ced262e342805304da014c3428c4711ab113c6c346c18d0a1b0421c8445089e112c62382f718751b0634286c118c2014c21882f718891b063418437020e373a17bc64b0c924572177c7c102c207ca155c6c105ed000e4c582ab00060314139933506820c0472c82ef11aa11cc73b48d59ca20c7446a4efb80aa0202177d40701760bbc153498b8556000c0628273266a0d0418084771cb2262c730c0bb1cc13b2e0928eb580aa01fa740ceb51d020cc47954eb5864e0c9474b4ea586523dba656c81119593a8631e85f107320e6c8c24e618d061a14a0382a70296503a726c6810d0a048c126493b88ce119479a489f8d0a0fcc22e476b88ca3b32178cedf0e5a393461e42ab8d061a141558343068a397c08e879b1cee3b8c1948ec505e230f2155c76b04e6000c06286830d021a1418483010556397c1278e611cb2027400c801f00460a9c090893b13150aae7648ea106c20fcc76782ab06260c647718ec1113e39da750c68508ba44b476783191ced) (ReplayFast.packedGroup 6 0xe02745c1c51d150cc630d83309d4b0e7c9a94e97905210ec7d54e8d8ada15ac263938693130d8413d827913113a2e11c90ec8d4716ec35145578af212dc2ab4e858c0e17dc39387ad09fd19fe051867e9d03082434288370cea1962739c209045939ae11b81c503ea3e948ef4e678a0a4fca731d07108ca119c8374e61932225ac4234e5f8c3619b48bf4e55890a1ae424186b50b2e3952668c59f19a1396e41e86589caf20c44148aa69cab1e5c2b34e4d8f2e15ba725c78d1639391e2d38cd09c871204241862b09f938fe223884f1c7b17ac10e41ad8b4606b271ac26705ce4f1a719c3f90cb138ae9ec8302916f199c45b4b49888e2d22712c58d03592b6e2b88cc1035a2b3e56d85750afe2b3a56dcadb0af22b320d6c481090a06b2711c65d0aea141499d92fa99a31204241809f0c5613e2660c48109063e1265fc61f0bad32f631685bd0906205c0e4860a993f4ca410e48b7832207e445b4c1d84e60d041584b4f955e122455b498b95ca2b642448afc93130f34144828b2306449c202493b84e60e8a497c10b0a2615a23e5c665125e172a3b5c59313110cc633685d685e3174c25842ef8e364b7a176c10701f22d3a0bac9871f3a488a0afc0030d061a0434282ef05da1f2c3b58c2718423074330857d0d1e25047cd815f10620cc49fa415f85de014c0af87cb08ee0bc400186850ed60bb43418c1d02ea192c3248c19080e398407e8e851c7e04c410a8e2503d239ca3b5c15f0f960bb4091817500060bbc0fc898b0ed624ec330868f1282450c1988f391cb6049c10f493b8f960bb4091800305de1a0c3408685127633424c5c15f00a61f2c23b889f05e124ee198811d01f63a3244fc0a30e520ac23e5c2ed02ea014c0af847302461a0c3428e471d92049c71e42f19c9a0bb60ba82ef02be0bc4198805506f63ce477982ed1cb50bc6178817505de057c02a837b1c8e3af476482ed85da50223d3c1f91f551dae34186810ed61e9c668857b19811e9e2be8585197d1dae341868116a22d3c2bc8b4a8c8f07e471145ff8d1e44f410f44439162266494f43b98c6218e48d842578c6e3eaa0bac15f0d061a1412b81750162500c153425784ae057c00183b907223b2473b831d1dc50ee60af82571cc50aae1558f0d1e920ca4742425784ae0bc6239805284af0bbc029815f08ee095c022844306620154001837b0d021a1479c8e351de600b48d088bb116a22044698e331976093474681d702563ad212bc15f00a611dc1d5825702aa2084158425787560e843e982f100a6057c23b800305de01541bd864b0c921a0430186850be209340eb81f300e600f4073801b016a101c1bc83ad06623d4477983df233e095a178c05310b6057c029847700060bbc1dc8443056250c43d986d70ef21cfc178444383d23c1a1dcc3ab0dbe057c02982ef0006218c3bc873f0e720bc61988f391ede0c4478b42ef82be0b1446880b52672084a162c2c5059a0b6c77542c59dde0b4c786421384260b6c1738f4484273bbc1708ef684030124370915e80a7057c001805500ee014c46882011dde0b4c1738f0d1cde3d12100c15f0006015403b805311a2080416682e11dd639bc77b42018006015416d807680a70b1402982f1042504de35c82c280a70e64177800300aa01dc32586490c02180c2048201026e0f4402983b91e2d0bbe1cf8003088621b417744438c0219241cc839f0fb609ec12f864b0d0a1014177873f0886007c35f8e2b0516117a177c6490c7a212c1778f228887000c0f242c58006015403b815f1d92110c16682e11d8a39bc76f42018006015403b815f0c96192420482010c02180c1e88053058a3ce2221cec905be391a1dcc2d51cb50bde039814082bf1a0c325864902be0bdc215840713160ee41a7879b1d010ee6341868508850bde17b815f0772080423786830d0a39dc221c34d02390ee634186851d1a04740a78ece85ef057c17b8f17285e3a9217bc7cb02bf0154001837b0c921dac0af83b922ae1cfc3d382c1273e0b0c1f382f706d2004c00f80b5088617fc7798e8d1ede396c172832f1e0a0a44353834f0ef2502441f91a68bff057c1dc876b0662000c3d3873f058219249cf83690586007c22180b508ea191a221c2a10bfd0ee60af84750ed63b3c76f833112960bac7238047069a44d2198c0030d0a110c613833105ee0ee2221c003089e110c2248cab05ee327a3e3c39908090cc63428c270896305a0afc76b0006057c44f83910f8e3b3c1988ee28bff1cfc13185ff0c020a4c37187070d7d227e0af876b0c92192c44f8405197a1e9c001873f0586007c1b482630bfe180449d86e305421afc1498706997b000c02a8077187a0e6c65e489f8006015444f807682bf000c02a80770ed6397c0ad815f113f262c1608e5b0e7e0bac7b5415f8006397c0af815b00aa01dc3b582630c961924202836904260e641ce8c3d0e7e0b0c00f889f055a1b5c38d86be913f18042f8829b10491dae342876b08de117444f8e2b0ed611bc44f868508be000c02a807704c60a4c1d18e5f02b630f439f82c3003e1b7c14583510d7e1fd43bc4e3b820e1e3474b4e2999ce1e346694c3d9c52392c1738e668f8f1a0c3428ee68ed71dac23887c68ed711c444f876b074524ee00180550c8e01da3b5c00300aa01dc61e87b912950156342846300aa))))) (q (q (q (ReplayFast.packedGroup 6 0x7c24181170ad14a1648f914301f6088410f85e925094f66341850b0b1a4f649485499867a2da2311c5750c4549960519264a92f04043c49278a5bf03e496f4f238b2a3c8a932c62b24ca07caa4ac5991d19524e13983a0a1f343e48ed54918a1e030a982c5bd2609438687089409b5f2dd42be8daea917522c6da548f8a9e152c28585b0a91b16142bc8b78869307241a4548b8b0a2dfa902c769240952261b681809e13099478454878a1615aaa42c7751095520e32d85c6a903142c9ec856ea8ff15f46af547d81464472a3dc07303e54c2e285930aa5af16ec341850b0b1a4fbc96b51ed8d0647b2253c4a70bad51e6341850b0b1a4fbc51387650eb64712883c58500fa441aa3bc1830b7151d6483895aa46b03ec91a85e90ab9476e10191daa8e7142ca38c589253551be03e813ea76701cc98e4559915a450c491894127661562a36c68327de471296bd3ed25ad51ae2c6850b27de1a0c25f92af238a1d9424e8a26a38b1afc89391c4a8d318cc3454a2d8a0a03ec51653b5915a450c49189412769476e07c91da927f131449f54678c6a155a8dfc579237e4fa2453c8a70d1551962088d80a22319848889422a8c71314305546183ee088a7a8c65d1ea1198e4188662a8bf1e2c93c545d882201daa2dc18b0b9550be3ba80e3285d516600780210345515e40390fca8ab146c33154538af2372a8a6c6e1229951460bf944f809606aaa26c45f1cc5512e2448adc85e30134178506d88d641b2898c5d722624612a24c4b727ca250448f928ea88f4adc879884aa6bf04843cf810726bd3b7e0ca8ede80a318ac0ce805087af099413083d68f9b0b6c3e654458fe64b92a21c27d0601510620c8bc0a87f0d0c0b6543d84ca098c200539f8b3e4e7a99dc1b3267550ee3b6834b061150e6341850b27da4fbc8938659286f043c8c15435889e087aa19c6e10dbe45faa18c0450349249649288b1043550be1398343061150a630285f50e4e4552939c58f24e5509e0df8222a84325249f4541f8d761de2a0ec4a70a9146c632f91b09e0f197c783541980be0092a0bc1b3037e2f3a904cd8d2412364276fc20b1dbd306e60d8548a82b0cf45c95411813a0d0c0fa82b1054e071c661540f8132066c0f644ad8a7612b23e1c433037e1f0aa05c03f0349502649a8974a80f022406f816aa807168c2a5540188be479a421c843121d3d260798f48a7fb168c0b553eb814205ba91dc069022d0146251897f24764e8c02847818ae61e029ecc5f90cb14f2624d84faa73f038c0b74ecd8cde162c7669290a70f0cf45ae537b8b161a5a9bcc5a50d354d968c18658a37f46fc4a25353816205ba9a5c65f0d194d0e0838e66a67707e421b821ca50f15d4943533984e60ac299ac0a32761497640d925ca6531b84255531d839207ca402c8050fea1afa941c273250549be8b6926f095d4c465ea929517611d263a48516a60f15dc88752df867a04f296bd1270cb14a561b0893aa5070d1418446238bce404a2c8c623097e164427c517d890645f2937c6e1060545ce2c09172a4cf450c8d252098912367247fc8ff08d9481e0c184b8a34f1c9c3e04f8584e60d0c7c2519f8a0a198a8cec43b086635c276bc4091dae101a8afc8030ee2212a8aec5952205455605084fe87270e4c856513f85221314381856e9ed31a9c7b44e5b8d7a1ae42428e5aa2670a9c16582b09c9b1ad424186b9090a3932897c56f0f5a15a2896c4491ae143ee02f8116a1c33e6c42950dd809e4b5a86dc8e5089a0eea844c18320e309cc1d5506fa7920e8a802c17f06ed3ffe5d7809305613e7630d919d22620cc27c2c08b05120a9a296c25f04c60c02294c5290c5e14b27bfc5f50bee0f4a7bdc3f306053dd613993348e7b1cf4370865910761dda7b8c4eb24cd3dbe139893b1ed70fcc180473d8dc21cf43bb4f698d621dda7b2c73f058d3d863e8883c8987130c04984fc9ebf03ec2ac4f57a112409c0ed8f929e270aa478982b09eab1b94024914c8be317c432c4f538d561adc3bb4f518a0a15d43c693dd10a53d3626184fe9e9301cc0b64f458aea4eb27a0c6e3050132860858ca09e7f0ae42034f3d8ae23a3279cc5990ad51a8e34184bf0d452ebe5d782b09aab355403e8b6a9e6b0f0c1544f318eba1afa5d7cbaf01491d3e3a780d10a553cbe2ba8dca9e5729ec53f80249e4f13f490484fa9e4712fc4974f1b8afe122486d868a9e2f15ac2b784bf0b653c4e03182909e1b160c9d64f0984be0e82783d20d23464df2782c639043d3c0e004800b022d3bfe311859112d93bde96085589de711b490383ba8c6318c494a4ef19036131489c4eefa14e0b4c85f4eeb9ffe0b4c8024ee784e60a9a771c4830b7a182a06fc0d901be009276fc3670303070c0c04edb8bea43ea3c7c26504c20f4a352c5fb0b7e0ddc1e946638b6a198c48740878f1e1a92042c0850002021a767c85323b24d924ffc1c925cd27f64fe89ff0049287650e8a2100493b362f986969d93165c34b85f30bee15a432a822c9d8b198c9a14891839e05ec01242e985d2437243cc66126191f3e0db93108b73196c94145b78b7221e20bcc5b902f114262db87ce88ff11fc28444bd88fe224223ec47d09790bc637282f09d8320a46674ebd8a264faa077c0b501dd3ad605d82be8a03115c280418d8c2606321c0c60f0cb6) (ReplayFast.packedGroup 6 0x556409182c9262d556607980c502d212246a98595295d555e1a3865b0cf208f43318d3b08a611da331c7e9090e07fc20a82171ae603145148d591aea146c3314a298cea1dd451455558c5213fa2b0c5610f35554e13282610799554634f8258aa9f19c424d85469dab3b54412528b819e4a2c4a7554d8146446aaa5c1c3032a453aaa4d355060201da481c9030d19551e1b08451222a0e8caa2c29308ed550e09281de8f8707e43e15541802e007408d553f8a1e046a0f7c03d03dd54f605e811aa767071c032534d8f7e0d5209cc0cf23de04e40c193b29c73115c71c502d8c4e09144ff48b78c2606cc0fc8191269a0e3445b447f842e47bc063847e872f081c1164393a05a0e5c1c950a9872a42a2a9dc387070554e601291831e7d54de3c8929aaa6b19d43ba90fca2cf1afc89387f106d2459a4bcc22912f151d601586c509b2171424b94750e1d54ce0e2823b1ce554c648f8f9b2026179c426552f902e0f429bdc1c907a12e36337937a97170ae40124b7b971a2e2c5bd552d9f4e498401f81aaaa571a9c37e9529901220925c5c86317154f9e9f38232aa4f06ac0f955258c5612fc39480a309fd2e365c588571719548e2f3855eaa43496c35f54878b16521a71bc8171c6d2e362108b8caa3f53ec4a0551d857645c2a8dc1c70122446a465c87711954eb62fe85ef03e546fe2c68a27255e4fbc3b2c7650d7d44c630a84b7237d25fe4bf913081bb03740728024911715d49d6888b12815176205945c92131b4448455198db612c2255c4eb095524262e2916f12121faa830c3e907de4182a8bc731056d4e0e3b6854aa10f421c22f5055a0aa41dc9c18ff6a0ab545c18e832f20a9545e7f783171fd53fd61978ff4aa2b039c059822ca78f102c2108ca89f974f1c17582d71f95064e0b98192aa271b24137435d87620d720f0c3db03c1475e30c91d6aa2318ac8be8025012213e27e8c1110b323f42a87c05f26fd4f86102822c945b247c8a181f914593b262cb8ec89def041c21b821f27c23bdaa86c1c7046e0434116550b813e18ac338849b08d2167c02884f9032e45f406d9298a1b7204486d5509aa123c9c2d952dd8dca4b721cec39d21bd542631486250b65541e00a801b0235541613a81aa8f8b07e43e2868eaa071984a1187e912861a3aa80c42519e117fe0fc85fea27708fc89d40d18b060344a7fd1cf29fb4f0409e435d917e454c6b1869f06b94f9e31691fb83ea07c402f803f27cd43562e085bb03553f460e28fa5045a05b410291de9f9b3f447e650ad8bc217a427041d98c3217a40ec84e0a15718848fd498988a226221c1c38321560e2486a438386fa0e0c85654fb923e3e6ca6f46239f36247c3c686231099131e2b3856b098e045aa7cc0a901ad3f4616d82e705ca3f727e6cfd105c20bac7e64fd1a14e0b7c7e84cb584d232d2900c811077d473e32e85830d1d222e33d865d239d156e282857701fa156c4459200a9ef05f40d154f58b7616fc4044eff8e52028c77f546f8b0a51baa79c59d093e151c2a487b3007a13eaa6fc55d0ab6179c95a4ec982223b2411f86410c8a15a4303822ca46b0c5c23649258afa48d44a094df12490886110821f0bd217ac31b86390abe476442a5469928251a2a78c0290d86148c26c8494a9df048c81dd48b1bb140b681d8395205947fe8ff82051cd5450639f9140a9db090c4ff54eb83ea0a6423b54e98cc21a32a41c43b2905534e53394898392205c3c754839f36450ca6954698442087c2f09468a46b247c8a19234a76b22b49da89230bba1572492c68f0d2218bc49254298cbe1a3a942c57d0c674a144a0863292ef1ff430f89769d9308fc76453478c1e4d1a105c20b29114e263079482a5cb169ca14512190324b92762c6111d893e8e1e183f31f46448416352a18ce64a82271c61909c5262612f89889d2f197c74b45cf8ae6173a931c1cb27114936309924c9693184c9314559888e080c07d857d16924f842ac54db8c2a161407d94daa9cf1fe42ea54e580e6538e39484fca9c30e6c3e98808a9872504782c44f1e0938fe1018f9b228620c471f54a7887643a43c694c2a7b3142c41b8e7d27b151b6381831ea7b31da42c693d928f2212c372946ca58306fca5351758afa5354a0d4f05a2863c148ba4f5f886610ec6b5463381f615f4a6786910c6618bc2ee821f25823d7a492c5e112493c1607c8f04a9bf18cc347492581f624942ad54dda56652faa6dc4b70ab153660c188f28e3f1c7c41254d789e6010c25886e51049231e21d88c6a9ab15f494254d3843e088431c85e4a9a316149f254cf8afa1a3c9428940a99b1eec3d9854aa9971db42ce854ca993130427b54c787ba0f646a654c585de0ab2a61c9412983450c7cd885110a618e471e51759f36450c22785e522e952fe4a0868ea97b0bbc15854bb8dbe2022a5cc36d07a152de41c883b05de449c40a8824a96b1214240854ea9671c9415854ad889e52b2a58c5c10b7e0dd2a57c1071abd5026a0487e6a95b20a49fa9221132e17844a4934aa4434fd44cb8107244152ae039926aa8a7514c6da54a9929221ac9be86332455249e30b81b3089a204498683b90c66249aa53c811124d529630f918ca9471c8c27d4f078c2e3c1a920d241132d52869778d74a93f1f7c3f08918a93b113c9fa53d990761e449ec549b8032)) (q (ReplayFast.packedGroup 6 0x1e3484e85390e7955862dd868514f629fc20584210832107469d8d7319e2326c10490fd106e54d43b08659017a145c08a91f8a60f21946a5517380b62f3425a84bf1aa618648b945519146246c450891500b62f349508d590baa354c30c807d0af61542950c669019e4c1a1e4c3c90cc72194ac38d4a87932da46b683c91ace4a845b48d6d2aee198c69d805b179a062c33086170d16251444d89430e26095473981af0c125582950d5771ace198c69d805b179a062c1c084870cc2185c345894511361f7422992a9035e077c90bc07300fa49ac6a9466380b62f340c586610c2e1a2c4a1867903fe253c066866319350f266b68b692aee016c5e686610c2e1a2c4a2889b122a1f741e48d3b23ca35642ea8d5300fa4a8420a8d72a3cb016c5e686610c2e1a2c4a187e903fe10548f792171ae50f266ba91e51a96114c9548209079155ae4148622a92f35642ea8d52a8bf47e48c244eb8ce619621e4c6090c0e06bc2fb85bb0fba29ec53f88252ad6525c37b945f0ad20f2433891ed12ee449a1e4c05b179a16cc1e484eb0bb5517e02d945f179955ae6b68b692aee016c5e686610c2e1a2c4a0958b1abd525e02d8bcd0ade517e320850b079246128f2c05b0fba118c12a840b1a7639cc2fb8609083233c4210841d1ae6326c9eb915b0ce654d49124f2788c6219a74bc1f91d2d016eac2805b118f106467841eb8412071411b822e81a721646b6405b80b656246b6405b81a615c4ac28d750cc21a3c4a08943129a247c7cd8713111e016c0799483188207ac5b488c71a765264ab5813c918f102cac241eb81e604446af878d29bd016eac28d7503d62da44638d3b03de310421d81f900b63a5c6b948c79aea198406985710d1e250453d8a7f1c7e525a02dd1cb1ace07ac5b48d752b0a198406985710d1e250c3898941228629f453c81ef188207e4a4188c7043a530402d882f105a06bc0dc85e102c23c9c0c192da9e4f183c33088f32222172401a80a90da2517a2f0c62d25cd07be0e282371ce507aeac2866101a615c434789430e2624443438055024607bc62081c523ca472c2f08d670306183c479840b0b921f7469d84871ce620dc0f581e9083a326ca9a8d590b664a2c793874d103e13a431f884aa3cb561423192268bc35614ab781ef18820714091958501a6526420e8c9b0bc245163fd95348bc3048c33085710d1e253444786871ab216cc9df8073223907be0918d752b0a198406985710d1e250c38987e91282450c3438463043210ec0fc94d5043a0944a608e971abe06bc2f087831ae6472c6b381ef030607c42f9862b23ca15ba0f7d5851aea07e474b8d730cc223cc88891ef0b921f7406280cd1ab2121c5148c9a81a756142318d7514f629fcac48d6d0cc2034c5b4958d1882094421d81f9243e533c7d58e971a76357c4138d731dbe472c6b390e91282250c8a1948329821c4c10e80f30f0645140d795770ada3a347e285f3033607baabbd5770b0a354aac6d58d01a62da4ac295891ada56442c285831aa63564a399593128243a42108d6729ce35caac9c7832b0a35d421c862d1f36214442988311052202c69d8d730ff619d441290fd0ebe45e2ac8d5851aea10e406994992b1a18b40e28b692b1235b43308a7b14fe1a3c4a08943129a3e6c389888f0816108469d8d731dbe472c41b8d670c1e4514ab3814101e601cc0f981830336253c74686392b1f1e0c428558d81a62da4ac48d6d1aea19846af947f0d1e2504ac5c78d295f03f4a7d40d394f629fc06994979882095e31691fe81a75614ac48d6d1aea07e490f8e971a7635cc06987fb2a6a107464d40d39ab207e4ac295891ada35d474b8d732396359c8748943087625048a18cb7037a06e40d794c10f06520c0798911243e34ec76f86611f5620b4417863514f629f453f8a790ff652bc87e874d04ae034c7118e8d1abe15d4a4b84910a49388e3168095033607ca12bd5851aea10ec0fc8e971ae6472c6b390e91282450c65b81af290603cc4a18911243e34ec76f866104ae388c2bf8095033644746a954af81e619042b594aeab135614ac3c42110b235caac2cd4b2ae621946b65583830603148885581813207caabfc0f9286955f640090aaaaf7539c9f891b51ab255e6243818325b155de2c1947f220a3562abac62d1cd555ce6a586612ae635d442d8d731052105469d8e8b26363102331c7130b9617243ee8662aae707e40ff8c411d1634eaab8c18323dd55be2058d3aaadb13cc412556b819a033c64d8d590842106410a8d7319e254d48e587dd268e359aab4c07325b5559ea7e868ea28b031406680cf193635643ba86750a96212c24387dd271126164c2914525bd55962108d4aaac702740f94985886e2612068c0f301a13cf621c8f509c4743a44a094c10f06250c488865b14f629fc71182571e7a357a12bc52b0c62095aab0c1df0b9601f43ee915b1aa5557e3128696aabb121ca5548ff913623faaadc2032361438e3149254879335b46ac8b6921c6251444d86170306077c039807d1aa618a48ad872907923c9aaabc6610caa463c6af95570d19556610b8415018a10446b9854d0eea326aaabc2091a7625047cd8d75262f11143c6883110a941f632d861720fa17143f487dd2aae3104a1181b3006a0d1c231861729d2255484a8945071a02a444d81df00e6) (q (ReplayFast.packedGroup 6 0x253444789451136245430b807d03be07740d785e9036206d40ec92a909be1b1c0798499293114a6094805b179a35b433086172372250c389945b1ace04fc6ac874f0a521cf23a7c12900b62f346b686610c2e46e44a1871328b620046b3473d8252016c5e68d6d0cc2185c8dc89430e26516c6b3813f1ab219c44a2889b122a2da42ea8d5300fa077c2f484df090e164630f917e8933032c06385cd120a1262294c18309172004a524271827e3564094805b179a35b433086172372250c389945b1ace352c20c8cf11a9619c4210840b083a35cc69d8c9b0eea515a0c2c05b179a35b48dc894122862da49698c40827f016c5e68d6d237225048a18b6925a604a402d8bcd1ada198430b91b912861c4ca2d8d67030a2da4abd813f0252016c5e68d6d0cc2185c8dc89430e26516c6b3822b9ae62004a804185988204fc28c805b179a35b48dc894d111e2da453e8a791aa616cc03e938d0a52009c2c880ed25ba00f402282c91f5208ac7c5848b0312061407a80f7254a09c22c8cc4100b62f346b691b9129a223c5b48d5300fa4efc9c685190b66033c09486610c2e250c389945b1ace3f1412a91e51a76114c18c8fde8a532da406785190b66016c5e68d6d237225344478d5300fa4e349df852901e604a4330861712861c4ca2d8d6714f629fc07485ab1f8a09548f28d3b08a64aa2294cb6900b62f346a9807d0026002c0528f83016a45aa09fcb69019e14646b6812900b62f3409f8c410a52354c2d9807d1fce3ec401e80a50aa3004c07445298252016c5e686610c2e46e44a1871328b6359c5b4861d0a5235cc33991852af245fa294c12900b62f3433086172372250c389945b1ace18745b480cf0a3224443f48a7b14fe105469d82090a5218dc872874f0a56121c64d874d0bb645fc32184212a02352c0d08453272a1f1c15c889101d243b423a83088a53033c20a8d3b0412187453d8a7f23de109c0c184212a02326c8c285db1a96190c24384a308a6101c202910f05720d9c6af85ab1e560454954413f96d2016c5e68d6d237225048a192d28253016c5e68b690fba04fc62081b303f204a439e807d1aa615446b68661237225044a191430fd2244491f821b1abe03cc09291050482085c6ac8d67030618748c285db0ce6121c6b988450a5115465b4805b179a1cf403e8d5300e604a409f8c410fba15446ac91f5248915460fc805b179a033c2a88d670316184c4a88241090e22742c88a2d1abd1546067866903f2016c5e681b31cbe46cc243818325b247bc45488a30aa2086c48d8d5f01e6149c28191008e7b04a409f8c4103f2016c5e681b30fba2da44b88d670e7a356433480cf242e397c8d9848703064b648f788a91226226445185510436077c48d8d5f01e6186429391731aa6140c87f521796d21cf46ac8669025204fc62081f900b62f340d98d6d049a46e43448941129a450c447922b277e10ac232833908ee352a39ecb69027e310409489711ace016c5e681b30fba17546a98619242e077c0c1873ca42f2da409f8c4103f2016c5e681b3112e450c963497183f2016c5e681b30cce062c30981df112e226444d91430fd21c4c4a2923f048247bc2e491b91abe03146ac84871ada142c337858b0a9104a609f8c4103f2016c5e681b30fba2da44b892171ace062c30981df112e22648a187e9043604a4120521796d21f7409f857100b6525c6b6861b0cda1a5c8fac865049525c60fc805b179a06cc03e8133025a354c10d88a90fd209046b394970baa35b46ac957123650906333818b042d04fe3ee8b6900b62f3409f8571048201cc03e8d530c5225c28e6c7292aa90f2633387e90e26085c2e481fb03fa1b449924241827e016c5e682411ace184c0c5866707921f745b492171a9647d46b991cd10be35b28e6cd750ae216142c1947f1aa63564285929b0cea1e0c8e68d3b0412114c41b840710961dd44b151cd80b62f340ff95591062111444e88a11f36226c8e68854a3eb016c5e68613031621946b68d75105215c402d8bcd0b0a160ca3f934b1aa635642858941128a4a6c7cd889b0f0647d290bd217084235ca90bd56f08c604fc02d8bcd0482359c0c583c916d221646b682550b0651fc6ac8113022a142c74085c11d32389c01f8f2a827f04fc6b69307027e561c6b6413f80b62f341208d670c26062c1e480f316d229f453c92fb07022534368888f25163564a4c80c5019a326c02d8bcd25f625344478945113625047cd818b0702121c30986670fba28a46b98d751052485c0ef813f0bd6263418d884ca42f016c90b8bcca93304ec4a7807900fa01d40fd81fd26494a2e02d8bcd16d209046b392fb129a223c4a189110316184c33383c901e6033c945813d108a35cca4c932390b6352a120c3c901e61f745b482411ada4c8ca4bc5850b06525a991c05b179a185c2e187dd14fa29e48dc8943128a253448a889b111e55846ac80cf027a04ec19d807900fa01d464d9323030606248388cf0a64724443f4866125164b648f786cb092e07ec0fe9322aac3170c3ee805b179a29f453c85190baa1cf46a9818300fa04ec0ee81df0196031c2f481b1036a076400384df0d8a243424c473d8fba5292120c5bb07921a143ee8a7b14fe19b472f91b3009a55846a5824110be1a6c6ba8d73082a211469d820921da16ac2b081131abe) (ReplayFast.packedGroup 6 0x204465c81bf089a22a445587e911c6508c1c2838b077529ee33a932a92e316342a548c78cca231a1cec7d30739257607d94db29aa51a2453c66103f2229a4adc0f91689256612192e69237027412841d58032008c0ea8ee2918f18442e548c58c2e1f3a44ac67125ad1fae2c9929a8e1f468c0f0455b867a0b663c6855a85a30f9c1bc41938c4245fa0b9c2d720be05cc8318193099a0b64822874d05920b8482d829f05263e34829802f00ae1c3c1688ea507360dec4ad470f85b24114170905b02e60a7c93581928e1b00e48b7417385b241140b98f8d053e231a0b9d05f05b2411402782c90dd20a041bd8193099a1c348358ea50736407482e802b03b60b840b9905b0526414c02b89588e1b0b64822870d20a60a4c463470d8d960b648228193099a015c386901d0056076c0418883126e0b8482d82a1230e41921aec17306b91c3636582d9208a0b2402786e90502064c266839920ba0b841d8905b0542419437788c5050d064e16c904505921c347c688c705420a4c832905320be1b0c377870f20c61ba402784b10502170c1bd819320d622541cc905d108a0ec43f58d63117e25d244ac04f05921ba41408193096252948b6419386f6013c37484b10b860bc41cd901d20ba00ac0ed817303260d7444a470f918e0b6482282a120ca0a4c82986ef0e1a3e3402b905f059200bc26c891b06f61c3c8358ea50736256e80e905d03b605cc4acc08306ba21f2387c37b09b21b0c42294750e1e40744ad839912723a1c82e491b8e9a0b64822870d118e0a8483286c30526414c3778f8d09b200bc02b905f05a241ac1c688450e1e34544ac895d10b622fc4408d03050e0f6c041470d8e1a231e170905a8e1b0b6414f904485b31d344c142d185923a943739351259e009c027804105a2231c4b882a105260b6483390272126246c84d8f5720ae096c055847b0dde015c041887d117e17346b18173075a1d4483f42d985b24074831906520be414c26c94f103b6015c486888301050b467da82d11f923f0c7c082a105261b347e38fbb1f821364377805703b6020c44189370e19244e4898fbd05ae3f2253cd04505ae413a4c1c2e705a6419a4b8cf9305b23e324a8c6b71011246e84d84d92125244e17582d520cd241616480ec918f231c17182d920b5231e83382cf20e90b467df8fc905a23ef2451c3dd265d224625f876b0d464abc25091988f8f08fc517474f8876530239ec4b70b511b1e12a8251038a4aa2331c43307b645ea30dc5ab0c1517a625b857b0ab916a63c685a88a5320c442845258f1a0f26a8f92fa84e318d4a9141dd9022034a0ecc833256d034e9f4878d1282247c7cd92b50aad03260c585c880b703240c181d900b62f340c591b51acd03260ec80d300b62f340ee8d4b04e234ec6ba81291882082406488c6825310ec90740c983b203246b381dd04e234ec9f88487236a0684403867321fa1d346a5805500b62f344c38943122220dc2dd86610252196429f85031ab244ac292857521ea357a138c1dd0816352a064c05b179a260c02d8bcd019225144c340c980b62f3430b8661025224ac2e484870192357c13881df00e60f246a984bf0b2a137e31484f88793198402d8bcd0c2e172424381d9025229ec53f8ec509ae35648dc86750b1e142c4a1810f0a921fa406280e101b6085ca11802503fe31042e08e811a7509c6341866100b62f3430b85c9090e07640948a7b14fe06cc620811104e2354c7628d590cea163c285856b0ad2043c2a485470e0217e407080db0ede48a48dd865884e304a402d8bcd0366310408885eb035e185c2ca91032aae1e0c11a842b1aea08ae8708986819303246a581dd90b60762064cd750456354c330805b179a185c49585c9090e4d1c3ee80c92956077a064c05b179a261c4a187e912823e6c330861712561724064802f006a240c120863908ca1792064c05b179a06d40d8894312564d1c33086170b92121c6a986d103b204a453e8a7903ba35641e484950b3e0314482854b0b9a1dd40648c9a83bb250448f85e903ba4a3a115c66100b62f3430b892b0b92121c9a387dd03b23b142bc8d592372250c3f4822b0c6e085c0628a2919361074991422b80b62f342bc91b91282247c0ee855683b335ccab2805b179a08ac6b3818b1ae619ac30981d91ada4d2c4a187130b9209c4094842720fa326a138c22b1ace016c5e6818b0c2607646488d6c845708ac6b9812904e20924ab242718456186c6b981290d3621949bc919b0ae2165c6a58d751aa635646af8829096e10e43c693f523b2404a115cd731ada09c41154499868e08f423b42718ce235646ba805b179a185c9a589410c8a190441484211a9609c48e18c4084e33e6c094823d0c46357c088822d0462181c215958f0add08ae6b9822b082a34ea115c05b179a35b41158c41241e113c6ba422b9ae604a453d8a7f0456540430f8801230a0684892823d10cd08ae229956483bb1e346ba41858cce516a094c18502522da402d8bcd0cc635b433086170b0a160c4c38d531ab2250c389945b1ace525ca73822a83b335cc2109306830b06146a59587027d0616432813f8252016c5e68b6914fa29e46b686610c2e46e44a1871328b6359c09f8d59030a09c42948cf10312103c69d820908a607646a985d508d254046b987f3106e437c20241d9a372)))) (q (q (ReplayFast.packedGroup 6 0x10d47c98ae70c1e4dd4576885715d53e4e7118ab309024fc42108aec9e6320047984f8b9c462acc65e80551f0710645244f818d0a08249824f318c423e2a53cc42515d9260e4c18a789c47218c5754d67902e359a6bac1f92635359e34281d11dc5191e22786469ac707e49cd8cb69abf193c324860a9ab353f43454d53885a3692673d3c128dd338e339917e8ecf1d9c7984ce18dbe1afa66dd11b0c5648ca669c0a1287d333637394e0998b04d419f4cc3833e47a2654c3d9193b06248114c8b8c2e4dd2612d33f05861adc1ba4bb7854e330c1584b55869a11da53fc1c50bc128e640888ff88963d423fad301132d1e064ca89230f01078e0db807d0c320f6c47f81e283b31fd40ec4a3790b207c2516c185019211a6368940883e307c466243bd8caa151a0f8c1f1176e0ef4612920f089e339a1deca2d195211a41de8c9d1c72322c0f88bb700ee0f746b14a2d88d2102c03b43bd9ab233841de8c2503e22edc4938ce6877b33140f88bb7077a322c1ec936c877b07c45db83bd145a08f453f4a2d877a07c45db81b7147228dc5169125085635646708987128225344708f9b12022d5403b83db08da339c408822b062e4802662cd5919c129fe1df8076945b29fc0d08a2d198a18742518cb59002176a516c4cd0c3e20045164a7f877a07c45db81b7075a336c3098667031635646708987247232444a08943128a0f6c3ee8f9b0e26226c03b834d14fe03240ef8cc500e612245aa8ccd01c209e4899816496ab28e451b912508a63e0253fcce119b643a44a08f9b03e22edc8ad8ce7244632a41df8077176646da1dec1f1176e3564670861716aa06dc330898712862514389889b077a336c0c580c928b631040ef84870fba52ac66243bd83e22edc6ac83bd07b611a403b4a2da31a49f42ed446990c6338a1dec80103e22edc6708b55130e185c0db9107198a1ca48ad85d51016333407680cf1f820ef412a41f188d230946b380771d1632a45168c9d1ab233840f890e912823e6c7114a2d945a359c03b4a2d88d230940e28a39146e08e422a93e7226d11a60f88d5919c229fc5aa8d5321d107c653f8b551ab233840f88c2508d233342c191cf128232d45168cd2996b35646708a7f16aa07c46128469199a473c4a08cdb1aea331431085bb19ce4acc64e81c9196911a666d8d75198a11a40cf8c8b263207c46128cdb1aea33146ac8ce108d2065c0ce81830ce2126c51c8a371abe540c0628fa90b3a338a6afca7f16aa35646708a39146e15c42be951119c6334c106947883e3336c6ba8cc50c4207146af82391d1632a40f88ccd1f0611a20f8c1ff1ab2338453f8b55239e250c3f491ef030607c26afc07719b63e4c6af4fa9a53254427c9c1c51aea19fc6624d7594fe2d546ac8ce129a235d46128f9300ee07146ac8ce114fe2d544a6888f0b0a18847d481f300e63ec4645848b16aa33347dac33d277d3ec620c80769f5301dc0cf8d5e9f2707143108e8b047232a40f88f83833e3e0a6b3cd5919c229fc6b3840b19513e2e0cf85da9f0332a4711d22319cd35d653f8b551aa7354c4a04a7f9f0235d403b8e23193a072453f8cdb0c4247ac645840f1952205c22894eb07a929fe53f87dd1c4632740e48d5919c23e047c989430e263e2c9a34f939ab243a46704f8b8306453a53fcf8b1aea01dc7118c9d1f0229fcaa384511f1b0724a96836d2a5d3e2e6ba80771c46327431094ec94ff32a46ac8ce114fe309490f8ce69c4729fc6128d5919c2198471189412566339a53fcce7038a3e0451c8a371f16044411686450caa195c53f4f8b9ab233843308d7500ee3a2c65481c5088a20c47c08cd327ea265c4a493e923c233127c1c40f191532564088f3c8e9f1d3c64a4f81848635d403b4f5783f22612795c0f9212935d66ba8d5e9d0f0c74a604e238c5a35646708a3721d21a343478cdb0c2a331404f950b199a15d467193b119a535d66ac8ce10cc235d44a090e90d1a1a3c66d86150ae2067c662809f25c655543918ce29aeb28e451b8257184a4f1c21b81f91dbe450c10f8cb701e6041c0d78cd31c46339ca608783292a338a6b3cb551aea359c61280f903f210dc10f9143083225047438c8a9aeb1a1c23182511aea38e46af4d759abe2d543168edf1d0e25047cd8d749d0f43a48e78cdb199a38a60cf848a9aeb32746738811086207145aa833d0cc228e451b8ccf10a618e43c18e2919c635cc8fe930b198a33345a28615127a033c4a6894f111e060ca3d93be9ae7071408a8113004a35b60cd95809acf359c5aa81c50c5a28e451b8e7319ce03cc6af8edf229e07d40cd819f00be336c01290e9022625046698e290afa53ea6b3ca39146e095c6afc419191523960df88e524010efe6738d5919c2357c6b18c9d086a20440db8987045625044a688e1120248d41df4d6399ce356467081d708c604a42058c25195228bc8fb8e3904aa04446458e29265e10e42f5822a9abf0f6c1ee8c9d1916357c6128e39278d357e6738d59025233826acc86119c5354e7828ce69a97160406789849a7720048d94cf19022214a65ac81724a9326e432886100ee21642108ce28b9f204422585ce988318648de4bcda7464d425b4c26104be0aa25a6c60510264ac25a5d14b196923a61ed88e8968b4c245a6857f169529fe342957514fb17049b54385819e) (q (ReplayFast.packedGroup 6 0x28aa107c59d0eda553a101c1d104aa08ca056c415056a083c056885b13e502b64ee8f81041e080c19b843f0afa185c34889411f36488c71f8415056a156442d8123002200645418d6708aa0744314952f014a1554056455990b62882056c0ad10c616c215ac9dd040610fc2be840b1f02083c19b89d90ab22b1c32f921d170a0ad45024559887e083c20589d90c2e080c4ee857d1f020cdc24093f1156e196c97d8559128228147cd9223056b29ac6b38629056a2ab24e7c60f1e3515564f9807d15ad10fe2058f811576105421f4441a0c241ea21fc85b16190cde4fa8b110afa185c24081ff2372103c4a18a610fd210f48f78415129e2b942088b25018a28ec3fd8a288407080c7d88336887b12040c1818b196a2bf21e4c57915b22acc58e43378406102c56542b5890215e419b93f11c45080e1078f810816277424082b5157627644d98617040628141e48a6b08824dd455f8ac715b62acc9f8833715590f263428abb03a2359c7c18629155a15e419bcab70c2e12040ff818b129e0e042dc80c5169e1f7420a8ac714525172101c20f08160ad44ec8f811576111c1018617236248ac8a1894121d21a4456d8ae8856b083c7c089dd0d721ad4222878d0f3e10f421f89e30aaa1a144fb80f3056a07446b38f830c52277c4ed857907910ad63c6844507ce1af401186b500320de44e9829110224c5c4ca88cf066e0ad44e7834715ce0fbc85c4ae7861643341d890ce866f1ae41f3801f058e0cdc57390c093ef1ae41f3801f058e1af401186b500324f7c1bc89d30522396c4fb90c121662b9e1d890c293ef0ad4190830f139e0d1c85b45558d6a1ae43cf83e7003e0b1c10789dd00322734090810715ce405c80382b5139e0d1c575443f8d6a1ae43cf83e7003e0b1c4ee878d088a3e0400c843f02422b9c2aa89f7202e401c2378aeba01e0fbc18590110786400a4fbc6b907ce007c163810713ee11cc86349f7856a0c8418789f7068e434485b83c307de4332573c6b9003e0b1c35a80190522118480b90bb0642431a2aac78d087e1ae41f3801f058e41a47fb82b5020e4e144fb834720ed10fe3c68445047a10fc22a908e887f08f43c683e70d7a008c35a801906f20a4421f908b21020ec482c443f888a20c453b93f5132e25244c3443d887e10f44d0443f9f0226ec107899d088a080c0d991b115ce271a21ec20f0d6a1ae43cf89dd0f1a111421e8685133a004401181d108aa3e0c5bd81a5031640fa21ecf811376083c4ce844513ba26a44089317132e252430b91b926ea2baa107cf8107ce277433d84810d721af4011801f0d6a0064316820f087a0eb41bc8fc5087e1a140e28ee31016390c4dd89cb03fe20c42208f1f10aa103c4c889a51e622dec2da860f121e0a4408d879f1cb615544c64f1f93963a463c689dc9c87390c21f823907ce008c35e843d075a0de410789dd0d72007c35a8019058e0a4408d879f01fa396c7f683231fd5396e80890150762400a21fcf811f8a10f410789dd1cb610f421f8f81041e3f144ee8e911376487c4e54e91a4da22c44cc9223299e2c4272dca111342288c2be8b84914f18542bc88a69c6b38d47e54383870642a41c68382887f10fc2208a229c87102c4ee8f81087a083c4d98acb157615f47e28b85a482488a21ec20f0c5a3e0420589dd003e00645c289b314d632f46b38a050232094421e4b85841e18b47c0840b07ce277435c801f0d6a006472d8cbd1ace218c08c82c70f3e390c2d88e91160a15e42be8b849c87028c3948e429d233de474883291e3d396e53b88632ae5083e3168f810816277400f80191f52090c107886300b632f46b38a1902424cda723d2eb196d083e4ee840b1f023ea41218b5513ba102c7c08fa91fce083c7dd8e5b1c8e10545744fbb93ba3e047e28fdf0856204441886152039396e2408ad1081e3cc45224a1d89020044011801f003228349f88a1c841f3f7c307842b1f0227742058fa91f8a0f9c7dd88311022083c04f898d0af2218c56a420f9022183c2e18fc5048618b44ee85bd0046007c95181f5041e180c42d8e5b0cee33449878a07203b15e44c64fe790c62c727efcf8113ba102c7d48fc790c62c127e2c6610cd6199c53c4fc389022b449f88ad69f7b18b4a764fbb9f0227742058fa91f63216c20a8b249f533ea45568e47157d3ea655d8481082a2b1c9f88ab70cb63ec47cd8fbb1f5228127ddc62d1ace29ac9118aca9f632aec2bc941b156d3ea690e8aca9f27218455f4f81881621947c04f8b847e466a7c0c8591c4710545634c9f90c22c72577c23714fd2bb69f4868f13b627ae2b88cc113d52bae4df8adb93ba15e42b88adb19822b5a574c48115e64fc458c4ae789024fc44df8b7b15b6327a559c5a719812a4e2408afd27e22c9253cc481161a4fc45784a7194ba531c9978b0c8663120400880230662397c524c801034527767c589dc941720dc7c049dd95d627747118ab315d2185c5778ae715da4d2c4a08f9b1d8229c453c8a491f26282c71c840b15253e4e5778e2315662bac4ee812915d13e0e30f88171dc529e653c8ae795de2bac4ee8e2315662ba430b898702522514505889b1f262a4c41b8f810ce62b9c0c581e114e214047c14f939c46102c5594cb58c3e32d2575caeb15d23e2e42c8aed1c4610845594aeb9f1629c47118ab315de) (ReplayFast.packedGroup 6 0x15f4241847915262b9497d8943129a244444792a1131618a439184fd00e63ed223cc13f0cc206b44ee857d0d1e250474894ae855704fc15581e113ba2c945718adb192a2a0a155c1e1015a2a9c42b82aa83c31a1c0f085af13ba06b400886b9003e1ad43ca80e907932b842be8b1d019e1e347f241e190c627740d6865f0afa1a3c4a081e1155e55ac56541e193ba02b40d6886303c2197c2be868f12822b6c7cd847913ba03f41e4447995ca3b0453743c993ba0ed619e920283c3108454641ad936e26fc43181ac83bb041c3c6844f276a08820d6c9dd136606b44d085750cba14140fc8ef6835b02b44d589dd139626cc34381ad192a26a20d6c685145e32f412a413f827e06b424081e1138e4fc45bd81dd1342277408383b5136621744e58a2b0a490ed60d681dd1342277424081e1138e4fc45bd94a71395078632f81ad03ba26844ee89cb105207844a08f9b293907860d689dd27d226d42ac8a2b0d1d07760ee81ad090a16f474089c703c2267430b934b1282250c7cd8713076a26940c689eb16f50ed64e58e3925e626a20f0c9c70d0a12047458cbd139626cc4d48811086a106c1e789a50c1e3cc45bd413f835a1a1c09f81e1076a09447f383c913ba1e3449243c983c227745118a190ab2281c30a857d01fa1e342f4891f12824bec9a58a1c877f18549ba43b593ba078407e8019035a007c08c86b51cee32f41488feb0d721e7c7fb857d0f1a0cb45118b1d12ba156456c41e183ba06b44ee801f003207140f0811b1ce50786342862d038a3b8c40584850b7a3a047458d670afa1a1c7e2868f12823e6c0f08b25158e2a0c21a929e83c33a2c0f0842115950786745857d0d0e3f1434789411f361a1431681c51dc6202c6b384811052213c21586c70f8a03cc2ac81e1076a333c55b83bf033e109452141e18afa07841dac42114d5078630785b510521a1c7e2868f12823e6c42687890f0a213c48f89450c5a19ec23c8ccf13362ab425b93f31266141c1da81bb038207841c09131030651ea0f0c48d091e21dc93c949f0a1104fe0ee84850b7a04fc4f589df0c1e078474089f313ea10944e88e39249e274a0f0c9dd0afa27ac4ef92fb1282450c0088023034a07740d68687003e006408c89cd049a03eca6a81f91fd210ac91f8191035e06fc4e88e3713a504fe31e81ad003207741e4801f147627744f581ad0022008c0d28019014a15f434381e1027e29b4539807d03163e1c431825483c3185c2be86871f8a1a2c4a2889b036e185c0f0818b15a22bcc8eb83db10c62ada0f0c1b71882078456a8863155918f61e4861713ba15f43438481090618a42ac8d671f8a27ac34589451136016c31e81b729ca077a3e2c05b163a333c55f463d8ab2062c57943c9835a1a1c4ee8fc513d60f242ac8a190c2e15f43438fc50d1625048a1863c8793185c2be868b1282450c0088023034a1a1c1268019014a0f2431ec1b303f248fa1e4ca07141a01f41e441dd815a2a7c0d680ad0ab2077454745598b3a33020eec9ab0d0e00440118019099a218c54681dd13aa27ac052825500fa069454b83c983163e1a0eec661127a25047cd862d10ae2aa45538e971d8228046b38a62835b02b424081dd07920cdc0d68a25084e2a9a1e4c1dd055702b454f41dd87921564155862d29da0772155ccbd0c7a07243168481090a3e9c9e681f283bb0f240ee85590c5a32f43e286b50d721e7c00f8019024218f4240848513f615242a38e6f055527ee34384810022008c2d1805303564fc443347c58c7a120424289ff02c6056c2a4455993ba1a1c7e2855915e225048a189fb0f8927f6083943493f71e3422794c08f8b2b9c4fa455983ba0f244ee8011004615643e289cd13d628340d2818b14322acc2d18a070af240923e2c62d13fd15660ee83c90f8a07741e480110046156412189cd13d6185c50681a5084a062c64889fb0fba47223e2c687140a093c65e8055083227ea1e4c9fd0d0e3f144ee83c914e21f1454181ad149129c60fc8a85164a2a4c824843310b62b2a524c6871f8a016c3e2c1f9089a21e49598927209218544a08aed19a23f0a1e4c9fd0d0e3f144ee94ad07922a140df81070f8927f60ee80110046007c00c8a2313fa29245028863143129264088435149233445038615079e28840d68a18949327344f581b707b648e450649eb89020044011861f0ce245fc52483be92ab119491c43bf8ce232fa0eec9dd0d721ad41df879f145e07744aa8a6b13b7218c02d4955890a16f474081dd13b62554563845308961e3484749db9596114c5aa4955905220443438fc508961e3406993f5132e25244c3895519a23a2c556495593b2276c22989eb0b3e43620eec4850b7a3a0451784210d0e3f14541895513e6334459281dd15ad255654184630d0e06dc1ed8a7112aa48e40c1848b15f5322e1ed9238970b062c0f043bf877e08f434384850b7a3a0443343bf89020cdc11e84850b7a3a041df8ac715fb109c03b43bf89020cdc11b84850b7a3a0421089f3083a0efa578c98715d92bae2108afa887b062421e8a60912716d425b878d11252ba62258c8a95cf06cc0fc930295b7007c00c8a3b823647da21fc67309020044011843f0bad28ae2be89be93ef08dc0e291e0887f10fc8bf4555a8962bc221fc80703450cde2d180e327050ad62b98505096e))) (q (ReplayFast.packedGroup 6 0x1ff489340bd845211bc0a780670496094431380bd13f6209205ec22908de053c12888590452053c4bc806708de092c1288695140210ac05e88610fba03cc33483931b6a27fc5118dd293ff24a48a180ad18b90e4e28c89fe817b08a40a78f0312f2019c237824b04a21a54500845f0d26189c4308355072602c405e8c1b1b8227fe21089fe87270e4c78190fb24764c741568273035528ee305865900d64312515c6830c9a46aa512c019003e045a511c61123b92886a418940941344f48ed4a018c56028c4b649ff9bf631dc5c98ded03f2352a0f3c42103cd158e34185f90ac61962033c7bd00cd131e6db84891ba90e4e00a801b022d0e0ea9d838283cf34942448d1481730e4c1c58389071a40ba033c46f029e0a84152835512f208a412582510c4e02e40f985fd00ce431408b80b1017602f418386d713fe131a05cca0108de053c11482a106aa3c0c4bc81e7016202ec05c80bd060e1b5c4ff84c70c9e3b5c86a41e788de053c114824b03ce2804128829b141228842fd91c708bd2886114814f022e01ac237824b04a2189c4bc868313f6182a504c11700d6005478181ab13f644e2500c46f2351131e128868314021d8c2c5866f125a159c26384c5003a471422e4a0184a21a0c349865911b220dc22e49ff8e7245e24fdc81708bd0fee1fd8e3293eb219c410884a93bf05fc0d242d187c210a41d682d0921300e4484499d8cea267230cc0291d95087e307821e8a13186428440c98c2603224eec41d278d273e32e89ce8d4b170435241858c2606124eac5112a6d1c36368870c925b12144964871907221c24e9ce4d00451d2672a8022818303043a449778ce225da4e8ce250045272e19e833b00ed26fe33a9446851f554c14749ab93fe50424cece2527b1266e0048ffe93171a0ca40495d837e436a352c5fd0d492546071943a925b526c01149258c2e4832490c0a1272521c640c94448f8b21348ec85e88f2b1984723470f8b0653fa363c1c527b64492354c03d1975197e0c58bc48c7b20e4890463383b6020a253c671094d17fe35489508b5f4edc604457b8cc217fa082c09d25b502a6054810510e1156630295548aab18b411c92a28197199c065818f042d149622792208a1315ec490448d80220064052801f01d2276455789b3125a2ab223cd17f073e175a10fc18b192107763398a0a827f1e3421c885282331b1c97b402383ba008a056c1f9043d008e08c8b110232008c7e38aba804702b408c80231422277435c801f0d6a00649af40ad8232008c508846313ba1ae400f86b50032093c0568a77197a04843cf8e3a815b04640118a11197222c44cc8ec1161a215c5824023823202b44ee84850b7a008c09f81dd153226ec5888421161a3a042ad8adc887b05cc83a41dd827e21642108861163104fe09f8119157604647e34023823202b4011813f15322aec229823d16a904fe4308865157d008e4ee86b90d6a04fc21e81dd10c21e543c688590022008c53f8331034a11e442c902903162baa23cc42113e5077621e80ad0232077454c8a2f14ee11e453f89e2887b02b408c81dd047e08dc4f1843d14ee11e61ed81b708f2108453c4479a49a2b4c5598b04887b08fc08c823713c602b454c89dd027e077428c848100221ae401186b51ace38e430f8629149a068c3cf8ad303121e342aa904283bb12142de81dd047e10f20eec4850b7a077421eca9915ba3a042108b0c83bb189442c919b08422b8a0d6c6251f1504fe08c8c9f162104664ee848100221ae401186b5027e04640d6868503ba15d423c848d0a122c74559879f087a28bc6b38e3923ee32f430f8a61034605444fa898b0312410221ec65d0aea2acc56c86150d6a006454282910a4a08dc345843d13e9149632e857515662b6430a86b9003e51243458941123e399c0798329065e4154829834b058510f621e870e8a132c74283c863159512360568aa888f3277409f8119035a0774056848d08f21e342ba865d0a0a4f741e48853086a298c6b3862928922a3a23cc9dd015a15d4546878d08f2216c72b448d827e04640d681dd13ba15d432e878d07923cf47a8842b08961234079848fa9f652fa246d1f725ee08f453543c98aea19742ef85e70d16251c80941dd83ba2b3c5598ae083bb2b940568a9113ba1ae435a8ae115662b341e48aaf0f3e1e340ee43c9a7ca250448f8f9b0f1a10e4a3393f483bb08f42298a2f211e112c53741ad827e06b457081ad13ba15d450c81dd1639078604f911c835b046409f89dd15662b3c0d681e10f1a288a0f0c9dd027e04645598acf1566078430a848d1e8a250448f9342835b06b41e49449091b077457243c9956607860ee8ad8835b2acc5049449140d046609f89dd035a078408c83c90afa123451081dd164912362468a2310c615f456584370c6512362be81dd105215f4504878d08f3197428293dd2a6221344a085df0d150f2642b811885572534447813a82331a1c2d78019003e04644ee81ad0d721ad43ca82ab01f62862155c57d1c9640620f0c13f03c20aac431885b16310aae09f81e113ba06b42be848109060aac5578ac70cba4fc455b860f019e1a2c4a1894d1222223c9508b4f155a18a455f872309fa01cc96442ab827e27740d6868700221ae400f86b501d20aac2d7879507910aae09f82ab09024fc40d681e113ba) (q (ReplayFast.packedGroup 6 0x45a20b1c07f1c5a000477481631d4a3a7c015829305423bf47888f2100ae1bbc1338f1909b218cc43e88bf04b20eb41d887511e1d099e02b80011dd23a9474f802b0b7645a492384cd06f60e6c319835d1e1d058e0008ee90bf617bc594412b8dce209203fc001053e3ba2033c41103e100060008f1080bb1bdc095403b8b7601fa016c3171e51000613380011dfa09841c4802d1e1611ac16d805d0dfa00ec45c88ed00ce39fc18e83191e523c540958303026b035c761412b8b7e16f436b929281af11cc03b40679e1611ac2dd82cb075a0a741ef8e2d03ae076c74f8ec30b0e0c045d9403b805a3c2c16d8389234209ac01d86cf1e4901760168f0b05b611ac1c480011dfa098413385bb1e421b2413588b511a601741818077067e0ac409180671cfe27ec7278cc51d863c745d9847304723c548f1831b1e51019e18c8ec308e63c5202ec03b00ba3b0a01dc5bb007600cc78c82011c9d01760008efd00ce38b4031802d1e160e2416d8f210d9209ac45e893712ae22ec44482610b7a16ec2e0812b00860174276914d0402009478e85191c9e029c09a80d68257019c716802d1e160b6c790846b04ce16ec78c812b1c9e0c045d981e90c3104ae0008efd04c227ec01e815513fe3a7c09584cd09aa3c7429e8036825700b4785838905b61b2413588bb2326000477e82610b7e16f43e6870d1e523cb438192be80cf00b41338073056100b6095838f00023bf417e8f29053238b401687030712099c327864d0b7617e431f82d108ca3b0c78a80670f5e15a43cb8163269a1a54395873905360b2418388671e4a468441f884b0d9e22f44ab87570a323d54a8442d180023bf417e8f290e0609842df85bd0bf617bc168873924fe1afa168c0011dfa0a64716802d071217c48d088b911da23d4197842907ce16fc2e083e105a20eb422c8082865f17e413385f100ee0c1c0008efd05fa3ca414c8e2d0f5e0a6c790802d0712468445e89571e4a16ec2f788451e5a0cbc34e85191eaa3c6427e84d91b690e3e17e942b1e510cbe1c48e2d005a544c45e89370d921c2a17ec2fd1e421bb4364838900023bf414c8e2d005a3b4a17ec00105363bf2095c4751d85020e78a84650bf617f478783d107d20ebc69a407f899a136426d8f19095a3c7202ec0430b764a3425885190dc23c9434e870a806f19342fc86950b5a44bc2d940058bf617bc4124001871200042dd80051176220401b86d50d9e1b4c3648f191e4a3cb4790820109e6393c716803300ae09bc040807f099a076c1788e9e806f000401b805d00ce3b0a02ec3b31c9e1eac1d88f0f04ca00dc4fd828304ce0a9a01bc3b31c9e00dc02e81551d8501767618e7f00ba0c54785405d806e39fc00083b31c9e11bc51182c905fa3c941ce82a51e4100de00280831e3200ec73f832f1e52017400083b31c9e22ec440828304ce193c31f8e2d116600dc096812b1e3a3b0c785846f0f620d5417e8699055900de1c7803700fd22ce2dd85c102460e3c03f8e9f03ae50c23d5cec30766393c00288b911da22cc45f87ab07be075c2c38e9f12f2076c71689fb1cfe01741438f21062a0a9478547ab800a22cc45f80010c9e19342fc863f08c611ac78580671cfe017419782871e523c843d591790f361ce42b486998d2a27d21d9c51d0765186610a8e9e8a3b16ec2e082151d3e00fc0d281e91d850ece00280831e3200ec45d8881111200041418e2d00ae09bc0408ec31c5a135c78e826f0076099c2dd82e5054e058c0338b7b1cfe1224a7c435b908a07c2041c8bb1102020c727835b117a24dc2dd83b31c5a13cc6428f20876700cc00085bb0b82015c137838f00fe3a7c0eb81a484df0494137435b8002010c0268e2d1d3e015c0ed838f0c3209be0988e7f1d86019c7854083917a24dc45d88810b7601246428f2109e6546471684cd005a015c0418633006f075c2c38e9e800b00dc0024001800200de36986c91e5a208479040018002230445a85fb0bfa0a0c1ea835b000b09bc013802d006e38b474f89ff1d8500062fd85fd05060f541ad8f15076616ec00291531166000414382591e421a64137803b005a3c642798e2c800316ec000805704de544c71686d51e4213cc78c435b86f60dfca588f0e800b3c541d985fb0bfa0a0c1ea86510c9e16fc2e08389080e0de478783e906b20d6c0029550873b11d414186510c9e16fc2e085fb0bfa0e74033840707aa3c541bc846507663c3c1f48d34873b1c241c486cf04d622cc45f85fb0bde39fc28e805d1d3e0a1c1d683b11e1e0e7441249fb807a16f42e080b12831147601b8389234222cc45f818304ce19342df85c10bf239fc02e832f13f60a1c79483ad07623c3c1ba83ab0f3615a434a851c944727ec1aa49ff8b7617040f481a493f70cbc3d78f2892f317ec2fe826504c23c243c78f0f1dfa1a861d88a3c8d2717c477a82d71dd117c617382d31e49161e2dd85c12861100e2f785f0871f00b41c781db0d4209ba1c9c4950806161a1aec35d10f90b8e17182eb05ae3f4a171cfdd05aa42fa05ec2dd05c63bd2033c0bd00ce25e4285822908de117c0a7824b0392094477885bb08ba1a4c3138a250d0627eca448977224e28ea033c22908de117c0a7824b039225e41288ef10b761174033869514021a4c3138a251e061a0c7ce81e9221227ec51588251476) (ReplayFast.packedGroup 6 0x5941768e74826b3d7418e8e8882633acc7be85c51ee5035e10a80d6825f015c10a8eb7062e0a5c74e41278e5a148c3aa40ab863a39e2043c2630b7e16f439f86e30d7d015e02b803b00021d1413185bf0b7a021c381827b0d7d021e0938057007600041398963042a0c547384057807600043a282630672031405583ab0612021c02b87030551049e10a8e9c81d74f5c35f40d79d66148c75640ab807600043a2826306720e841d593bd06c20f1c15480878b7e16f4978403b8076021c3d68215010e00ec18785611ce100ce39c86df10921de2018c03300623a6a043c0eb04ca00ec062864d0b7e16f431f821501561ce406b85490dc2021c35f40d781d6099401d82150156017475782cf056603142dd85f90bde035c28f8ead229a4ca402184fe81af0ce406b87a3199502ae75780c50c7e0b3c05582b3067219341828eb30a9a1cc42908ccb0f523a6475886c30eaa25848ac951707d6049ca2e40eb81d60854753412788e63aaa01dc215007503ae10a803b07de1944062864f05660d5c20482151d5211ac78483a5059e0ce474c80eb010f1c0c04340eb8fba16ec02b80eb060a328c5d988f3048e3292075c5bf0b7a01dcaa4827f25260c1206bc2730601020e1148082810f0c2c74e40838296092a02bc5bf0b7a4afa01dc3111d6d00b618880008053049c73a400180023ba402b8273005a00a420980011dd2015c01d839f1e5a04c42dd808304023c64368847b07323c3c3e4825d06f6097c2df85bd0bf617bc41282ef0fce0a5c02e872b12ea3bf479486f3126900a60008ee900ae00ec1cc8f0f005a0fa478a80291e163c44235813481070004774805700760e7c79680291e16193c31f8f2510960b841ad402d81060004774805700760e7c1cc8f0f1e22193c328840900523c2c12f85fb0bfa18fc04382971e9e3bf41d88d3d10960174016408780523c2c0008ee900ae00ec788846b073e3cb41cc8f0f0f9204c4023837b0b76170479086c50fce21ec477897a81070004774805700760e7c2fd85ef104a0004774805700760e7c79681310b76211479282011e321b4423d86e3107e0e6478787c904ba3c441bd825f052e01743d98efd1e521de48bb86f30e56021a01dc0291e1600ec2358f108077020c09780011dd2015c139807708263a7c328864f0bfa17bc788803b1e420a8c71681f303b6035c0758bd2807704c40148f0b025e0004774825f02c600ea075c40907363cb201dc7091e223a7c0008ee90bfa17bc71681f304ce076c01d8bde810704bc02b80291e16000477480eb1e4a0b8404140eb80023ba4097805700523c2c2fd85fd1e2211ac075839b1e1e096414a8efd07a60ec44248d4c84b33a7c075812f00523c2c788846b0bfa17bc71681f303b621245f540eb80523c2c788846b026216ec1008f19025e3a7c2fe85ef1e5a03ac2e28be504b207ca097ce9f00023ba402b85bb0bfa17bc2318f1104d60e6c796826f01d604bc78c85c504b207cc602885d1805096612c8130825f0004774805707363cb4098837b00523c2c2df85bb0b82437410085191e4a0b84365875912ca259c47588f508520f9c1f1837881d73c442dd85fb0bde076c71680eb2ada3c62075cf2d00023ba402b80291e16193c31f80eb1e4a212c170827303e103ae0148f0b00023ba412f813103b638b44fd8e7f1d8605542dd85c516f604bc78e81d700ae0dec17f853d01d61334484426f9e5a118c06bc13100023ba44228f2505fe16ec1008f190b8a194432785bb084e105476180d7080e328a135c26b082a109c327865108123c3c788805700023ba42fd85fd04e609bc78a83d1075e323a135c057074a193c328840900023ba4139826f04d6193c32884091e1e3c440148f0b0bf617f478a83d1075e0fa44248c8f05c23c92135cf0f1e2217ec2fe8f1507a20ebc1f48d3c8353062c5ed413182621474727413184d6118c0148f0b1c9e0b7c02b80011dd2194432785fd0bde38b4098827304f206a41cc8f0f08120a1c4ac81f5168e035c1f48f14850f16ec2e081a484d7393c0008ee900ae00a478582df01073c44235827300ed015e0008ee90b761704a2785c10b7e193c328805708120dd4203845107863bf404181a98c32393a041c0291e160004774825f010627ec18a8e7e81070004774804700523c2c788846b0b761704716808303523a7c0ed838b1775020e2dd85c10bfa17bca9340578b7e17042fd85fd06ee3c3c02b8f1507d23c441e8837d075e33a202bc5bf0b820ddc02b826b0106393a135cf0f00023ba42fd85fd04b23c441e9837d052e00a4785846b04d5015e2df85c106ee3c3c02b85bf0b820ddc78780831c9e3c440148f0b08d609640008ee904d60a5c77e83b119d609be2398ec284d738b40148f0b00023ba49a28f2505c23c8401d82671a06344c641885d04ee53d468a88451e59099e2dd85f90bde13f427f853b21b909660148f0b00023ba412f816393f639fc14a83151df9020e0008ee90c3201fe2dd85c1289d015e1be8f108053000477485bf0b8201fc716816305f2393c1498341068609cc77e8f1100520ddc3528f0f01060df41d8826f16ad00a603f8e2d00023ba41498efd00ae0a84790816304e60be4727802905f63c94328864f0b7e16ec2e08407081209bc1ba83ad050e23044618907110253c40408f19099a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c6ea48bb9172220468448b9883210946ea48b58832348a459c56f00451e563ca826690f70334ab347db8b3a469a3cac7db0f29039607294428fb7218c7458c6b10c6216c3d6c1f90cc2113c7d588291c291d4633081f9089e3eac94288291c0635a4408930d25ea18543c194731bcd099e3d682671afe13ac385c4211b3913ae42b8d9a84cf1eb43a8870b04ce21ec71c81a709d514862108e1889d738e422b85210fb610e427588818842349243dc70b0ea21eb413388811bae261c4a0914310f52206440812910d122068e18c5890f74cec434c42118d914866ea84251a11099e36c82670a02115c0d388571c2e374c21c8d2309d706241ee903684cf19d4133836103b21fec29090fd24220e8c21584eb241e283487942678d0e093c0d388691bae099c6934869a38631643f6c419185d1f6e20c8d268f5b1eb43e6c8631b351eb642d870b0f5a38e44318e15084a348a3d6c70b10b61d4436c87ad08a2554c1b091f1079a10044c38941228638dc3d88c6f22322b9c07980f91c0a49cc5bd47b186c2470c6368a0d084e307c15d82b912de09f41d1828b22e11eb63a8885b0f271e4c70c84251a4d1e4e43191c318d51d463a88be50eaa1084602475590ae300a3a8c70b10b62f543988e390e551cc66028ba3180e191e33086468e171c2c39887510f261b643aa8d690842351a3d5c0db243517de30485f70e4a20923aac75508421d5430b924f1bad1d566ea83db130e25344808431083a11b40f88e15067a1d545bd47938f26276a3ccc60725511e4e3a887930f2b218c70b47938c2e493c3acc8631c291d5e91b8c6c8ea3301439c87508eab09cc4a8475188422f9239cc86318051cc6398870b0e7235a42128cec8e73261c4a2889b118a34944c38945113623145748d268e631c2c395cc05084a2ef2385c6d910b61c2c39587311a6e351c3fd9535083a325a398c8571c2e374c396c4350d851cae5ea8be5083a45145d8470b90b61c2c3958d47083233b2395c987128a226c46288571a451c2e5f2841917791bde8e18c3e8de74664320864327de45c41d886be8ddf226c46246d98db236f44318df28db310846fa88571be50dd604f83748daf205c31681c906c21fec1d283a31e9e209236ad4b92a591b4e66783db0f311b3ea108996818303041fd46cba2da11e2362c66f23d9158e03585f90cb2158ca9e46a18cde3b34a9f865886ff0dfc3504633817a18ca361c987129a24044a088e107b606dc408920108da0c5c11546a58f2624fa34ecd111776342c6878ae919d502f621080bc8d3310845e1467b884618ce67b84151a1d186621081f08be3074411645bd895a0d449c0816c8b5b008c3419304881320dc20444ad890a12b22b3c483090a159c01145918b2216b416682e1214916b685382d7213d164616d82e71ddd15862418485004616642b045878e8a1e7a2b0c56712c64bb42b444ad890612b40114521801e00840d28f088a3b19ec8cf44f38afe1e52275c81b074a09e414581a5039a0f4a171c2e3059a0b8416f8fd889ab16ec27544ad8b3215a20d5c015001206aa255c17320cd11be0888f38857f00f43549514817f0afc75a80bf0459119e5e6917e8883002c9dd43ef83b653dc9ac43eb868211da1f1c1131f2d0f7e3598868878f10049b08406871b0f1c1ca838d20950f1e846838920a10f0e33a94848767110483083eb20b90256121809503d90ec61b487da875f19c42c8439d8eea19d4a47438f81fa16a21bcc239038a4f9c8d743758c5649621b5c5670ad21e0c079946110a90d76004834d04f22eda1adc35b25b50aae15592fa86b707b40e28250867f0cf42188ef2865f2d2c1e94311834e277c1d142fd85864bb4160820d0cb10bb62fd911f23310ba611d82dd838a453a168c0bb02350b3e14f853922d20a8427f42cb8fda1f6a14dc6750a990a1e1b587da84df187c305426b8ce2495a133c3dd193909763b680e30a99096614583d483b7002c8a441638db61b648bf4135a9122a02097cce729a1049e50494d081af51cc68c40bd881633fa055c7010995020e3fe93d680c70c049aa81f080af2d2c1ea403b9c7a134a018c38d071623ca014c02900ae00ec00082630b7e16f42fc85fb00c61cfc041803107423e8c3838ce1075500c6041837b005200c405580bd234222f449b805701ae3db47b386c9228d035e02b831b042a3ada041c02910420eaa031c0bd007600041318063010604bc06b8126825f16ec09385190a4204bc10a8eae824f16fc2de82e90e560bba031c06301070854759406381560ce401480c5061218fc1bd8031017a468445a88d3117a255c02b803b0002098c32685bd0b7617042fe86cf024e020c03b8cc52512048c15483a107560ac40318fa308ee2ecc04c947d004a32c405d854f006e3a3a093c215063a3ada041c4630d9e11ac2338f5d0672049c74482630b7a170405d82b100be009402180991da2020c7b1412f8db612aa05ec029042a3a6a055c2dd005200ec00080bd0592015c77c9141015500a616f82730ca2031409780570076000419c864d0b7617e42fd85fd03b6021c38392cd051a450414a913f026a4eb42358bb3045a00a40b28163166d076e02b81db025e085475841db842a3adc75981db0dda1b0c093891d0e15076e2dd8eb71d663ab437690dd22d2146426692aa82c7) (ReplayFast.packedGroup 6 0x18e205806315212b8e9fa851d13211f1e21087c695b72b6c87489411f362b8c5e7922317b52b8e2058ae28f8f102c6d54763881636a20f3c4191a5d018e7938b85205a10847938b850f8e1d243128b5717ae28dc21d8343181e10640fc88170cce170c0c5861303664d6c45488ab0fd21c4c44d8241019206140ef80c5090e1f74039852d24d618f441282ef0576018c18282730ec6079c68c4bd79e4e2e143e3843096af304c63d84191a660d8499d8a3711521c4c5ab893a8077450c7cd803a8dab072440b8e370da9047e408867d197206fc08f4b859e4e2e1412284210c4a1064697841d0eae07c25c2c4211c42016c79384351022303c3318a1f18ee225c7648f9b253e382a50fc6131709286e40884350cfa199c2da8a1b143e2e9c30981b711d22e141ed8733912e226420c88e11f3624cc38992010776213c42986f50f921ccc5164bcd905e28b25dfcd331aee387c5908b250c1e43a44a089452286226c8758b8518f6095c6094bb39d2e2f3a3b9c773285928de20e8421146d2e8e78b864121f920161398343013a3b9c5db828d21de0c2418180c50576085c402908896af1f740c248d78cce475446b80c8969f4e0415343159d7e3b1c18a8e74968f215c5304b378816106461543a784ca003c010825f034a0e9a1bfd00906fe3ff217bc183042a0bdc96d4a71881629c2594c68d1282450c8758afb883230ca57cc419084234ba57bc40b15eb106467e4af3883234a2578c463083218ca576c41919e52bae328822c8fc706443f14ae5881610645dc4431884231da0f1cd6f172237ac21881e295c7368c51e8d3c95c315e45f84add8816368256dc40b1b452b56088927295a3102c5eb4acf84f252f2566c40b1b1d2aa62058a918842369a542ce1b14e710546d04a718842368a537c4332091298e2108bce94c310842058bda949310846054a3d836e322a51dc421188528ae2128c32944710642108c34941b10846b74a098832108469549558366255490740eba2e218f407549ff884a2efa4fac4210816313a34cc4190d31276e2108ba6908719ac421497ba1ce045401248e5862e23924bcc76d0f81259e07e85e88e17102c38546698a0247dc07981110cd2261c4a0891f26ce106468d47958f2a34da4b2c5630c15255e288874a80eb218c03a48c190320f4203ac85b00e91f362bf8de48e6307242288e3680eb01d43e687311d162304635493f8e4a09cc789473190b61cc44328e108e631f3403a873110ca3a2c4ab8c688e6301d43e681c908a238dc7c682470e6124de1398f75274a0c0a434d35302d91e4e4cb8949239d02560cd809486f332f41bc4759a986473a3abc27313551ce62ba8e0e8e570cec7ed470f889e4d6a37bc4c10f3d154600485508cd3385c3c68e0080eb219403a4497819e1c3a03ac85b00e904ee8e7894100f33e6c97940758e721d64431886900ea016c30b924f1c2d01d637b87cd1c721cac49b87cd0dee38e436c8a2f047a2dec06791f701e619a43ab8583239e185c4a1894d1222223c09d807900fa01d43c98af515f234940c4932725b218dc0fd81fd0a56001c366890d092d1e4e21289648eaf1f3437b8e390e6324fc70846f78dee1cc443446f78f2621a44c3894122861d5c4b38ae90ded259e63792371ad51e4e43187928f63194c32a84048f2721a43c988690f9a11448b29115287a38dc3d88e168eaf261c4a091430eae35a2434c8631c1d1f3643487cc92cb218c69149619c2210546cc4959847a0d1c49a493790ca24da4abcd65247a384a49bc863126d24fe2128d20926f14641338e0e926b115423b491d813e4e7a484c111004524063429489197a095a14ec62d104a07cc14e83d491eb028c1ad48ef884e3752476c6430ca615220f0c33701c60d2c2d181c90f1e1db44a8830522d209f404f81e102d206541cc80bb281a0092461c6bb004921a64318868917b2bdc57d82568fef09f44b7426784ce1fdc45e840b1ba522f613387f710d3216c20a8e148fef099c4318857082a102c6ea47958816351a3a8c237145d099e1338d9b0f9a35fc42b870a8de74be4abf426784ce1b643ca87510de51fb613c87ec8ecb1d6c3b247ed81320a9a379c6f310d2489c6e987f70dae1fb23fbc8370cea205ca44862d03921a145058209145e47dc22b823707aa2dec2b1833d0c161fdc79984651e6d1fde41b83552a6a0a2c20382bb0fed22e63ee953490d322e442b88811c7221a245ccc591c72342442b88b88de722f437988c3244d2316a928e00918722f437991451186374a379c8570de61c9446248d38b3a028c8e648c59dbe10742108af715f607c43b68273068a0ac4181808f01322e2a45fc4211ad11bce3168661156a2adc6a38c590412095c6eb8b7b0896204442b8dd525c20f3c4cb8615129236c4347859d0e4615f46e3946b13aa1dac24e86f2917b22ec42b88b510ae374a3a8c79504ce1d4436c412b8dba04aa3d6cd6b1d2e35a23a8c687117e1d4436b88670ea222fca4486d7117a015465e81c9102e0d841e9841d084207c43b6834504e624ec145951d06051d4645f87511ba6230c8a287ad0a41230e20e8cd88ea3215c45e8661083a10840f88e191ad21db43a8930d10222dec30a92f50b460d2c6f38783234d23063d68e16917f22fc69184191ba522fe42b88bd1103106444048bd9bae)) (q (ReplayFast.packedGroup 6 0x25047cd860f087220fc33387fb0a020764412840b083a2a6c54e8b6f194e0cf46488d8f0b06033c17b83810b72559c4a786d1092603d407b86370c7207ec43b852b10a225a43c3875282e3012c0e2862d050a018c3b190e9129a223c4a08f9b087220fc33388110832333c429882f105a1e2c0b88a4f14a611a4577818316ba4e1c0f98073014608540a085851a2505c60318763050a43a44a08f9b08722044429878b199e20b44179223083220fc33387fb02e22a6c54e8469030641c420e8ca682e3012c03187fb0ec60a1487489411f3610e440888530f16333c416882f104e18e44a68419038a223c4a1871311c2183c33382091cfa242420e8171039a060c83881830c5a2d4c51a82f70ebe51f45a241cda1d2250c389860f107e199c2e4847b08d228cc4de9535264e2b7a0b8c33d08d60c5c5a983b706ae2292025c28500c60b6402d839312aa018c14282d900b60e4c025840b1709012e2e180630ff60b6402d837b08c60a141c9824f102e43a44a187130c1e20fc33383e706c20e941d18183009623cc2e481a50da205c40e683d305260d64836907886b30d643e4897d11bd0e4e3b190e912861c4c30784390cce170c231839d034e320c479840b0b921b4457a8a2f08ae47dc12a81450296054408881231f6e3e2481e879b006a147c26b903f0f1a0e4a1ced0e912861c4c33385c30ff61404205841d17b22a7c653818b0192121c8cb893b20e20e9c6c58363286232bc1ce8acc85b30a14031876321d2251444d89411f3610e441f86671022287c20c8ccf10a627a44f28bc1105e20b43c587fb08d2060c838841d17690a16031828505b22bca331c11103dd0b663b1866705b2198c36b8adc8cc731c402d8663195a3682331c2cb18e2016c87588a90fd207e43fd8b01160a107466f8c2f100a2e3a16cc9f715ba1d8c3fd82d9083a060c8388cde85b32f3419e87fb0872016c20e8cdf2a6a37dc16c8e07038e0b2c76f883710222c14580825708c641c4139893b0cc6333c42986390f0647bc44e88a1119a24ac6588ec507e637a43b784bf07c603a2331c7fb127609cc83895351bee071c1658edf106e2c1458082571322265438988cf1d8a32c46f483f322b61ca40518c8f0edd0a160318c09050a31c456e84190cc634a420e805b0ff60d8449d8cde850b2bcc0318a3d0ec505de21c8811143e0f6c47481b70816225c44c889b11ae23847cd87130da248041dd828502ed28f66048aff160620fc5ab805b13ef140456e476398d2387451e8c7903f210dc4fb904900b61b5c3b14a3d9c3a2c6c58e8a3d0c5a095c5ca833d0ff62c6c58e90e912862534205841d111e36a4672875f20e237f40c180cf0b0632bc96c81412aba37ba51ece1d182228f402d85010ec50cbe0e286850c5a08dc735832f040a4cf2138c27110a132d60dc92789963082473e87370232101c0f480f305660aec19982ef05060ab2484c90903dd329640b937a9213242412b4c9f902e072414e4c9d90224bd2648c7fb078620d4177476f9d7a0c1c012876121de023c14694c48ebf0b2c3fd867521fa1dbc879875f23321c6c4124c8f855a03a440a80130521322e20c8bc4959f106467a43a78ff60e9c0ec893b1f0a0d0c139907106c6277c06f8097159e1d841844c858ff609cc1a1893b20e24f0c4ef803f176d320e0c8818b178131be5ec8cad174931a620c8d30985f10d46388cdf037e54d46fb90891ac5255620c94411a5225546194bd7883a32225e6cb8f160a2c0412b4b859b422f644aa8c4c962f10746554b13881610646804aeb8816106467d474b883234b20e3c19b0e9502260e3808903e9223624485268fe3085429342cb906e204c1b482ca8f8b102c6d2474b84fa0eaa350c40b17b916062058d3e80c7018c554451583a208ba1cbcaeb27650d7e1cb80248273152c2a6849d2571018e793806306be10840f38b930d4231dc0fc8e212afe22a43f4841d03e222b4467888d01f2505421d86250272160402d4335972631dc07c8e211c161e6c08e878d202d04e676f8b151632205c0e48361027235b41e9893b1bf60a0c14582890ffe1fc419a833301d61dcc89380250f060acc28a874a8b0307e4abf88b1133222b444685b5102204fc97a8e0b0f063bfc6f68611023e12d439a8dfb019e160496f46a19dbe2e4c58a8b191c42189434082091c7254cc0e2823b05d2016ca0a80f32546066c408805f12f6382c3cd82d90f1a3b846fd92450d4237b441387c492eb0af489448a584e624ec42ad20b07411cd62c5929086bf3c9c031835f0842303c5c981e71c720d8463b88a50fba24ec51b46f588322d7a31dc4191a650d7e1f385b5084238846078b171626016c33e8613086a204450f81b707b623a444b88991136235c4708f9b12661c4c36883bb24021bd420c81778f92184c33e86670b6a28b43f3882f12ea21548a9873506be05dc31d4b578cfa16d40db86131022287c44b8933086a0f6c47092010dea23a41dd87c911321c4c7cd866708322f346674a91a33220924e0c07324d63552399c67d0cce16d459989c513822dac3098a1f036e0f6c474843510221cca234d0e912861c4c30788f308d2172250dcc131c3e255463d49f798f230444aa8e1c8cbf064432f4901886a286c0fc86632092302a197c1c50c5a205c4808fa72a5a27dc2e0817f065d) (q (ReplayFast.packedGroup 6 0x5de430817703f2108470f8a6f1aed0c7604e9338827b012c42b813d00960c741cb8a61025221845384397827a1f1a18ec13d014e27d209ec04b10ae04f20bbc42118f504fe2158e36827b029c025831d027a04fc0bb90e912820e5c78283f8872f0c7402580a7027a04fc0bb90e912820d841da8f0513b505de4308439072e1f740e69295141104fe02580a7027a04fc02580a702ee04f6232813c863b029c1ee8465063a0fe4235c1290d310fe60538a22863b0f7402580a708ca43a44a0914308c61a1c127866706f611ac1b08439076a276c0fc8e970e9e3eac65b948313de2ccc4f689f10f0e1e343c5882d035e03cc18e832906a211a45ff8e3720b6060c2cc81cd07f20ae482685bc876b0ed410f446b87ba029c232813f8d0e04fc2358bb3173911ae0948a3a88cb1a1c2108a1a87bb012c1ee886114110f8e4ff8c0a87bb012c053813d02ee0d844308439072e0ed63ee893b03990e5e52481851252450c9ad8359884231ca0ddc421172105de02580a710c2283409fc421120104f6430829c814f012c42b804b10c2029c57880a702ee04f41ac81bb0842102c025868502ee18b40e290e9027e205c19e89dd21d22534447862d0e4a0d14139882505621f7405188f31b1a161417b413f92823e6c2318459081634f421c833d1022277409f839d068a365c40a84c51e6e182a0ddc62d0842102c0dd4359814e29c215bc1c50d0a439c4bd839700490a3606790e483772dc45538aa323fd04f63e380a782ee071431686850096029c40b94891c7232f422b91f724960f54079836d00d206ec09e90e91282247c7cd84210e4a20943ee88f3030606440f9827104b702649d441bb9c720aca09ece391411029e1ac80a70566282421086f515da43a44a6888f12823e6c0bb81c50c5a199c40884350832333c4298a5b14ae20bc416878b067a11a40c1821503e601cc05181410b0a3452053c35902ee012c76f813d03760a3421080a715062a0412d41c1818a1db44b840a7809605dc30790e912823e6c4a184210e261fa44708edf0412071431686851ada070420e80a703e21ad41ce41c1838a18b46b689c3138e070420e81f0851b06ec2108b09161a3b7c12dc1c50c5a35b40e681c18e4a09cc1a282a9127e1c14146870307c600920ddc3b521d2250c38987e912823e6c470860f00463b7c10481c50c5a1a146b6842107ba029c6b0857d2b15029e39283e70cce204421a8ccf083a18e4413882f03e2032c1398345114a39f4154893f06ae0a0c146881504d20f0401288250376070405382b90fba00042e3825b056e11ec46543dd96d62e24408813e876b008c76f81c50c5a1c946b6842117223824584855b1bf2073413983450eda0aa41818f13051a2e2a09ec13d076a0a7430781c50c5a199c3928421172e37fc2c1833d0d16253444793bf00e607cc9988183195e37c21dac13d053a10845cb8dff1c1a03f41da413d827a3b7c2108b21164a071431687251ada4eac285858d27de4c2c2b487910c0a30e21dbc815073b0d1449f413d853a183c3338421172e38342be833d01fa1a2c4a6888f027a031406681f10eda4a0a1c9c30307e622921c0c4211a650d665778176810b1c449b7808482ef012c4308176850b1c8c3b5422b8e4618a43b541778096215c0bb8af102ee298402581770f8e0a148748945113624544a1871312823e6c307837b0cce170c0c5821f081603243ee847b090e108456d8aa1102e497c6c6920913ba0cdc5b8858500fa310448184e30bd6119411585e50dda20bc4168a2c850b29c40bbc177050a0acc210846305b243a44a0891f1f362bb48fb8a2f01e60954088841904e10cce3c2878910e509c668f84390f1a09c409f42d9883234aa159c4210c750a160bb82850832108452d8a5716ae2f0a142c4211826387c69983dd26d905de02581771c72199c2e18463050a09542108d6f16d62f3c874821f067a062c4a187dd0e2607340648487138224ec1a28f8f06ce502c80f42859c72298c71c85c3084235bc10f87dd039a0d2c392828483f710846bb41779c7207ec231825506f6012c159817708421ccc60589f113da0cf48748941039a3e6c1a28725127e09cc66790730dd6411c417882d0d92245a159c2b30842304a159c1b707b648e414ec4211c3d07ee0258e3906f607ec408843502ee108460590e912823e6c09f885317fe1e0c2cc81110ad60d4439286a5261614443e0893f1cb23c4a142c27312760ac41d5809713bd05de0db817683f738e41bd8421177d05de21083db24722c2c5838176839b107430c4063a4a6087a025c06310b2012a0b8c96523ed012e025866702e20a1430780630ec60734594805b039218b48748941107e10646198a4f14a635d43a78f05105e20b43c58b5d08d2060cab141d985760c120e6c17100960a140318763107e199c231837b0ff6073402d881703921b5c22e840b053a313454d8a9d030635d43a7882f105a1e2c23441cd80c61fec1bd8171050a1d8c87489411f36183c21c883f0cce20449868ccf10a6285c509882f105a1e2c2348183083a41c4611417180960a1403187630872170c34281c502e2016c40b9489197a0cbc0e68af721d2250446688370412115c8fb83d501e60a0c20c8407270e0acc19941cd8b8652243428cbd065e205c0e2862d21d2253444789431222) (ReplayFast.packedGroup 6 0x449c8cc9462865f128c2ed40c18d16148205ec04b017a030442c827190c22aa20aec801244a058c4c740c190b221840c7885910c210840f3823f0d0a218431288590cda08240d6863b0d364de42dd87491d92200436592251cbe1abc2549125018228dc937815d060d063e2108e14817b063c342804b065e02f413883ef09421b1c20586d9038a08dc7d283d70ddb106467446d9894209c457246c789424fc4240827108c60eb42058419177228fc11b84590d8d12868e58271081610265a38bd887df0cbc1388af1065e09c42508a6084e3187c2dd8685041209c441b81dd0ce61fe48da93f10cb2013427186d9272e4e64a2c817b0832107420490fd17560aeca19853107de466435184ae8db346d49f8804d041220dc0ee81c5046e54340cb8fa51cfa0092138caef039a108434c8e391002187c1db8c0e817b012c0c7832f04e2102c20c80bd0db21cb4376870590ae33f2376c1d70c3e10fc33486eb90ae016a36cc0bd0d93102c350c8571b4102f621084190816118c53880bd10021cb41d48d3c8cd34fc43fc86730c3e16ec342881703a2263c37c878f0db613bc91489bf24490ea640b83a8879320041d4c61f1da909c60eb804b031e0cbc30f85bb0d0a08241e48271106e077433987f9236a4fc41d48e7d272e4e64425804d02f6101420494330a7e232489580c123321a8a138c4210832261c4a08f9b123e073433486a123ee03cc08882708d431cb467946699c72169e400861f08c60edc4334517902e187c2dd919700ad138e0ee83a888cb20042fb8866879308240eb804b031e0cbc30f85bb0d0a0f2420c841d1412292c5268c87106e19cc3fc91b527e254d432c884b272e076c02687710ec205ec89591990d46145a1e4c04b031e0cbc30f88011c72108453c83a70753200410485bb0d0a20dc2d3867308c90e9e210852b1c350cbe23183c907521e541d3840b152a2a5c1978bd4874f0f241fc81d70792118c1d4879508161c2c20e8a97074e328a26bc78d0f024fd21d4c3c90752102c20c8a95152e2f5412b8cf887f3102c27143a9886a20441e483db036e10841fc840b0926261c4518d9d0306250420e8cf911c2328c3fd83bb06ae09cc1d443f987f20f2626b86d90d9219a435086eb0ea247dc08883c917f51bae5e486631aba0f263c683c91e791a866b28751180119a636486eb0d42135c36c84191a4219a467646c98dd6135c36c88110d9210646908bbd0cc623fc68d46eb8d4220dc10485011cfa2424375841d190a325a375c6a1106e082473e89090eaa1b2621a86a10d861a9642b8e0e8d43220471c88bf0d42108445e8c048d4310d421086c31c21135e26b851904ce106469044d78a32099c2108e110ff654d420e8cd6831f135c0c7463b8b7650cc46c44d790c221640fdc4211c41063e0c7804b03f620fc549863b0d162bbc26b4619838a08dc7d28685041220dc331950d0cb2230c28b44d789ae46d49f8804d03061fe430f8381102e4b1441244d7a36a060c3fc86730c3e169c9cc861909ae2b3a2d3c837041239f42d3466990ae19a2345c8571c2d18ee41f8a931c261f1458785a70e95186640b924a8b4f1a1433982090b7646d49f8804d0ff2187c16590fd22562324a1991990d7e160638c88248303060401241fb80963c9c0fd87c687af522465e895e87030e0435041fb8b022204577861f0b7607ec40b81d1145e115c8fb83d7021204440a781510296169a2f2c9470d1d06060cb81808b4f074434288170c16115c392924b07aa0ac41b68b4b22fa013c27d45819c72148430f88010a5707341dbc725076e2092271c41919f112860e28237198512462b4802288d312842ed41e1884238420c7c1ad009611a442b8519031e07843e34381892616020f0caef0c3e16ec2d18685092207ec40b81d1145e115c8fb81e10296015c14ec723279107ee14e81fb191606241c041fb83f6135e645849387b64da2248c9eb04121a1424888010ce225dc30f85bb0e4a52dc41286590a1a4662248c421164111a60258f2708d2102c20e8b13285e32aa234c6750a321a141048837031e16ec3fc8465a7e214fc87e43f9881636621eec4211a790ed61338e10872f038c084850f0572445a0f0c1110f322b520c7c2671c2505de2f58c40827b0d5c4ae410190aa0e8a053c62b2669012e025886102ee012c053813d0202215c0c78a0908323a5c21d81f920922bb440b90e91282450c74b81f90c5a1c9441287dd2afe23cc5af8183072d06f640b862d0e4a0d2441287d3200a3e9c48d931c8373027c2d39554831f108442b8419186904060258861076a04f402a837b02ee012c33385c3031e205c65e885707ba07e421d842107f248743a790e91f561e0c4a08635105e20b48a19483196e03cc0de81b9039a04040f0930b16e245d46cb410181e643a44a189110f062a9455086670b8636440808d9723fa36349048caf0afe1fc21fcc85714e10f7605389f5076b012c430804b027a0154075818f8096029c0c7846304a2215c0e68463068a51320c7c04b027a215c18e81cc820343a44a189110cce15d43c4810108d2063c10a92790922443a18ec34b0e4a0c720bbc04b10ae012c053813d0f8e215c0bb82b2872f027498e417782ee0154075ccbd0392205c1b083d31dbe522431687251ada0a2414588252306009407587ff12e9)))) (q (q (ReplayFast.packedGroup 6 0x35bc1ed881123ae0eec6f583570baa37e46b18183280246120a0c1e1070205020b8c17106b107662108c7b182607ec70f41cd83f210845bd8e11076a033c2c18984837b17545fc41058c5a20040cf8e291e6207b476d868880ab010c23180551e4e0bdc1d681cd102e0f740e483f9291206f404e83a906a21c941588105055e1fbc0cb8ea505160a243b386bf01be07620e6c3d71e4e0bdc0e682b325ca10642108a0919e638bc68a41cd88c6010c02a8f2708be0f5c17b83ad086a10ec0fc861f013a0d4439282b1104a1fbc21082d90cc23eac413841915e2073467982e929ba327417a8408886b0bdc15944098ae2116a1fcc0230d063e0a1eec61f0ffa1c7a1ebc2f70086288a12ec5a304b90eb65118a0908d60aca1d3c573252d0cfe69684251c3d0b1e21282c685ef01542318801075201544008f2705ee067c7148f3124fa06e604f872325c606e218ecd6f195a368a17bc05500863c9c17b817108c610840fd8c13179e21e430a8bf325ca0f220b8c42102e10bde02a88010c3e0e9a174c40126c6101a163ccef247a34b2138c1290366228c699425b881e30ca0fdc129241e10cc6bb4171974e310c3968c7a81d70f6c64c40bd8366228a02ac04b1102010c0258f2700aa02f40758c6d1b3a487c70c40eb81d63a5c2f240eb882a312205ec96100ab02f402a81e101d610846368c050252386205ec18f0842073405e831d180905063d68c3e817b31b470892151ad1010e0218859009602f4021827102e205040fd842110c2079a0fdc19f05d105060b88141084221840f388611c72303ca0a8801146e016c408843507b606dc23688fb11c20eec1ab893a82e321840c7414190c207ea060c6250b36126c2ea87ef104253242904043817a012c0608043028205c412d91cb08161064382425b881613aa0b8c6c90d0a118c12a81710b76187c33987f9236a4fc421f804d0816096c9cc939703b65164a7b801502f608b417b88170c16046c2b184c5106a48a4163897728661ba407490831c6a0c1c63f42f7a36a060c17b840b0dd90bde205841909262ee212dd1b50306187c21f86690dd6102c249840882e31b245bd83f904ce473c2058bd5129a223c2c184630ff61cb43ca833d277e01f48cb8d888283010c060804b02822bc438581711002118c1d483dc82e3200412d81c5033e3cc4714817084b71cb45304171a8fa49f20a0c04314e104d630f880128bd010e06080bd0096010c41b81350c5a07140a0825b0b7619cc37582090d0a05c212dc14110ae10646918e3900b5050609a81c50c5a20dc1048685028216ec0ee86730ff246d49f8819d1cfa43f4a19853f119244ac8cc84ef1049050609a81c516f60bdc3524135906e0824342846304aa050409a846304aa28bc5bd8d65179219841338617130e033c2c1894d111e0cf46ac93bf083203cc03e8ced1ce635443fd81e38c12456a09ac46304aa20dc1048685026a05062dd861f03ba19cc3fc91b527e2138c32c945903b601349cb85ab002a39cc08d85630a22182c8cc943321f904d65bd86a504ce473c4a089431f361fa46678419083a18e43968bbd176247bc3fd90888087082406080bd0d0a012c231868b0b76187c0f1833f038a010c210813504b60eb440b845723ee3e0c0a043ad826a118c5418419039a33cc400819f1e6238a431d92db0756356c40a886704fe4fe42ad8b4d1ac1096e09a81c50c3e16ec1048685138e2dac40b845723ee05061e8860b00d6096a021c1c50cc2082434284630842010c1d68419067a0f5c68c80cf0b06473c4a08943129a3e6c3f4888f199e050431c807323de060c1ad43d794ba2964408861f0b7625dc33883d71a3e034c68a8d2f08cb028c14e43ad875a187c23188010a56219a021c4210dea271c4e181c508c620040cf8f311dbe38a431d90ab25b62e1c302864110ce010c64a8b89225e017c9d4433f8182012c05e868b08c60954517833f084210640e685a719e50cfe05e846304aa012c06081e30d16108419f86c30e5a27bc4f984648d871cb434c446584121a14231872d067a0f242328815102639cc29080f3092e2fe219fc4350d862cca0f1c68b03c628240e284631002067c7988e290c764b6c240881510ce06ec21081cd1e120eac6fc827f27f2156c5a68e0883c7118c12a8a2f141a1a2c50484351022118c12a8a2f037620042108c0b07b606dc19e833f08da078c369835711fa175431c87e91bf247bc0c183a48d1722045bd868b038a078417b8e39117d0bde13391cf129a223c4a187e912823e6c2c18ccf0c7247bc19e82f68d172dec2318255145e078413391cf12823e6c45f83819d821cb460240c18096030434586c70702472c58943818f8a4fc424083810cd22c4a1c0d1b503060e02363c40b1b3d1a2e06087c687bb102c1ee463b8c3e20040cf863b1e611a269e888248c7738a49e945e5882a367a060c04b01821794271841910ae34c20b8c81702e1179602580bd0182106421081cd1a6620042f2819f20e1179671c8d771002387c3308b9708c6095460983db036e4d246f885d51bfe033c2c1868900e6119439492691ce64e9c7e0425b87aa0db413483a90ffa449c2b185d111ea07cc12d8b4a8a4316ec4bb86710953449ca9044a38b26224214ec59d0539128640a9199224e496a1f7c5750bca4d9a1ebd1ed1076) (q (ReplayFast.packedGroup 6 0x9ac8b442c185920b022adc6850c3514ae38182ae8a2f16ac11a45058dfe1e7a275c7d51abd139615487031e2510d621a82b089af25bc1e944ad9b82374c6da8caf1bb1129e1798390892701a4168447f8f4a3202236c8151e2511ae23580f9020e2de2235cb3f01fa315a22fc7471079116e0b9909c888706dc0ef8c4100e649ac6dc443f85920d5221ac03d175d10ce11e8a2e8863163c285943723d910be227844313f910865cd8425174d10766da84891b8108ce8fd8232838726ac0e195048833460c01291271e7d102e1a580e327f9102622692c087df114423b43df8f1a372a17bd12705ed0f760c1818b294a01d21edc86116fd0f5e22284d686df20641b7924a87a31e342bb80fd1d9d0de622a95530d0a0de212cc81b04b10f264b786a286ef09cc1bb43b586c222921d8c6cd22a10eb60118111095a274a1b1c19506c64a021acd12b0611002e0058358874f46348b64381890e03221bbc31120e105b6a03816c86b3143c60d43498eca151a17bd333080d0ba62b38e8c831f036c0c742d98ffe4f5a165c83907610ace0a186a880671e8c01940c98cce0322138c59313a9087631b847e84171acca9541fb8a1646fa0f3c8151699078621c8d5283b7060ca4941d98342129a0e9c197041507363c68966831f168c8b141638f220aec4ab41298afa1e3424740eb8f1a0fba05ec505074d015630a934a8097120c24288b280870154430804b017a04a49ea818f017a205c02580550252072489c93d50cda16ec31286810086118c8d98e5f104a06740cb816309ca1be425793f701d60d241bb87d908ba0f7c4378517290e2e3486286c48253015402580bd025220040c7c7f915f104a619886250d0246cc72f804d10b2108458a8aa9083234bc094898e8283181c4974129a58a1c6c40b83610c7a05040e9828907a503ae65e94890392205c31e8521230621bc14483f507a502f602a804b0cda010c05e957d025203ac42c81e681d7016c87588b1133219b4abe80ea8283460c290412990b219b4abe8a2281d73b0406bc4251a6102f605e805510b2016c2108c0f1c4210cc64e83db11ca1f0a05ec05510b2010c218404b80aa2164025818e80ab015442b80550086012c06b80bd01d60504094840b083233f40b88bd682532bec20c8817236a1fe4339861f273251649f88481009a076c4b781cd08162ee420e812917550736907842b07a1050607580d7028105c630f86730ff2205c412816329124fc424091b510e254d487e927b0e3243ba0a0c14115d646d49f8804d0ff219cc0944141883210746434129aa6a43f48cb912a817b010c02a804b01ae03ac0b891b5017a05042058af5106e04a402d843b236a065c33093f1009a12040c187f9037e106443c8c9d29ba18543c1841d14a2322468995351a2e358c2ba8b5d1a3a06f6650915c825346d49f8804d09021fe4339861f0832297c20e884b025232320a0cb37106e46d49f8804d09021fe4339861f083227e420e884b182a04a6a1987610eea050489540bd830606f405e8129288102f664580bd092633d20dec1bd083230a20dec41909262e6a0b8caeb106e46d49f884810ff219cc30f8419083a212c5258c8728661d84a9a927b028346648ad40eb916a035e06b80eb02e246d40d0861f0ff6263c339816327aa10fc9f88661258a1c6c0a081bd039a076490e8129083a2eb20ecc40b162d07363fd861f087e0504205841d183106f63fd836124261d7a0b8c0d701d605c420586d71b3505c633082670ff6465c3e6868f1282450c0b8841d037a48740949310837b301c66e842f252a367a0b8c7fb083a307c94a840b189103ae06b80eb08c6472c1278171236a068430f843f27e219cc33087fb086e483c608805b18de279ca6e90fd0ebe10742b885af22562ed46698343014209cc8994171a36a060c8e5805b09262e92075c0d704ce19846358f5f241e300c02d8e1729ba15c439c88c50f99035e41f8a7901ae03ac8da81a10c3e1fec4c7867302c64fc438d92c5028210748788a310ebd050649d83c304ca48a209ed229137d03ae06b87fb081610746cc929519ad035e41f8a791c1e387406b841d081646748da81832396187c075813d17962cbc4f08ad1037e358c3af8bf4827b07e48da81830c3e1fec91588a90fd204f48f7814114ea34e43af8d5682831fec61786a0827b2d9c5a883db027a24ea075c0d7083a472c604919d08c6472c127845f1cc642141a180ea81af46d40d093f10ce6187c3fd8a0f081610746258c21059643f4a9a90ef225620542c040558086012c02a80d7028206f40e6817103b210840f081c903f2198440b8419056610ec9428d1f0d461bcc68a41e184e21a620ecc04b008601540ec80d682e305040de81d9083205c20ecc141144507360a08880837b050450441bb8c3e2004392898e828306ec40b8463079205020ddc81708c610841e48e10828310845bd826718da033c2c18f5681af0154021814114462824330841908422d7c679843321d6450c4a0893d1a2a0acc64e94cf239e1e0c06b8d1e82e32d8474b8b5e8283010c231805504a2012c0a08105084207346364141884207640b881f90876505c10e9143116225044cc81410c3e20040dd866102521a343478b330c2a160c0de8bf283771084a0b81f90876087445588e31136118c53881bb1816) (ReplayFast.packedGroup 6 0x14846bf880107511486252878f09c203440218d871b0a205c4c389451136250c38989411f36247c30b80d50cc21a1c10f818b0b921f74243925f1af232bc6bd83370eda09545b681cd188235f42f58a2709a610ac7d644e181a2010c20a8de3106207fc4c38945113624544a08f9b0c2e198433c804323e611142f585e70bc621449fa88f90f063734281846f0fd62e046db8585188201f40c584e11baa1c243b344a9882a010c6a681751bc51296068804317a6010c068841517d50b2e40085bb0ce225dc07d82cb0951035625288570fe2129402180d100ee19ec3b5881b0c3e20044c389430fd225047cd8e390cc2010c2138ac3158e353440c881110a6213c3c1878d0c7237342908dc301aa085c0c185db230a0eac32087eb22d91dae02180d100ee23bc02180d100ee19ec3f8876b1037109c6f1476b8086034403b876b130e250c38980c90da211ec0c585b5128a226c4a08f9b0c2e38e433c84271582353440c81b71022214c26881df1266213c3c587870f1a016441688849033112c6a647f1894a215c3f848058ff620cc41a906f05de09ec54844a5894a138e3c784e30ff638e4068867900861e1430b89871282250c4a287131136378402d8dd3036e20440c580c903be1344243807324d636d2252c04301a2129403b47f1808603443aa80768f1f1a1c0688866894b010c2088d82827b1fec8cb88170f1e19cc9f883f90ece0574252871b02791f6620a8d828eab010c21384111b091c460218afc8cf7010c0688077084e2faa1b2c3651181197607e857d0cc2033419d956681a3218c0684067882a019a097d223025d034634380d08c5f18843aa46278922498a0b1c83b02c5186611d86268c0301d4388415f9d42057a250ca0b0c3103ee2fd84a0815303ec0544139a96a04e2060c68101810876317821c81d7197407542ed8c020bb224bc2371fa1082e40a820a82bb187c0ae431795e219ea167c2cf21b90a2616582ef104905de13e83ab008a0c02097c41119c9034642d80d1025e0a2460781f10c2e388433089870ffe25044a287f111c23e6c44d8b9304e60fc41d1835702ee016c0db88110896214c18b83c082ef38e48cb8da71bda05dc8f9412f81a20a24607812f03e10fc60c1818b0fde0eaa097c6171c4219844c387ff128a226c3f88b93025e016c0db87d30fb2369a097c98712823e6c47889430cc219e422a81d11c7254bc6d3835703fe20c422291f307e221449fa85e306521e0c705890f092e04bc2818dfb28e237b23f8c9590932016c22987d31b4d1fbe40080748513206406887f10c2e261c3ff894511360a24672880500b606dc13983ab030610540ef87ef1b51201671c88708513185c42a8987128a226c48a87ff0c2e11540e88e39102e0f5420a8b6f194e465c1a082730512362c1d592a700fa16140c182b103be1c2485647f198222cc43f8805b100a493c970860f0c2a265c03a8bf1129220042ea91cf17ed1fc671c87f09033034440c86171036339424c845310e310546d4481b90362156927805a903708f44ac8a2f082a329a40ccbb50932114c3f8c41517b11f6613987d88fdf01cc1ee47d98756481c1eec45304e60d045db9133039f073c95440d181a20f7411e842706762e4a1eec0d1067224d423b805b08a6109c6078e2102ea369a068c7ef0fe21f6410484530592198402d84271726303c71080cd130e1ffc408844b1282250c7cd87e910a6213c3c1878d0c72209c7058217080e0f749768dfb01a23c5a402c44b18211ffe3ee8801043e01d23f8c2c9255a1f623f7c23d16aa114c3ecc4270822369a3ead1cb1ba513462da818b019224cc26881de84af2afc55e82568fa7442c91147cd8eda038c2d1861a86bf0714aa5835e8467071411991ae8f9319349f747c780862aea3e2c0431a91148630f85bb04121a14338897709420b2c41287150a411f0e91e8d388f5b010c63047a5839238da3ccc647173d0d769278bc6812f025c1ae47958086316a3c4c0431bc51e160218be88f03183c92747718c1e3a4a3b7c263263e254a09ad18f1e46190409a476b843e23ba3b3c8010c3e263a1d7c61f20720eba3b1c5b50cca243a30ec5850b0636b2197c1a10c3a0cba234c61d08d11d866a280fd16c91d7e066833b1f7d1d560f4897e8ea7205c0e483d28ea3010c6e6474f8086377a3a5c04318bd1d266638c93247a07c239ccdc52446350a354c8591bbd145e35492c30a2d1cce9c782a88e5b184c0c581de8e3f19b4abe471180863162385c043167d1c160218c528dff010c5ba46f98f56152a10dc1f9015a086c21592fe8def465c6dc46f5a5fa0322313c62725450f5e41883d68d2f2e0c34b8b3e8ddb37546db84891b851bae9228db487933c8c1e446d9a47a2d92369c86518b91b2624f84de8d2f111c5b6456b8ada15ac2f986410d2d1b1e62b878d18c104ce3638fb302664062363c12d024a3f92362c1b30c2e42520a1c1432a1d1b0e0218ab88397072c9f044918906121424846a9802624c2352c4451bb91a860d5922c8d330b24161468b816a0bcc99044f38c2a13ca032c04316fd018603080648d130b2407343bd8c8a0ef2334c61f0c5245a231bc0431b81186e32290908bcb071411a45af808637622d3c255046115ce314955512da1bda2b1c25113050dce837837284df16ec137426ba2da))) (q (ReplayFast.packedGroup 6 0x15f46bc90e31af903ae34380eb004e0954517808d0106010c42b8342818f215c5f5408d8362031c30b8027011a261c4a2889b045d06c634380eb004e095451780830086069e2078d82818f010c0138be88107023401380430d0e020c68688570d39020e0138043011a03ac3438255145e343442b8632804f216c0138083015f218c710408390c607644c38945113602bc046835d004e34bc21181f10c2e1f3c063805b0c3e114ca1e8d670105031e0ec8987128a226c21181f10c2e1f3c046866100ea069c10f87dd00b6114ca1e81d123ee54bc40b80f301720db41ea812900d22c64705811326b902be013886301d62e4a013c42510c60234698837706ba109443181d90c2e0234013924f00b6114c0e883f92aa6020c2138c888107187c2dd845304121a140e8881707aa0dbc1348082804f076430b924f00b607644c389430e2601d4064848708f6087c3ef87e10fba062c046882908a6251444d87e912823e6c30b866103a247dca97881701e6554c1b683d5025201a452a8a4f1a3a044c0128027072e17ac0d881b5079e2134193878b0f0e246493c821d03fa031c057439783be3104039926b1a250dde21280eb011a218c5ae435d90c60d74207817486bb0234697841519f90b2e2078231884a2dc20ecc85b03b210944318c0e8107020c17b41d990c602345e0418995c22ff2075c35d01d6076402181890462185c4c3894511361f3c2128d4c846306240ec8043084a2faa0c4c08d03b203ac34380430d3904f625f8189253903ae0ec813d011a08c416591f7145e03cc0a8811102960ddc42b804301d610946f140eb930e250c389866100860e5c075878d091e15e41e38267084a370c14e8db6878f010c21280c91b6e121ca514397808610946e64377930e25047cd891f00863444683878d29be03ac2bc8d051a060ddc42b8d0e86ef1e344c389411f36010c414884d10160a74391862900c63422165c2cb06bb215c09e42cb83b2010c1658343881e10946c242cb83b20234319423183b204f4046866100862eec4eb89d917da08c48fb8a2f01e604240868111028a2f8c3c680eb091e2f842bc8bdf084a2fac902849f093600940d3836d250108c602181d9011a2eec2078bd283b3218c09e41898c52486209ec1d90c2e04f40468987128a226c0c4822f808634343e7805a831307644c38941123e04f404686610086489c6868de1081e360c8fb8457145e03cc0a781110f360f7c6e59367091e3704a2994e700860234686840f1b0606246e981a7043e40fc8198eb70fba0c34740953525da40c20ecc04317d204f642d813c82eb10946d3413d811a076430b8987128a226c09e843300b61f3c698924f1a5d04f60ec813d130e251444d8617011a016c3e78d3102ea33f20ecc1d9045e114c24c422f811a08bc207842517b508be5dc84151785076611e808d027a0764104845326e208c4084822e83b302340ec422f984a0f1a0ecc1d9175a108c5dc41d9881e10445d5413d847a11545aa41358086375420a8d7e81ab010c6e184151af503460218d35082a3532046c08d10ae138c09e408d8f1e04f434380d1026a0954517808d01aa010c1178d4f17060b2c0ec8dd6845f1e3c09e868701a204d412a8a2f011a261c4a2889b1282238430b80d5045e06dc408844b0e4a09cc1a282a913362edc14180730782077c1ab81da845f28bc10480431a9a2d9411781d91a8d08be4c38945113625047cd8043043e062c3ee85f7045e10ac269880b0bd6310492f8d408597261c4a2889b12861c4c30b8043043e062c06487dd090e110a09ac0d50f1e04f471c808d01a204d40ecc8010c3e0eda09ac34b130e251444d8617008607640db8135249e12e46ea41d9930e250c3898941008635346a78d471052062c0648487066e350c3118caf1a8a08ac6a04135836e261c4a2889b0c2e010c6eb821f03161f740ef807304e60d0c5db93c3075502360688043027a38e45e3837717d602345968bed102204d45f28801249e112c30a84d30f264f8a09ac0d100860ddc3078beb027a38e41ae408d81a2010c06a813d13ae276425281d917c22fac71c8bc717d22fb44ec89d7249e28e430a8be317be04442cc91fd04e21c8c2b9808d0269076630f88010b7608243428397294a25dc33881d9059647e407d84c90ab51296068804317d604f471c8bc717ca183c9278bec827b035406884a5027a12a427080430bc7215c6c1452184e61fec49d906f0fae456a1acd16d06b113863fd8857008613848da93f10c3e06842408521159209cc49d880520de1f5c1e186ab22b612ba290c17500b513863fd885709c207fc4c389451136250c38987e912823e6c30b80430a42353c0c58241019206dc0ef80c5090e01cc514926b0e7232bc6dc44a9894a0dde42b84a8827b12943fd80d501a2010c0e8813d0bc62f4c6bf89870316250c38980c9090e41c48cb8377008a35e45148caf1af5178e06a8857095203444c389430e261fa40ff87fb10ae010c2708dd70316090406480c5090e28a46e28caf0ded13860218dd31062261c4a187130fd207fc3308679008616d412080c9121e0314243851b14523702254c0d10f0912960688043094a13842548d851a6a185c9278d8689731c94139818b09720ac2254c0d1095114860218d4702ea375a270c78f01a2010c25284e10d0e) (q (ReplayFast.packedGroup 6 0x19840948083008610946834037800e02fc0418036825f378c2128d1081ef18b40e291f703a604540898025033a5602075c0070106009c02180eb15de2e02075c0270106010c2128aef16b500de0218d85084a33da003c12f0086009c04180d5036a001c6f18135004e02fc04180431b0e3b7c56580d501d600dc07ac62d0e464cc404d8091004a044c289929c806f020c02180bf1b0e38e40138edf01aa18b40e2868501ee39cc6b6872504e60d141ce84e505520ba4985803704d103ae05f80830086361c71c80270c5a373c0758dd7100203d209ac0830e2103de565819a81d743a44a187131282247c3078083008602fc6c38e390cc21a1c6e7865d00ee03dc6dc82b501d6371408c876d04e60d141c940f7a1d2250c3898083008602fc6c38e39004e18b439180f50fba4e249a384870306499207ac0430cba0edc03b40eb9b9e250448f82b51b8a1db413983452266050c1844007804e0714003819f28fa031a003c0071c72009c76f80830cc2010c0758dd51a9a206487487f5102204a44298943109e37343c189110c6a03d48fe930b0dda0a346e140f5958e066a075ce390106010c0758d470276099a075c661025220a471c8083004e071434286870086183c874924f128225145328a691a8a3e6c48a80eb023210ac26988511016179c406880f0f061e1c09e930b1a82350c2c289cf09121f8448b84dc81d738e45358edf0335001e05f8083008636146bf8027017e020c0218a8d0c1e493c69a8661025235f4075881706c643a44a1896b0e2616d44148a87151618b40e286850cf204d40d8813d1af2079c07b80f50e4a263c3ee9389108e231c4e782110072210c0c380070e5e12f20f3c0bf0106010c3428661025235f401381c50c1e493c69a8817027a35e487489430e2618b4392898f0fba231c10a81832ad20aaa0d8ca8d033718b46b94135902e2a342b881b10b0a160c31f85f90b7e19346bc8d7b29e607ec89792af24be1b941148113051d04a607e8128825f010c0138083017e03540da866117022e0c5b68e3916ca4bcc4d981c5132e25243fa8b7b033e18ec4008f311c52031c96d846916ee13b4347857503ce2de206ac62d075a47fa05fc12f10ae020c0fe80d5017e009c0e2867e81ab04bc20a88570086020c05f812f03fe198433c8dd51bc616d48748831128211147cd88f910a24fd428187830fd6373205fc12f10ae02fc04181fc817f087404180270cc2010c05f89af15561854a6889430e26097c13280c702022ad205fc027017e031e0cf88011e6238a493e40bf8106010c09780c7025e0f9c04181350086020c3b886610d1a250c1198945122a1c4c05f812f0106010c3b881ff004e0714316885701aa105499384c71b6e060c9c4858325b61f740399251131d035642b83e70106035209ac857026903ae1b181c50c5a453c930881703360ada05fc043010602fc09780c790ae031c20a8de2818f020c06340bf804e020c02187710cc202fc3468941123e04bc3428cbd04ae142c2c693ef01d608a498585690f2217cc8b887a9131d03ae09780430106104403b876d0b1a142c3428027197a0d8c0e2862d102e0f549ff8d6d04e60d140754233825e215c1194257825e020c0218857046610546f18db7039a3732119c21d0106010c20a8b8083b352346d740bf8106010c3b8866103b202fc53587d3159502fe013862d01060f9c05f41d9843a04bc1f38083004e0714342804306c6076428590e70b1a08cc0cd8cbd004a25ec9c5423385ba009a0ecc023038a453c930881703b2066c485839f011e0f4c1af82990926050caa4422f9b8632bc6db421d95de009a0bac57d1b9504be0ba8083008604ba0fec3e7081e18ca0bac175036a08740fe83e701061484a2e40d184ca484a063c3e70cc203440638134843b07f40da87fb232d07f601380830cc2010ca45868f1282250c7cd87e90e2607f40da91cb0ff61dc410e822f0822060c8388076845f07fc3308043042e517406291ef0e72099c84c8a28843b2e0c9118b6483fb009c31686870106010c43387fb131e4f54a4488170d0a32f416c871b245226fc0fe8183095907f6267931c83b318b40e281f5229e00fcaa58685197a205ca44898f056e023c1528f4f06be4dfc1689548836b020c9134175804e020c0218257025f103c68640bf88b208ca041c863017e11c401380bf0856071411c954d01063a2c097805b10b605d40ec8615036a20442078da883b3362c20a8dec836b103c6d383cf1b5105d66988d2f077e344a097c02703b2026404781c504725534046812301063a2c3308cc300ea43a44a08f9b02ea09cc15f875f00b604bc653417584720714661807521d2250c38988af030623cc3ee860f2a9618b47458685020241bc0fe8265103e1acc2df86bd0c160adc26540bf804e071411c8e8b036a0d0405f81d9054a0a7c0138239038a4dcc0418e8b115e060c42d81fd06e20ecc0ba8cfc83fb18b4661807511e61f74412881320dd07662aa8026836b009c11c847681d71dbc18140c78c1e1f4a046c85b004e031c745808d05962d6420a8b5e818f023401380831d1608e40e28cc300ea183c5c9841516c6493c5b9408d804e08e453f408386f2009e075808d0106009c0638617130e251444d87cf0086109442b8d4c818f02340218027018e109404141b18b0a) (ReplayFast.packedGroup 6 0x222a02bc0750c1e16d400381ff00ae019c874888b128220c4415914318f6304c1f6922a8153001c0548b2b167a470c5b940a9800e10545998b41172e111c907406786f601d4003804300ce43a44a0894322861fa438980bf059203340548c4f17b606a488c80c9284610a401a88f7111253e2066c00721d225048a18c5115ce2f72054c2c9000e43a44a187130fd225048a1837b17b22a7454d8c4d0316087c06481f9197244640d994230fbe00d405494f90b6e236c44340bf9b4e026e2138ca680cf001c0ff90e91282250c8a187e90e26019c164841500e231ec6098b1f1646483c88c81b30316032412083e9006a05e40544071800e487c63b406b9b2a015e8748941000e10546338e3f1c19001e00380830086015c564814280af001c041805180863782013c62d038a35b487b954b056d001e028885700e2048c028806b004e015c0418043000e2b0c00e800f04be098c23280e9084e01dc18387b90a59014603580570106010c02881b50136539c6e0409b804e473c2c180cf01da250a028c06b004e015c05f8083008606d433980510136146433985bb027646d204dc0430ce601442dd91b529ce065c2508b7680d7033403588570106074a035c0cd10ae03d403890e912823e6c30780570106010c0358d0d03224c9c08a8639235a016a035c07101ea033c2c190e9128624444a08f9b01d602fc066809b0246020c34380430a021fec55f805b00d62044225884f10a618c43c1874d174501ae013808301e6070403540f5819a026c09940eb81d603360418043000e2ad487489430e26033204dc057017e082404180270086146413390e91282250c7cd8713019a20dc33a8a0b01ea51cc3c1809b29a6204493840f58a32099c87489430e260334075c8570cc201c409480830086372a066c60f0106198402180071586099412f842502022902038c057004e0714041804301ee26bc11b91e080af02fc1048027038a020c3428661008603d402b80cd0b761884075861d0d1e250c48880fb106e077433984d50a0614442898135019e04bc29388030fe6121c2eb8197033a39f435f8025275613141348e730c5e01c209ac0cd01f602fc02b80eb0267010c04188571b8103ee05f80f500ae03340758043010603ec30a80071586493c5338457287903ee3308043010618743478943004e2aac6d68007019e03b63fc812e81d716ec01380830086142c740800715562b0c30a80ea819b033442b80fa819b010c0418dd3026636d40668d0d1b82064465740cd81ea02fc01380570266010c3308083026a47dc6da868729de048c2d980cd041203ec41b8e7d038a4aa421587710d1a250c48889411f361fec76f8dc1038e033c174878309ea21444088635111a351a066c123008601dc1aa80ed019a1caa09ac08301ea009c09980f3026a198402187710d1a253444781c503a63704657938d030655a20e9c0431ba5070610488371cfa1fec76f81c7275506c635a86b903371e5c2b34135808636d2099c0bf00ae03ec104899d0086020c07a8057017e009c07d8675141620dc10491ed0bf21704099851904ce19843b881c5026a262c8fb92a90f0610ac27a881100b504d641b82090cea47b42e0850b0806282c330868d12861c4c01381c5010603cc03595350eea1f742dc85c7090e39f40c1854f275600f40f941338a1619d434385710b0a53bc2b48aab14f61da49d5804924ad03ee04180430ee2009c0038ac301d7493ca69406b8cc2010c03b89cb10f5015e07a813510ae03d404181230086076434385b100ae2af405f8209026a20dc34284d50ce6198434789430046009c0e2808300861e6c1ef909727e246d42438183009a065c0f492d91f5e01ac0948dba80d7143c4bb8533004a03ec099806b04dd015e34380f5024616c4041804303b202fc01381c50d0a1e6c1ef8f770c5a03ac40b845700ad03ae04180430ee203d409181d9017e009c0e28661033603cc3b092a9102210ac075419b80860f7c330868f128253ec6e541358cc2020c021800702522ac207ac0bf004e020c021813501ea198c4d7814390ae001a07ac0f5017e020c0138043000e2ac455589af158615e425b81eb03de20a421580f30b5104ee0cb84a116fd04d60418043157a03da097c6210bb2338c0c18487257902fe05f808300862a242f18006822b205c47987dd22b5026e25f86750b1244148f6811502261704012809b0d9103de00380f5843a010c041803681d7514c1ef84f4806f215c5bf4007800e020c021812f01d6001c0da8083004e19840218037041204d407a813b01ee050c40c8d4d1a1e2b045628ac7102222546e191cf019e160c4a089431f362444211884f10a618d4417882d0c621e2c1d885268287010c013808301ee18b40e2814303361c8c251419b808610946758d030c2a493a0a1c48114d6493c30a8285155903de3428cbd01ed04ee04188ba81eb020c33080430c1e43a44a089431f361fa438980f51a1e064447984230b921f7403b8487027620646a68811109e18e48f782170382370a09dc0830086343c0c885c3004e18b440b84572496327c92f882506da4ee4a66822e81eb020c30780270c5a071402187e3249e290c67591f7102e492c08a811306da009407a87250132340c41292db0b0a1f74a3b413581d6001c0418661008604d40948dcc826b))))) (q (q (q (ReplayFast.packedGroup 6 0x185c0d9937d222242544a28427018a03cc48a874902d215c41d784b70c8e3352037c80101a2187c1b4836700de04dc15382a901164e0439082ef230652dc15e8406826f200430f839904f652942ed84af258a0284157406f82be200430f813700da11b4412406d903e1bf4148806d00de09ba09bc8010c3e0e6413d8297052a52942ed882527f6181409ad5550ae219843478941228648dc02d413393a605440d8412f85760ff41b4880101a2187c1cc827d04fe0bcca5285db06b2120417b91990b0104560578067021711441b083cd10024c4c3b340af90c602bc6d380af10c636a40578647000e218c62640af882a042c90f80ae82171054003886318ed03ee30b81b31e5502fe07c80ac80cf216c031c86300ea018c0c8860f017e4444062802f0cc21a3407687e3084607c447987dd06f6001c07d8c0f024601d4307862d00ce1144aa9863d102e327c0e486d5194a20941ea8441035611d4105811727ae0a5c4e982f707fa0c0207dc0750c1e00bc330868d00c625043f1840f021502fe03a80630fc602fa031c86300c503ae0c385b680c701d43078661005e018c34680eb12823c1469840eb80c6001c619406380ea183c01780eb00c6218c07bc0070cc231dc033c68d1282450c9778f051aed018e031873100cd03ae43180eb00c6019c07b866100ea183c017868d0e6225048a194a081ef03ac03a80fb005d03ae0318067000e01d430787310135019e07580f700ce01d43078661005e1a344a0810b9e0a36aa07bc0f700cd03ae43180ea81f7183c33094c30d1903ae075806681ef01d4307866121f200ba07ac3ab12e60c0a075c075005e105430786610d1a25047828da881534dd402d406380ea183c01780eb21d203b4054806312823c145e240638cc201d43078687000e00bc091824d21d2250c3898063128203b40fc91431e0a0252054c0750c1e00bc07590e901da25048a180f5243e02a207ad1db17b903b64a2889b12861fa44a0914303f2062c0d991192a860902075c067000e03ac4318c3281d7218c33080750c1e1a1c003802f0246093434689430e26018c63b80750c1e001c04dc85518f1019e431800700ce3132017c85b10c600bc0758425172500be431809b005e01d430780eb03221f8c4798031072a0e1c81080ed01ee216c07a40f7848641e48259451204503d66098879179d03b642d8075013603ac01890210fc63ef460740eb90b6026c0178d310c8e34ba04dc86310b6026a066cc37084a31ea04dc075005e026c05fc00718ed026e00387e3186502568e88bd080c70d8422891152a8a040202cc361020211448b283b51312007c09b4057808200fc1d5402f90c600bc02b80750c1e198403190e900b2198402d930d1729018e003806310b62d02031c0071686183c0318731000e493c59d4063800e2d0c4148687164e093410f87ff0fc21f7caa380cd167500be03a802f21d225048a181f900ae183c330805923a2016a02cc9430e2625048a18361102e086c08080f313a62622017c05700ea001c031802f00b2020642d8c7680b3090c316954b000e016c02c808104861d5a040c427184d01661218089012a183c00386611052204450a8a19004a112c4c6857100b20d1c0b688690216027c63280d318c501660038427184500be05f805700c60dec03a800701d603b404d898712861c4c06489451136062c30781b703be00bc10f86d1128216d433c881109a224cc02c808110fa21fc4838939092a1f9c34f8a3908f903b642d8c4281d7216c5d340cd8c1e198434689430e2603244a2889b031606dc0ef802f08f625047cd85b5000e19e440884d1109a24cc3788059010221f4441847d14260cca05fc0750c1e198402b80630d1a250c3898007017e1ffc0668781084e025c61388a504e6277c1d540cd80ae018c02d40bf9752493c5ce406380ea183c003866106c21144aa984011c6e1e9442d868d12861c4c0808063017e2e9a031c451102e445496a829700c502fe4e6842717320ae43fb40a98c8e2f6a02bc86300ad01c65f984f317f101ae03984de80af015c03580a900e202fc680842510b636aa05fc0750c1e21e442d80bf1f7a08c45ac40bf9a7a1094674407180d6015c0038c2b084a01c2054c06b00ae01d405480cd21d2251444d8bdd0cbe02fc68040cda3862f6205fc031124902a600390e912861c4c5cf8c2b031a01c642d8c4e80d7015c03a806b00e243a490f8941081e450c5b0926d1f7a33d2038c05700e1026e42d8c7a80e3216c0038415081e30d2035c05700ea01ac874921f1282103c9338bc480d7001c12d405780ea015c0358b6f10b6001c0388c5103f243a44a091431f7a474469f407180e2191c6d3406b90b6015c035809b082a2e5a04dc62d00ea026c8748941228649b4a7684151aed026e003841518f501ae90f800700cf105463b405790b601d4003806700ae313c5ed91c31b55015e03a800700ae019c87489451136250c38987e91282450c054860f0b6a198433c809b068e01ac6288bdd03f206cc88c818b043e032412081df01e62104062807311f205a428d858f1b2501ae03a806700d6470c038c007189901ae003879880cf001c20a90e91282450c0388c7b234a304a02bc07500ae01ac0338da7000e183c2da80bf18a22f740fc821f1082222a05fc60f0b6a001c4148c4d03f2) (ReplayFast.packedGroup 6 0x15c40a4859501e6035c2bd81a9143906d6071891d0a5a059407980d7035204dc2b8857b18ed06a629686611052061c02d8a1918c6204465080d318c9061e33087a681af035c71040bf833a065c0cf802501be0ae4180830504ee3da47a990df017d05b6005862d0eae05b20bbc1f9284d0596071818702c905b6005862d00f6070c2f04137813a05ba03dc00b068e11dc43281770c3e04dc057816d0006122c40085db074a0eac8b681a900f6078a0d4c5bb102e1d9c1e284ee826f05dc005834708ee21942288137036a06a40af83e31a5632a46b741b582ee04dc005834708ee11442158865035206d409781cf0153108430b80a8839f04bc0e08c45195230da0dacc0f241e30d46548c4283532004838417f90ca02bc5424177801606a40da817f068e11dc230817704e6208479a83a0835305fc0d441b582fe21940bc41a980160d1c23b8fa708c105fe43281b5004e19dc0bf800b068e11dc139949303520eac1b383f507ee036441085ad270230720ded2e100b506d6005834708ee038c0bf81a984e63daca49418781c6274c8ef9183057252420bfc00b068e11dc22880750856219409b817f036a06a20bfc1b502fe018c0c341b580c6057a09bd2e90015047e0de80230b2a159a07bd20f1c3503ae19783c8819b40d41c4838b06fa40aa065c0671621002e42d800a80af112c1e840278d5e097c13186bb287a1ddc238830280172194013834100ae002c06680af01ed002e432802710c6073c1a0800b10c6009c1268477085604da005c34110ca009c02b8273113e031c03180cb1b4635bc70f9223132e21ac65c800b18e5032e02b8edf1d1609cc1a0889f018e01d433385b500c6075c1bd802708c635bc6f581a916122e445868b071616387c0da861103f206fc91b8811023e22a445584bb0fd21c4c47180cb02020d5c1dd83c101d60f9414188e70fda3b9c2e6808f275d033606683ee80af21940bc802700ae03de4318e1a80af03dc1a083ef00ae001c1264057868203dc22880271d16218c09d805700ce386a07bc86301ee05e401381d90856114c09bce1b004e04dc9078c7683b3009c1a08477049a073e0418e1a81ef05e40138e8b039e10ac2398e1b00b619845c98c7701ee06fc30a8cb71bda450c39480a319b625042b8868e839f386c02d8661172631dc07b81bf0892185465b91431bda2504394868f066a15c45004187916e302a0c0c6b30e362054a94417f80c634aa0bbc27306820eac0bf93c5062250c40bb8f651ee9009e4328026826b024c7a640bfa30644a415c8180804f009c05781dc804f009c1a083ef017e03363988e39049902fe013834110c60fbc05f824d010606aa05fc34110c611441bc813b00ae018c0d540578392096440b886f194a0db40f5862d287a015c158882501321ff420c4057994a0db4a1e87211042449c64f819d0269009e4318057015e29ca005c2390682218c13980030aaa079c31681c52a960414a07808f017e2da478982a90d4e1ac435a881504d238ac3bb8025004e18fc06e85b1001502feaa581c50c5a000c410881f01a23b8c15b835f26fe4d5a03dc415030d015e43180bf04e601ec3358341019a3a2c22983dd287a076441481fb00ae1f744108801086a01d47ba8bef0e9a1f2c1f88c0880af0eac02b92a72586073a0fdce8b0c521ca478986b10d6a205414487dd100201d402d844b25c2264438981851811076622983dd00e650f4745820904e62c446b88c0d07e206dc0ec893b0756015c4ef851704e60d0439485d51e263da449b41d98fba20045a48074819b01ec70e805b036a4b844cb886b197231c205fc863035601ee1a08067000e16ec05f800304e601ec400824d1276218c1d5847707e60fd41fb81890602462c2a88f69176e3c4c39492a6817f218c0fd800703b2033405f812f174a054461983d918890336003866b10521e9c51540bf800e019c0fe8941228602fc06641fda9a250a48e78dfd1bde15c424d80a322250766003842503b107ee0fd80070896191c2128c2883f707ec224842519e907ee00380cc83e7120c2428023144a44ba0f7cfef1fda0c2c7f5417f875605fc1d141eba87a09dc13a841883cf028c2aa41e39c3e0c7463941dd90c629ca0eccb390c8e2d820e3d143089e3a1ca1a41c1981a04bc5d441b5889644b463a4137800e2e9409b8c0e8357109469441a980ce31ca0c4cf7b0745061e62587c31b4905e6057816d82da368c2078d2a82db109420a8cfa82bf10941638c3082a32ea4622936d186d050e9cc83cb272d04ee51289d2826f218c097c06f0c8e035a037c06700de04560cf8801018e078ca3e407b833e2004082957d07560e942398475025e4e52037c86300de045409b807b0d8a07e48d884270892256a09bc07b0d0e001c037824d03f20fac21591b0826b50f4a9c409587320e9c2ed406f80de10ac0fc91b100f7191c608406f869a045404b806710020344057861f024607e42dd866116aa04cc037840123ce1ec449d83a50746060c0cc827b296e1014325820d05fa4e043a28137104a0abc30288dd0ade04d436580950a320dec33080430c2e06cc9be8f07222242544a08945084e450c44d874903be01eca7c888711d648dc1f041379002187c8bf80d103f216ec330881f0e524b142188137012b0624323868f227a025209bc8010cc2)) (q (ReplayFast.packedGroup 6 0x10c0088acb00060d4c42e8561019627ac03e40638086141c0218483004600441d685990d06121403189e314222aec65e844f10ba29dc0a68b0d037e20a40fc836a80c7010c00883ad1566018c4e689d90016113c033864710ba27ac03840638032010c0118011075a1a0c65e886300c501f600186b90d5a3f843bf816080c72814535844f0c8e06fc025cac709e627445574019808600441d68ab3155a2b4c5038ad910ba191c56b401181ce00443e3886102090046082814b0276039c01186870c2e03b40b28829002226cc4da804b269626844a089431f361c4c7608439135221446b387830c3e159c5bd858d031a26dc09b89a5083e273c0c1806f0fba41c2008c007020a052c073816d155a161409d807d0d0e018c0088019014a008c1298f910b1a12320b6c13b0c2e03b40b2934b12823e6c760894d111e04140a58023090a120c89780f303e60cf4a37840d083629b45478e39148905960738043159503b6076810510ae2c92076c04301d9052e0118481045503b607680e7000e2812076c13b0c2e04140738481009626cc56393f113a22adc55780ed1e19012e30b843b29520ee44cb88510f06159c025857101e62884348413b81ce018c02189d8820b039c0218abe81cf018c24080110d72007c356800301ce218c16181b102760cc44f593f10eee16cc0b087292a120a7c082413b90b61ab400188630d721de4432814b00061ae400f82c30022039c0b0829f0542218c0d8813b13a601bc24080cb2a1252d40b2816d088a3f54114891282db019c54c416588a64e520a5c8630d72000c356885b0ef204160018011003e039c0bd40e985860582031c14b10ca052c42d814b000601bc0748165161a018c082842314b905960a5800302a3109c037414b808605440a58425158d05460a580230d0632f4240804314d6290c5638f31156e3e4c3e38007140a3e84565414b90b212049f880230d0632f43e3814b00862814535816d156d052e42c815081d303a411d823902a103a60b2885b02ca091c0748189029605fa0c4c0230d0632f42408f310196019c5088a77247a2c320bfc6ad00061ae43bf8011050205ea0b2c16504a105ee35c801f058604ca0b6d30f1595059634a892c82c30b8c0afc30500dd053653b8811162103a601180110d72120c00f86b501ce03a4001814b029a1e5c39a8151800e1f1a0a6c00310c21f1c003814b804604ec2c6892c826f26dc5bd89bb195e26d2099c3071c6a01ba097c50d1192151a03bc077086e235203bcc510872311a037c13300de010c03b885b025e07c2037c04300ee019c42d81f10016001c03741339936010c03b886319bd01be08a806f1732309c5748c16825f002c2128007182a323491e8c7c824352740fb82208217139c278860a81ef010c6df40f18ce6457a06cc0071571035e0218abc817f19cc4248775095e064a057c2d71ff5026e04d82e705ca3f2204dcfb905d6413a03dc43d059a12aa005c85b001602ba02cc161029612449c0400b90b601642288003001645945aa807b13121584099407b80160d841d1880100cd002e03d809b000607c4211800a81373ef402cc45100061a1c04d92ad06c2445405f8059049a551c23b87dd100e0a4c03a94d9074101668e580750c1e196c87489430e26016205fc45101360d840019115255a1a1c05f824d2a8e11dc3ee82930742060c47987ee817f026c08a80628137218c04d40a99f7e0b6c7dc409b90b6000c03d8d2f084607c203dc07b107e018a04bc5bb0ce203849b240959f9a03c42c8408d87360252041d24708cd01ee041807b011a109c0018647084a3232046c07b0006109c2128c1480f720fc08580ae8007218c0014071974e505c03840158b4625e2005c007002a2f0a001c85b10ca000c005808d00f6386a046c00b000612642298a730016000c03dc123011901b638987e904825154064402783f226049ad4003804e002c00182491c3601b4013800b00060924539406d804e002c00182491c36009c0058003049231c403d80030016090c1248027181206cc70e88290a4a01b4703800b08a20d848b2911523e21ec4a36924280f7000c00582490356009e0138c7700f6000c0058243004e470c607407b9c42009e03180af025e01ec04b810b004d025e0978a2a80f7002c0018243025e2e92036c1f90812016a013c6170135005669991c31869000e0bf800b068e035c013801508ee11440548003017e01ec04b8273034a187c400893b03120fcc7b483011e26036440f806d03aa2d3a06bc00b01c600541a3847708a202a405f807b01ae20047b740d78016025c0d2401580160d1c23b8451015201ec00a85c102f60d9c00182731276208c4108732815321940bc800b068e11dc22880bf0856219405483e302be03dc63940a980160d1c23b8451017e10ac43280a9181e261c9078945186a1bbc62140a9825e02a409781c1186e31141ec8150817f02fc005834708ee3ef423040bf8c5a002c044807b068e11dc215886508a205b40cf8197033a035c0908027160a02fa090c33f0b7618b404480e30ce225dc48e852d026e05942b8858f029a03cc011812103ea460c15c850f0c0619641828827296e1d343ee81a91bd61cf470441a98cd639840de40d7833a065c0cf85c300160d1c23b84510c5a022421581b5004e02fc01181b113a6) (q (ReplayFast.packedGroup 6 0x491a0fec2c9259d07ee164934c83ef0b2497641f392a201ba0f8c2c924ed07ae1648f4083cf0b2443641e38592258a0efc2c9197507761648ea483b70b2446e41d385920e420dec2c9221904de09b806e835b0bfc03741a185f601ba0cec27500dd065e164828083170bcc037417985f201ba0bbc2f500dd059e16490f082a309cc037414d8eba01ba0a0c34b00dd047e1a2806e81e31db403740eb85921df206fc2c90efd0356184806e80db09dc037406b860201ba032c2b900dd006601f806d017e074c01380890e9e079c03280510e9e20a4333801903f2102402d84151b061e942158f052afe24a44588427133201bc26985df076901963a787d9024619bc028874f0f0a0194aaf824b0cfa38e402d8811036e4bcc309818b0b6a26444c98713113617b40648c4103be12d4243806b1b690196309818b0b6a162c2cd8dcb1b6a142425b8c5d00ca016c20a8e391b0503163ba806e8113216401f406d817e00fc03688590e9d01b605f81d300da010c05f802700a2079c62e808900322fa2044c18b082a360c71c805b036e022444b892918821cb40c280c91b6a01cc93a4089882a360c71c807900b501b605f802700a2010c6e081f903ce05448ca841500b6360c1b08f05113a076c8f740658cfa20440db91911881009e05f80650086022405f8785007e3784013804b084a1aa2013c6a9004e016c91e8c5d00da06b46e0406da47a31747648dcb047e20a42e792f31b6a26449bc85a501421c4c6e983812225009e41480d70d02205c0138dd30b7619b43b388011cbe01b40ae913b01d613bc62e8dcb035e1492036c0271ba634ec0d088010ece205c41480d7035a168462e84150366360c1b083a3052e14941e981bd0282372a013c62501aa08fc62e806d1b8219bc2d081b3031619ac414844f0a4a4d6c0138dcb1152031428587130de90356414919b1b8201b462e8ec9145e372c6c181ff088a2b8a036c8290cfa07e403688a90e1d022601f8625017e2164122874f01ae010c0f3871f2a9603546e9808918ba03c40fc8de1105219f49fb8dc1048a113440881bf238226444cb851d0ec621ac2138dcb0a0605dc037859706d603cc06f955f02ce13142b58645029a0c7c06140f1a05a016a071c0e300dd032e979805a817f219401fc5af000601bc01f84271c3500fe42d85ae8047008c01f885903ce1d3a01fc0230b5e006443380cb00de00fc00780230032010c3308de1243a360c41b81791ba605c48da819d032e19cc3fc80f100b6212c1e194dd193a02fc6e08783023e3cba0bcc0430cc248746c188370096003c316860f21d2064443c9111128600c4479805b0e261f740e488170b92263c31e83c3083a1c646e081370a3e148c7ad90d71eb213a201fc0cb00de16bc0258065008607e43308de1243a360c01f8dd30c1e064499388f31172370201fc8370b5e012c0b887f900b60f0c1c2863680470064001806f10ca216c011803f0197108c025402382f20454011805b00162a1201fc731022a016c011c0671c3a48f470d4019808600fc0658c5d18e2019c00c811500450066021803f0196006462e40cb800e16bc001806f1d16032a01fc04303ba078c11d81c510b221946f08abd0e9e360c918922f1ce6016c215881109a6265449181e71dbe453c06a8619007e01940e08dcb07a207343758dc083cf109402541e380861b4a0eec85910ca10543a741d98aee0f442f3838e83ab067c41241cf80020b341698eec810711e404141c386c20e8a0b6cfbf05c23f2204bc81702da0f52008c011012d03ae00880ea81bb004406e41c180224eaa0dec01109ad06d6008855a836300441a441ab80221dca060c011018106a600887aa834700443b2419f802246620cdc01105d9064e0088496831b00449c04189802216aa0bfc01122cd05ee00891c481bf004406f416d802225ba0b2c0112451054e0089170829b00448ef414b802247e209dc011224d04de00890ee822f004435f402580220092082c0110b4619c42dd943881db1abca0f40e981d242c416990ca81d30b9c16b90a28043008417382eb1f9d039e00886f8819710446d040a580863152038c62d1049018e79d92491d45008685782e51fc5005e001885b0ef9003e00b8043001e2b0c2128a40801f010c00b800f14ce018c0108ab51592183c00388791405008600b80431482097c13287f90705003e00b80431482018c343825f0042003c13294890346001c038407da69e01ba038c24f2035018e00b8043148201c442c806280e3005c3614063884a2b0a02bc26304be14b49aa806e803b0c0c2c8806e802f005c00cc003084601ba00bc04b10ba000c037826304be098452c801706a616443d982a8802f000c037825f003a099400b89a30676006451f939d08a2114c4fc811701f2015c1a7837f2015015e131825f04c240041698ff88097010c686800300de008c694885f084e34ba017c81100ad008e0038c330086343442d8d2f0016016c91e8d30803f190c9bb40198006104c03740118096000c00f80190d721ab4008877b1fc200bc07440118032004401186b90d6a163c0cd404b8086006455f402f803206c400c801102a6274a00cc86100220eb409180430032018c0eb80710096000c037835310ba158403e89eb005e109c586404b9576281422781b30c8e012a038c06303ae) (ReplayFast.packedGroup 6 0x51e7378000828b394c16d8e4882870e0c03c401790c6005a095c6b10d4e04aa05cc3ab017201e20a0d135130504f676e82e71d7504e643180188257187c00740af9dd60b9c057412182420b5c17390a08243432416990ae82233e5416b8f98815f02bc775410f9fc60b54864410d85a63aea03cc04310c63444021886300f2218468540798086218c00380791859042e4308018812f554c04b400f801e0752084c683027903460a6816280d74d54035400f81a2003a082c1070f1a048206acfcd01a903b600080e7859a0b5c7a140e384c61ac435b873f0271035e9aa87b90265033e0678eed05c23bd2067c2db05ce3d0a054c0cf05be02a2067c0a905ca411a065c3610741030e40b80708183001c6a440bf800e2df2055d143128222b44918f450bba4a1a046c1e904a901de03b842d04d9022e00185c50086099c6e840898116022481d408b807e160c5bf4089807e0224a398dc0811305d45bf4083808204ac0cb40818dca535ca7a810a80f3215c3238d0e80b7010c6c0405982ce5192026c0431b0210546ed40278d9a460200ac019001b097c34285a3001a01340a080f1041608ec11880e300b61ba40b4802700b2022c05082a3031217041359169002a19c488f80ab033e09ba026c85706a20132013c5a304be004c00d80db031e039c0b48671004d0136006825f009a08f411f8067884e0142026c5a302d6036c026405b808e01040b4404d839616f2013c0a122d10036084802701e207940068675009a08f432286430452016a026c109004e03c400685450eb61b8c33886750c86168c12f835102de01041518295031a065c02687a3033e075414385f30e0e045a013c00d0ce2009c0338145029e500c0b0916903c61f6a033c00d0ce2168c033854122d20d449f540678b46009c2a581470062078c03d40518086001c6ed40318e4a1f02013c00d0ce2168c0a0820b01c645a43ed80a10e4e15cc3a2815e801b00341a881110212168c39287c1004e00c43cf86a70e022054028864d00ce07fc0fe854a80cf097c105819d0cd206d2028c5a3048207fc2a34031821204343a187410061009e0888109021a097c342815104f2078c01281610b82081410b911f0a561e7a006c3510222042408685a304be1a1437180f10ed2079400685ef0be617d430688610c3e18b439286290cd2014413c8863004a081402687a300ce009c29a821723160abc41380790516010c0038be71b9236cc6a48ddd1126374203cc2050eb603c4342817b0086001ca32402786a2168c12f854902de194c14a802680cf051411485490ca6016e203875480a3042407881e50ed2168c9a281eb0a920104028865502de08f41148407062d009e38382870345003608480f10eb61da4371810d0b46097c01380310a62020c0068041054606340cb81d5009b0e7c6669280801b04343d9825f004e0424078875b0d32168c1a88769009a00c432686550a6a0032026c25f004e0424078875b0d32168c1a887690c7e19142a2800d82de089c11e8229080e00340128279062d003607886e304be1a140068197055e09a41488365034500c63428a7d04be00940d4804c804f097c013892125ca13040d187d122b5009e2d180510ca60d4412f80310f420a8c38b846f004e062406d810902d100c62d180510ca60d4412f86850062181c304818901b604240b49117052a016c3d1870680b703c437186570ca6190c3ad825f02f60b02018c0f10dc6194c3b4825f0062009c3d1846e8063168c02886570ca6193c32183510d0a1acc134803101b60424061823507f6117a028c6530c86011c026c04f0a9100c632b86530c86097c0cb8025055e00c48b48c1b279a085c116403184be052c0469280804f068c26584ea804705ac3608168802319c49f685990a16043c9f7868302760414008941c8033006405f8003000e109c04080190006108c02580bf00ce045400c80bf0006109c005805b0046249c42d8c0e80470064001842710b6388200cc043003234340d380430032343401184251bbd008e021802317d20224003802727423172013c0430032008c41b800718ba009c33987f90c3e050a013cbe9036634346e980312471008e01180198086014403c8c5d003202240fc802700b6249c22690490faa2fa2013d21f1b061b5c8e18be88033010c03c8c5d03f2014400c899710d6489cabf8026803301440218ddf00f2317400c8647004d006602880431bbe20a403c8c5d0246006432385ae8033010c03c8c5d00a2291c02d8687003220048d98e5f27aa1d9c026824b0d363dc42c5949d1b9501e60218051000e00fc01380191a761c7c42c818317d2377c20a8d831c72016c0db80c11b6a310403c88968183035c42c8ddf082a360c10488011cbe121c69d8199009a060c33680c12596370406780cb1322244495e92a10ae2372c25f81c10ada189c0cd9138819738e406540838592020a037c2c901d9005600a806e812b0b2404a4243a99601ba06ec0dd00dd090612e806e81eb03d40374003800601ba11dc7cd00dd08e616493ca846f0b2495d4233859211fa0b1c16300dd08c6205806e845f0ed4037417182e201ba115c39d00dd06ae0d5806e84434a5403741e585920792072c0e500dd087616482fc842f0b241594033859200ca107c20f00dd0836164914084170cdc03741ff8592)))) (q (q (ReplayFast.packedGroup 6 0x2c401c408f849e005412a408b821e0bac16b8fd68113022483a82df1f910226175816c810707843528d808083001c5f340379bb61e248e1874a806b097c131801c805314f4075400b80162dec1ed8029006a2d6c4008037075100a60418b3f07b62df43308b8316ca00a4a6e8c9d17021e0c42b8088806b00d41ed8b7d0cc22e0c0418b3f243a2db4128800b16f601043238b8080830dec9f887f902e207fc1c6403581062cfc1ed8b7d1706470c020400b81162d6c1ed8b7d21d2250c389860f0cb62e0c4d6800b0106064459f911111e6172401a87e50135022e1ed8b7d0c1e196c5c1808b16ca4c34047408b87b62df4048804101161f7410f409187b62df432d8b8301222db490e808e81230f6c5be90e912861c4c32d860f06c204045c189ad0016001c1288b3f0122060c88888f30b9200d4368809b83f243a44a091430cb6113ca1a8fab298232dc08180ff105e20b43c58cb481230d8443a81ed052a3dfa045c08b006e2e02045c09101162db2048c4270441022e04183e700822cfc34b955b0115023e0418b3e81170f6c5be4087889e0412041c3db017d01fe06683a100f101d608882e705a63e7a010c7bf0f720082036c2510135018e12a809a80bf0e8c03c405d828a0b7c1728eec8097248c2af40418082012c4328b2e80972cd40258b331052001c593844f030d012e021885b165901060218b2c8073017c01240338e4a030a016c1c925b60d8406582950ea500a600386d90e15002e02189b1139200b4014800b134e216c91e89c4805b267c00380298052010c4d8402990ca26e2013c08f0049005e0ad843e800b01e402540038e4e0062000c0271042009c00285bb21ba097c32685c10bde000c0148001018a0a6c09a80dc800317e42f784ff000a16ec86e864d0c7e0a7c00b80010d1621242a640298bf217bc00184ff004e00142dd90dd0dd2097c32685bf0bf618fc014829f002e0a54000868b01c6153408b80330e0d00a601380050dd216fc2dd81511011000e01385bb000a43742cd859f09da14ec2fe802d073e447401c8003005100e600285bb21ba14ec2cd859f02720954092402d800a17042b2800503fe000c2dd90dd0b36167c276853b0bfa4474014c255028d00062dd800101da080403f40178bf217bc2cf9154800b001400b839f004f17ec8ad40178bf217bca71800502a2005c014802d053e1b9c01385f90bf617bc151829509ee3c041198f470e0e021c1918000805b00a401c829f1e8603b4175802d1ca500e60a880048053001419c8029000200e402080e702a1010616681ac807300140148001067201fc0a840298072001401480170dce009c2fc85fb0bde00b40208e65010e05dc15184f7052a08cc3834041800a0b840a84039802e17bc2fc882109f9005e02e8039002e00b400080411e95017600b80270bf217bc150817909fa055c4824039802e009c266805d00c63a8c79d870d00722434441806d120a048c0a580a1029238c477d8e8280db000c32785bb0c7e06b4425806d1e85017600b802d0002010600282cd02a100b601380ee802f0014013825f0bf217bc00b84fd09f20104041808b0122394c03a805d0f6a4f3c0168e68812300a410a8ea2811739b40148f4a810717bc2fc8017012101d62dd863f00ea193c4258e6500db21140218dd4808300142f785f9002e13f402082a100c5010619c806d005239b200bc00501060a7c0138017021a01b4045804102a1022e041829f004e097c2df85fb0bde215c9e7800100fe160409b406d80c600a40364083800a0544327863f109616ec086808300ea0102041c13105d601b672085c51cb901062dd804311dd00162fd85ef01ca020c00180e505460104045806d04be17042f780050dce53d405184c301420a544248859004a058412a80bb0629001607282a30009043675c82151cd903962f785f929c5022e2fc85ef0115024615084fc81170a8414f84fc80db17e42f794e3004e17e42f782a309ee0564482806d000a53d4023c8570031009e013814b0b3a162432685f90bf618fc2f780470a9e022c27e829f00fe0a5400080870f361c1a045c2a100fe000438e8086808f009c0a5859f0a7a011c150868b01d9011e0a5853d008e009c12f85c10bf217bc27e829f01da02d4261802480ff0b541668e52804f039403f864d0c7e009c2a780c50b7616fc07294bb0122052c2cd85190b763b44772808b1d310396048864d0c7e009c2a781a104be16fc0d581770006052c2cd859f0bf217f42f780e5029a453c38c810d09f905362dd85c10bf617f42f781a5073e07d415180708123052c2cf80030b360944326863f004e153c06281510057010c0038ddb084a342a013c25f0b8217f406e8027012244742dd85c102a24ee2013c18b000206b4001814b0b36167c28c84cd0b7617042fc85ef04aa50c40868edd1da23a6471384fd0d9a00ac24a919312d2009c42288211dc9043612a825f0b76170402081a51d3204340a6868b02f227ec0008ec7061e39d20a6c2151c8904360868124829717e42f784f9054613da0a3ce45042a3a62092c5bb0bf217bc72282eb05aa0b7c76e80011d8e0b3c14f91571c4e39d409282a11c4e3b442fc85ef1db213f426c86fe821b0434023868b03be000473a82cd1d8e0a4c1908ebe821b052c0868146829704f434581731db9) (q (ReplayFast.packedGroup 6 0x4a43ac844f1e0a55fc03780d900ba2504458947313321e0c04340ff8d46036207bc59d036103be343803c81b7218406d40ed84be1b7438a817e804b010c01240998086006a013c099004d01fe021807e8037010400d400b8086002a042c04301090016212800481d7010c04440678272019a030c13900c101de09c807681d304e4101405f8272017a041c1390105010609c804081cf04e41ad400b8272002a015c1390055030609c80c081cb04e43c4405b8272016a011c1390045029609c80a481c704e43ca405982720162026c1390099038609c87c481bf04e43d640db82721d3a06cc1390ea1035e09c874a81ab04e436340cf8272421a066c13904a1032e09c8a02816704e455c40b18272093a04ac1391a9d024e09c8d4c811f04e46e2408b827236fa044c1391b9d021609c8c56810304e46a2407f8272372203dc1391bad01d609c8dd080db04e46ed40638272375202ec1391b85015e09c8bea80a704e45f3404f82722f1a024c13917d9011609c8d0a807b04e4433403782722b2201ac13908b900a609c8c5a804b04e461d40218272311a00ec1391859006e09c8ba0802f04e4688400f82723772006c1391b0d000600086450ca2192c32b800f002e150c3ad800d043a01aa006c0170eb61b8429c800d03fe1c94334819f01261e8c400815322d213048c482950e0d005e007800110c2005c30d80d50b3a07fc374804f096204e406a8115011e022200bc00f002e007429d8084802f04e40ff80010a7601240078861002e00c4253807b02aa0114047401781661a22007c001002e02cc024800e802f04e43dc80170001003600687b904be098c006813306a208e200bc61b0b4607ea007c3510d11003601a854300ad000600086e10eb61ecc006802103fd0036000800f0f72005c06b87b903ce0ffc01440018272003c00d81ff0002014c00685370a5e19642b886e903fe1eec0458747004319a401e400d8272006c007886100420d4400681610046078c01840218272006c37481ff001e21843928669006e024c412850d0c0a15343389169239a234c14f82550111006e09c800f10c230f409980d506a2032c0fb86e50036153414d806300da19c40e287bd006e18b440e8181010217fc40486a1055a0b041b78290803704e400780d506a207ea00bc8d101aa017429f400f802e150c29d8351001e1ba436d80750039003e00b83510a82150c0c78025001e06f400e400f8a86005c2a080250a7607fc33486490c9e0d4401a87250f82447c007880102a632cc3808920802f0094324864f0a8614ec2a08861002e097c0ff86e900361a2c03f8165027602541508293053e00dc37481ff0092024c412911f0ab245a406381df00410256324864f0062447c7b080938e4a003a03fc0170dd2006c0ff86b10e2e00f601b800e804304e412a817308b63fd482b401b8cd2005e2a18049012a150c0108025009244d400b85d30d1204e40108861003602c42b180b700fe20041fb8cc8802f04e42a18049004a44d400b80210fa21b9401b8808804b150c299853b00921504201803d0bf217042dd80010d26033413180b50042009465980932721033601e80cd000316ec0009168819b150c067815b027900f609c85430a6615048f6865900a607fc109803d0272014c0ff80790d0a047420b846b1d2a0b9c73d40cb86a20082062c6cf27e902fe09c80d8817704e40038ddc8173054c4c7408790a621442ef86fa8097021c31c8107010e27f42178635115a179c02540b7827217942d340af827220fc03340a982721162050c6130cca08ba037c043027201bc4308db480df01bc09c8db480df04e4050806f0e0a215c6db86471b71028609c80431b65026e2499114812304e412a405182720142037c13900dd023609c800701ed022e04587bf02c101c609c8e50807b056c4a5402980fe00a401e406f800e36ca030c043000e372200bc857003a04cc030801713060186062801d023e006202fc043000e342a013cedf004d01162d1825f06a2038406d80451c5245a2022c7db0e4e3a148b0947d032a45f2014c1dd005201ac39f884903e2218c0ee802900d61cfc42481f10f6e1b7c06f805d11a2011417888ed00be174410e405f80520774035873f109207c43d982b103ba00a4035873f109207c43db805f041a07940b581e92789011602281dd005201ac39f884903e21edc36f80df00ba23442e985d111da0872022c1dd005201ac39f884903e21ecc02282b100bf0774014806b0e7e21240f88861011a02a2022c1dd005201ac39f8045013e4f1434c404583ba00a4035873f109207c436f80df041a4c52014c84900be01140ee8e6f01d601bc0f88029058a073c2a185450e7604bc05b817d004a073c162881d1046208403082b080bf00dc2118078806f2184431805f1002215c3ee87550086109c6ea87890e96376c01b930f11e62fac6a681830059017e431886110ae019a01ec38300bd00860108071007a0074042c72500eb074c3e04071807a008405c8725008a21844318141008a44d40ef8255011a03a40908075015e075c26d812d010900f64308133007a02e439283a310c601b403180710186204c1b983f30e6e046404681db055900f60a1803d01721c9403880c3268100f609c8062804315c401e802101a900f63df801d016a08dc05c4039807a) (ReplayFast.packedGroup 6 0xef403a84870192546c029401f8032005400580fd0216154c0008657003e1d043cf85050e0600ac01a811d03a20f5201ac0b7019a3fac7f883130f5e3fba015c01f0aa61d043cf87030ca6192432786430032005400580fd021600ac066811d006a0fec3d781ee8057007c2a987410f3e1acc0008457008e20f200fc657002a042c2a98001003e0244066800700a2179402a8083106e010401540558216005400f80cd0122010c05d878d017e001c00081c90ca6209c324864f0c86006400580fd27ea07644ca808d124617a4037862b24ba015441c813b093a03da02ac047009901460858015003e033400380190002012e22b803990ae013200fc6570ca6209c3218019002a002c07e810b0aa60004021804b0856014408e95072a82001c05d8a2f0f1a4fd40ec805b132226540468713124610442f480f100de1674121820f003e00e403a848701924cb40294051800217c4027c015001603f4085855300863fdc3c6804f01a9012e00c80150016042c2a980010086145408e802f81fa3fdc7f8878d0636003c7f7857d005d010604d9164804f10540104015802a006200dc0290096003a00ac04300360054003802710ae001406f4027802a198400d806f02164fa44a08f9b123e15e425b83510aa61e34a6f85572026041c31a8041018a168c02840158216010c00780270216010c02a808b008e005400180af03e501560858043001e006c037800107ae016c42b8003084a38e403c401b80360152028c319064a0cac86990bd282642d200dc10b0002006c012842500f21c8c3b34027809600a2012c04300ea01ec00386470c01006e1a8810b0002010c01287230036184c3078053084a072404f911d018601e41cf82b080371c8c31488290f1a042c000842500f2263c3ee802710a2527421584450036001c71c805a8037010c0148021043e1e9400d4041811a0292013c8290cd626444cb8713129206142e585c70306121c213821103721a34105851d17e900960858001008602ec00780df21d2183c08384251282425403c9143035e4b44056813f0019000600c8861004a015c00080070cc2009c005812901bd00be3df8ff2804b006402b80430002001c0658661004a009c02088570006014406f92e1102228e40698997014a01bc4a4950b21d21802000c04100ae038c0008aef001500060138057004a010c007844b00c2265449180e30032010401781cd011a01bc2ce80a30e4e13ec8b080012246047c1574057804e010c0fc810700ae002c02e81bf0892088c458899900be003c030c78d19e1017e22481f9004e041c0df82230032010402188a7209202ac025806f04ce027c14e808e80bb009c021804b0129015e013804300960254013804b00861124027d285001d009e00c802700de2184027807f00c203ac042864700a9013e0538040804b010c0608024804f042c01380570086003c04a80df0c2a474a013c4cd0082010c00c810b009e017400380270c2201d442b80c7005500c6212805e804f006442b80670152006402e80430182010405f80630062112c0e28007099a000c41492e1084a264403c871312d63b7c0138065018e039c87b8075030608a4762808d0b1a142c9c580dc80cb0064001842500f219ac0208043017e018c00384cd018e039c03a81831d8a1724046848701e225c2013c66b0152010400c8043017e0714036811f02a2009c032806a80db02a476f8039019e07a408f8151004e02d407a4067803201740238003084a01e4033805d0082006402180bf038a001c08f8151082a016c9548113004e44ca031c3510325017600c805d01c6185442b802501c6493c001405d8032008c07081f910ae46540014023808e008a027c04300fe0184040861510f20212020c10b0082013c02bc04301750106021804f02160304020800700ae20fc033844b25c2264c44d8019084a01e40db804302a2047c392822b296601cc3968075100204aa02bc01900ab215c001404f8216013a025c78d0095013e021804700060154027801b247a012202ac003008601540708029247a003a02ac0030086261c4a0914300aa191c91b809480ab185c012924f01bd0146225844901bd00c6023806680231094001400580460864037800306a201544a09143123e001407581070af212dc05e855d015a023c18d8327065a168c80690bd280a42d2002c003004616640378055128a226c1a880050c5a187c008807a800b01bc02a8941228648dc04a88170b32251444d835104321854002807b0fc6005c008803101e602b410d836100ed00c62cc8351013a4c74ac181688023086434380b100921b140d98f490e59001603780551282450c91b8095006e07e410c8005009246c4212842b00ee005c008836123ce0572002c0c70009008e32380038086039406d806d00a2035c0fc80870016113c001806f0c2a53a400c894106a2450c0e394c1286a1e0c03880f306521664985805d0afe42f40118e6f0061000e02180db00da014406b80e52386015c00180930392205c22781f900c653a44a09143298250d400c807101e60422031c04301b601b402880d701ca470c02b80030126072440b81f90bbe183c21780ff00c5000e02180db00da014406b80e52386015c043800b10f2327430a807100de000c1ba40878086036c02880d703f201b433080e50de6))) (q (ReplayFast.packedGroup 4 0x2740664005808e000400d81c9002a042c02180370022005c00280130079001608580470006006c00080430022005c9ea802521d225048a1881700de001400580f9024e086c1b0800c8023011c0084005808e010c00280ee8037042c00080430036014c00781b3089e32dc45488b10e2626640238003084a134c02285df007e105402d8361003e06ec03a401f8cd6040421381508037006400a804310ae000c323804901f6002c87a8004802b042c004804300fe011c00186470111001e0858047000600c40008e39000e0132009c59304e2205c314872301721f2492a40098002154c085801500320024009801b0239004e004801902160004009801b800e012a009c0090856005400580fd0216154c02180cd009e50947f9857d0035002600c8015001603f408585530002010c0048013019a3fc401787af1fde0c341898fed1fd60a2c2c340138012006400a800b01fa042c0008043000e02ec07485e523ee1e34103805b0106405c3d7879d00b20134207807d02a201e2004c01f003200540858553023a001c015822500120b44203803880130004004801300d2025a015c10b008600542a9811d01761e34003800103a2006400580fd0a2a28bc259865500b6020c08d88310a5207644c88995011a1c4c49184110bd203c4037859d041e) (q (ReplayFast.packedGroup 3 0x10c0038005004e00040028007001618043b388010006042c0048085038600f421380d101d9002e001810b0086001c0028029001602644c389430e26000420a8021084e0282005c0430216001c0028029022a18043078661000243a44a18713008e000c013802d06c21d4c080839f052e030a002c10b000a010c007810b0086001405980010036072400a800b001a4f5403a861100de004c00c400d800a042c021800c8017001408580430016003600880448017000400d844f03f2006442b8003007624a400587dd0065002e000810b0086001400d81c927aa01d433380070b96060c005400580460012005d14f25b6) (ReplayFast.packedGroup 0 0x86001c002800100220072000c0470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38998 : (runProg 6 (evenMask 217) (s38998,get4 s38998 0) p38998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h64 h78 h84 h87 h92 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2988 124),Z7082,(R u1 Z3 1)⟩,⟨(R u45 Z631 45),Z4212,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1513 u94 94),Z5042,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2236 107),(R Z5839 u56 56),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R Z164 u20 20),Z3357,(R Z7350 u16 16),(R Z164 u20 20)⟩,⟨Z934,Z4506,Z934,Z934⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5433,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6120,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z315,Z3619,Z315,Z315⟩,⟨(R Z1142 u94 94),(R Z4694 u56 56),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1889,(R Z5607 u127 127),Z1889,Z1889⟩,⟨(R u113 Z2613 113),Z6354,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z455,Z3861,Z455,Z455⟩,⟨Z1311,Z4866,Z1311,Z1311⟩,⟨Z2062,Z5712,Z2062,Z2062⟩,⟨Z2786,(R Z6715 u16 16),Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u124 Z3089 124) 128),(R Z7177 u16 16),(R u65 Z31 65)⟩,⟨(R Z749 u16 16),Z4248,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z5217,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,⟨(R u107 Z2272 107),(R (R Z5871 u56 56) u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u84 Z186 84),Z3454,Z7417,(R u84 Z186 84)⟩,⟨(R u84 Z1028 84),Z4545,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1771,Z5454,Z1771,Z1771⟩,⟨(R u49 Z2499 49),Z6184,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3683,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1160 23),(R Z4730 u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1959,Z5638,Z1959,Z1959⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6430,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z505,Z3984,Z505,Z505⟩,⟨(R (R Z1354 u92 92) u94 94),Z4927,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2090,(R Z5743 u56 56),Z2090,Z2090⟩,⟨Z2867,Z6823,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z3165 30),Z7272,(R u65 Z64 65)⟩,⟨Z813,Z4430,Z813,Z813⟩,⟨Z1585,(R Z5254 u56 56),Z1585,Z1585⟩,⟨(R u109 Z2315 109),Z6034,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,Z7585,(R u65 Z239 65)⟩,⟨(R Z1090 u87 87),Z4581,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),Z5476,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z6240 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z379 u16 16),Z3758,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1238 84),Z4782,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1987,Z5663,Z1987,Z1987⟩,⟨(R u113 Z2718 113),Z6476,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z532 43),Z4041,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1386,(R Z4987 u56 56),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5764 u56 56),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,(R (R Z6922 u16 16) u92 92),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R u124 Z3307 124) 128),(R Z7324 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4468 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5276 u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6080,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z286,Z3572,Z286,Z286⟩,⟨(R u30 Z1110 30),(R Z4636 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1862,Z5501,Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z6282 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z397,Z3810,Z397,Z397⟩,⟨Z1281,(R Z4837 u127 127),Z1281,Z1281⟩,⟨Z2032,Z5691,Z2032,Z2032⟩,⟨Z2769,(R Z6564 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z588 u16 16),Z4102,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5013,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u43 Z2214 43),(R (R Z5785 u56 56) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2963,Z7012,Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2997,Z7107,(R u65 Z19 65)⟩,⟨(R u109 Z660 109),Z4224,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u94 94),(R Z5047 u56 56),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2240 107),Z5845,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z172,Z3378,(R (R Z7358 u16 16) u92 92),Z172⟩,⟨(R u84 Z970 84),Z4514,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1742,(R Z5439 u56 56),Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R Z6130 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z328,Z3637,Z328,Z328⟩,⟨(R Z1147 u94 94),Z4702,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1913,Z5611,Z1913,Z1913⟩,⟨Z2628,Z6388,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z471 14),Z3875,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u30 Z1318 30),Z4887,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2076,Z5719,Z2076,Z2076⟩,⟨Z2804,Z6756,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 Z3108 45),(R Z7185 u16 16),(R u1 Z36 1)⟩,⟨Z758,Z4330,Z758,Z758⟩,⟨(R u30 Z1541 30),Z5235,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5968 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3462,(R Z7434 u92 92),(R u1 Z195 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4552 u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1777,Z5462,Z1777,Z1777⟩,⟨(R u113 Z2507 113),(R Z6194 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3707,Z357,Z357⟩,⟨(R u23 Z1164 23),Z4736,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1966,(R Z5643 u56 56),Z1966,Z1966⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6438,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z509,Z4004,Z509,Z509⟩,⟨(R Z1358 u94 94),(R Z4936 u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2095,(R (R Z5749 u56 56) u127 127),Z2095,Z2095⟩,⟨(R u128 Z2871 128),Z6863,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 Z3195 128),(R Z7296 u16 16),(R u65 Z68 65)⟩,⟨Z823,Z4444,Z823,Z823⟩,⟨(R u23 Z1589 23),Z5262,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2320 109),Z6042,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3521,Z7619,(R u14 Z255 14)⟩,⟨Z1095,(R Z4586 u127 127),Z1095,Z1095⟩,⟨(R u107 Z1830 107),Z5481,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R Z6248 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z383,Z3762,Z383,Z383⟩,⟨Z1242,Z4803,Z1242,Z1242⟩,⟨Z1991,Z5667,Z1991,Z1991⟩,⟨(R u113 Z2726 113),Z6484,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4047 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1403,Z4996,Z1403,Z1403⟩,⟨Z2177,Z5769,Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R Z6928 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,(R Z7329 u16 16),(R u65 Z126 65)⟩,⟨(R Z904 u20 20),Z4475,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1630,Z5298,Z1630,Z1630⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6090,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3582,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z1869,Z5587,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z6298,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z402,Z3816,Z402,Z402⟩,⟨Z1287,(R Z4845 u56 56),Z1287,Z1287⟩,⟨Z2044,Z5696,Z2044,Z2044⟩,⟨Z2774,Z6612,Z2774,Z2774⟩⟩,⟨⟨Z602,(R Z4107 u56 56),Z602,Z602⟩,⟨(R u30 Z1467 30),(R Z5017 u56 56),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2223 43),(R Z5807 u56 56),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2971,(R Z7037 u16 16),Z2971,Z2971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u43 Z3018 43),Z7125,(R u65 Z23 65)⟩,⟨(R u30 (R u14 Z677 14) 30),Z4236,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u30 (R u14 Z1527 14) 30),(R (R Z5053 u56 56) u127 127),(R u30 (R u14 Z1527 14) 30),(R u30 (R u14 Z1527 14) 30)⟩,⟨(R u43 Z2244 43),Z5855,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z176,Z3401,(R Z7377 u16 16),Z176⟩,⟨(R Z988 u87 87),Z4524,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1748,Z5444,Z1748,Z1748⟩,⟨(R (R Z2460 u16 16) u64 64),Z6148,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z335,Z3649,Z335,Z335⟩,⟨(R u23 Z1152 23),(R Z4708 u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1930 109),(R Z5616 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6410 u92 92),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u14 Z478 14),Z3882,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1322,Z4896,Z1322,Z1322⟩,⟨Z2080,Z5730,Z2080,Z2080⟩,⟨Z2816,(R Z6773 u16 16),Z2816,Z2816⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3121 45),Z7224,(R u1 Z40 1)⟩,⟨Z774,Z4350,Z774,Z774⟩,⟨(R u23 Z1577 23),Z5242,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2300 45),Z5982,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3467,Z7479,(R u65 Z221 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4562,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1781,Z5466,Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z365,Z3715,Z365,Z365⟩,⟨(R u23 Z1168 23),(R Z4747 u56 56),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1975,(R (R Z5649 u56 56) u127 127),Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6452,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z516 43),Z4011,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1362,Z4960,Z1362,Z1362⟩,⟨Z2100,Z5755,Z2100,Z2100⟩,⟨Z2876,Z6872,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z87,(R Z3235 u64 64),(R Z7305 u16 16),Z87⟩,⟨(R Z827 u78 78),(R Z4454 u56 56),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1599,(R Z5267 u127 127),Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6052,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3545,Z7664,Z263⟩,⟨Z1099,Z4600,Z1099,Z1099⟩,⟨Z1841,Z5489,Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z6266 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z388,Z3767,Z388,Z388⟩,⟨(R u84 Z1246 84),Z4808,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z1995,Z5674,Z1995,Z1995⟩,⟨(R Z2755 u56 56),(R Z6540 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4072,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1409 u92 92),(R Z5001 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2200,Z5774,Z2200,Z2200⟩,⟨(R u113 Z2924 113),Z6942,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z139,Z3321,(R Z7335 u16 16),Z139⟩,⟨Z908,Z4488,Z908,Z908⟩,⟨(R u128 Z1660 128),(R Z5303 u56 56),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2360 109),Z6102,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3589,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨Z1878,(R Z5594 u56 56),Z1878,Z1878⟩,⟨(R u49 Z2587 49),(R Z6312 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨Z1301,Z4857,Z1301,Z1301⟩,⟨Z2049,(R Z5701 u127 127),Z2049,Z2049⟩,⟨Z2778,Z6624,Z2778,Z2778⟩⟩,⟨⟨(R Z614 u92 92),Z4115,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1492,(R Z5025 u56 56),Z1492,Z1492⟩,⟨(R u107 Z2227 107),(R Z5816 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2976 124),(R Z7060 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u107 Z3041 107),Z7160,(R u65 Z27 65)⟩,⟨Z724,(R Z4240 u56 56),Z724,Z724⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5211,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u43 Z2251 43),(R Z5862 u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u84 Z181 84),Z3433,(R Z7386 u16 16),(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),Z4536,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z5449,Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R Z6170 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3670,Z348,Z348⟩,⟨(R u23 Z1156 23),(R Z4716 u56 56),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1943,Z5630,Z1943,Z1943⟩,⟨(R u124 Z2662 124),Z6422,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,⟨Z1341,Z4922,Z1341,Z1341⟩,⟨Z2085,Z5738,Z2085,Z2085⟩,⟨(R Z2836 u87 87),Z6789,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3150 109),(R Z7251 u92 92),(R u1 Z44 1)⟩,⟨Z809,Z4364,Z809,Z809⟩,⟨(R u23 Z1581 23),Z5247,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2311 45),Z6008,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3493,Z7519,(R u65 Z231 65)⟩,⟨Z1076,Z4570,Z1076,Z1076⟩,⟨(R u43 Z1792 43),Z5471,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2516 113),Z6226,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3733,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1201,Z4771,Z1201,Z1201⟩,⟨Z1981,Z5658,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6464,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z525 43),Z4031,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1382,Z4980,Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5760 u127 127),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 Z2881 128),(R Z6917 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u128 (R u124 Z3302 124) 128),(R Z7317 u16 16),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4462,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5271,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2328 109),Z6070,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z276,Z3555,Z7805,Z276⟩,⟨Z1105,(R Z4620 u127 127),Z1105,Z1105⟩,⟨Z1853,(R Z5495 u56 56),Z1853,Z1853⟩,⟨(R u113 Z2550 113),(R Z6274 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z392,Z3793,Z392,Z392⟩,⟨Z1275,Z4827,Z1275,Z1275⟩,⟨Z2018,(R Z5683 u56 56),Z2018,Z2018⟩,⟨(R Z2760 u56 56),(R Z6554 u92 92),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z573,Z4084,Z573,Z573⟩,⟨Z1416,(R Z5008 u56 56),Z1416,Z1416⟩,⟨Z2204,(R Z5779 u56 56),Z2204,Z2204⟩,⟨(R u113 Z2937 113),Z6967,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z152,Z3327,(R (R Z7343 u16 16) u92 92),Z152⟩,⟨(R u84 Z923 84),(R Z4497 u56 56),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1678,(R (R Z5309 u56 56) u127 127),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6110,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3613,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1133,Z4687,Z1133,Z1133⟩,⟨Z1885,Z5602,Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6338,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z429,Z3845,Z429,Z429⟩,⟨Z1306,Z4861,Z1306,Z1306⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨Z2782,Z6664,Z2782,Z2782⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4202,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1506,Z5034,Z1506,Z1506⟩,⟨(R u107 Z2232 107),Z5830,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2984 124),Z7068,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2989,Z7092,(R u1 Z5 1)⟩,⟨(R u45 Z634 45),Z4214,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u94 94),(R Z5043 u56 56),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2237 107),Z5841,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z165 u20 20),Z3359,(R Z7351 u16 16),(R Z165 u20 20)⟩,⟨Z936,Z4508,Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5434,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6122,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3620,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1143 u94 94),(R Z4695 u56 56),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1890,Z5608,Z1890,Z1890⟩,⟨(R u113 Z2614 113),Z6356,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u30 Z1312 30),(R Z4867 u127 127),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2064,(R Z5713 u56 56),Z2064,Z2064⟩,⟨Z2787,Z6725,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u124 Z3090 124) 128),(R (R Z7178 u16 16) u92 92),(R u65 Z32 65)⟩,⟨Z750,(R Z4252 u127 127),Z750,Z750⟩,⟨(R u30 (R u14 Z1536 14) 30),(R Z5218 u56 56),(R u30 (R u14 Z1536 14) 30),(R u30 (R u14 Z1536 14) 30)⟩,⟨(R u107 Z2273 107),Z5956,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u84 Z187 84),Z3455,Z7418,(R u84 Z187 84)⟩,⟨(R u84 Z1031 84),Z4546,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1772,Z5458,Z1772,Z1772⟩,⟨(R u49 Z2502 49),Z6186,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z353,Z3684,Z353,Z353⟩,⟨(R u23 Z1161 23),(R Z4731 u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1962,(R Z5639 u56 56),Z1962,Z1962⟩,⟨(R u124 Z2671 124),Z6432,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3998,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1355 u92 92) u94 94),Z4931,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2091,Z5745,Z2091,Z2091⟩,⟨(R u128 Z2868 128),Z6833,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u30 Z3167 30),Z7275,(R u65 Z65 65)⟩,⟨Z820,Z4432,Z820,Z820⟩,⟨(R u23 Z1586 23),Z5256,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2316 109),Z6036,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z244,Z3505,(R Z7594 u92 92),Z244⟩,⟨(R Z1091 u87 87),Z4582,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5477 u56 56),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z6242 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨(R u84 Z1239 84),(R Z4783 u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1988,Z5664,Z1988,Z1988⟩,⟨(R u113 Z2719 113),Z6478,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4042,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,Z4989,Z1397,Z1397⟩,⟨Z2155,Z5766,Z2155,Z2155⟩,⟨Z2893,(R Z6925 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 (R u124 Z3308 124) 128),(R Z7325 u16 16),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4472,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R Z5281 u56 56),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z1111,Z4644,Z1111,Z1111⟩,⟨Z1863,(R Z5504 u56 56),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z6284 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z399,Z3811,Z399,Z399⟩,⟨Z1283,Z4838,Z1283,Z1283⟩,⟨Z2035,(R Z5692 u127 127),Z2035,Z2035⟩,⟨Z2770,Z6602,Z2770,Z2770⟩⟩,⟨⟨(R Z590 u16 16),Z4104,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1436 u60 60),Z5014,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u43 Z2217 43),(R Z5788 u127 127),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2965,Z7023,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R Z7108 u92 92),(R u65 Z20 65)⟩,⟨(R u109 Z663 109),Z4228,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5049,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u107 Z2241 107),(R Z5848 u56 56),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u84 Z173 84),Z3392,(R (R Z7359 u16 16) u92 92),(R u84 Z173 84)⟩,⟨(R u84 Z971 84),Z4515,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨(R Z2457 u16 16),(R Z6132 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z330,Z3639,Z330,Z330⟩,⟨(R u23 Z1149 23),Z4703,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1918 109),Z5612,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6402,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u14 Z472 14),Z3878,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u30 Z1319 30),(R Z4890 u56 56),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2077,(R Z5721 u56 56),Z2077,Z2077⟩,⟨(R u23 Z2805 23),Z6758,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3115 45),Z7191,(R u1 Z37 1)⟩,⟨Z767,Z4331,Z767,Z767⟩,⟨Z1572,Z5236,Z1572,Z1572⟩,⟨(R u107 Z2277 107),Z5976,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3463,Z7442,(R u1 Z200 1)⟩,⟨(R u84 Z1038 84),Z4554,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1778,(R Z5463 u127 127),Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z6202,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3708,Z359,Z359⟩,⟨(R u23 Z1165 23),Z4740,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨Z2681,Z6440,Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),Z4008,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4953,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2096,(R Z5752 u127 127),Z2096,Z2096⟩,⟨Z2873,Z6869,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3209 u94 94),(R (R Z7297 u16 16) u92 92),(R u65 Z69 65)⟩,⟨(R Z824 u78 78),Z4450,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u23 Z1590 23),Z5263,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2321 109),Z6044,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z258 14),Z3524,Z7623,(R u14 Z258 14)⟩,⟨Z1096,(R Z4588 u127 127),Z1096,Z1096⟩,⟨Z1833,(R Z5484 u56 56),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6252 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨Z1243,Z4804,Z1243,Z1243⟩,⟨Z1992,(R Z5668 u56 56),Z1992,Z1992⟩,⟨Z2731,Z6486,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z551 107),(R Z4048 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1404,Z4997,Z1404,Z1404⟩,⟨Z2178,(R Z5770 u56 56),Z2178,Z2178⟩,⟨(R u49 Z2908 49),Z6933,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R Z7330 u16 16),(R u65 Z127 65)⟩,⟨(R Z905 u20 20),Z4476,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u30 Z1636 30),(R Z5299 u56 56),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6092,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z296,Z3583,Z296,Z296⟩,⟨(R u30 Z1115 30),(R Z4660 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1875,Z5588,Z1875,Z1875⟩,⟨Z2575,Z6300,Z2575,Z2575⟩⟩,⟨⟨Z403,Z3817,Z403,Z403⟩,⟨Z1290,Z4847,Z1290,Z1290⟩,⟨Z2046,(R Z5697 u127 127),Z2046,Z2046⟩,⟨Z2775,Z6616,Z2775,Z2775⟩⟩,⟨⟨Z604,(R Z4108 u56 56),Z604,Z604⟩,⟨(R u30 Z1468 30),Z5019,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2224 43),Z5809,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2972 u60 60),(R Z7054 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u107 Z3028 107) 124),(R Z7131 u92 92),(R u65 Z24 65)⟩,⟨(R u30 (R u14 Z679 14) 30),(R Z4237 u56 56),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u30 Z1528 30),(R Z5056 u127 127),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u43 Z2246 43),(R Z5856 u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u84 Z177 84),Z3403,(R Z7379 u16 16),(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),Z4528,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1749,Z5445,Z1749,Z1749⟩,⟨(R u128 Z2477 128),Z6152,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z341,Z3653,Z341,Z341⟩,⟨(R u23 Z1153 23),(R Z4713 u56 56),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1931 109),(R Z5621 u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6412 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z483,Z3883,Z483,Z483⟩,⟨(R u30 Z1324 30),(R Z4899 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2081,(R Z5731 u127 127),Z2081,Z2081⟩,⟨Z2819,(R Z6775 u16 16),Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3137 109),Z7235,(R u1 Z41 1)⟩,⟨Z775,(R Z4353 u56 56),Z775,Z775⟩,⟨Z1578,(R Z5243 u56 56),Z1578,Z1578⟩,⟨(R u45 Z2301 45),Z5984,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3488,Z7498,(R u65 Z225 65)⟩,⟨Z1042,Z4564,Z1042,Z1042⟩,⟨Z1782,Z5467,Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z366,Z3716,Z366,Z366⟩,⟨(R u23 Z1169 23),Z4749,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1976,(R Z5652 u127 127),Z1976,Z1976⟩,⟨(R u49 Z2692 49),(R Z6454 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u43 Z519 43),Z4012,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1365,Z4961,Z1365,Z1365⟩,⟨Z2101,Z5756,Z2101,Z2101⟩,⟨(R u128 Z2877 128),Z6898,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩,⟨⟨⟨Z88,(R Z3236 u64 64),(R Z7307 u16 16),Z88⟩,⟨Z828,(R Z4455 u56 56),Z828,Z828⟩,⟨Z1601,Z5268,Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6054,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3546,Z7675,(R u14 Z265 14)⟩,⟨(R u30 Z1100 30),Z4604,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨(R u49 Z2531 49),(R Z6268 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z389,Z3771,Z389,Z389⟩,⟨Z1247,(R Z4809 u56 56),Z1247,Z1247⟩,⟨Z1996,(R Z5676 u56 56),Z1996,Z1996⟩,⟨(R Z2756 u56 56),(R Z6544 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4076,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),Z5002,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,(R Z5775 u56 56),Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z6959,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z141,Z3322,(R Z7338 u16 16),Z141⟩,⟨(R u84 Z920 84),Z4492,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u128 Z1661 128),Z5305,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2361 109),Z6104,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z300,Z3601,Z300,Z300⟩,⟨Z1127,(R Z4680 u56 56),Z1127,Z1127⟩,⟨Z1879,Z5596,Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z6320,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3837,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z4858 u127 127),Z1302,Z1302⟩,⟨Z2050,(R Z5703 u56 56),Z2050,Z2050⟩,⟨Z2779,Z6638,Z2779,Z2779⟩⟩,⟨⟨(R Z615 u92 92),Z4116,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1503,Z5027,Z1503,Z1503⟩,⟨(R u107 Z2228 107),(R Z5824 u56 56),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,(R Z7062 u16 16),Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u107 Z3045 107),(R Z7173 u16 16),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z4245,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1532 30),Z5212,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u107 Z2269 107),(R Z5864 u56 56),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z182,Z3434,(R Z7388 u16 16),Z182⟩,⟨(R u84 Z1022 84),(R Z4537 u56 56),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1768,(R Z5450 u56 56),Z1768,Z1768⟩,⟨(R u49 Z2491 49),Z6174,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3672,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1157 23),(R (R Z4718 u56 56) u127 127),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1950,Z5632,Z1950,Z1950⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6424,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z499,Z3934,Z499,Z499⟩,⟨Z1342,Z4924,Z1342,Z1342⟩,⟨Z2086,(R Z5739 u56 56),Z2086,Z2086⟩,⟨(R (R Z2837 u87 87) u127 127),Z6800,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3151 109),(R Z7255 u92 92),(R u1 Z45 1)⟩,⟨Z810,(R Z4368 u127 127),Z810,Z810⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6016,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3495,Z7543,(R u65 Z232 65)⟩,⟨Z1077,Z4572,Z1077,Z1077⟩,⟨(R u43 Z1793 43),(R Z5472 u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2517 113),(R Z6234 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3735,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1204 23),Z4772,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1982,(R Z5659 u56 56),Z1982,Z1982⟩,⟨(R u113 Z2712 113),Z6466,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4032,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1383,Z4981,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5761,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2883 128),(R Z6918 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u128 (R u124 Z3303 124) 128),(R Z7320 u16 16),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4463,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1621 u127 127),Z5272,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2330 45),Z6072,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z277,Z3557,Z7818,Z277⟩,⟨(R u30 Z1106 30),Z4624,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1856,Z5497,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6276 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z393,Z3794,Z393,Z393⟩,⟨Z1276,Z4828,Z1276,Z1276⟩,⟨Z2020,Z5685,Z2020,Z2020⟩,⟨Z2763,(R Z6556 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,⟨Z1419,Z5010,Z1419,Z1419⟩,⟨Z2205,Z5781,Z2205,Z2205⟩,⟨Z2942,Z6976,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z156,Z3328,(R Z7345 u16 16),Z156⟩,⟨(R u84 Z924 84),(R Z4498 u56 56),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5312 u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6112,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z309,Z3614,Z309,Z309⟩,⟨Z1134,Z4688,Z1134,Z1134⟩,⟨Z1886,Z5603,Z1886,Z1886⟩,⟨(R u113 Z2604 113),Z6340,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z4862,Z1307,Z1307⟩,⟨Z2056,Z5709,Z2056,Z2056⟩,⟨Z2783,Z6676,Z2783,Z2783⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4204,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1507,Z5036,Z1507,Z1507⟩,⟨(R u107 Z2233 107),(R Z5833 u56 56),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2985 124),Z7069,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2990,Z7103,(R u1 Z9 1)⟩,⟨(R u109 Z657 109),Z4216,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u94 94),Z5045,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2238 107),(R Z5842 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z166 u20 20),Z3361,(R (R Z7354 u16 16) u92 92),(R Z166 u20 20)⟩,⟨(R u23 Z954 23),(R Z4512 u127 127),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5435,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6124,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z318,Z3632,Z318,Z318⟩,⟨(R Z1145 u94 94),(R Z4696 u56 56),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1892 45),Z5609,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),Z6372,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3868,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u30 Z1313 30),(R Z4872 u56 56),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2067,Z5715,Z2067,Z2067⟩,⟨Z2801,Z6742,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R Z3102 u92 92) 124),(R Z7182 u16 16),(R u65 Z34 65)⟩,⟨Z752,Z4328,Z752,Z752⟩,⟨(R u30 (R u14 Z1538 14) 30),Z5220,(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5960,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z189,Z3458,Z7419,Z189⟩,⟨(R u84 Z1034 84),Z4547,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1774,Z5459,Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6188,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z354,Z3688,Z354,Z354⟩,⟨(R u23 Z1162 23),(R Z4732 u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1964,Z5641,Z1964,Z1964⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6434,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4000,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4933 u56 56),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2093,(R Z5746 u127 127),Z2093,Z2093⟩,⟨Z2869,(R Z6842 u92 92),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u30 Z3176 30),(R Z7294 u16 16),(R u65 Z66 65)⟩,⟨Z821,Z4436,Z821,Z821⟩,⟨(R u23 Z1587 23),(R Z5257 u127 127),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2317 109),(R Z6038 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3506,Z7608,Z247⟩,⟨Z1093,Z4583,Z1093,Z1093⟩,⟨(R u107 Z1827 107),Z5479,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6244 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z381,Z3760,Z381,Z381⟩,⟨(R u84 Z1240 84),Z4801,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1989,Z5665,Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z6480,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4043,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1398,(R Z4990 u127 127),Z1398,Z1398⟩,⟨Z2175,(R Z5767 u127 127),Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R Z6926 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 (R u124 Z3309 124) 128),(R Z7327 u16 16),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4473,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1626 30),(R Z5294 u56 56),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2335 45),Z6086,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨(R u30 Z1112 30),(R Z4648 u127 127),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1866,(R (R Z5505 u56 56) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6286 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z400,Z3813,Z400,Z400⟩,⟨Z1284,Z4839,Z1284,Z1284⟩,⟨Z2041,Z5693,Z2041,Z2041⟩,⟨Z2772,Z6608,Z2772,Z2772⟩⟩,⟨⟨(R Z591 u16 16),(R Z4105 u56 56),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5015,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u43 Z2221 43),(R Z5803 u56 56),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2966,Z7024,Z2966,Z2966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z3011 43),Z7112,(R u65 Z21 65)⟩,⟨(R u109 Z664 109),Z4232,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1523 30),(R Z5050 u127 127),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2242,(R Z5852 u127 127),Z2242,Z2242⟩⟩,⟨⟨Z174,Z3395,(R (R Z7360 u16 16) u92 92),Z174⟩,⟨(R u84 Z972 84),Z4516,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1745,(R Z5442 u127 127),Z1745,Z1745⟩,⟨(R (R Z2458 u16 16) u64 64),Z6140,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z331,Z3641,Z331,Z331⟩,⟨(R u23 Z1150 23),Z4704,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1924 109),(R Z5613 u56 56),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6404,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨(R u30 Z1320 30),Z4892,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2078,Z5723,Z2078,Z2078⟩,⟨(R u23 Z2807 23),(R Z6766 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3117 45),(R Z7192 u92 92),(R u1 Z38 1)⟩,⟨Z772,Z4332,Z772,Z772⟩,⟨(R u23 Z1574 23),Z5237,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5978,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,(R Z7451 u92 92),(R u1 Z206 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4556,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1779,Z5464,Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z6206,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3710,Z360,Z360⟩,⟨(R u23 Z1166 23),Z4741,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1969,(R Z5646 u127 127),Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6442,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z511 u78 78),Z4009,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z4955,Z1360,Z1360⟩,⟨Z2097,Z5753,Z2097,Z2097⟩,⟨(R u128 Z2874 128),Z6870,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3232 u64 64),(R Z7301 u16 16),(R u65 Z70 65)⟩,⟨(R Z825 u78 78),Z4452,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1591,(R Z5264 u56 56),Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6048,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3536,Z7640,(R u14 Z261 14)⟩,⟨(R u30 Z1097 30),Z4592,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1837,Z5486,Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z3764,Z386,Z386⟩,⟨(R u84 Z1244 84),Z4805,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1993,Z5670,Z1993,Z1993⟩,⟨Z2734,Z6488,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1407 u92 92),(R Z4998 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2197,Z5772,Z2197,Z2197⟩,⟨(R u49 Z2911 49),Z6934,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,(R Z7332 u16 16),(R u65 Z128 65)⟩,⟨(R Z906 u20 20),Z4480,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5301,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6094,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3585,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1122,Z4668,Z1122,Z1122⟩,⟨Z1876,Z5592,Z1876,Z1876⟩,⟨(R u49 Z2576 49),Z6302,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z404,Z3818,Z404,Z404⟩,⟨Z1292,Z4849,Z1292,Z1292⟩,⟨Z2047,(R Z5698 u56 56),Z2047,Z2047⟩,⟨Z2776,Z6618,Z2776,Z2776⟩⟩,⟨⟨(R Z612 u92 92),Z4113,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u30 Z1470 30),(R Z5020 u127 127),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2225 43),(R Z5812 u56 56),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2973 124),(R Z7055 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 (R u107 Z3033 107) 124),(R Z7134 u92 92),(R u65 Z25 65)⟩,⟨(R u30 (R u14 Z688 14) 30),(R Z4238 u56 56),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u30 (R u14 Z1529 14) 30),Z5209,(R u30 (R u14 Z1529 14) 30),(R u30 (R u14 Z1529 14) 30)⟩,⟨(R u43 Z2247 43),(R Z5858 u56 56),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z178,Z3412,(R Z7383 u16 16),Z178⟩,⟨(R u84 Z1018 84),Z4530,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨(R u128 Z2481 128),Z6156,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z344,Z3654,Z344,Z344⟩,⟨(R u23 Z1154 23),(R Z4714 u56 56),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z1936 109),Z5623,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2659 124),Z6418,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨(R u30 Z1325 30),(R (R Z4900 u56 56) u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2082,(R Z5734 u56 56),Z2082,Z2082⟩,⟨(R Z2834 u127 127),Z6780,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3139 109),(R Z7238 u92 92),(R u1 Z42 1)⟩,⟨Z776,(R Z4356 u56 56),Z776,Z776⟩,⟨Z1579,Z5245,Z1579,Z1579⟩,⟨(R u45 Z2309 45),Z6000,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3489,Z7506,(R u65 Z226 65)⟩,⟨(R u23 Z1044 23),Z4566,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1784,Z5468,Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z369,Z3719,Z369,Z369⟩,⟨(R u23 Z1173 23),(R Z4750 u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1979,Z5653,Z1979,Z1979⟩,⟨(R u49 Z2693 49),(R Z6456 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z521 43),Z4016,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1372,(R Z4962 u56 56),Z1372,Z1372⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5757 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R Z6901 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,(R Z7308 u16 16),(R u1 Z89 1)⟩,⟨(R Z829 u78 78),(R Z4456 u56 56),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1604,Z5269,Z1604,Z1604⟩,⟨(R u109 Z2326 109),Z6056,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3547,(R Z7695 u92 92),(R u14 Z267 14)⟩,⟨(R u30 Z1103 30),(R Z4608 u56 56),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1849,(R Z5493 u127 127),Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R Z6269 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z390,Z3773,Z390,Z390⟩,⟨(R Z1251 u87 87),Z4811,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2000,Z5678,Z2000,Z2000⟩,⟨(R Z2757 u56 56),(R Z6548 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z559,Z4080,Z559,Z559⟩,⟨(R Z1411 u92 92),Z5006,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2202,Z5777,Z2202,Z2202⟩,⟨(R u113 Z2930 113),Z6963,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨Z146,Z3324,(R Z7339 u16 16),Z146⟩,⟨(R u84 Z921 84),Z4494,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u128 Z1671 128),(R Z5306 u127 127),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2363 109),(R Z6106 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3602,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1128,Z4685,Z1128,Z1128⟩,⟨Z1880,(R Z5597 u127 127),Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z6334,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3842,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1304,Z4859,Z1304,Z1304⟩,⟨Z2051,(R (R Z5704 u56 56) u127 127),Z2051,Z2051⟩,⟨Z2780,Z6640,Z2780,Z2780⟩⟩,⟨⟨(R Z616 u92 92),(R Z4120 u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1504,Z5031,Z1504,Z1504⟩,⟨(R u107 Z2229 107),Z5826,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R Z7064 u16 16),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3079 124) 128),(R Z7175 u16 16),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),Z4246,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 (R u14 Z1533 14) 30),Z5215,(R u30 (R u14 Z1533 14) 30),(R u30 (R u14 Z1533 14) 30)⟩,⟨(R u107 Z2270 107),(R (R Z5865 u56 56) u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u84 Z184 84),Z3451,(R Z7392 u16 16),(R u84 Z184 84)⟩,⟨(R u84 Z1025 84),(R Z4539 u56 56),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1769,Z5452,Z1769,Z1769⟩,⟨(R u49 Z2495 49),Z6178,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3675,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1158 23),(R (R Z4720 u56 56) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1955,(R Z5634 u56 56),Z1955,Z1955⟩,⟨(R u84 Z2664 84),Z6426,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z500,Z3976,Z500,Z500⟩,⟨Z1343,Z4925,Z1343,Z1343⟩,⟨Z2087,Z5741,Z2087,Z2087⟩,⟨(R (R Z2838 u87 87) u127 127),Z6812,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3153 u127 127),Z7266,(R u65 Z62 65)⟩,⟨Z811,Z4422,Z811,Z811⟩,⟨(R u23 Z1583 23),Z5251,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2313 109),Z6020,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3496,Z7572,(R u65 Z233 65)⟩,⟨Z1088,(R Z4574 u56 56),Z1088,Z1088⟩,⟨Z1807,Z5473,Z1807,Z1807⟩,⟨(R u113 Z2518 113),(R Z6236 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3737,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1209 23),Z4773,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1985,Z5661,Z1985,Z1985⟩,⟨(R u113 Z2713 113),Z6468,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4033 u56 56),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1384,Z4985,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5762,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2884 128),(R Z6919 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3305 128),(R Z7321 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4464,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5273 u56 56),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z6074,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z283,Z3559,Z283,Z283⟩,⟨Z1107,Z4632,Z1107,Z1107⟩,⟨Z1858,(R Z5498 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R Z6278 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z395,Z3799,Z395,Z395⟩,⟨Z1278,(R Z4834 u56 56),Z1278,Z1278⟩,⟨Z2021,Z5687,Z2021,Z2021⟩,⟨Z2764,(R Z6558 u92 92),Z2764,Z2764⟩⟩,⟨⟨(R Z586 u16 16),Z4096,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,(R Z5011 u127 127),Z1425,Z1425⟩,⟨(R u43 Z2212 43),(R Z5782 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,Z6978,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z159,Z3351,(R Z7347 u16 16),Z159⟩,⟨Z926,(R Z4499 u56 56),Z926,Z926⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5431,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6116,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3615,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1137,(R Z4692 u127 127),Z1137,Z1137⟩,⟨Z1887,(R Z5604 u56 56),Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6350,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1308 30),Z4863,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2058,Z5710,Z2058,Z2058⟩,⟨Z2784,Z6694,Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4206,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1509,(R Z5038 u56 56),Z1509,Z1509⟩,⟨(R u107 Z2234 107),(R (R Z5834 u56 56) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2986 124),Z7070,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z2991,Z7104,(R u1 Z18 1)⟩,⟨(R u109 Z659 109),Z4220,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u94 94),(R Z5046 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2239 107),(R Z5843 u56 56),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z167 u20 20),Z3375,(R (R Z7356 u16 16) u92 92),(R Z167 u20 20)⟩,⟨(R Z960 u20 20),Z4513,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1731,Z5438,Z1731,Z1731⟩,⟨Z2435,Z6128,Z2435,Z2435⟩⟩,⟨⟨(R u23 Z320 23),Z3633,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1146 u94 94),Z4701,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1905 45),Z5610,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩⟩,⟨⟨(R u14 Z466 14),Z3874,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u30 Z1314 30),Z4881,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2072 u56 56),(R Z5716 u127 127),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u23 Z2802 23),(R Z6748 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨Z35,Z3105,(R Z7184 u16 16),Z35⟩,⟨Z755,Z4329,Z755,Z755⟩,⟨(R u30 (R u14 Z1539 14) 30),(R Z5221 u127 127),(R u30 (R u14 Z1539 14) 30),(R u30 (R u14 Z1539 14) 30)⟩,⟨(R u107 Z2275 107),(R Z5966 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z194,Z3460,Z7430,Z194⟩,⟨(R (R u84 Z1036 84) u92 92),Z4548,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1775,(R Z5460 u56 56),Z1775,Z1775⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3690,Z356,Z356⟩,⟨(R u23 Z1163 23),Z4734,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1965,(R Z5642 u127 127),Z1965,Z1965⟩,⟨(R u84 Z2673 84),Z6436,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z508 u78 78),Z4003,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1357 u92 92),Z4935,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2094,(R Z5748 u56 56),Z2094,Z2094⟩,⟨Z2870,Z6857,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3179 u64 64),(R Z7295 u16 16),(R u65 Z67 65)⟩,⟨Z822,Z4440,Z822,Z822⟩,⟨Z1588,Z5258,Z1588,Z1588⟩,⟨(R u109 Z2319 109),(R Z6040 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u14 Z249 14),Z3517,Z7609,(R u14 Z249 14)⟩,⟨(R Z1094 u87 87),Z4584,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5480 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6246 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z382,Z3761,Z382,Z382⟩,⟨Z1241,Z4802,Z1241,Z1241⟩,⟨Z1990,Z5666,Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z6482,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4044,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1400,Z4992,Z1400,Z1400⟩,⟨Z2176,Z5768,Z2176,Z2176⟩,⟨(R u49 Z2898 49),(R Z6927 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 (R Z3314 u127 127) 128),(R Z7328 u16 16),(R u65 Z125 65)⟩,⟨Z883,Z4474,Z883,Z883⟩,⟨(R u30 Z1627 30),Z5296,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6088,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3581,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1113 30),Z4652,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1867,(R Z5508 u127 127),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z6296,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z401,Z3814,Z401,Z401⟩,⟨Z1286,Z4844,Z1286,Z1286⟩,⟨Z2043,(R Z5694 u56 56),Z2043,Z2043⟩,⟨Z2773,Z6610,Z2773,Z2773⟩⟩,⟨⟨Z592,(R Z4106 u56 56),Z592,Z592⟩,⟨Z1466,Z5016,Z1466,Z1466⟩,⟨(R u43 Z2222 43),Z5805,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2968 u60 60),Z7025,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u43 Z3016 43),Z7115,(R u65 Z22 65)⟩,⟨(R Z665 u78 78),Z4234,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 (R u14 Z1525 14) 30),(R Z5052 u56 56),(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u43 Z2243 43),(R Z5853 u56 56),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u84 Z175 84),Z3399,(R Z7374 u16 16),(R u84 Z175 84)⟩,⟨Z982,Z4520,Z982,Z982⟩,⟨Z1746,Z5443,Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),Z6146,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z333,Z3642,Z333,Z333⟩,⟨(R u23 Z1151 23),(R Z4706 u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1925 109),Z5615,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6406,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u14 Z477 14),Z3881,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1321,(R Z4894 u56 56),Z1321,Z1321⟩,⟨Z2079,(R Z5728 u56 56),Z2079,Z2079⟩,⟨(R Z2808 u56 56),(R Z6767 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 Z3119 45),Z7200,(R u1 Z39 1)⟩,⟨Z773,Z4338,Z773,Z773⟩,⟨Z1575,Z5241,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z218,Z3465,Z7475,Z218⟩,⟨(R (R u84 Z1040 84) u92 92),Z4560,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1780,Z5465,Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z363,Z3713,Z363,Z363⟩,⟨(R u23 Z1167 23),Z4746,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1970,(R Z5648 u56 56),Z1970,Z1970⟩,⟨(R u49 Z2687 49),Z6444,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨Z1361,Z4956,Z1361,Z1361⟩,⟨Z2099,Z5754,Z2099,Z2099⟩,⟨(R u128 Z2875 128),Z6871,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3234 u64 64),(R Z7303 u16 16),(R u65 Z71 65)⟩,⟨(R Z826 u78 78),(R Z4453 u56 56),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u23 Z1592 23),Z5266,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3540,(R Z7649 u92 92),(R u14 Z262 14)⟩,⟨Z1098,Z4596,Z1098,Z1098⟩,⟨Z1840,(R Z5487 u127 127),Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z6264 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z387,Z3765,Z387,Z387⟩,⟨(R u84 Z1245 84),Z4806,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1994,(R Z5671 u127 127),Z1994,Z1994⟩,⟨Z2754,Z6509,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z556 107),Z4064,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1408 u92 92),Z5000,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2199,(R Z5773 u127 127),Z2199,Z2199⟩,⟨Z2916,Z6940,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3320,(R (R Z7333 u16 16) u92 92),(R u65 Z130 65)⟩,⟨(R Z907 u20 20),Z4484,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1659,(R Z5302 u127 127),Z1659,Z1659⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3587,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1124,(R Z4672 u127 127),Z1124,Z1124⟩,⟨Z1877,Z5593,Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z6304,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z405,Z3823,Z405,Z405⟩,⟨Z1293,(R Z4855 u56 56),Z1293,Z1293⟩,⟨Z2048,Z5700,Z2048,Z2048⟩,⟨Z2777,Z6620,Z2777,Z2777⟩⟩,⟨⟨Z613,Z4114,Z613,Z613⟩,⟨(R u30 Z1471 30),Z5024,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2226 107),(R (R Z5813 u56 56) u127 127),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),(R Z7056 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 (R u107 Z3035 107) 124),Z7149,(R u65 Z26 65)⟩,⟨(R (R u14 Z693 14) u16 16),(R Z4239 u56 56),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u30 Z1530 30),Z5210,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u43 Z2249 43),(R (R Z5859 u56 56) u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u84 Z179 84),Z3432,(R Z7385 u16 16),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),Z4532,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1755,Z5448,Z1755,Z1755⟩,⟨Z2483,Z6160,Z2483,Z2483⟩⟩,⟨⟨(R Z347 u87 87),Z3668,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1155 23),(R Z4715 u56 56),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1939,(R Z5628 u56 56),Z1939,Z1939⟩,⟨(R u84 Z2661 84),Z6420,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨(R u30 Z1326 30),(R Z4903 u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2084,Z5736,Z2084,Z2084⟩,⟨(R (R Z2835 u87 87) u127 127),Z6787,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3141 109),(R Z7249 u92 92),(R u1 Z43 1)⟩,⟨Z808,Z4362,Z808,Z808⟩,⟨(R u23 Z1580 23),(R Z5246 u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2310 45),Z6006,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3491,Z7509,(R u65 Z227 65)⟩,⟨Z1067,Z4568,Z1067,Z1067⟩,⟨(R u43 Z1789 43),(R Z5469 u56 56),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6222,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,Z3722,Z372,Z372⟩,⟨(R u23 Z1174 23),Z4769,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1980,Z5657,Z1980,Z1980⟩,⟨(R u49 Z2694 49),Z6462,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4020,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1381,Z4964,Z1381,Z1381⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5759,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2880 128),Z6909,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u128 (R u124 Z3301 124) 128),(R Z7316 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4461,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,Z5270,Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R Z6064 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z270,Z3553,(R Z7755 u92 92),Z270⟩,⟨(R u30 Z1104 30),Z4616,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1850,Z5494,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R Z6272 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z391,Z3774,Z391,Z391⟩,⟨Z1254,Z4826,Z1254,Z1254⟩,⟨Z2017,Z5682,Z2017,Z2017⟩,⟨Z2759,(R Z6552 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z565,Z4082,Z565,Z565⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨Z2203,(R Z5778 u127 127),Z2203,Z2203⟩,⟨(R u113 Z2934 113),Z6965,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z150,Z3325,(R Z7340 u16 16),Z150⟩,⟨(R u84 Z922 84),Z4496,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5308 u56 56),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R Z2381 u78 78),(R Z6108 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u23 Z306 23),Z3603,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1131,Z4686,Z1131,Z1131⟩,⟨Z1884,Z5598,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6336,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3843,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1305,Z4860,Z1305,Z1305⟩,⟨Z2053,(R Z5707 u127 127),Z2053,Z2053⟩,⟨Z2781,Z6662,Z2781,Z2781⟩⟩,⟨⟨(R Z617 u92 92),Z4196,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1505,(R Z5032 u56 56),Z1505,Z1505⟩,⟨(R u107 Z2230 107),(R Z5828 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2983 124),(R Z7065 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u128 (R u124 Z3083 124) 128),(R Z7176 u16 16),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1534 30),Z5216,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5868 u127 127),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z185,Z3452,Z7411,Z185⟩,⟨(R u84 Z1027 84),(R Z4540 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1770,(R Z5453 u127 127),Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z6182,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3680,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1159 23),(R Z4729 u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1956,Z5636,Z1956,Z1956⟩,⟨(R u124 Z2665 124),Z6428,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨Z2088,(R Z5742 u127 127),Z2088,Z2088⟩,⟨(R (R Z2839 u87 87) u127 127),Z6814,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3158,Z7269,(R u65 Z63 65)⟩,⟨Z812,Z4426,Z812,Z812⟩,⟨Z1584,Z5252,Z1584,Z1584⟩,⟨(R u109 Z2314 109),Z6032,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,Z7574,(R u65 Z237 65)⟩,⟨(R Z1089 u87 87),(R Z4576 u56 56),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),Z5474,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6238 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3756,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4774,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1986,(R Z5662 u127 127),Z1986,Z1986⟩,⟨(R u113 Z2714 113),Z6472,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4036 u56 56),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1385,Z4986,Z1385,Z1385⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5763,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2886 128),(R Z6920 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3306 128),(R (R Z7322 u16 16) u92 92),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4466 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5275,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),Z6076,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z285,Z3561,Z285,Z285⟩,⟨(R u30 Z1109 30),(R Z4633 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1859,(R Z5499 u56 56),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6280 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z396,Z3800,Z396,Z396⟩,⟨Z1279,Z4836,Z1279,Z1279⟩,⟨Z2022,(R Z5689 u56 56),Z2022,Z2022⟩,⟨Z2768,(R Z6560 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z587 u16 16),Z4100,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1434 u20 20),Z5012,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2213 43),(R Z5784 u56 56),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,Z7010,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3352,(R Z7349 u16 16),(R Z162 u20 20)⟩,⟨Z927,(R Z4500 u56 56),Z927,Z927⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5432,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6118,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3616,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1140,(R Z4693 u56 56),Z1140,Z1140⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6352,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1309,(R Z4864 u56 56),Z1309,Z1309⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨Z2785,Z6696,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4208,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1510,Z5040,Z1510,Z1510⟩,⟨(R u107 Z2235 107),(R Z5837 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2987 124),Z7078,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38998 ok38998)
