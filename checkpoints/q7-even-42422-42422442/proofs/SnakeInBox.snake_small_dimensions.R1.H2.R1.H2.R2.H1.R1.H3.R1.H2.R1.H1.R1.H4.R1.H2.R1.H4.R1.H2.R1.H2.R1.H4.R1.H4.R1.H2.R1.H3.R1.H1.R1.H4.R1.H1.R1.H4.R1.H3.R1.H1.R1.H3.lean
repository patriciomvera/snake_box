import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s26337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 1144027566593523790) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 936842190108573704) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 1062952873400713276) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2885804043) (lf 1080971123556745246) (lf 2885804043) (lf 2885804043)) (node (lf 12953460905) (lf 7600923349557583544374) (lf 12953460905) (lf 12953460905)) (node (lf 2023635) (lf 1153018271562596372) (lf 2023635) (lf 2023635)) (lf 1675407238955302996)) (node (node (lf 12416376981) (lf 954868685058244672) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 9371954909019137376334) (lf 103916399648939) (lf 103916399648939)) (node (lf 1013431976714698912) (lf 134151156957246) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139104664527037)) (node (node (lf 1351717) (lf 9371954882630858309662) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 122609506582576) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040680) (lf 140748628934694) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326245))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 109963645616186) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967751) (lf 8707709954294892953608) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911055) (lf 9003074060844199149628) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080497671) (lf 138551552737404) (lf 2080497671) (lf 2080497671)) (node (lf 1089973376418857106) (lf 9371954895824997842998) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 614427) (lf 1044925284241702948) (lf 614427) (lf 614427)) (lf 2023607)) (node (node (lf 1269907) (lf 1144037463741677664) (lf 1269907) (lf 1269907)) (node (lf 139101174472891) (lf 122609506304014) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 6789149506826970382372) (lf 1892547) (lf 1892547)) (lf 1153061709118619870)) (node (node (lf 88859811120682653817520134) (lf 7379535391378320605224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 140750105501756) (lf 13490512007) (lf 13490512007)) (node (lf 15638012073) (lf 1044949474168602666) (lf 15638012073) (lf 15638012073)) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 12685025453) (lf 113263120072776) (lf 12685025453) (lf 12685025453)) (node (lf 132506252353737) (lf 1153002877996924942) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 140751448604740) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 149536802717704) (lf 15033720928) (lf 149536802717704) (lf 149536802717704)) (node (lf 101717107859607) (lf 8855446063959214129210) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 1071950180540858410) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140753999134904)) (node (node (lf 1548437) (lf 1144008873956327454) (lf 1548437) (lf 1548437)) (node (lf 69823216705567) (lf 950356289404665892) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549)) (lf 3162371)) (node (node (lf 57727649128487) (lf 12483657786) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 140753864646772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 8781496952580097933360) (lf 15772246187) (lf 15772246187)) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 16040386703) (lf 139651802185806) (lf 16040386703) (lf 16040386703)) (node (lf 134704470204565) (lf 114358739255310) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464106941382832) (lf 1153055660864077932) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220741) (lf 1008913531129298998) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 9371900858127027437632) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 114361558630456) (lf 2072797) (lf 2072797)) (lf 17114816699)) (node (node (lf 1319071) (lf 7084387480700872769566) (lf 1319071) (lf 1319071)) (node (lf 869298094524989600) (lf 950367284923760682) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047274535) (lf 1153055656032239652) (lf 7047274535) (lf 7047274535)) (lf 3178773)) (node (node (lf 92919941079177) (lf 927843789363068986) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 6272631650169745866760) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 1153051258790969392) (lf 132507057823917) (lf 132507057823917)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 8560081976655523119240) (lf 1144052855360962684) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 6789194527430081380360) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541540430) (lf 8707746011679214305340) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269899) (lf 11275624488) (lf 1269899) (lf 1269899)) (node (lf 1080969475564863656) (lf 9298023804341949300790) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1826967) (lf 1153024868632461332) (lf 1826967) (lf 1826967)) (lf 16980549861)) (node (node (lf 12416360585) (lf 1135014321366990912) (lf 12416360585) (lf 12416360585)) (node (lf 846779546229620890) (lf 9372081019704308629600) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 876647) (lf 129756332032108) (lf 876647) (lf 876647)) (lf 9445872513899808129212)) (node (node (lf 10773348921001831055364) (lf 100066832859176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907571875973) (lf 140752455073840) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960214593576) (lf 936845490925207594) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 123157785346106) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 140746615668744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 114362363183166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9961593097067773902854) (lf 12214362166) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339772796967) (lf 7822284280641524072506) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 846768000148668454) (lf 1810643) (lf 1810643)) (lf 17114783927)) (node (node (lf 10671579275) (lf 92369580261406) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 116008409350164) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 8560036937906308562980) (lf 1925283) (lf 1925283)) (lf 17249067261)) (node (node (lf 15503532199) (lf 8265006128515753967656) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 116011630624830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1153049059365027882) (lf 7315742795) (lf 7315742795)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 15906218149) (lf 138551887888456) (lf 15906218149) (lf 15906218149)) (node (lf 1080987069898670280) (lf 114359947870222) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 1153055658179723332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 7822320312737077985344) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820749) (lf 96767761170480) (lf 6241820749) (lf 6241820749)) (lf 2056315)) (node (node (lf 990895282853200020) (lf 109961766567966) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738356260913) (lf 1044957720103157796) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 8707709969688055742500) (lf 16443580645) (lf 16443580645)) (lf 3252619)) (node (node (lf 31339370061861) (lf 13825835086) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035209) (lf 6493920521460625080328) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930637) (lf 1044931877553029168) (lf 68727060930637) (lf 68727060930637)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853696258190) (lf 139652204838996) (lf 130853696258190) (lf 130853696258190)) (node (lf 729171) (lf 1062963870799069198) (lf 729171) (lf 729171)) (lf 16577896691)) (node (node (lf 1237015) (lf 1135014320695902262) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 9298239982621621616704) (lf 1515703) (lf 1515703)) (node (lf 778271) (lf 882808891795603516) (lf 778271) (lf 778271)) (lf 2072701)) (node (node (lf 15100813471) (lf 7600923336363444011038) (lf 15100813471) (lf 15100813471)) (node (lf 1153027619828400288) (lf 1071972721200316458) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040927463) (lf 6936768496512700645414) (lf 16040927463) (lf 16040927463)) (lf 3293461)) (node (node (lf 128104984289447) (lf 927851485944463432) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 738665109840494600) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1153024870645727282) (lf 139104127590573) (lf 139104127590573)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342104577679573002) (lf 112162400469046) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854109071898132676) (lf 1153018270757289992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058063) (lf 1062963873886076988) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1417355) (lf 1409091) (lf 1417355) (lf 1417355)) (node (lf 11289920813158002606098) (lf 9298059833138968330294) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568218308758) (lf 1153051256911921172) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1135041812513980628)) (node (node (lf 101165137297544) (lf 1135017070347386952) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224218816401005428890) (lf 950356287525617672) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 106994141370981130044981282) (lf 1071984265401319528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 1026915284316102818) (lf 116559507521576) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7822338331541218279556) (lf 122607895035960) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 936849888971784234) (lf 15638257833) (lf 15638257833)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 109964048269376) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 1062963870396416008) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662171752) (lf 17181573182) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671480967) (lf 12482797626) (lf 10671480967) (lf 10671480967)) (node (lf 34638307680295) (lf 9371810782835944980538) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056415) (lf 140748629737510) (lf 2056415) (lf 2056415)) (lf 17249001705)) (node (node (lf 10805797013) (lf 11544018974) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 122607358967856) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 1153014974101405732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249067201)) (node (node (lf 8486322021408760414342) (lf 8265069178910537269288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534404) (lf 122609506746436) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 6936804530807277813808) (lf 16040960235) (lf 16040960235)) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 11879669903) (lf 123158993305676) (lf 11879669903) (lf 11879669903)) (node (lf 1728707) (lf 747675607630135310) (lf 1728707) (lf 1728707)) (node (lf 132507057660081) (lf 1071986467645800556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685179542) (lf 9298077853035035983936) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305037) (lf 1062946279820984368) (lf 15101305037) (lf 15101305037)) (lf 8523833451)) (node (node (lf 10551960982613777399822) (lf 123155906297886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 116009617309734) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 140748494716964) (lf 15906676933) (lf 15906676933)) (lf 3178761)) (node (node (lf 57728185999397) (lf 16912842876) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044949476249747592) (lf 792721504474628104) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590604) (lf 936856486444302384) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195205))) (node (node (node (lf 9740205152082650513412) (lf 837759151492251678) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 138554572243056) (lf 4362477609) (lf 4362477609)) (node (lf 680007) (lf 1153055654555844622) (lf 680007) (lf 680007)) (lf 16846315699)) (node (node (lf 1302679) (lf 900827140340645946) (lf 1302679) (lf 1302679)) (node (lf 1531963) (lf 9371873840927309676616) (lf 1531963) (lf 1531963)) (node (lf 1826975) (lf 1071960076145508412) (lf 1826975) (lf 1826975)) (lf 14020088513050675216444)) (node (node (lf 303139) (lf 9298023791147809767454) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 950360688256548912) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 8560118003799113007142) (lf 16577847527) (lf 16577847527)) (lf 3473695)) (node (node (lf 101716705222821) (lf 1144024268058640456) (lf 101716705222821) (lf 101716705222821)) (node (lf 1495245658989871172) (lf 6272640657369000624136) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 9298240007368016167084) (lf 8707709980683172020280) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 131953610063926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920488879339945998) (lf 8560117987306438590472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 8707908141265799938108) (lf 16175194319) (lf 16175194319))) (node (node (lf 1679533) (lf 109962706837576) (lf 1679533) (lf 1679533)) (node (lf 133603213598867) (lf 8265096208204882935862) (lf 133603213598867) (lf 133603213598867)) (node (lf 761931) (lf 828752502127525924) (lf 761931) (lf 761931)) (lf 8523800631)) (node (node (lf 2080595987) (lf 1135023665269669972) (lf 2080595987) (lf 2080595987)) (node (lf 1423205656265465914) (lf 1044957718224109576) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876163) (lf 140753461575790) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718)) (node (node (lf 1368103) (lf 139649252048936) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 122609506680892) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 114360618303530) (lf 15638241449) (lf 15638241449)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884139) (lf 123158187999296) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178595529) (lf 1153049057083326472) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363565) (lf 1071986461069115454) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 927828394254614662) (lf 13691543628) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730988573316399126) (lf 7600977394952135344186) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 93469226287146) (lf 1728667) (lf 1728667)) (lf 17248985273)) (node (node (lf 1548443) (lf 918828892587393054) (lf 1548443) (lf 1548443)) (node (lf 69823350956087) (lf 14161281086) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 8560081973902582349860) (lf 7047258149) (lf 7047258149)) (lf 17248952545)) (node (node (lf 22542605918217) (lf 9298167911833444024360) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 140753059438696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 7231970450385677025328) (lf 16846282987) (lf 16846282987)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 16040468623) (lf 116562057658446) (lf 16040468623) (lf 16040468623)) (node (lf 64327135043605) (lf 936849887092736014) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419117745) (lf 1153051262549065832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243039678052057092) (lf 864791194952532022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1405158271937331240) (lf 9371873836529263165504) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353237) (lf 846774597218435122) (lf 16980353237) (lf 16980353237)) (lf 16980599019)) (node (node (lf 999887088878043286) (lf 6863008537417445982238) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197728441) (lf 950360687853895722) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 140751448342564) (lf 15369543845) (lf 15369543845)) (lf 3408145)) (node (node (lf 57727649128457) (lf 954863188104085558) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181279307) (lf 114359947821064) (lf 7181279307) (lf 7181279307)) (node (lf 139104127639725) (lf 1071971072335527984) (lf 139104127639725) (lf 139104127639725)) (lf 3342661))) (node (node (node (lf 13490004101) (lf 900827138461597726) (lf 13490004101) (lf 13490004101)) (node (lf 1369155863667154984) (lf 7527109351664846848054) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 581655) (lf 140748226986004) (lf 581655) (lf 581655)) (lf 68727329300565)) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 9371954907919625748556) (lf 67624059232299) (lf 67624059232299)) (node (lf 193520556818524) (lf 13959954494) (lf 193520556818524) (lf 193520556818524)) (lf 141304224768237)) (node (node (lf 1351843) (lf 8265060166213724373022) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 116010288398384) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 8707709970787567370278) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 128105521160357) (lf 1144026467081896012) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027432139) (lf 747672309095251976) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 1071971072872398904) (lf 1957999) (lf 1957999)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 128105521160329) (lf 1144030865128407124) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432133) (lf 8560054936911655288840) (lf 14027432133) (lf 14027432133)) (node (lf 13503584177088541573222) (lf 140750105329724) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2885902347) (lf 1134996726899245086) (lf 2885902347) (lf 2885902347)) (node (lf 16174686377) (lf 7822284278442500816950) (lf 16174686377) (lf 16174686377)) (node (lf 1728663) (lf 936849887495389204) (lf 1728663) (lf 1728663)) (lf 16980549875)) (node (node (lf 10805764233) (lf 954870336271843392) (lf 10805764233) (lf 10805764233)) (node (lf 103916399648923) (lf 9372081009808703979598) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 17181179966) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445872513900345131228)) (node (node (lf 1315073083908046852) (lf 9372026940224896368670) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 125907840344261) (lf 1044951123838697520) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 1044949473900167206) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 112162668904506) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858267791) (lf 1153024867827154952) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1153051259596275772) (lf 17114718415) (lf 17114718415))) (node (node (lf 5301854223) (lf 139651064365182) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 9372080996614564446262) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1007643) (lf 140748495519780) (lf 1007643) (lf 1007643)) (lf 17114783987)) (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 12685107373) (lf 140752454795278) (lf 12685107373) (lf 12685107373)) (node (lf 1892515) (lf 6936723459416915230756) (lf 1892515) (lf 1892515)) (lf 1153061709118554334)) (node (node (lf 10847144912192639614982) (lf 9371783751342576058408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 140751649865788) (lf 15503843527) (lf 15503843527)) (node (lf 8855486620552901755048) (lf 1062963872678117418) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195187))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (node (lf 130304812916909) (lf 116561655005256) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322191048) (lf 801728704132038670) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419363537) (lf 1153049061109858372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18254004232) (lf 15033983072) (lf 18254004232) (lf 18254004232)) (node (lf 135802102669479) (lf 9298167921729048674362) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 801737501433020464) (lf 6510321749) (lf 6510321749)) (lf 135256306679992)) (node (node (lf 1810581) (lf 100066161770526) (lf 1810581) (lf 1810581)) (node (lf 69823216672799) (lf 1004399484933111844) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 1153022670682914852) (lf 7852564517) (lf 7852564517)) (lf 3187075)) (node (node (lf 31338833174537) (lf 12886310976) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 140753864745076) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 9002857881465015205936) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 96768433111182) (lf 123159530176596) (lf 96768433111182) (lf 96768433111182)) (node (lf 1098999269653364932) (lf 140747018321934) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818463007429755056) (lf 1153055660998295662) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1745045) (lf 1080963977066709046) (lf 1745045) (lf 1745045)) (node (lf 12953526455) (lf 8855446067257749012544) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1044936279357980728) (lf 794719) (lf 794719)) (lf 16846315707)) (node (node (lf 12953329823) (lf 8264979101420431556638) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620096901296) (lf 116012436766762) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927719) (lf 8560054953404329705510) (lf 7449927719) (lf 7449927719)) (lf 3195157)) (node (node (lf 128104447402149) (lf 1080966176693944378) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 6493992579054663139336) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091597) (lf 1153052358302613552) (lf 139104396091597) (lf 139104396091597)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 8560118009301034123400) (lf 102266795671606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738501) (lf 6936768480020026228744) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735787) (lf 8781532987974186729532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400971) (lf 878301994170105896) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 9371810780636921724982) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 114359141908500) (lf 2023623) (lf 2023623)) (lf 16980549845)) (node (node (lf 12416458889) (lf 1144019869408149568) (lf 12416458889) (lf 12416458889)) (node (lf 1126003273486450858) (lf 1004392885984198664) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 942183) (lf 130855843659886) (lf 942183) (lf 942183)) (lf 9335178535360133824700)) (node (node (lf 1315106069256880132) (lf 102265856147496) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125908377247941) (lf 116010422616114) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145191) (lf 1153018273038991402) (lf 16175145191) (lf 16175145191)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 131953878499386) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 936856483759947784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 127557308317758) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671480971) (lf 13087719478) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930791) (lf 8265006138411358617658) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810635) (lf 114360350670886) (lf 1810635) (lf 1810635)) (lf 16577781943)) (node (node (lf 12550660251) (lf 7084306415907579953182) (lf 12550660251) (lf 12550660251)) (node (lf 16980123837) (lf 140751649538068) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1153012775078117412) (lf 1990851) (lf 1990851)) (lf 141304359002353)) (node (node (lf 12282290311) (lf 9298023796645367906344) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 14161674302) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1153052357899960362) (lf 7315742763) (lf 7315742763)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 15906349229) (lf 139651399532616) (lf 15906349229) (lf 15906349229)) (node (lf 1080987069898653896) (lf 1062937482520002574) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856689) (lf 1062977069367787624) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 9298059838636526469184) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8389369941) (lf 882802294725836848) (lf 8389369941) (lf 8389369941)) (lf 8523849851)) (node (node (lf 1302559) (lf 112160789856286) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 950352991003951142) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 1153024869706203172) (lf 15638241477) (lf 15638241477)) (lf 3285391)) (node (node (lf 26940786647049) (lf 14228488276) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747652) (lf 936830095480487944) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429645) (lf 1062946276330946608) (lf 68726792429645) (lf 68726792429645)) (lf 3522881))) (node (node (node (lf 1122313) (lf 13087522846) (lf 1122313) (lf 1122313)) (node (lf 130853696225422) (lf 131956428636256) (lf 130853696225422) (lf 130853696225422)) (node (lf 729159) (lf 1071971070053826574) (lf 729159) (lf 729159)) (lf 16846332147)) (node (node (lf 2080563219) (lf 1144021519950659638) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 9372026958916594040896) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 114361827065916) (lf 1843423) (lf 1843423)) (lf 68727329366077)) (node (node (lf 1581217) (lf 7822284265248361283614) (lf 1581217) (lf 1581217)) (node (lf 565315) (lf 1098994318964588586) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 8560081975002093977638) (lf 16577798375) (lf 16577798375)) (lf 3359007)) (node (node (lf 101716168335497) (lf 954873083708735560) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 936838891573641224) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 1062947375842574386) (lf 130307497500845) (lf 130307497500845)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 1342130966965346338) (lf 113261912113206) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1695823) (lf 936846588155150344) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1071971073140834364) (lf 16175194343) (lf 16175194343))) (node (node (lf 1679499) (lf 1597612) (lf 1679499) (lf 1679499)) (node (lf 11289920815357025861650) (lf 8265060179407863906358) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288981) (lf 1153052356423565332) (lf 6510288981) (lf 6510288981)) (lf 2023543)) (node (node (lf 101165808402568) (lf 1080976073842098252) (lf 101165808402568) (lf 101165808402568)) (node (lf 1548349) (lf 1004399483054063624) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 140753058922600) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014)) (node (node (lf 8412490009117514285188) (lf 123156577386536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 122608163471420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145189) (lf 936852087995072554) (lf 16175145189) (lf 16175145189)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 112163071557696) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573325) (lf 1071971069651173384) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662171696) (lf 1062977062656868414) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307581975) (lf 7600959380553625829434) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826971) (lf 792727003643379754) (lf 1826971) (lf 1826971)) (lf 17249001657)) (node (node (lf 1319067) (lf 819749700785061918) (lf 1319067) (lf 1319067)) (node (lf 35738356244511) (lf 122607895838776) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 6789194542823244169252) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 1384489) (lf 8265096200508301541416) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123534344) (lf 140751649931332) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846266603) (lf 936849889374437424) (lf 16846266603) (lf 16846266603)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 16040468651) (lf 131955086458956) (lf 16040468651) (lf 16040468651)) (node (lf 1990867) (lf 1153014972625010702) (lf 1990867) (lf 1990867)) (node (lf 141303419314385) (lf 140753327751276) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 7822347334334842257472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980386013) (lf 1071953479075741744) (lf 16980386013) (lf 16980386013)) (lf 8523833403)) (node (node (lf 10551960982613777367054) (lf 131951999451166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 1044957720237375526) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 936856485638996004) (lf 15906676901) (lf 15906676901)) (lf 3293449)) (node (node (lf 57727112224777) (lf 17047060606) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249731208) (lf 801728703729385480) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091627) (lf 1153029268558086192) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 11342520455) (lf 878304192522305566) (lf 11342520455) (lf 11342520455)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (node (lf 679959) (lf 792721505279934484) (lf 679959) (lf 679959)) (lf 9224480056519836713138)) (node (node (lf 1237127) (lf 918841538850160698) (lf 1237127) (lf 1237127)) (node (lf 34638710399027) (lf 9298113886230101524552) (lf 34638710399027) (lf 34638710399027)) (node (lf 1843297) (lf 1098981673909780540) (lf 1843297) (lf 1843297)) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 9371810767442782191646) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1004403883784994864) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1153022670817132582) (lf 16040911047) (lf 16040911047)) (lf 3490079)) (node (node (lf 97318121808009) (lf 927853684967718988) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495254455082893380) (lf 6494001586253917896712) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8855504637150434525356) (lf 1153024871048380472) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 138550679928886) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879339913230) (lf 1153022668803866632) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114718443) (lf 8781695117560772362300) (lf 17114718443) (lf 17114718443))) (node (node (lf 112161729888388) (lf 109964250415176) (lf 112161729888388) (lf 112161729888388)) (node (lf 837769598262853778) (lf 9298113876334496874550) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1007709) (lf 846766900637040676) (lf 1007709) (lf 1007709)) (lf 2023667)) (node (node (lf 2080595979) (lf 1135023667417153620) (lf 2080595979) (lf 2080595979)) (node (lf 173731159187514) (lf 140751649439752) (lf 173731159187514) (lf 173731159187514)) (node (lf 1876131) (lf 140753864228980) (lf 1876131) (lf 1876131)) (lf 141304358985975)) (node (node (lf 10846928731713944436742) (lf 7084369471799921393704) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 1062965523153518652) (lf 5302198343) (lf 5302198343)) (node (lf 16175145161) (lf 1062942977796063274) (lf 16175145161) (lf 16175145161)) (lf 3178801))) (node (node (node (lf 1122437) (lf 3506545) (lf 1122437) (lf 1122437)) (node (lf 15906218155) (lf 131954281152576) (lf 15906218155) (lf 15906218155)) (node (lf 123709085556937) (lf 1153051256106614792) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 140753326932030) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288457225) (lf 13826023502) (lf 3288457225) (lf 3288457225)) (node (lf 101717107957927) (lf 7822347331036307374138) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 114360619106346) (lf 2056395) (lf 2056395)) (lf 16443580601)) (node (node (lf 1319061) (lf 1008900885134966814) (lf 1319061) (lf 1319061)) (node (lf 69823350956063) (lf 14966587454) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852630117) (lf 1153018272636338212) (lf 7852630117) (lf 7852630117)) (lf 17248952513)) (node (node (lf 57727112241189) (lf 9371954888128416448552) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 140753327775852) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 936852088397725744) (lf 16040943819) (lf 16040943819)) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 11476983951) (lf 123159127523406) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 936852086116024334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107210014896) (lf 1153052362060709992) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 151738241949700) (lf 878307492667850806) (lf 151738241949700) (lf 151738241949700)) (node (lf 171527639580712) (lf 8265096213702441074752) (lf 171527639580712) (lf 171527639580712)) (node (lf 1810645) (lf 97867272798258) (lf 1810645) (lf 1810645)) (lf 16980598971)) (node (node (lf 999887088878043278) (lf 7084369466302363254814) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 141300197728433) (lf 950362886877184042) (lf 141300197728433) (lf 141300197728433)) (node (lf 9003074085041038983332) (lf 1153049058962374692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457297)) (node (node (lf 57728185999369) (lf 1080963977670688822) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 1044923083607834632) (lf 5167996939) (lf 5167996939)) (node (lf 130307900154029) (lf 140751448440880) (lf 130307900154029) (lf 130307900154029)) (lf 3375433))) (node (node (node (lf 13490266249) (lf 918841536971112478) (lf 13490266249) (lf 13490266249)) (node (lf 11879686313) (lf 9297996782744185028662) (lf 11879686313) (lf 11879686313)) (node (lf 974871) (lf 6936768486617095995412) (lf 974871) (lf 974871)) (lf 1675407238955417700)) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 9298113889528636407886) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556818520) (lf 127554087092286) (lf 193520556818520) (lf 193520556818520)) (lf 141304224719085)) (node (node (lf 1368227) (lf 9298113863140357341214) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 122607358165040) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153024869840420902) (lf 1908841) (lf 1908841)) (lf 3227941)) (node (node (lf 128104447385737) (lf 954876382243618894) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 936839991085285384) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 140751448506424) (lf 69826572574823) (lf 69826572574823)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 1080987067414872160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832771277) (lf 1153014972222357512) (lf 14832771277) (lf 14832771277)) (node (lf 13503521126143666995278) (lf 936856487249608764) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5033517067) (lf 1135014319085289502) (lf 5033517067) (lf 5033517067)) (node (lf 16174817457) (lf 8265006136212335362102) (lf 16174817457) (lf 16174817457)) (node (lf 1827015) (lf 936852086518677524) (lf 1827015) (lf 1827015)) (lf 16443662549)) (node (node (lf 12416458903) (lf 1008913531800387648) (lf 12416458903) (lf 12416458903)) (node (lf 138001394393267) (lf 9371954912317672259668) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 140750643003460) (lf 843877) (lf 843877)) (lf 9445872513900345131196)) (node (node (lf 1315106069458231330) (lf 11544100904) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 125908377215173) (lf 1044957720908464176) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 140751448358950) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 113262180548666) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 114358336602120) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 1153052359107919932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43432789794827) (lf 12214255651) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 7379562422871689527354) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 792724804620124198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577880247)) (node (node (lf 1532059) (lf 1144046259834699888) (lf 1532059) (lf 1532059)) (node (lf 139100906021037) (lf 950352989795991572) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 747687702258040868) (lf 1990891) (lf 1990891)) (lf 1153061708850118878)) (node (node (lf 12282306727) (lf 7527136365566029725736) (lf 12282306727) (lf 12282306727)) (node (lf 13893165191) (lf 140750105600060) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 1071971071932874794) (lf 1925227) (lf 1925227)) (lf 3227955))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (node (lf 1080978823360118984) (lf 846764700405825550) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507191877809) (lf 1153051260133146692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 9371954898024021098554) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 828759099197292592) (lf 6510321741) (lf 6510321741)) (lf 140753999036600)) (node (node (lf 14832607381) (lf 102265185058846) (lf 14832607381) (lf 14832607381)) (node (lf 1581121) (lf 950362886474530852) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 936852087592419364) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 57728185999399) (lf 13423181896) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 936826796945555464) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722712141) (lf 1153024870511509552) (lf 62129722712141) (lf 62129722712141)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (node (lf 130853696258214) (lf 131955623329876) (lf 130853696258214) (lf 130853696258214)) (node (lf 990909030104334484) (lf 936856484162600974) (lf 990909030104334484) (lf 990909030104334484)) (lf 1990771)) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 9298167925027583557696) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 1062950677867495480) (lf 778319) (lf 778319)) (lf 16846250171)) (node (node (lf 15100813471) (lf 8855274911780210950174) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620096901280) (lf 1044951123436044330) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 7986798631) (lf 1153014974235623462) (lf 7986798631) (lf 7986798631)) (lf 3227925)) (node (node (lf 101716705222823) (lf 1144016571477246010) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893197963) (lf 6789140484234552836104) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 1153055656837546032) (lf 139104396091565) (lf 139104396091565)) (lf 3391821)))) (node (node (node (node (lf 548875) (lf 3539297) (lf 548875) (lf 548875)) (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906480325) (lf 936845488643506184) (lf 15906480325) (lf 15906480325)) (node (lf 132507192090831) (lf 1153029269363392572) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1663115) (lf 1409059) (lf 1663115) (lf 1663115)) (node (lf 11289668611578869858322) (lf 7822320307239519846454) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1630359) (lf 936856484565254164) (lf 1630359) (lf 1630359)) (lf 16443547861)) (node (node (lf 87970997764232) (lf 1144021520621748288) (lf 87970997764232) (lf 87970997764232)) (node (lf 1126003273486450842) (lf 1004393985495842824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942187) (lf 17181573280) (lf 942187) (lf 942187)) (lf 9445872510601273245884)) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 1004406083345154104) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 8707664936990316838954) (lf 132506789404841) (lf 132506789404841)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 138550948364346) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125265038) (lf 1153029265873731592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 129756331606078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124955787) (lf 12482723875) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772698647) (lf 8855301948771138011194) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 1044926383753330726) (lf 2056413) (lf 2056413)) (lf 17249001717)) (node (node (lf 12550627475) (lf 8264898036627138740254) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 116009886548010) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 936842191987621924) (lf 1990819) (lf 1990819)) (lf 17249067249)) (node (node (lf 15503646887) (lf 9371810772940340330536) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 134154579509310) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 8560090987698906873904) (lf 7449960491) (lf 7449960491)) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 113263388508236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 696403) (lf 140748226936846) (lf 696403) (lf 696403)) (node (lf 141303419347153) (lf 1071984268622545000) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 17046683683) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685277846) (lf 9371846814931498893376) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369933) (lf 114361021759536) (lf 8389369933) (lf 8389369933)) (lf 8389615675)) (node (node (lf 10551960965571011592206) (lf 113260301500446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222010417) (lf 950356289538883622) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 114360215650340) (lf 15638241445) (lf 15638241445)) (lf 3293443)) (node (node (lf 57727649128485) (lf 15033794656) (lf 57727649128485) (lf 57727649128485)) (node (lf 936859236700815496) (lf 738678308946083848) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788193594314408036) (lf 1071953475719905328) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3547567))) (node (node (node (lf 2751537157) (lf 819744752982736926) (lf 2751537157) (lf 2751537157)) (node (lf 130853293572238) (lf 138553498501216) (lf 130853293572238) (lf 130853293572238)) (node (lf 974937) (lf 140751448162318) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 3691241495) (lf 864793393975787578) (lf 3691241495) (lf 3691241495)) (node (lf 1581241) (lf 9372081002112122585152) (lf 1581241) (lf 1581241)) (node (lf 1827023) (lf 1044938478381236284) (lf 1827023) (lf 1827023)) (lf 14020088513050675347548)) (node (node (lf 1843361) (lf 8265006123018195828766) (lf 1843361) (lf 1843361)) (node (lf 614467) (lf 140751649718314) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 1153018272770555942) (lf 15638257863) (lf 15638257863)) (lf 3408159)) (node (node (lf 128105521160359) (lf 1080973873275338824) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468997) (lf 8560027915313891016712) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127393965) (lf 140749434241074) (lf 139104127393965) (lf 139104127393965)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 1342130965958639626) (lf 116560447045686) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12322920488879339946054) (lf 6936804508817045258248) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203907735759) (lf 1098992670905106492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1417349) (lf 100067102187574) (lf 1417349) (lf 1417349)) (node (lf 102816619585683) (lf 7822347328837284118582) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 747687708834709540) (lf 5973385289) (lf 5973385289)) (lf 8523800691)) (node (node (lf 101165808386184) (lf 1144026468625399884) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311931) (lf 116012436488200) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1071986464424575084) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102)) (node (node (lf 1026913085091496068) (lf 131952670539816) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670170696942895236) (lf 950367286131720252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 8707709972986590625834) (lf 132506789388457) (lf 132506789388457)) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595533) (lf 1098992667415445512) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138928) (lf 1071984262045827134) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13892706439) (lf 12886237248) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 7822320309438543102010) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 801734202898137130) (lf 1728715) (lf 1728715)) (lf 16577798329)) (node (node (lf 1269909) (lf 837764099294576670) (lf 1269909) (lf 1269909)) (node (lf 69823350956091) (lf 116011094507580) (lf 69823350956091) (lf 69823350956091)) (node (lf 7852597349) (lf 6936768495413189017636) (lf 7852597349) (lf 7852597349)) (lf 17249050849)) (node (node (lf 26940786663461) (lf 8855392010868080934952) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098123517960) (lf 17181696208) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726091) (lf 8560118009296671146032) (lf 15906726091) (lf 15906726091)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 11879637135) (lf 138552156323916) (lf 11879637135) (lf 11879637135)) (node (lf 1728659) (lf 936845489046159374) (lf 1728659) (lf 1728659)) (node (lf 141303419314353) (lf 140753461969006) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 151734014066692) (lf 837769597188259894) (lf 151734014066692) (lf 151734014066692)) (node (lf 1515577) (lf 8265069192104676802624) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 1098975076840013872) (lf 1843421) (lf 1843421)) (lf 17114833147)) (node (node (lf 86441664369572064459407374) (lf 138549069316126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187618913452080) (lf 950356289807319082) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 1044949473765949476) (lf 16443547845) (lf 16443547845)) (lf 3293455)) (node (node (lf 31339370061833) (lf 918834391085056054) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 846764700003172360) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1044949474571255856) (lf 132507057873069) (lf 132507057873069)) (lf 3260741))) (node (node (node (lf 13490004103) (lf 864780749256523806) (lf 13490004103) (lf 13490004103)) (node (lf 7583703081) (lf 139654889193596) (lf 7583703081) (lf 7583703081)) (node (lf 778263) (lf 846764700808478740) (lf 778263) (lf 778263)) (lf 2007157)) (node (node (lf 1499287) (lf 954870335869190202) (lf 1499287) (lf 1499287)) (node (lf 34638710399019) (lf 9371954905720602493000) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457348696) (lf 140750106132540) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088509751603462204)) (node (node (lf 352291) (lf 7822320294045380313118) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 950362887279837232) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 936852087726637094) (lf 16040911015) (lf 16040911015)) (lf 3522847)) (node (node (lf 128104984289445) (lf 1008918478260535372) (lf 128104984289445) (lf 128104984289445)) (node (lf 1495254456089550922) (lf 6789149491433807593480) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 9298240007368015970476) (lf 936856486981173304) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 139650191573046) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 936852085713371144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1153049060572987452) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 112163273670732) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 9371900852629469298742) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 761883) (lf 90170691403812) (lf 761883) (lf 761883)) (lf 2089207)) (node (node (lf 3959676955) (lf 1135030262339436640) (lf 3959676955) (lf 3959676955)) (node (lf 173731159212093) (lf 122606285078542) (lf 173731159212093) (lf 173731159212093)) (node (lf 1925351) (lf 6272640672762163413028) (lf 1925351) (lf 1925351)) (lf 141304358985967)) (node (node (lf 10847144912192706764834) (lf 8264961092519480180776) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893181639) (lf 1062972120223285308) (lf 13893181639) (lf 13893181639)) (node (lf 16175145129) (lf 140748897370154) (lf 16175145129) (lf 16175145129)) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3178869) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (node (lf 132505178579145) (lf 1153052355618258952) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 140753461166142) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18253725704) (lf 14228414548) (lf 18253725704) (lf 18253725704)) (node (lf 101717107957911) (lf 9371873833230728282170) (lf 101717107957911) (lf 101717107957911)) (node (lf 1663131) (lf 1044928582776586282) (lf 1663131) (lf 1663131)) (lf 17248886969)) (node (node (lf 1548449) (lf 1080958479173025822) (lf 1548449) (lf 1548449)) (node (lf 34638576148511) (lf 1004393987374891044) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693637) (lf 6936804524210208047140) (lf 7315693637) (lf 7315693637)) (lf 17248821441)) (node (node (lf 31339370061863) (lf 9372080988917983051816) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035271) (lf 140753327874156) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 8560136023695180660784) (lf 16040943787) (lf 16040943787)) (lf 3195197))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 16040419495) (lf 131955220676686) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 8707709957593427836942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 1153055660595642472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220755) (lf 900827140072210486) (lf 1220755) (lf 1220755)) (node (lf 171528109367336) (lf 8855392024062220468288) (lf 171528109367336) (lf 171528109367336)) (node (lf 16980353229) (lf 846777895753318456) (lf 16980353229) (lf 16980353229)) (lf 17114816755)) (node (node (lf 999887088878010510) (lf 8264961087021922041886) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197728417) (lf 1004406082405629994) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892455) (lf 1153051257985663012) (lf 1892455) (lf 1892455)) (lf 3490065)) (node (node (lf 97318121824421) (lf 1144014372453990454) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 140748226887688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091621) (lf 9003056039848619868208) (lf 139104396091621) (lf 139104396091621)) (lf 3408201))) (node (node (node (lf 900812293645844612) (lf 954870333990141982) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953460909) (lf 9371783759039157452854) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038938879508502) (lf 936845489448812564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1675403390463279188)) (node (node (lf 12282224791) (lf 918841539252813888) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 9371900865823608832078) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345375905) (lf 129753110380606) (lf 141302345375905) (lf 141302345375905)) (lf 141304224719037)) (node (node (lf 1400995) (lf 8855446048566051340318) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 114361021128752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 114360349868070) (lf 62129454227497) (lf 62129454227497)) (lf 3260709)) (node (node (lf 101716705222793) (lf 1080977171810222158) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758980293) (lf 8560036922513145774088) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574799) (lf 1153051259327840312) (lf 69826572574799) (lf 69826572574799)) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 1135039059036438640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906513101) (lf 6567833598545164107784) (lf 15906513101) (lf 15906513101)) (node (lf 13503584177088541573198) (lf 8560172059089269456956) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1171595) (lf 1144021518340046878) (lf 1171595) (lf 1171595)) (node (lf 132503030833321) (lf 8855301946572114755638) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023647) (lf 8707709960891962720276) (lf 2023647) (lf 2023647)) (lf 139104664576213)) (node (node (lf 12416376969) (lf 1080971125838446656) (lf 12416376969) (lf 12416376969)) (node (lf 138001260109995) (lf 9372081013107238862932) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 127557308776552) (lf 876645) (lf 876645)) (lf 9445872513900345000124)) (node (node (lf 10773348921001831055364) (lf 864785697729937448) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 140751649767472) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960348811304) (lf 1153049059096592422) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 116560715481146) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 1044909887320473608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1153055657642852412) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794823) (lf 12215148598) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638441930803) (lf 7600923351756606799930) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827037) (lf 828753601639153702) (lf 1827037) (lf 1827037)) (lf 17114783975)) (node (node (lf 10671579283) (lf 1144052856904466556) (lf 10671579283) (lf 10671579283)) (node (lf 16980091067) (lf 950362885400789012) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 936839992964333604) (lf 1925315) (lf 1925315)) (lf 1148555360443678942)) (node (node (lf 11342766215) (lf 7822284270745919422504) (lf 11342766215) (lf 11342766215)) (node (lf 15503777927) (lf 140752455172156) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 140751448391722) (lf 7449976939) (lf 7449976939)) (lf 3277107))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (node (lf 1080987069898670284) (lf 87970460188686) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419347177) (lf 1153052359644790852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 9372026955618059157562) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 846773497706807344) (lf 8389402717) (lf 8389402717)) (lf 140753864818872)) (node (node (lf 1810621) (lf 105563719991326) (lf 1810621) (lf 1810621)) (node (lf 35738356260921) (lf 116009483092004) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906709733) (lf 8560136017098110894116) (lf 15906709733) (lf 15906709733)) (lf 3227907)) (node (node (lf 57727112241161) (lf 13691617356) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1152999579059339272) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 114361020956720) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (node (lf 1071953479747289230) (lf 138552693194836) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1098999269653364884) (lf 1153029266276384782) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852679219)) (node (node (lf 14295408773) (lf 1135007172595253302) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 9371954901322555981888) (lf 12416639145) (lf 12416639145)) (node (lf 1040479) (lf 103364830937148) (lf 1040479) (lf 1040479)) (lf 9372081034555501134010)) (node (node (lf 12953329823) (lf 9371783745845017919518) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620096835744) (lf 1062965521945559082) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 6912794663) (lf 6789194543922755797030) (lf 6912794663) (lf 6912794663)) (lf 3277077)) (node (node (lf 97318121824393) (lf 918844286689706056) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 6936714436824497684488) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 8707709977384637136946) (lf 139104127590605) (lf 139104127590605)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3162467) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (node (lf 15906611405) (lf 8560081958509419560968) (lf 15906611405) (lf 15906611405)) (node (lf 16175194347) (lf 1044949475376562236) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 1409187) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 8265042165009354391606) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023575) (lf 140751448211476) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 101165808402580) (lf 1135017068199903304) (lf 101165808402580) (lf 101165808402580)) (node (lf 1126003273486385306) (lf 950352988990685192) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 876611) (lf 1062977066146562152) (lf 876611) (lf 876611)) (lf 2089087)) (node (node (lf 774711505958748292) (lf 112161460944936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172896167502018) (lf 116010825269304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 1153019372550635562) (lf 15638257865) (lf 15638257865)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 11879686315) (lf 139650460008506) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092016033906830) (lf 1044949471886901256) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 130855843250238) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706443) (lf 12483584058) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508519) (lf 9298023806540972556346) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 1062940782262845478) (lf 1810587) (lf 1810587)) (lf 16577896633)) (node (node (lf 12550627467) (lf 9371702681051725103134) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730668) (lf 116010289201200) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1597603) (lf 8560054952304818077732) (lf 1597603) (lf 1597603)) (lf 17249067233)) (node (node (lf 15503515783) (lf 8265060171711282511912) (lf 15503515783) (lf 15503515783)) (node (lf 57729259970569) (lf 116012436979780) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1153019372953288752) (lf 7181262891) (lf 7181262891)) (lf 3178809))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 11879669927) (lf 116561923440716) (lf 11879669927) (lf 11879669927)) (node (lf 1745107) (lf 1153011674090078222) (lf 1745107) (lf 1745107)) (node (lf 141303419347121) (lf 140753059315816) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 8265060184905422045248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1044931881311469616) (lf 15101305045) (lf 15101305045)) (lf 8523833459)) (node (node (lf 10551960982613777399830) (lf 116558836432926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 950362886608748582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1044925280483262500) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 31338833158153) (lf 16107536496) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044945627757707400) (lf 747685508200841224) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144652) (lf 140749300023344) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3178821))) (node (node (node (lf 4899282953) (lf 878301993499017246) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 1153049057485979662) (lf 729111) (lf 729111)) (lf 16577880243)) (node (node (lf 1237139) (lf 878307492936286266) (lf 1237139) (lf 1237139)) (node (lf 1515689) (lf 9298086864632337252424) (lf 1515689) (lf 1515689)) (node (lf 2089183) (lf 1062952876890751036) (lf 2089183) (lf 2089183)) (lf 14020088513050675347516)) (node (node (lf 15101075617) (lf 8855301933377975222302) (lf 15101075617) (lf 15101075617)) (node (lf 1614019) (lf 950357389721616432) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 936849888703348774) (lf 15638257831) (lf 15638257831)) (lf 3440927)) (node (node (lf 128104447402121) (lf 1135017068803883080) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153092) (lf 1153011673687425032) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368016167116) (lf 936852088934596664) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 123157516910646) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322848423038629232654) (lf 936849886690082824) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114734831) (lf 140751448539196) (lf 17114734831) (lf 17114734831))) (node (node (lf 1679493) (lf 107214598930486) (lf 1679493) (lf 1679493)) (node (lf 133603213631667) (lf 9298086854736732602422) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 792723705108496420) (lf 6510288969) (lf 6510288969)) (lf 8523800679)) (node (node (lf 1269787) (lf 1135020368882270286) (lf 1269787) (lf 1269787)) (node (lf 173727132655674) (lf 122609506254856) (lf 173727132655674) (lf 173727132655674)) (node (lf 1990885) (lf 140753327358060) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550)) (node (node (lf 1026915284114751620) (lf 138549740404776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 116012436914236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1153024870108856362) (lf 15638241481) (lf 15638241481)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 12684992683) (lf 116561118134336) (lf 12684992683) (lf 12684992683)) (node (lf 123709085573321) (lf 140751448113160) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792527921200) (lf 140753058463806) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 13892837519) (lf 13087801408) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407757334) (lf 9371846811632964010042) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 846770199171924010) (lf 2056403) (lf 2056403)) (lf 17248985321)) (node (node (lf 12684845205) (lf 900814494077878302) (lf 12684845205) (lf 12684845205)) (node (lf 35738356211743) (lf 122608164274236) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 936845490522554404) (lf 7047258181) (lf 7047258181)) (lf 17249050817)) (node (node (lf 31338833174565) (lf 8855446054063609479208) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614661) (lf 140753059340392) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 1153022671488221232) (lf 15906726059) (lf 15906726059)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 16040468647) (lf 139651667968076) (lf 16040468647) (lf 16040468647)) (node (lf 1744981) (lf 828740400922951694) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 140753864622196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243039678052057092) (lf 878304194132918326) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 9298086860234290741312) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832804045) (lf 140749300826160) (lf 14832804045) (lf 14832804045)) (lf 16980599027)) (node (node (lf 8191075032088930599054) (lf 139648580960286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557171361) (lf 950357389318963242) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 1062963872275464228) (lf 16443547813) (lf 16443547813)) (lf 3375377)) (node (node (lf 57728186064937) (lf 927841590339813430) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 87970057535496) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 1062963873080770608) (lf 139104127639757) (lf 139104127639757)) (lf 3293509))) (node (node (node (lf 11342520453) (lf 878307491057238046) (lf 11342520453) (lf 11342520453)) (node (lf 7583834161) (lf 7084387493895012302902) (lf 7583834161) (lf 7583834161)) (node (lf 974919) (lf 87970862841876) (lf 974919) (lf 974919)) (lf 68727329415253)) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 8855446073854818779212) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457348696) (lf 107762877497406) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224768245)) (node (node (lf 417827) (lf 9298059819944828796958) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1004406082808283184) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 8560136018197622521894) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 101716168319113) (lf 1080976072298594380) (lf 101716168319113) (lf 101716168319113)) (node (lf 1495254456089550916) (lf 6936723444023752441864) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 9298240007367613317292) (lf 1062963873617641528) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 105565599039546) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967755) (lf 8560136001704948105224) (lf 131405666967755) (lf 131405666967755)) (node (lf 17114718439) (lf 8781713131959281877052) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080497675) (lf 131954482970736) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177395601554) (lf 9298167919530025418806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007691) (lf 114360216453156) (lf 1007691) (lf 1007691)) (lf 2023655)) (node (node (lf 1302683) (lf 1135030264486920288) (lf 1302683) (lf 1302683)) (node (lf 12953559227) (lf 950352989393338382) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 6494001601647080685604) (lf 1990887) (lf 1990887)) (lf 9445881521099734106334)) (node (node (lf 10847144904496058220550) (lf 7084387486198430908456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503794375) (lf 1098994320172548156) (lf 15503794375) (lf 15503794375)) (node (lf 132506789159081) (lf 936856486041649194) (lf 132506789159081) (lf 132506789159081)) (lf 3244337))) (node (node (node (lf 11074084997) (lf 3228021) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 139650862661696) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353741) (lf 1153055654153191432) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 1062963874422947908) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18254004238) (lf 14228676692) (lf 18254004238) (lf 18254004238)) (node (lf 135802102669491) (lf 9371900854828492554298) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056347) (lf 1062942981286101034) (lf 2056347) (lf 2056347)) (lf 140753999134952)) (node (node (lf 1810593) (lf 1135001674701570078) (lf 1810593) (lf 1810593)) (node (lf 69823216705591) (lf 950352990869733412) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693605) (lf 936849888569131044) (lf 7315693605) (lf 7315693605)) (lf 9482770506746634698944)) (node (node (lf 26940786663433) (lf 12215222326) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 140753462091886) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 8707709976285125509168) (lf 16846250155) (lf 16846250155)) (lf 3244349))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 16040419471) (lf 138552290541646) (lf 16040419471) (lf 16040419471)) (node (lf 102762974726248130400632852) (lf 1153024868229808142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 1153052362329145452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14295408787) (lf 918841538581725238) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719529) (lf 9298113881832055013440) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810637) (lf 101165807681592) (lf 1810637) (lf 1810637)) (lf 17114816747)) (node (node (lf 999886538786652302) (lf 9371765731446508404766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197630113) (lf 116009885745194) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449944167) (lf 1153052357497307172) (lf 7449944167) (lf 7449944167)) (lf 3522833)) (node (node (lf 101716168335525) (lf 864793394579767354) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893214411) (lf 6125057697579801018376) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823949) (lf 1153049059767681072) (lf 132507057823949) (lf 132507057823949)) (lf 3424585))) (node (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 7527136373262611120182) (lf 16174686381) (lf 16174686381)) (node (lf 1728711) (lf 8560081965106489327636) (lf 1728711) (lf 1728711)) (lf 13724936101522781798484)) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9298167932724164952142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564942032) (lf 130852622024766) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224653501)) (node (node (lf 1466531) (lf 9298167906335885885470) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 116012436815920) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 1044926379994890278) (lf 62129453998121) (lf 62129453998121)) (lf 3309861)) (node (node (lf 128105521225897) (lf 1135020367338766414) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480331) (lf 1153012773199069192) (lf 15906480331) (lf 15906480331)) (node (lf 69826438324303) (lf 114361826263100) (lf 69826438324303) (lf 69826438324303)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p26337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c416f82351d813b7600a8c0102f216ac61885531dba00547788c008e8b2fec0c7819703f230bc2b08015180205d40d98c131e621e443a287851e4d3cd60a08bca9e632fec0c7819703f230bc2b08015180206cc79882fb18493ca62d58f2918613cc60ba821304221434003800b033e3b541494197831e06cc60b8bfb184a0aac3408c0d069600546008175032e067479887829dbf153476f4f3382ea1e0c3c7819f0f9f001c10a47af869a09e20cbcc1717f61f3c0c7819717f60054600817503661ebc003819b0f0a091c3a28c1d0f223bcc796c2f518491ebe61280150d0230040ba818f0366142410a878f0e861ebc60b8f2d1819065e02281969e631d0c3d782d8832f1a040c78179041615340cb4f2f8f261d2475d4f2d86960b62795c5ad18650d765ec835d186d3c963a0801086433c8c5fd4015846605e400a854d1db908d637482f106420c6460e40158466005460b818f0d023034617820b04ba3094619834b0c5a270c4e7873b0cc1005611980150b7a08d41788179011608a200ac18f03f230bc3408c0d186618b411a82f102f208cc4e7865d0aa616dc0cb8015045108d60c78f2503f230bc3408c0d186618b47958235043619745154f2b831e07e46178681181a3c94619862d02f2273c32e8f298aa63b72792cf251826063c0fc8c2f03be2fec2b0817303661a0460685bd04be2f14029819f0f061d0c3cd87bb184a08cc4e08301183a0d2413c83190c4e18bc3748c310aa617c2792c18f03be2fec7928f29031e077c5fd817302f20a3c7748667179630d402485570466065a794c18f0366077c5fd81f9185e15843d187450f0a05cc793c19d1e4b0ac46124f2382e60aac0ce819b0ac6014c619825f17893c8631685809d7f1ba42f88c370c4e18e43238c331d7e30ba78fc13d17b13c761b78f1b881a0e5a204c36b0a8211641bf43fb88120fec260418f808a063a788c8470f411c363d288430f2519fe33f83e91e2106560bc854d0329063e0c78c1d1e1630d43408c0d02f206542a68553185e30c4375870d0cc61ccc39d8f1914791c367858c35031e307461886eb0d0230343178a711e361cdc382c705095a1c3278dc18f183a1a046068a3b1e330d246124f178aa63c560bc81949e2715bc0d8806500ce1ac42484f1188ae11641cb8c2a80c7018c24847d586de0e5a3a5c067092119f63ea874b108219f20c7c179008a091c0c74f0f90921e72786c557032305e40c84f0b8aae3c260bc804503293b060bc8ec09057032c767474f8e9e20aa783c8470f053c160bc804d0ab20652781cc2f0d6e30da780c8230b9d1d263a48786902f3bfc2d587990a221d3c40b4eff8b56084a77ec5ef1df716cc2da84c0828b05142604ef98f06211c3cd4ef782f2155c3368197002e0a7a77ac6b9186d3bce1098ef18b563bbe1248c309ddb21243c846818d02077411e8179008a063a775c24f18013ba6063828c8c9f30dc2db864f0be13b9e092830c9dcb3b5c3dd4ee382f2065a76fc1791db91a063408c35047a05e42ab8edd808a065a76dc64f186d3a8e3d088470f5d1a065fd8681047a3b3460b87cf855630923b1c36f009a15641c9468197f605cc7698bcb1db606cc0fa8c2f0a6a1584340845708b230ac1b7804d0ab20e541d585851dba2062340cbfb1db607d461785610a6a06cc33a8ed317962c543408c2b06de01342ac87630b0a0eac1ca839309ae119a3b1c1731032206c3a187450f061d8c75180010f9d1a0676d81f5185e158429a81b302e63b4c5e580370d02189c2c0881910361d0c3a287830ec63a8c3e7c00901b11a067698bcb006e3b6c0fa8c2f0ac208f40d981731dba0dac29a87cf103220f41bf85810d020fa42e486e91dc93b6e7698bcb047a3b3460b8ec918560dac2a0803708b23b6c6178561038a3b7c34086e91dc61e0c3a187cf10320dfc2c083e90c4e1724772c5f518613b8e60b81c50ac23b860b9819c9dbf07142b08173107a3b763a1878303393b6e11e8ed982f215340c84ed7908e1e3a76ac78510921e8a769c13b17b13b4626d84668fa7210c3e94ecf8cda0a82766c04503e23b2e0bc818e9d9305e4026855903253b1e4138ec590861dea761c53f006a062a760c29b053a005c28b81969d7f157c2c04ebd899e14022fbc24b0beb17d428a85f69d7705d4029819e9d731d5c75bc8590ed53ad66fd8e17068e38c2759c0510ac2067a758c1c1036a2fb2757c4eb0e72140a756c4ed1d1d0ee61dc84909d5716e43124ea986223a9e37286e30a613a96093815f025200aa751c56103413a861b784610aaa0e5a74fc1790ab2065a2dcc5bb0b72130274ec3e3098216e42174e9b8242048c0154e999006162642787f08b0f162428285869d2f213c4014e9587ae0fc2749c3e5085d11d623d84750e253a46276839d07be10c421443258db6086c192830e9d1f0e742164e8d873a13ac21b84289d171b843914e898db61c2a743c3df08213a16370867105413a0e17481129d031c4c185c77310162182184c30b097e0c2273fc55f0b5a1812093c0f7024e057a73ec5d90bd214c2095c12b02b139ee2458e7980f60f3a73bc1611ce139d619b8e6e9ce7138c24984c309ed39c608f81589cdf03b40a74e6d898a0fc2735cc33186218ac6064089811202342604e6982ea0bd41094e6781960a7a732c171030d) (q (ReplayFast.packedGroup 6 0xa400b82f102e22c5458b8ef3183a3bd46188f37186a153c3b486e90db60c6c3df88430ef61d940c580d90a8a115c1fd4769802a2fac01a81710d221aec22b8c2f01b214e43b4818b0ffe1dfa79bc01517d600d40b885431e6d3bd606580151de630745e583b905e22fac0b88ec30ef6210c3df8ef5186a3cf6375831a9de700545f580cb179600d41dc82f1001a3bcc1808c01002a2fac0b8818b0eee211c3c78213042216b479dc081186609645e241e583ca06c21dccf3b05762fec15f82bd054a05fc00a8beb02e22c5458b8f3f05423b3c28b852b0ce230d42a18f3d031606140168039006a06ec6158bcb185e0ee40a1813507260ff42604f3d802a2fac0b88777108e1e0c40e8f3c9e7f3cec15d8bfb057e0af41528017005203140658bcb1e7e3bd461a4f419de6062a79fc01517d600d40b8854303161ddc3be884710621e0c3b380d908ae11646158f3f0a963cf279fc01517d605c458a8b17072a0ee479ecc2f0ac206ec0ce4f3b82fe00545f58171053a0a6c33680c5019630d45e58543006a3cde0c5877d10621d9c06a4f279e3e3072789c25118662f142b18f0f80a6068a4c5c2f50426084428480070345143e1d0802a86af0dac22c837c801b303400a8beb001a06d45fd81b3057605fc0e68c2f0ade06c40328067003e2c5458b829f0cde1242006c17f002a2fac0b883570576143c1788f0f18023c4c79381b103da3bcc6178f370cca3cec3bb88470f1e203c4c5800d01020d746194f3b802a2fac79cc17103093cde00a8beb02fe05c47338f39179630cc01a8261030e2f143bb8081108e1e3c1084f27802a2fac28f85750ade30cc61785391e713c4e17880611e6e2f143368f2718693c3e60683570a1e0aec0bf8b15162e09741808c33184a3074787862d185e30dc0f68f129e7305fc00a8beb02e216b4109879310861dec0c380351cce2f2a79bc2bb1e6305fc00f829e9e4f00545f5854302e202041088f1b8f26210c3bd81849d43007c151450f86ae0aec0bf8f1b1d42143a78dc357057605fc28f829c8e83020478d450f86ae0aec0bf801517d605c458b81b103da30bc29c8f2718023cc460e829d0536199406280cf019a032c5e5803503061ddc42387410f1e203c0068c3304c230940af8bc5010208544c5850f00223ccc0508c3706b2251a799c3330662250a006c5ad0abe0032798cebf0eee211c3c78f1b01022f141308f2d98663094734c5ad1cd13c9e6178c0d06ae3c9c15d825d186630943168f2d1e1e3072796c17f053a1494794c23704513c3e75f83490ef23c3c13c4f27857605fc011829a9e3700545f58f2d13150d5e1ab8f19908e1ddc75f4ef3802a2fac2a18c35002a2fac29c8ef18d7630ba75fc01517d605c433fc67f186a3afc618853f03093afe00a8beb02e2060c230c54f002a2fac0168039006a30ac5e5836f08c23c6a33fc1710a8606121abcbfb181a0d5c3c78783002a2fac0b882a51d7e066c2848563000e014c6198bc5042a097c600435797f630340bf835705360a7c28b85250cda30d400a8beb0a860bc43c78171108230041808c25183a0d240c287790ef62124421879d0f7e09e433f83190c4e30c43748eef843617c2420c78f0f06084c1088509000e067a33fc2f1002a2fac0b88eff18020c046128c1d06921bac18c43578f1e2fec606817f002a2fac0b88023002e00a406280cf019a032c5e5803506ae3bbc14e85170a4a1994338866f0cda30d42a181890ef61df44218831104e1d9c4208ef1045219fc60e82391862036400a8beb0a862c5458b845708b230ac1ca839707720fa4617862f0b9d19fe00a8beb0a863bcc61886eb0cfe1742779c01517d600d458a8b1701b2115c22c83fb98560fec1cb4ef198023ccc2b0881d185d3bbe178801517d62f2c01a8171042630041808c25183a0d24760818286af00545f580cb179600d43c7878317f630340b885070a1206740cf800700a62f141ab82f1131630041808c25183a0d240c48ec18ef60c5e42187bf062d262e0b8821086af169400a80cd019e008c0bf8b17053a19c43378ec118623bbc104898b1dba300461282f506620cf460e898d12520d5c0ac4eef802a2fac0b885a5162e3b746008211184a0bd4198833d067e3074777835906ae1c840ac89569ddf28fc35e87209dbb08ec1144ec18b56169c600825f18653afe00a8beb02e20a9415d8bfb036a0672750c01f0535207635e8c368e8715242d146818772168a123c6bb182d08d60b885390315065e03381b0831f012c75040158d0230340c781b3002a30040ba819703be078c60b8c2f046a091c60e834d184a0bd4779878f0e861e6c13c862f1ddd0d761308bc4848f091c11ac015180205e4794818f032e077c60b8681181a30941a58235183a0d744e1400d842a003428847459086207216fc12f025a00aa11ac313002a300411a8c1305ee0c244e042358d0230340c7819703be305c1a681e3185e005460081750366309417a8213034a1e3c77b8743186a1e6c3dd88190a6a09e418c862d0c5e30cc61885530b623afa0cbc681181a3c7c60e8f19031e06cc00a8c0117f61a040cb81f9185e158476e8f330e861e6c60682790c5e30c4124818f032e07e46178681181a06cc00a8c0117f6158476e8f330e861e6c13c862d186618bc61885b10aa6189c3dd87451386) (ReplayFast.packedGroup 6 0x8b417882f3183a1c042f88285001908b600a8beb02e206245fd85090006304c61282b10b5a30041288bc500a6068c3c288490f4614341474189849e095c7958c00830b30940018c13030a062415882a717f6305c12b8c330abe3bc20c4cc250006304c00a8beb02e20624619825304ae09646008bfb178a0bec2b08053010230bc10c879310861e1c0cd81b7048d06262858c250006304c00a8beb02e2158c5fd824f04aa30045e282fb010208643c988430f4a0a3a0c2c185186208b40c48c32845b30940018c13002a2fac0b8825304ae09646008bfb178a090c15880530f261d240d14189830a30c46128003182600545f5818910921de43c887a30486300461b830505e20bcc60e86fd06b608b4197435d983a0c667748f34860b000c6098c25049e2fec158801517d605c41468303800a062a121c17105f63bfa0c4cc3703121adc6174189903606146188629002a2fac35c858103a2305a0c2cc250006304c00a8beb02e211842a78303185e061460e82430e02193c60082fb03122fec12a8bc5010208643c988430ef630dc18281d10d72305a182c0151cca2faa0c4cc250006304c1818c2f08c200545f58171056206ec0ce876903110c0e2308303183a06160018c13002a2fac61282f302e2062c3bb88470f061e3c109818518022fec12882b11e1e2f12181c2430c96153c38085f10b6617d458a8b170272036211cc1a3000e0862062cf190f05003611c8701065d000e612800317f60c143bb88470f1e1e0c0068c17002a2fac0628c0d039205c41558f23033a066c60085090f9d000e61280c5181a0c640068c17069600545f581c902e20c143bb87790efe211c42487ff0f1e1e743eb82790c4e0d7460083b9178a09846198e6b0b5a39a43168215183a30bc61b80030496151c35b86ff186a17dc4ef83e9081a0c0c5e543b9860a1ddc423878f17b21d0409e8c1c86bb0c64062817f04ba39ac190c5b701163b7218cc01517d60314606835d18020c143bb88470f06003460b8c2503920c841ae8c0104ba00545f580c5181a0d746008301183a0c143bc88490f3a003460b8c250696072413c862705e21dec42187bf06321ba46198e6b0c5a16dc61785471ddd0e5e155856307710d760068c17018a3034178801517d607240b88397060a1ddc423878f108208445fd808106b90e5e00a8beb05e205c461985ad04261e4c421877b060b003460b801517d6031460681c91d7d0c0e2048c2a830b093c1cb8c00818b261c1fd80c5030a003460b89c3137e0b5c4c24185818a061461283fb001a305c00a8beb162e270c4c28347036e30745fd8305060603d4350825502be095c49887270676274a062c18505e200545f58171036603146008eeb17f63c644204eeb83660314600818505e200545f5817103d230bc29c8257186616b478d82129d4305fc33782c71d4206c24efc17f019620ac15085250cde17c437f86c0830b06144c3cbd906be30da0c2c185183a003460b8c25068e0fec4ef82f51802261c0d980c59d7e1ddc42387830189261e0068c1707f60d1c00a8beb130e277c0db82f51dd62fea0c2c3fb030a30c461b835b0dfe0cba789c69d0d8506160c2801517d6003460b8171036e2fec12a8bc5049e30042d58081042a1e4c421877b13173b0c79a4185802a2fac29f8c25001a305c0b881850eee211c3c1878f018a30042d5898b05562fec12a883f1789262e00a8beb02e20854003808103362f1412a8bfa818b00340628c1687f709041fd822f180120ae0bf882a87f7003460b898b07f62fea4c5c00d182e00545f58c1d02e2262c0e88c2f04aa2f146128081068e0bd4108878f108e1eec18c824518621bac61b86b71869262e75f8777108e1e3c12b8f2c8cff16b441f450780a605c4283819f0a0a14240c28ef5107d141e0b887830f0a211c42487770f220614283883e87f700545f581b702e230941558241183a0fec42387770cfd1f0641887c0907f020410a47658b421b0a207c2c709210ee60b881b70339031600a8beb049e2fec61281b71e45003678f80c505762fec61282a5001a3b4c2078c01002a2fac0b883b90eee211c3c182531e250ee600a8beb179600d41dc440f802a2fac5e58035183a05c41fd88470eee3d021dcc3b9081e150c61786658d7630d21fdc7830f1e262a1dcc01507fe2faa1cbc01517d605c479d42178a12068a062c3fb186200545f580c51e6e30d42a183b905e200340b88397045e30043b283fb186200341cb822f180216ac0628f37186a090460e86eb002a2fac2a183b905e205fc0b88003006a085c5e587931cce210c332883f0cf50e5e1fd8c31018a3cdc61a817f002a2fac79e802d007200d46158bcb06de399c28b86710282307437589d10e16137426c83969e7b0fec618801517d6031479b8c350a860ee4178817103161dec42187bf1e7e30041808f3d18393cfe3bb88470f1e0fec618801517d60ee417881711dfd1d962d5876503153bd676b877687f70ee477a812507f53cee7348f3b04213cde0bf866d053d3bd60628ef382fe19c414f43fb962a2c5c06c83fa9db71ffc3eb43fb801a09141fd47699e0e1dda3b2c777108e1e3c109440f802a08d45f543ff82e2062a1fdc0c5001a05fc14f85170a4a3b6c2f940d987fe103c26040c5802a2fac0658bcb006a0ee414c80cf018a))) (q (q (ReplayFast.packedGroup 6 0x262a0c2c44f03093c7e40687cb06a93c6e30b8722906f20e441b4f198d3e162c35f4f0f89de1ca434e872088cf1a2c2334f038f8a0d4a37ec7330df908c627482309de30fec3e34eef86823a062738e808c07139c3014eeb850a0d8a774c3df09811c061df84908597138c26386cb0e010b26164848f05953a06740814e9dbb038c1474ed5862a0d3a769c5c919f9085e0a7821706a53b460f283508f6f213c3db4ec1889a0ddc22d47f58076026a3d4c8590f51193e26d864e8d4f21643fa847c8d471a8c3538530856b0a2c15a4ebf889e3b4275ec4a30c153a5e275844109fd1f2e3e687ca9cef217c3f6c8390fd90c2e274834306151c06389870109ed30962758165184930ce7538c329cd70c7c1b04cdf823e056261ac453098130ce186830f052e0ed2618c0890055309607e8e7090131a8436047a58d96182a21fc4d1087e13fa381c5930a62174c36c8702825713c4095430b8d960c2c73744f5892e13d2233c4d908cd1dae3e287c910b2202c3b588090f4a053a3bac7cd0ee91eae42287aa982f1a7c34d8530982713544ef4c0d869e1b4c08e87c5062f216418b430b8616182a600c4e10db60c9c38342318462053a426c84f109a1bca5fdc7c50f922164405876b1012053c24e84f683cb079442b4beb89e203c473b419789e2065a5e5c4ef1ce11e463c8876a978b1b7c36e8530962f114c36e86728f07151c2d147738ee61e0c1a84b1589de1b8439349df889e119a4c5c38108c5261e263884189c6200427c481d99be0d346644813889e118a3f9c80b10111fc6065829a8fbb13bc30b87248faf0e8424847cf8dc21b5419744d389a61c1a149c59305251e9e2fc86348f4b11bc27b47a38d0a1a3430fc61b0c3e14c23d0c6170e3d1e5636683150de11e3e273878e8f232164400431789ce0c5a0acc4f101fa05623c7c4f71002216418bc76b10ae0c5a0cec4e703391e260b684d502911e1e404878390161f2211cc4eb02da08e23bdc59b0d8905be275816e8e831b2c739860b0e03200437fc85910ad1bf626e85e30e111996273869906721c4a32fc8011ce5193e07181488c17139c34c83430e250ed6113853082df05bc1da46038e26215c42c87c5069d0c8619d84e9033b131c0ce8321109a11b4427880309ed17de34c8339064117c607080dd0055169627582388abb13ac26a85028a1b0e741e8446185621bc21fdc84f10990ee62748333023a053a1dac4d50e7a140a1aec3b50fe2213c3ee435b908a1fca1acc44d0926117c74c8e728643139c365819d0e260c66426884f10b50c5e0a7847b0e250c16370869d09de1cc4390430381e2043a158ce9710990a4e34e84ef0b1614c436f860b0e3d0a3e07a810e851b113c34685b90a61091e34186890a61090e40587728473134c39a850284630d3c10bc76b03cb21643e241a381ea1aa4166419d8d961bc20cbc0f10255062e2758ebc830f00e40c3418989b611920c2c4d707021192067c5790aee124200ac6e10d521c82007c17b0af2065a006c5250a52033c1504005801e00346068003182600545f58171000a30bc0e68ebf0eee211c3d081850526031c7698bca830b0034606801517d6001461781cd1d7e1de4424879d0eee211c41687a10f1e06145fd800f184a000c60981710a1a142c1098c0104ba30cc316860304f20ce41a4835c800b068c0ce8c17001e06240018c13002a2fac0b881e5052600140c541e58006304c3338664831300346068c25031230741a4800f062e1e920c5c18b0a8619920d1cc25001a30340c48c1d0692003c760419d984a00346068189183a0d240018c13002a2fac15381c91d7e1de442487b105b10626007800d181a30940018c13002a2fac0b8881d182e0a9c0e48ebf0eee211c3d08318830b0034606801517d606d40018c13184a0ac400781711d7e1ddc42387830f42066c004828c818b151c2f9400f984a000c60982fb1802031412e817d05e63074178800d181a00545f58321046e003c6188e6b0b4a14fc0c287790ef62124421879d104e1734374818904f20d141974189981a00545f5817d064239ac11b81c9182e273c19783590cbd061600a8beb184a000c60982fb180205f4178832118620bcc60e817113150316612800318260bec600800d181a00545f5817117f60ac40da8185178a097c6198563018a06720c2c00d181a00545f58bfb036a000c6098c25056205c402980c50335003e0be808b1e5100366128003182600545f58171001a30d42a18667001e0bec6008251049e094c5e28bfb1866014c158856303461e0c3c2884710921ddc3d183030521003e0018c13001a30d4333801517d6150c6128171162a2c5c0c28c01042e2fec0bd825704aa06246198bc5010208643c988430f4a204c1478293054a0a9c0078c170a2215742af81e5185e019c032822d8d6a124210bc1851802000c609800d186a199c00a8beb184a05c4158828f0f4e20c43c48795042e2f1412c8c330b5a158c11c42178102014c10b8218830b000c609800d186a199c00a8beb184a05c4128824f04a62f145fd8c330562014c2b1828f1daa068a006c01517d600340c285391e0500366128003182600545f581710a1206245fd82b1001a30cc129825918022f1417d80530102068c3c288490f220842006c003182630942d285ad0b4e300461882310a9e) (ReplayFast.packedGroup 6 0x21747374fed823a0d04369878e9fd706941034f2d8e623cb27f4c25d05a11fe63fc8edb06f53f9e13082d0844f089c1874fe5814602f27f1c1cb1b6d3f862e489c69fbf0dec1ff87d98fb21e027eecdd308b232027edc59d0d8d3f662a88392825304a405681569faf0ea42484eff81da3bfa7eac0a31ee53f4e36687c29f3b3e740a64fd18e5e3cb27e7c0f300f921563af88549f9b028c6244fcb873a109a7e4c8531f8f1fcc27c45dd80e603cc7d345d38bba174a7e2c48f02193f0e02383909f83123c0874fbf814605427dec39b10b13eee2ce82ef0d893ee6261849306ee3daa7dbc59d05de1b1a381c7330e0502c605580b100553ed604e8fb3886a0f7c7b64e87886a3a1a780c5111e013ec63968faf8d3a1b1274fc7291d3d3a962708ea49f5b0a5c3394fab891a04427d4c6991ecd16662cc85308f4f027405d87a7085d3e9e17781109f4b15643ea4fa3891e044a7d0c7ed100d3e7e07881129f3b11e420b4f9b867a04747674f998d360a727b0c0f31ec13e5e2fe8f958836106423c84a102993e4e1ce84469f2316c42f94f8f891610ba1aec37709920d7422e4f8d808e0e4a7c5c6711ccd02ce059815c9eef10e47bb4f8988823c927c3c6a90e4d3e0e09283270db63e0a77fc11d1dfd3e163f687708faf017c3eb4f838e121c1c260854f0b6a17ca7c0c4a107e13dfe24f87109efb128c3894f7b844a0c3a75eceb70dfe39be75e8e6e9ef30f8c30684268fcf169c29985830b9e1f9c40d43e187c21302305c3431ede182a7bbc39d08513c6678c8f490e0d3dd6049802a9ee70e6c20b4f7180820e4241fc0ff107d3dbe430824302a53db630c842a9d333a6422d4f6b88ba162440184f69ed303dc0154f678d961c4a319c5c90c653d962bd86c29ebb15541c94f5787be109a792c4d50a013bfe369833d1d013b0e1eb84169d67128420b4eb18a723992752c125064e052274fc6d50e451d363a687f89d3b152c1c94bfb834a0b42105c1a5041521661eb841487c30f84015484f8d421b0a424c39d0795211e01e804108c9211602e84909087133c27f483f81f200aa41cc6e91ead1c0607a8700851b1a14146483389ca3d72231c44f08c5205e0ba881689c7138c5fd476b89c61daa418c4f11d490a4e396829286b3130c1ac482d89da3a72412c0451d3d061e2a28186904305cc41f4815837e3ac2408c1c71d65202e0ba8efe89f705c4761415189d205420cdc17303350a4627184fa82ef05dc148419f82e6067a10ac175042908460ba8210842705d4109421982ea08621bdc36b06f50df61b5837c86ff0dac1bf441789ca105a22fc44d08bd116e226845a89f3138c27c471389ce1c4a0aac4e902a90536274814c82a713a40a9471589ce1c52388c4e70e211c662738718883b139420e441b89ca106a20ac4e5082910662728418830705c40c1475d90161d72008c84300211fde42487f68fa321243e847bd90921ef23bcc8490ef11f9e42488248fcb20e43f3475b90721d6a23ec84508f91d1e42787468fc3213c3f247c390b21f823dac8590f690f763e183dc901f1f0c41947ff8f8620823ecc7c30fb11d563ff87548ea71ffc3a947b390621eca3b3c8310ecd144642385108ffb211c79247fb908e20b2288c80f0a211fe640a85108fef204428844a58ffa12923f0c7f909491d1e3fd84a488fb1fdc23e43dd8fc20f72008c74700213bbe369811d1ddd3d8e2b081a182e6068227ac4e309e93b3e076814f89d2053a38bc4e70e2d39d62748e74931710e44c5428f85d20a3a3f8c17f0fe1062622781889d4315dc7504409806e102233fc1750cfd3a4e0bf8ece9d1713bc7454e8589da3a4a741c17f1d090e3e1b7838e872b0dbc1ca467388a619ca068c45501a1064e0bc8192836305ec0d8450389d6140a280c4eb0a0113fe27584fe88cb113c23243e786e60f9a1c8c36f07210e4e1b78392885313b421443a986e20ea2114c17d045110ae276842a884f13b4213442d89da10b2217c4ed085d1c9e27787268e3f13bc38f472389de1c8a150c17f05410a8e0bf82a2853f05fc14f429b82fe0a6a14ec17f0539399e0bf8e669ce303d4741415d89e2057266fc4f11ce1055e278815682b713c40ad472189de1c82392c4ef0e49058e0b18cde9e1f1b54787412789e2049a7b0c02b0be203bc08647038d821b1c78c869b0e05057e278815e9ebf17247294f5d829a128420b4f5b8b92345a2e9c5d30d453d66276839d09213d5e38786cb0e7e1bc42cd86750d853d561e08490887713ac268843b0a0110fe275843e9ea715342d14f518d3a1cb47a64f4f81ea04427a6c4ef0dc21c8227bc4e309ed07960f283529e971f141a84f498db21b5c29847df908a1f7a7a3c5dd0ba614c24c5c61913151e8639586d50f41215e42c84e710ae1c4a3d0c4ef0f413c6e39986d509de3c6a380c6a1199a2cbc3808e829e8b1b4c273833f0d321c4a3c7c78f1e8711bc2368e809e831a8417486c49e7f11542484e8f817e075405e498b89e202dc747445d889a1172231c46313160e142f94f3d80de030a10bc4e9042d3cee16b827306a53cd6362856d09213cb634e86c09e570ddc1d8474d80221ffc3a64f29836a3312737c4e9068639ba00ac4ef00293c8e246810c8f9b030c3afc7cd0ebd1fa642c87e8962f1afc58b829288cf113c233498b889e)) (q (ReplayFast.packedGroup 6 0x415c1c9510981c63afa756c6191d5943f621b8500a0a703ec064802a92bf0cc419a895ea08707348294c09899a410a305c0ed0c150d7624a835c835f05ec0d74961867225821eec1d118110db61b683dca1eb13bc87e46658d96199283fc03f20fd061e0b88186825703c4095506582da15723dcc5fd20ca1c523c7c6cb06761e3a3dbc2fd0f721edc121885b21e941763b98150885b10b421583a520b9441e08f81610291441641b86368257059c0955103889e1242880ceb709d21b341dc811d08e61f0a181c161060543fe1fb87e51ce543f6228837121f71a742484fa18da63e82842c3152085207640e834706923312450cdff069637ba44fc45721092276450889d0b92227a846c4db211943e626788129e5b0bb434e87310d893c7637384c09c9b0bb47964e4b89da43425fece4b1baa18ac726419383e6064a5f9c4c310ad20565f98f1d102a34a40e58bfca1ef09f41b150f5823a43ce1a090f18e2639e623d814e8b3f0dbc1b8859f1cf143be277845106e22dee3548b7aa1a313841b98451024a1b6c2604fbf86823efa842c36f0c2222fa80cc49908311f963f288069e3b2fcc6078d39037235aa76cc36f06e240625c9c1f51db12e4622883710d422dee07a849096a70bb40874b498e5a1c8a424d0990bde16cc38f46f5887221222ccc4cf08c916462c885988ddf1bbc24d86f4933726b449583431335184e02385511e39183e309860f0a612cf60d282ce966713b42759084963301ac0614b0d96662cda408c17f02fa0c4215cc699057105ce0b9881096172c3459e8b49038e2c2a586cb53161a06ec58c4b538372074c5a94b13a1a22c4a599cb3316752dce5b98b9316f60d345c850ed8b5a084a875c7690335435e0f790d6a1d314742f950e78402439632b8288a1c712cc258902ca1a3434458c81cb169143460e690d0a1c315d40d850b987ae1b2c7d04b85879201f25a1d0b904d106be29081af00552c4e5a18b1303a62e1286fc56f0361437627784f111de24341a08876963b028c58e50c1a18225ca86dc34114ed436633f87931d8a13ea86bc56f21ab016c0d850d38b560852868c1d91615433e2d385ce807b00f403e4bbd977a2e9a77fc6991dfd2e36316827896e72e345bb834716e52cce1a38b32a19b131c7f6495986760ce419a8958a197125c83650c98d961e3a863c4c31fd943161a089ac92c30d0c19f8960a187014485550c1867a2ac285fc2ab1dc142f60408214a17313b427890b8a177101c82550b9810e428a5c6c34906962e3285bc5ad0429414e29c862d0abe414c79c50b58c5a42ce2af8582a163014c85550af80b600aa4d1c33b134542b6029819ea157158c0cf50a98c4e42622edc5db0a61429e04380b8a14b014c2b0819ea147015c05c50a19dea085215cc0ed06861eac15c4c09839a074c604509f8062399284ec3c50ec5426e28285090b9d42662d885ee8c231364345881289af18441d184268717135c1ef84350bbe0e2c2085097878e152c02083949f1305b47c450958a8e153c35f5093892e419a848c49705213e862fe908f0e2211b423b84f71f421052847c85f10c21fb43f9841508d613da68ac0410a960f1c1c94d119a2a334c3178d10a11b038c232508ba116350469481c317d9422e84581b7039e2ff2845cc19037235c2844c837100d137626c84dd0fa942062a885550e092fce5f981cd038207645ef4bf3a102074c0dd8bf2a10342045f145e789ba179c3844cad97b632b40dc8ca0a10f06ec0e08d34a10b101c2234d9d85ee3672841c75f101942060e38d1ea0ff07cc765507d8aa6064283dc4cf0a0541e624c84f6a047167c8115077898a13da83ac0bb189941ce22186638cc6109432d507182f605e4104506f89b6204a836d00d09ed41ae26384c514a941a67f089d0a06b40d4401504189b64102833c4c709ed419624f8414a0c739f438450618176317a82fc4ad095e0c3a82ec3e50055416e2da83e6a0b3034401550578086011c2324f8b861e3e2c1845031808a40c282ac6cd0de1414e2c187ff0f013b3e24683ce8f231e4476750518a7239943b4819ea09f1f641bd40f781ee337a826c11f0291412e2128446a093086c184504789761c8a822c5fd0e2d3da607d8f68a087172436686f2a083049418f8148a07b40fc81e8a1ca07f40fc517833d12ad40fe19f8343128940f681e8a0a9dc701242ab8ee2a07b0d044a1503b80961f5281cc49b09ed15b61de84908ad715b42b58490a06f130c22f50358fc20fd2819c175030d178e2f185e50135215e42b84f6a063154c1248ee297872a6c4bd8343160d2ef65de86eb178519be3378e6684230204108502f893a126c740502d84360c3a815c21b062140a60518c5ea04f088c298502586260522811c39d08720f42810c07b05ca03d4089501f870e039c0c4501d8e9e173a80dc2e30d423ffa42bc857100140662cd83caa02f0a5c348501585c62022809c7990429404635487dca01f39cc806cebd1001402e21a842aa01301043ea500786e61302745c6171d15401603780c09dd70b8c77550038e760b8c800c31f1dd53ffe39d877a9ffb185421347918f2239ca7fdc57b0c693fe62b48bc49fef123c0af4ff5852a00aa7f9c7210e4a3cb436286df0dba15a42a485309fe339cc19e87ad823a200475b8ece8f571eb43d582431fdf) (ReplayFast.packedGroup 6 0x218290fc09913a53a3e13a8e911d0e10c404e82591d1e36ca775c73b1dd54876051860a9eaf164c3634eb38fd23adc05184d782a6054423c8eb2882318641fb84bb086a3d5c26b83711d4e177c208854b0cb90fde27683df086a0fdc7ab521b8d520b4c8e347878f0e0a42300c4c3149d029605286010e990f8607a86a9224a13bc0d182d1054206ac22983e0a00f11448035219898e1bca90bc8cf0716298290ace9b0981484e84683811595484614a912aa41f01d4088442b87be10aa8cac6cd098e419c15886f2a0170f7c1fb842e8baf175c37d919493b709dc4ed4fb3813a028c7d98a969f3b0f7c805438b889e13b41ef843509ae0e2a774c4ed1dd1127e05187e91d6e128c24f8f9c9f2f028c7cb51179c2e1bac72940af815e445a906c1ad04d541e60518f949ef301bc1d94e8787be10c47e544178ee23adc3f6880120f2105a3fec4c509ee200475b87e91b050e2e1c587fc870710d41ef84d709da0e747bc8c350bbe0e0c7434c358a623a9c61a4ffd893a13da6c1c3d701463e726aac3df086a3ff2617cc2f1aaa06e46c1520ba25e0b42904c6d51f0d30c624180f31861481e0cc85f904cd3dee16f8f7b005548162a887d4a40704944085201994606d465851ff806247f629f8e64a3f714fc79c51f9a18e29924b3c0cb12cd47de3b58350a3eb2004848480f901e1e324d1c333134547ce1cd909110021fa442c51f1866647be19d8a2ea3db012476551eb81da0cdc0a942d382fe05ec169495f8676257a8f4d0890c692ade199833b156d479e0df90c2a3cb0d1c1a58cc6a3c73adc1dc51e1903a339a8efc17f02fa0c228eeca231d2228928edc4ad0e41476613480610361204e2a8854f1025475e3f78775029947560e98ca28f871b2c3e151d388063f0a8e8c33701da085a75cceb902a146e637091b8a39f1f2c1a851cd84ee0d423b0c76101a93efe08e8fbea39715141ff51c981120f9a3b9c773029d471e30f8f86a38b06948e1c6a905a147061c0908c87ef11fc2604185830a024c1fb505d84ee028c82e51bf886614021fbd01f07ee44d28dec099065d46ee4078780a373185c7c351b7884212428dac6231f0d46ce19d82caa363186432d51af86660cdc505513d873644f286dc34321b546b61bb8a30a3570c8c0a44a9986ee2a62811c07b204544f605183d7227946a622986a5092126de13889b6a34f08cc8ab4847908e04428d2c6a91629468e2a8838ea34313343ca4e89864e3a228cfc1a50411467612685c307e944f689e81528b8317041f347fd9d4e1302239c0a10ff911c605183d7099a13a408e83330d9a0544238876d08e61d1a8cdc5f91629466605180be9fab0f5c7ea42bd857a1242287c3710a1d465e3ab80c0a32b1a8c7a651938aa2151c1e55191812220fa75cceb9017d44fe04e80be88e313a41eb80a3227e0534238918f8e8e1db28c6c71d0981462e36586cd156146260768230a30f0f5c88c4aa18c72099a426c33b066e2a823d0c27113751cae1a782310f8e128c42645d38daa1cac2e987a0958b3b6c1be4aaba30e2aac19d8ac4a30f0ccc1a08ae687ef20fc1fb5185896a10ba8c1c0cf036145be289916e9e3b14ac29383731e390f961b983e50be1460688e807d00b6098a0c8c1f3032145fe11e907e9f4b01347d2476387220e3c3b180410a960832252c47d094945f60248f14a2f7145428b86e6a2f3032c1505177878a211c1c95105826a13021fbc3a122050fce1f9849907ed21468828850a2e745cc2a884c10dca17ba74ec3c31d3945c61759170a2eb0494370830ea2e715442da85eea2e30a041b0516f8a3a17ba83acbdd20ea335a8b6c6eb1cb1069e0d38208a2d7028c20b5169849217d20c8c557047a064207cc2c905a203e4150516783560b428b2c22f22ad458e2aa9161808e1f528afc6a90e49457612285f4a2b7145c29285eea2b30c448abc08b0135455631c82649fdf155c78a476f8ede3fba8a9c3a5085d454626d84c0a29f086c134514d8436099288bc0b500551ef632d861908851ec63de87b0a0a70274756c4391d5917562ea853099bf10e432e4367850a0d9a2e9c5d30e11239621c911682b7047c66f815b010e414a471c8e311ca00aa7c9c3cf1f260f4a8a5c1e72293016c03e4e9986ee3a6427b514786120aec13251458976399e215842f073a112a53ec6752211259e7338f370a2e14942f9870a92bf0cdc1998a7c92b325644af8966a28709c44c251418fee20ba89fc3d70146053489ecf85082d44ee139898486ab3bc41aa502b865a049436d902a8c070cec11884a30c0544e608e8333042d44de66884fd1bad37ae6f58ceea26b037c073802aa267049419246ef8b921bba816c31513a137ae71184fd1c2125064a080a3140116362c685951789379e3708d9b824a0c8c8164d8d9b1a366c6f582f71c0136366f38d9505e636326f3c2fb05ea379a898c37108a21242897c2570e4d3d768468f5d221144b612782d0a25703bc06851298906043a893c0f300d144960bf817b059d448e240845305420b3a6e1cdb91b86116463d512186760cd44a2495f8666257a88fc54b0fa9442e26d910aa23b015c88dc03b00f9446622684c90e8d445e30c8fcaa22b1aa4889c0f505ca2fea888c0af1d0921b6436886f0055443e44188850055443607980750219442e84691090aaa)))) (q (q (ReplayFast.packedGroup 6 0x104248dc95f12b1245e2499036825b04b490849118d4a3eb2487c4e11f051c0659887008f1f131c3c7490b899a4212483c6dd04ae03e247fc69d0e621f72420cf8f0e4920462c786be8707125c05183828bcf19b43484473813e11ca2ebc7370d16405204bc11d0dfe3adc36990f28127025c04984ef21a20c9c09286db1022137c3948c010bce175c38447419c5e38b43148e2a8dfb03b49114093812e0c9c36d816b0e821bf442086a105d203d4193913317f6024c1448b7321a121061fb83270db6049426f884111fe39cc483841115fa2a5434c80ed205e13e2483c33706762a7247fc80111fe284c75e8a6091ff2004759833706762872420c8411dd1104605184110522127424c846b02a23e148b54741812e0c9c36d816b024a137c3a084ed1dd24344240884105d2024a420d22d06191d061fb83270db61bf43a086a105d221044008e7309f22b745708ad3093a12642fe829111cf11bc4854841908223fc049c1250db60c9c408809290831fa475b81250db60c9c40888411f2e24340494841824a0c9c36d8811120e024a3a0c7411ce62b84569923715051d06400874110822b6475e8a8090831fa475b8f97147d1d065758ebd150d0fde0718466812f0fdc3a0809687ef025c1fb88410bf21b8447384f9052239cc24e849908de20cc485c0a323ae1062473c5f90d3a20043f48a5f014640641ef48418d3a2c52419c8e723822bea1fbc09707ee1d0634e84178c462c521fbc0970dc21a7426383df1bce27221efc0a309f220043938eb70fd217e47ca409782d6025c90f84f30e7e0f7c3a0841707ee20cc50d8ebd100239cc5334833824a137c22791c110663ba4364833b1082244407686991d02240624e84f89083200475e8a1a90672a5c80688e6882f2ba456b84171002203475e875f151203d435082e91e821b042a48bfb05a226ac0d68e8f0b45105e739841723822b7a3a0c4f30e7e0fdc3a088331082124c8d980992331210626384f910023af450a4833a38248723a0c4c709f22004378cebd1419127e8e7880c88eb3af442043df89e61cfc1ef83f7121e2a4440091c1082e0cec4f54417a1222b2a1efc3df09e61cfc1fbcf4105d21a84360854901ea1d041fb43df898e0f7c19d841087bf1b2c37891c1093d0e0e1cd8416812f0f7c04b816b07061d0407a86a105d211d47a043df87be03d404b86a105d23d043a084758d82164c1fbd01705990f7e90f816b024a137c365890b10660f7c04c833b0d9611d4739906708de11b424b871310c2090c0a9809d07ed11d619d86cb10023adc37f8ebd0e2a11d42fc8153013a3e744eb43dfa1960f7c480490b8d9620cc90b409782d6025c1c19227121603d417486a1123644c42768916923744940494395a12e01041ca85550d85242e0b58741121639cc56f891986760a4427c846f08da40ba485c80112160e2e0b5809913850c5e19d83168707049426f838b07062bb45838aa3098639cc07683371002104475b8b031f6a054a1c1ca9115de2004739891912362bec1c1909115e52bbe75b86ff1d7a2a247d9833b153705440a984a308e92a460a5890f100239cc54d8bc32469243e75e8a8912170cec759438b824a137c84691c106de489c485838b1d7a20044739091121d239e8488aee8717239c1c58a969217242c19d8eb3100227ae208849b0146182c488d0911521242e5448acb1d7a47d21fbc9fb07be244204bc09707ed104627c8eb31001025e09d82e90d4203d489281252422044404b843d1db201d403c8f74812f025c208474185d21a8407a908d01c647041c6811108232fec16881ab00f90fde0b5812509be0fdc36484bb106648bc208921f098e242c3a0906d0c16125c04e8099122327ec7bb89ea92170cec48584931ce646cc400847b1d6e1bfc0a98715013a17e47ce809913ad242e04c89d88823240456c8ae1121610d42084901898e432c7b687411202240c1c189109edb10d446c8a83082339cc406875f08223db4137913ea45f05ac1fb86c91066487c90bc6f1013248fa419c12509be42348e0836f093e20cc90e92169067049426f8833245e131c8368497146120ce46c838b1501127e263849f1066487604c921c9067292c4198a1ca43b46648d984971389127e51f921d14190fde0b5849f07ed432e8658ad287ef026426f812507ee1bc44e99199247e46cc2498a58a47f1b2c8cc91b30926487450a51998d3226fa865c7411501244654190cb15911bc651f8a0d0e8228da24fd1090d6e42341b791090d1a1a1424f813d0de10fde30c83f68de3049426f881101320e2c4e4449f898e13e4846836f221219d40718125101a1d7c24f83131022183c488449f90060fec40084c7093e1bc2488c911081a19741379198a47b1884217491189be100c232490f921e24441c5483381da028c24b84f50736200420b87e910651c5e75b86ff0e2a1c5c2518e78a47719b491cc5570d2140e619d87c50f92138c37f87f3207211d27fac2e71fe948de1a192358146182c759849b1081177e2ef8690a467153c34852318d961bca917c90b07162b62916c45508a60a7a915c2d706a51ee638b84770f71489e9138a74a4531fcc833420b8b3a082a913c6db064e1bf2912c3df22a5488e34c8e80907320e43bd4ff58d42167436140938126025c41f82d1059a06ac7fa52219f8e) (q (ReplayFast.packedGroup 6 0x6040e98c2e987b30f472d83af1c8d42862a385eea01713b426f900aa12702dc39384bb097e10bc246815e953b1a841748a9ca10b01ec089507981ee02c2820d0f5121902ce07980b286bb3f047d180d300d60d7281cc955062a251281bc5ab1e5d40d622982a087630fbc31483b09b9b450c4e14dcb824a46aa2dcc4ef0e3a02242dc84c09b9337246e686291b9540be2bf8cce96f713bc5bd484581e6211280cd0a109f5405e0d88107019d30c60778c308b7316e420f83e6a02b1a8424850139c26383c3148e109fbf37cc6a581b71af539768b68e5c9f9700e47ef460d8c1a3f2a806c1ed21bd3a8e16d8ea31e85401e0828490a00b17f43658633106a21663f486ff10b211dc388415b8086056a7fec0f50599134626891be9fef48a44294ff3856241da3dbc6d3023a0d043db4fe78e623fca7a6c69d0e5e3d32215c43308553f3e39a8fb49f7f07bc03e4fb589aa05942814b4985261b745a44fb38e5e41927bec7c520721dac37f846d1ef9257e4af809710013eb67fb872699bb151c36347f986d61fe240ed1e1103a479466e4f2f9e5e20827cec69d0e4916a62d487269f2f16ac85e4ac58a7e00d456284fa8cfb116433e83569f2b0b040324b3b96762ce42484f8f9f06339c17982fb196d3e162a591609f070bcc17b8cb89e1315347844065801e06c40328490958b1dfc22c8ac49eff00d429f83ff0eee3b5c2d588209eef18ac8674f6d8586435a7abc05717d602e27a1c66702ed3c7e2a180351cc91e660db8e648f1b1e343cc8e2f833e001c10a4cff9c5e33fc27e8e3c9dd3143c015807507993b5605b8e91823e057a747c10f1f9e0452740d109211a155407184db02da04548bb818a81ab038c0b59040818f031c06a4e779f26112a72fcc23075e3832671c0270036026a5e5c5551f192f0e3bc818696e70f8c2174b078c5a18bc72f4b038bfa2af257dc4cd15f52bf67828f150a9a0f3a57dc3d70b9240d427c4aa388d6420c05f4a9b95362a8a579c16701e22f2a578cddb0c5a393a577c66d05390fc61bb83f082ab0474076833d02a9056e09d815a95db14dc0b9837b0fa21e12570c1bd217d2b36195836782d60d9a564c11502260384241848901e6485255fc4f1023e401a55ec7e90dfe106255dc16b05c23b72559c69f0d3614c41238f56956311943484aa9807e0652553cd331a8207046904aa3992e32640eb8ca095372a6c0e681c919c52a6e66781d119892a0e22c8a4e9203033c7eb42b78d320ada473c4e10db60c9c384471984fe183c32d44998cd645ec348446b898a13e220ac83510761fa43f984f90522126423584148837113c22986908833106c20c84771efd107655188011202239a0a8c15302a211e423d84a10946107473b871890572004415471f8dc21c7a4fdc01700260a7c28f81b0935b0ebc1bd491985da1b12391c3311da917b639785028bbf1a743968fba87c309dc78f84f887170474199815086db0cec2ef413186da04c40b58093212239cc1f085ed1dfe24641fb8a83159203d435082e9071517b656691c115c10f8655291c115510e3636a87290c461c8a098c36d07c21a74049838d01ea0ba41c590ef05d203d431191151f0e17b40d186dd0262044403e801705410e364008eb7071a05ac419cf9b141917b605a922485a703d435082d287c320041c6816b012e28fa1c6c09302d6287a1c5ce911fce3a1a1b6c38d135a0db454a8e7309be20cc36a83f70e5227ec2f6832d0e110db61f0838b135a0e341f4836d1e1e02644ff436d823a0ccc4008eb702a2027c40183fb06d92a465e291c687c3024c4d68a248263137c070813101963a0c1f049ad871626b419989ea935b024c04c89c0923339cc27c9091098e484c56f45a98b2e163c5e2438d82d6024c1c684110b5239cc48c895f15fa0fdc8e08b0321262bc24afc11d0da63d0c1484919957647048488ab28b530e344008919012e29821b6c11d0f6a131c366831522021bcc17f85a906da404a48cc093071a28922efc6ff1d6e2a6a208c41106820ccc56c4411954e0cec55e438d82d6024c20883f70bbe39cc1c68abf12322aa22efc16b10023adc75985df1f7e0ccc51f45df90023acc551841102d6024c4af86a105d2177c4d691ef156217f455649ad8e661dea2efc801012605ac759895f05d21a8407a82d1034a06ac09d911b022110460b580930bbe39cc4d6838d88220d04199833d15c20e3454549ad8bbe39cc0b58093135a10441c68abf06762aa24d6c16b0126257c208482b82a605442378ffc8bbf028c0b580931002203475b8eb30ebe2a8c2fc882b023a3e6c7df8333029a2a2c07486a105d20e3416682d1034a26b42ef8aeb04ea02fa2efc5df15222b32415c8011d6605ac049895f01ea1a8417482cd071a20ac54ecf410d8215242f3482b812605ac4008eb312be0e3417486a101ea0b441668aa30bf220343af80a309e61cfc0d2882b0bbe2a72551c7e91d6e41e2415c8011d66028c55145df887a166c361866d1056044403580c104de177c32e4aa3901a1d7c55189a3156f09c48024aa3901a1d7c548899e953b2adc552438d85d21a8407a82d1059a423488491c101c60e3434282a10222007c0d2807c92bf257c86d8ab0952f1fb4235841a91cf13e4148849911cd2a5626384f8952301bc05e4a87867627ae75989599002) (ReplayFast.packedGroup 6 0x9c0b38beb017205ac5a985271e5a148407e84410c4a0dbc84682ed054a0bc4295851908921cdc37386910d86121c0a2836104fa0a0411481b104d905161b98451026e0512224c52b0a321b1c1b2832b0d2111061b7908d05da14ac28c873b0d8e2b34348416781fa23a422088bb06de24140b3887701e241043698699067e4234481849317e50e0e9108f4482cf241419e89ea81fb23a422082f1117611441b880270042059c48288db01ea2dec5c880fd2082437443b80b90da62c74234813111f9059e26b82ed11d222ec00d8029004e008444588e102ce1cec2ef859f0ffa23ac46e886d06820e0a0b3c8bb11d2135c44588e105da006c2938029004e14840108a191ada21b4579816701e223ac31290850bfa1124685488b85da03d45fd44d785da0bc4295802912b21cec3fe89250a42008444581b109ad1ff60b3921689af22ec00d8029004e008405c886d09ae0d0447f88ea89af028c62b8c511d66070c0de919688d313141eb84e5023a028c26b87fd08d21d1a4acc8e905e22af44ac88e0957b0bb417888bb003600a4013802112b2286444582751ada21b4579816701e23e7c0ae88eb00d602742fe8abd232d35b64f5841d068217e44758cff8e623e724acc2ed0a5600a4492c0f50d423fe243ec36f003600a4013802110fa184488748e9888205bc45b4441888224944ac84eb172208e44744441924a25642208cff1f6608e477f8926924b25642208cff1176249418a811d066613ac5c890650e72417450c492592b2110467f811d117641946b6830b124935b618a811d06664172492c72f0e7224924acc95911852afe278845109aa047c7da8fcf0e5e3c72220c9591186110417885270a5605a42d286e709aa2afa67fc8bb12b221fc62588810042009c00d802909d62e4443683310a4e14847d98887195f18942fe8cfe98971ce4832495997d621ac19988bb12be234c87a80e907723adc4ac495f8666257a220c0f121e910fe2208ed885071ce421f420b85ce0a0c1054b6f8da617f438a4ac7823a1e42554c69d0e5a1f72504c72f1f69281e0fd8aa881fb1a8427880fd2261280637d85ee8c1312dc25884908b9b169c29f85cd1d8e427a303c31f0611142630385090c1127fe1998ac68bab17842ea49fd8a6a0ebc1ab49f98456064a4fbc1f71fdd27ce20187ea93e31fcc54a489f913e3c624f7d06708da3d9a4f6c1c91ad927a62fe885893cf02dc22249e58d161c1a4eec337067627724f1c23913a1278613b89ce92cf06dc6da493fa4063dea352c6a5052e0b323dcc3391e49197e3f6865e8f571aa490542b781da1eac15b47698e5a4042380c0971e9511c63b490c288771bfc3f485fd0f71106620c843b1f66135487e870102de270c49f89f91402279449b84710b4a282249fc41902de270c38084d521fa3e2421d8937127e27dc0a889f2927f24fc4f189fd08e21694503493f84ee05444f0916d0b4a27fa380cf89139e1c0449cc16f13851c064f384d521fa3e2421d834504ee24e481082890e0124e613b89671392065c0a8893f200a24e20a8c33b02a1279e26a90fd1f123ecc832843b13f205bc4e18277032e25042d285f51412172489b8c4b05120954177902119fa32bc67282ab13b9259e09286db064e3a944b380e122b124de5f58930913303c474841518bfa054220ccfb320ca05bc3b889f10e72270c4f68899086627a42fe8beb126e0cec0a8c4190146054244cc16f1386419439c89ed0ee23ecc4f885a513de226444d89e70bea11142e48b6f126e0cec67e49019da21c523b4c769213d1dee74b84410b361dec26786c709160f2c1e8855520111d2e3a5890090570f24225445f8996117a1c1c0a307063acc415521d8d3e162c3624e7b891e39ec03d818f0221485e1428368876b0ed41344ff985420b326b8c5491ff126b601989ac9acf35c40e68d6688bf125422f4ff98d3a3e747fc8720a42b1a745a486c49fcf1a747f34f198c221a2c26c90811e31484e4df80ed126140b681689c08c7b16c431e85f2a3eb100c74e51ef8a963e328f2c02f00e1478624882c3230502260238088a3b71fec30251d78d6a2112743c03b010e447412c8f571d0e026a1abc03706ad268e1e287ea87fb268c4944089811213041fe809a9a0b116468251cf8a96192e0238ebf0fa9031632580c4832700fc0c951c780823f628e1c48b0d7d46fe34d829ea36714943484f5d8bea17cc27086d901113c96138922a97f71a845fd47ed86761c5a3f5cf5d07211dc60b68f2488331dd443187710fda028c2fe841889af1fac3b684d686fb15141be91ab8fb2061a781c33b0e2e3c0a8ccc84500791d0e3508f410e861b028bdc2e1238545b619d8097062a3d2a8b5c0e302210c6618c8714a2c30bbc0894b178d3a2c5a841d083156d44fe34e872d16921afa5b8c4c3098e299a5b7c16101e2057405980ad0be2043c08682ef22352d365b88b6f05522d32823c16101e202dc0ae4841a08e21021f9c6eb07e543ce2d083d0a1df136426050df81d63a8a865c56b0b453f9e1768fe68b77153c2f743e78b760f9a740d1090d723a0285fc5130ad21a4435f50bd9ec2044a1e0c4910782044a2f6c69d23b617b2164c17f02f60b224d6c537135938be2b185ad1c5d355e122823d1aad30be7838ed71d76142441041818302349c0e38c2e8303))) (q (q (ReplayFast.packedGroup 6 0x14e45b586bb16c923de12c825516d2430c5a548f58f0a1de475848f1889e23c2451c3af114523ce0858b2c86bf0c544e042dd96da002435e8b58801305dc0048b5503920d7c3be87b305b9104601d805b03de2e1216ecb5b16aa0d3416e435f80122d540e481831e720d7c29f8b6686bf113c01c861316c10026004835f165900260bb8b5b00122d2c5af8347097212dc187848304aa057c58f847f096a095c2178b69090244bc229845511e60a8c0d28411125625a44b981d10bfa2d945b6865512dd1046051841091e72d7c1a382d50902120c5ab82cd05e60a9c53b48f187560ebc5b091d316c51e66326844a8a17426c2c0450585aa12043614177827a2cb2004c0090a8614e45b58b650d6e2db2004c0090f0a1de43cc8035164a04ec596400996be0aac0db844f00123c443bb81771ec606845b285050f3200e40188b61212e2c3a0bbc1b7089e000402887991d622c3c2a28b65212e2d82004cb5f055606dc7708b5f055606dc28588f116ae05dc004819a91e3120416a848303320b44916435f86be2db2477c5632162203c30248e9889e4542473c4951d81238e27e844a91bf1cfc35b870a91bb0b9c14e48db8c8a412a46bc33b1ef922ee2478f94914700cc57648418072210244fc733113d1dee39c877a86fb00e41be489d81ea45ea114c4c50451222e22a888a9103151444040b382c202ca306c3e30c190d5e2a083568bff00fc4fb45c1847a2e4a124c24920f9023e04785c0814b17fc05248399ffe20e244dc4c521fd11462288f1c9117120c89148858676436a440c03906fd21f634f856f0d8921ee84184f48f0f09dc3b9835108de1e1a43cc11d098e0c548fb487784ee47441a9849d1f8e1f22439c1ad05a121b6371891090af137c26d87d49083151482781868ffb011c20683d11fb11cde6a081c71a411c7e7ee8de48cfb150433e471b8e3e1c6c55381bd038a34e238fc71f1ace07240e88d6a8e3f348468f81d71a511c6e0da81bb12cd1c4628a91b28bdb34442f6862b0c5a343a2f6ccd10c52333a2cfc0790219149e13c8ef91dc114863119092890f188c05b884121261c6c7d6443f9c9e394c3148e5484871794473416788b2324207ec0fd090e21aa07ec0fd116e05bc0b340fd82ce03f42758b9081fb059c07e88bb003600a401380210486235c62588e3087e0544475443f9e9a059a121c16701fa22ec076833704863ecc2908283087e23cc89e88f08a4303f447d88bb0a4e148465788f68487059c7a68167048608e4465424391a619944308243066e03b445d80a302a5059e0b388c2890f059c4618165090d135e39785ec890f065c55f432b83ae07445f14167890e03f445d802700422fac05c81670656167c2fc84d7083a21ca26bcf510bf222ec20e887b110a221c36584d68b3f1c4444288f90e3e249c2cf8a871211167e142859e8e231c4439b8873110e1c7e34e872d0e3d1cde4f587370ffa0cdc42b88d70ed223ea42bcf510a32228a3fec8ef1386379c4864737850a23fc13488fb0436228a388c7370d961c444f58a950c160cec40087e90ffa3f5442b827f04d2086c47888d7203623ba3fec7fd11e5215e7ea889b112e406c4e147fd93d60cec46f900311f91c4638888728e6f028c43d8873110a3d4444386cb09ae17e4388cce30a3309fc8a744d7898a0f5c84788590e22200423684f6882b27c4430432b82ce008401380b909e603f445d836f00360dc4399832b0886166c1e7806b082a028c43985e311cd105620a84d710e502f6406875f017910561b78611082a135e3998b2321a1105647a8e73101a1d7c7f2432b86de184476c832b0146319459090d111e623d41bb88f086571ba41b7887b10e621f443c8377176243420b3c8bb09e60dbc1b8844702ce0cac3748415014621ec440887710fa3c3c13b839b1ce6221c43c88070bfa0f2c41b8ffa882b0cac27984470042009c05c88bb01fa149c2908b21082a31b4394862518d617f486888fa882b434447b432b82ce13cc2238021004e02e445d80fd0a4e14642f7832b09ae1a74370841518d21cdc4408913098a0f7a39bc7372336107239bc87b0b92221220ac0a310f622044428877162a09dc2fc84150c65135e28c85270bde13cc2238021004e02e445d87fd10ae1cfc7af8c6d014622020b3c4f3088e008401380b9117603f4293852102ce0cac18286250e6e028c43d8881110e135c44247378a32149c2f78c6918d6227439b88811f9a31b41af914e8e6f18ac13e8c548657146429385ef11e623e443988f701461724634416789e6111c0108027017222ec07e873702ce0cac43941678e6e13cc2238021004e02e445d830518da028c4408167110d215e493873f02ce248a3fec9130e7e059c48a459f84d61cec2908021063e400477582eb0361135e26290b8890f026444944698dfe1992224c6d3067e215a220c331158d0ec62fe8900873739cc40287df10061f84261849707360f5c1bb83b123e50cae0518c6c8453124c74c41679176149c29086270bfa18942238e54828b339c7c18cda81fb059c29580fd11d222ec1b78519211a05141958691045105160b388bb11d203f40a28441045339345f58228888305ac17686b706c908a611488c313d621aa0a2c36f211a059c176852b0a32051424789190d861cdc3484229867a0cfc44341458042) (ReplayFast.packedGroup 6 0x3aaa58cd1dd14412c5e1388994961f3d9431b4a9d8a96168a2f5c6a101ea0ba454e82cc856b1a4c15a45db8bd6176a579d1d922992bb6701834b1be52b362a883d28a43148405b848f02b92afe63a8ce908b233ca154cca5199e071c5e8429b85522622149c2e901fa1cb434e84ef0b361aec1498b1708a62afc14d4ac59e12093255fc01f01de3f5a55ecf0b0499118623090668c3f188c07e861e95670b5c4c94aa788de478a552c33701da1dca54bc4ef1e820b4c5c88d71101129de1228d16940703cc08949f78c5e341a424c69d212a21224f6c2e321ed249e2b486c490bf025c400829108de11b4777480985d2202224fc49f09f110ee34c8339087641142fe880110be2a5c148471b924e1c6a4f0c43d00f643ca4eec42f01f9276e4f8885293b31a7439349d782d633d24eacdd3075e304224fc277093d268607a82e9225925ce0dd8bf492cf0d045b7416982d203c40864881a35622024accc231a96074c70e49418db60c4249ec60f04c9249e49e892721ae25046db81b51ae525060db89ec927b350c69d81d5037a2fbc86b8d2a9267249c6a18d3b03aa2fba493c927183607246084927839e3f8a213c37106e6109c07e48e78992239a492c4d90dae1a1c383460f8c3203f430744e589ca461a491c44f21dd24669008cd6922b48741238ab30d81244e60b86c09223274c4e08eff1261243635082d09213162c1234905824a0c3a481cbcd03762f3a1c1c4c5070514b628d852d0d21139e1848ef3061d012602491790a2e3c520a2c1451f1e139c17a8cb491fb1a7439048f18c9a280244ec0f3241d225e44b81cf03aa34e244bcdb50396350229dc53b1e01225636a87290e1121760788161021902f605e8e7290a30d443e287c910531bfc3f989ee904b0474199876b069d207e2708e888fcf18a486747a38c521f9a3a8c53903a63992392c51321d119ce34186728a871b2c30545058ac23cba273cf8f19b10bee70182fb1bd111f60bd817d04c90bee17d8d9688bf3fcc6044217842e2fda1b4c36922bd0ac615886ec86d30b8444e825706d111362458724802f005c03e44338662380a1f8cf33235e251210bc2171aed0eb63d186b922bd0d7e1308d7a86170ba40d1421783a6348a103c4552069079672580fc80ef3ecc4e981e5130a14d403b8771189605b40f2898505de19d44f18beb042e081c137844d103a0c2c189849d0bed085e38789e30dd22864499815113ba275c21985f51da62752103c2ef0cea0ce44f18fa910be1d6c42d858902da10641038b190229081e06980e308be272a0f2cc4b068a06cc1448dcd00ee07940b6906508321adc103902f1431081e0b684190756419435c86b7051e39c4786803d0356081a0f2c9e3068a06cc6e682d7067207947d4407782da01dc4c2841900de085c8a183ad05ae278c374834509aa312c14483f106be0cbc6058db10212441c49843f1832e24c210bc077228626141d682d702960cdc076821706a6127425087c50f8e3adc75e87e123d605b47d991090ee210644a08a0308660fc452b43ad937e01dc8a184eb068a1a8417486c10e720a240b68419051e39c459783ab23310e562e48851121502ae73c8f6680ef02ac1d685dd18260bbc282816d021e0a3c20c8fc1022a03bc44a889713b2276c1d586c3072a01dc1008ccb1eea0ddc4ea40ab85de14144f082ef1fa2274c05583ad1262278c19b830b1d7a045c3e2835106261e22226c27712790eb60b680ab05de3f442828543054a106406989e301c61dc44e984e706723ea434c875110b621742c4921313961134265849508ba0eb423e4751939e0ce44f18fa910be20dc13b86370c6a17f47f084331391150e4df85358d42444a055c2ef01e205a48b0807301e2043c078811f02ae223c05b80fd015617c2282c7391fb512061e28f70840f081c38d8984869b113c23f9205234601041e842a78c7642620fac55f0a6a075c79041f18a860ffa0bbc1d7171900260bb800883433b6c414881f2136160a017c62722d1002625c84b7061e2d6c0178b5508a61154240848305422d5c5af834905e606840048b59059a0a9c5054009961e002459f8045005e2d540fa8b6503e2076447889a105d62a920fac1f9032907c6227847f079e0f442018fa4834300bc5aa8b5b00122cfc8188b67008a281c5b2862f03422d641a681d703e207845a585610552149a0f8c009167e3fbc28241a196ce2d6c0048b3f096e113c25481f70bfe04247828b6b0e162c945b086eb08b2299a017c009167e08f40048b3f12063c3447e8b0f00122cfc4818ee3164a00bc0d981dd03e207d45a58b5916ca01442b0882516c20ebc03887511e0e068415282a91dee2d5a412c009104a2cfa481c009167e1204481890503e207d43614905801247b459f490380122cfc4818ecd16b1240e47e848305aa044247ec009167e41fc004823d167d23ce32685ee85bb0104902400985ba00244798b5891f714e40dd85610b0523e61d58ac485bb00245ac88fb161e2d944788b65161e00c40e988f90efe1d4c16e8b1f11ef013c03842dd85ba2d545b28b0f0062074c47c87771e0e23da16ecb0f11fa23c416e48fd961e23f416e48ff8c7e412a16ec2dd16c923f60e5803111f202ec58f87810ffe1ddc7838539216a2da41308173169523ee35e8b6c91f300245ac8e650a86)) (q (ReplayFast.packedGroup 6 0x35ec0f18afc80e301448f3878b0ea601c20f4d0610a9a0114225844311fe189c2098e250b4e07a46bd81e31e2907a68f3880f0cf9002e6118e230152352c29f81e91b8a072c8ff87810ffe002c1d580bb18be0d6c70e862f216a23ec142435b9c2e072c8ff83ab0176317c3bb8ed709e62e845d2860d1c1a21041be84c507d639cc40088ff1c4a18ac2e6835b1b2e42dc0418fd310150d6e0e591ff0176317c3bb8f0723ce035e12d8d7a8017308c05481e909e6385c00587bd0895002e0548d4b1b8a072c71191ff1c2e1ddc3fd8ed71e0e13cc5d08ba523de3834005884106fa13141f58e731002112c22186270c7e104c71291e70b9a35ec1ad8d97216e020c3e18508801747bc70680a91a9600c46e281cb1c4647fc70b87810e9e1df43b387771dae14fc27986031b2e09342d58f9718be021c04d844b0086189c31f8c890b9e38941bb90b70016035a301cdc5039647fc3bb8f07015213cc225863f1c4a479c6bd835b81760d6a0f4c1e91c4508fe023916483d3352c29f8c2309e6385c11691ff03d21ddc3c0860d008e1fec3ff8e1d22ca365c11f83ab0c0e389446d8c5f185e212211fce1709e6112c22186270c8a104c73f8e24845b352c6118ba3174e06cc4ac81b9039e195c6bd8df3088e112c2b7877b073a08b20f4ce0d1c2e14fc611803109e6061c3bf87810ea61ffc11f844b0756180c04a8043130a32240f48e1d0c0e389446d88f718bd181e31490b283d307a46bd805123c9180e7068e1709e6308c29f81870f021ffc11f844b075645946cb837d1ce620343af81870eee3b5c13786031af609547cb8c5e8c0730bc05f423f8c4e195c3228e1d1c4a0ebc85941938aa608fc0c945678c76412a245cc5f0cfe1e4c76283fe884f236c12b8c5f1af606ec1d4cc2f0eee061a1b3c03f00ae198c0fd807c86bf15a40fd8f5286b7096c62f42e58aa23e3215bc5ef21422b32032c6b500c902a683280a8850b0d7c7124243810e317a0dfce251af6169c47740a997d6187c0df80a880ab159c02a819e8423109c1d441bf824a2e9c0df91df05d23d045c8921d0b2630ca0dfc2431d1608440df82ef1f6e3eec245910b0ec6383414282b715262a6454742b78ede0d6c5288fb705de3eec245867514c6239c522428593062be20dfc2111b8a0d9c1218e8b050a06fc6f9921d056e2acc4d442b7837a07546bd90d5184506fe16a81bf1352267407686990c0506fe13881bf056e2a12142c7a115cd090e1b38e8b042237144bc896d130209c449d892d048625fc26682850bee25741728aec850b19d47db4211824a2e8c5d38e8b050a254470191df109a03d445d86a105d23d045c8830f1e6a164c75340a98c3e1b9c6f380a91b8a084413186071c0614d4426460792fa09dc4b64263936e2b8c13a89a8842302a41b182eb0dce27b417886e704360d8c3038211024a0c9404a82632096385a131c21b15e6144c8b78f15049908466e28d9718be09a4131821105761e4c762875521c240340f581df1c3a308c3a88d4a8eab016c05d8c2281531b9c6f3812504fa380c19280a904aa1d5442680f505d224323aac97f10b6091471140a98dce366c25d821b024a0c94701827d1b2e379c3ee841305e2317c73380810422095c3cb8d7b0eaa014c054884d121e17ae88585ea921f03d45d18ba7073a4052426c84d15ce0d0c54246e797462e9c48786e68c3f2fac30f49d79cbe3872243c11f090d1f762238e168c3f187c4eb906512a227fc34e87dc85cb25b413882e51259260e582837715e906fe0e081b5037e38745ad8d4a92df04cc2604773823a1dca4b1ceff1431212612b8d7a8c3f419430f400d801a130230fc61f13ae27fc4b6896313020cd4701461fa0ca21242708e9f0d3a1b543848707212a1a0c460861e9093275c424906512a12126502906512de21245718983158121264fa88490b92260c56149f593ea2b924b7cacf12de2bda502d06513ff2aac70146e78bea1b9c71149f58b9221264248e2293070ccc701496f9c060ccc19b8a7904ee457c6e2862304b240a455c4967899a48c24b2c96512ce27fc575496592de260c19a896492cf0cec1a08aac90fb096412b825318be35ec6cb8561037640da42dc97d0b9225e2373c9d1140a17244fa45bf8b7e1b9a272c6d309ca216c4b3474390fa1d0a439c6ab10e52d8e8d68a328dfb0d0c37e4b619dfe28b25afc5c9146527ce75389f296b7281c6114b599c6e38ac27e8cfa93e7409c1874879866621e24d0c04713e50ade1a182b68cfb158c302442d806e19f2213c427085922ee35089a08fcf14cc3f3477b890622ea3a8c0310ea119ce34d867285070a0c3bd460d808e47d2053c4390c19029605380a496af02447ae4b558e5a48525a9c489186116a634e85a8830301ac0c04b4b82fa41e23d1c55f0f452cfe0518eb8876b183c90683b4927b033c49e4b2d84fe4532592d0df05f9108e211849096472f1439349dd84ee0c021b8c37106e627723b9c3330ee52c7677f8a2890ef0cdc43b43b58c1e0ed2579c21b15e50ec613b83b0936f09dc4db4813889e204c77e49e182f605f4131422385d20b4c350880910da1b0c2c9858b0caa191c298822315891c061748b1c86030cec38042cd86020b32245c48b0b3a278473d4ab39566285a590c4b902bd2c7e7dc8a4a963b1a847fe45738ae6) (ReplayFast.packedGroup 6 0x1c00583e9010638742af86290fce208c4138ed70ff61f4c02a80a91846064c6cb867f216e181462f807f08263d5a0c9c1f313f208ac2ab85591c4e383420491ed191102a602a8e2500160fa43f388270fa6208c78389ad1c1a02a40b98d7a8153001c0ee823d1d910156712800b07d21f9c4118ed71e0e001c6a580551b2e19fc62f82551af606ec717405580160fa43f388271d8a352c3a88c2310463c1c0be80551af606ec8fe90b1030e00d462f8e0d0116322402b836f0be1020e04185c1000d020e7118e25000e020c61182010b4e2e8c5d380a91b2e064c6bd8563033e317c7978fdf1c2e08168eb8070833f015c0388e168327104470b40a9840208bc4c2824f1fbe385c10082ed21c9020e6a5853f1c4a001c0548d97010600c429f8255091502a629f8055010735ec0dc847080ab093c00340018002067a003ce1701ae385c10280070152002c7118e1d07d2100c02a84050a66371431783e9045a35ec0e085610106365c119819303ee26120c9c233032508b601f817917462e9c02d81e121c209842ba807d01ea10f421883bf16f603f42488eab1c0620c416182df12ca43dc0c940559c1a388c70e8dc51c4a08b46bd81c10abe14cc31780550fcd08b601f8e231b8a016c0f0807d075614cc3d187e703ae209c6f987d302120dea102c007140e02a20dfc05700f900ce1e48032810716ac80e878c80ab209c3a28580800f385c7118dc51a9614fc054800b07d2100c7068039000e387431781cd23fa1e043a787ff0a15001e6a580391c46371429f8ba1174a15ec2088d7b036a47f442088810eee1e0424a8f071dae1d3c7bb8e25037e365c126898521a601541018007010637ca0dfc06b17422e9412f8c5f00a642b402a819b0aca0ecc3ed86a70566380a054c0a90343385c06bc407001502a670b8e2301ae308c6e2800b07d2100c706853d01523b7c70e862f03b2397c0d089ac8327371457683631385020e2d5853d0eee1dfc3c08f071dae3b6c3a7819b21a6202c1bf85d1055e0ab4041808509961b3425240d78016035c2038e1681af002c1f48dc51c46352c29f8c230062072c8fe87810e9e3ddc71280a920c2352c6e28c230396261401891fd0eee3b5c783825f04c2365c6bd82050b5601441758213033610cc4e140a98132002a019c63f06bd002e054800b006608b406b81931a95035e70b822d048a00cc01d809b010e317c04691651b2e13cc5d18ba70ca206fc14280d722ba111c70e90811cce383412b80391af6158447a8eba845b40c4019822d1c2d0f6e0e682438a72158447d881910363c1c3bc819f00023992116cd4b1b8a00ec2e184f3018a38740e683db22ae026c6cb807f045a389431d8f91089617d484083ab04850f6e27980c51c3a07342e1823b1b2e08b4712863b2096112c62f83ab078a0204121ce0d20660df44208777098639cc76b8803042a1f842d783f4845b031470e8539039a08b41d583c5216a383440d8779206508b60628e1d0c5a073422191c70826383473f91bb20650316324882a80672e8c5d38033018a01142a98e1701af09143288b570135031670b8d4b006609142798651045a112c223915d073a138406280d70c7a42041e740d79846457427080c51c3a091406b854f2102389c3838e0d0976399c043809b0086322478f87d913f9035e8ae84e1048a2e8c5d380d70be503161228ba3174e031406bcefb026633d2019d0311c2e308c6e28d4b039600c427980331c3a14e406b83ab1cca14e40e587810ffe02ec85a8c5f0ace389206bcd4b0a72308c6e281cb089618ec71282e51c1a397c85a8bc3103500ce6a58dc50c1a38342a284f30c92112c1d581cb0b86427c1be88410eee130c7398f071dae200c05d87e118be0fd42b383db1c4a42dc8f380d71b2d002e054800b006645fc2798d4b0486385c142c1b300762e8c5d381bf1c3a07440dd8df31af6041c02d8284850f0b0c24842439c4613cc70b803b22ca365c29f85ab037e387412183ab078a383421381871c4a1e043ff8606848706fc70e803b22ca365c22586451c4a157c121911d00fa317c02d8f2f1af5090e01d91651b2e079c1438d7b01363cbc12141bf8cae20aa019c00b0152371401981bf140e38740eb8df3021633d21bdc37b006e32221b3c107050b01f41df91e0837f13cc70b8dc50076388c8d38d97037e0eac1e482851c3a317c3178f971dae1e6c67a827902162bb20dfce230896110c209836718be46c431381fb00e218fc02d81be806737140058ba3174e352c01981b3039207340da8df31c3a35ec02d90d71eda0b047aa911a80e300ec5c240339c4637146a5800b015200cc70b83ab078a0f247068e1d030e18bc3c087ff0b0d00ce70b8e231a9600ec279844b0886104c8d886271a2a18fc7068e25030e169c3bb87fb0cfa35ec02d8fbe8017002c0228033047a01c41adc1b31d9501c671185c11c3a08f402291650136365c04385ab18be26140ee85051af500ce0058045184602a46e28033036607640ca8e1c806713cc0198e171b8a308c03883ab20c20a167118e1d0a6637143178045010e026c1198d970b5607a46bd82611c4a196c85a855f088e206420991da83d315842c187ff0f1901c66e28c2320c241cc22540339c46385c6e28c2320c213cc61181e9077a0eac3068e0d0066011447f8e2500e2))))) (q (q (q (ReplayFast.packedGroup 6 0x418a24dc49b0df916be2d785f0894b02548c84361894a193a194cbeb12ad09f613e832905da05ac1b042b18b920ac483b429997822ecc22c8b2a8047008c75382df00560c3414c89f28b5f01cc50145918b2212341d288308b233a1421784bd02bd162e29f90ca85ef36bc17b8d8a8b0f131430045838bb239f460b8810894b038c80f910d1d3508866ce8dec825f12942c18bcd03b2328205cd22d0172017c00f91be804704bc01182208b0712940e681cb17b5160607781108763276c1d8457190e62a422b4c5b10c49159e04b8ebd1415005e00f80168acb47a427b4553937e41b44e9454d8c121c9a2a2ce3105ea369a29fc6b11ea9139e3148dd884430884273424383520974591419183d606420f6c1bb048501960f680648a6b01044d14481a2ee1202299c03d1bd50ace0dc82b28a5b12243bd4511807a1e22172c40d05c9142e36b8672876b27841da42938b160a4a141c2831071142639989148a0b1a7c79a44e58b221b0a058c0b701fa02c2113c6e5044d132e19d84ca89a31c6c86a8932899b212c414885289971f1446b8eb70dfe127424d90f0893319d420cc79508321132245c2fd08de03ac751844c88f709c4592447188b2332a230c4c708c111362638ff720a904de30a844d1aa900f601e84d5026d10ce0dd8bfe87cb31e46828d1a86331a8407a82e90a6a1d0c1684137827a140a055c91b086500f6397848b1d021dc40b6848b026e135439e80ab09d60c4c23887390e6a0c6422283e5007a28fc5198a3d128e28ec1d8884b0dfe126218cc7350e7211c40b6848b026e135439e831321fa2fac11b8a3f146610cc265918b14760ec423d831889972abc5748adf15ae10f44b844998f4a2832245c7350e7a11c48de440589961012238c73d026e11c2216d125215e018a09bc72f026d09063ae80c2846f05041474137846e2fac120816d0ee204dc26a80ab09d60c4c4ab8a2f04ee04741998aa520ba2874530843700791066553884a87cb279c44c4241864604dc4e942378e7229cc09bc73502822fac39c848b09d602ac39e84d502da106487e832f02721c3c18984510076090411b8091026e44a40878fc1108a03bc01588af0a0a231209bc03b05de460201ec6a101ea0b4c14782e909a20f9409b803d167a081c2664419828210643b880ab0e72139422283c5211a0efc1e48079075603f43878beb02da13ac147891b085a043c7e086c3093214b426a8b52885b041c35986b909222eb41038b2917522e2c333842c88331ce43b884e5088a0c8c1d5816d0831139624584e48a0b277443344e58e7a46f2268c05b11162112266c4c10ce245e2245c32300ed10f608e84e4815704f405582d5028204520b4c5fb0a2102ae397816901561ce40b78a3a82d310f40a0816888f717f451a443d887a05bc35e80ab08f60c8c09e824b04820ba42198cfd09163322252cbd1199e074c64b4495925643144cf448b8c5e2d6223dc16f0156270a21ec0ab02de10f4238c323138510f639a813d02de02ac51e816f01560cbc04c824b16be3392219c43121822a2a218c88512c2256a213c2e91e9d02ae5f580ab0e721cbc53982770626255c2188427145d10c608e8aa502a62872213c72f0156109a215ca2f084f0c8c4e940ab97d602aa1d8c5c912cd054e0b68e7081570c4c39c842707620c8c4e7843104ee10cc19186cb06260d4448087c50f8e17e475b86ff07f624c47b3847b0dd202ac0a9849d013a48c42159068886309dc2188433867624c2218c6cb120217f44e443b197d610c42138313027a44841d884d1087a10cc4a591cd1de2242a21eca23239a17243e383fb12cd0ec689086cb087a0ec4219894c887b25140a88a24886709dc8b644318e7205b47388a1917d6254c77f8a2a884f1cd45f587391f6629c453a8313084e05b4738895516c2277453d44278646278a204cbd119960ebc6674405899a293a160c0911d3604ec82c428785820a1a1fac40708950e4e02d901686ff08ec1af437b848e244a1b3ce0f183a0ebc702435f81161fd21adc54f19b9035e06b8d351816074c6de4307809236ea167c1e3079200fc8a441938326331a161c3ab08950ace617877723fd0abe35a81071eaa077210bc217055e06ec0e38be6855f351c60f81b91aed0ab60818490850b147c2b890be845b04ec09f841b156219ac005422b9ed205720afcf6902bd086609f91c9001501260248c1c8327064c62241f3860e19c41514063907e0b3a02fc0b900be018a0eec84500f9017e02f80b883432e7c5ca8459164d067e76b8e2e832702ec5ea40658ade01920c8c05b00760d9a06bc0d717ce07646a340d7839a072c60f40a98826020e1d5844480ab0eac1c940498176316a005c13f12dd001e70b80d700aa001c0058e230106387443e8d4b008a08f41ad887d1a96094c6cb85ab07d202a461182571af6158411e81f31d9238340c88e2704ae35ec1298d971d0e317c0408ebb0f0a3bb43e8821908120bc417d8049191102a612b8d7b1c2e0fa420188a31c19020e02a8007010635ec2b486411c4617046a582531b2e16ac0c981b30372308c12c8c5f10421e4c03f80a91c1901fe01c807e832717046a582531b2e15a4320825918be30bc3bb91ff030e308c706820101530f1c54e408380aa095c00340558342015203fcec5239501567128e230b4e) (q (ReplayFast.packedGroup 6 0x520b1c09b1475051e52391c114a504e620b83df14b903f6191801481ab1be4005409b84fa0052014cde70029009e19680148037006c010c0990029006e09c80fd09da2e4406a8371013a006c7d982391156234c43585431195006e013801b013609f445b813901aa0dc404e80270036026c1b7908d01fa13b45c88163028e379c010887f11c224842a1891e804302944008eb70dfe00841b691eb11d5008600d8029004e0084437910f0cca221a0a3c13906de423407e84ed1722051a0b1c36f211a03f42768b9103ca051e45588bf10d6230c22088b28273006c014852f0162226206ac0270036026c07e86230c3217e413e80d505aa22dc46388d310d609dc78140d58a5603f42768b9100520a7c013801b01360354191904881ab058c07e8623004e006c04d827d09da0dcc09c80d51d1a13540b6823908a204d4747827b103a22da06ac0270036026c07e862304fa17e41b7908d01a904e607e84ed0272051c196845082c703f431185f9004e006c04d827d06de4234212877101ab230c45f88b711a6197c43540a58b0e13e203bc0ab199100560528077002a274c447889317d624c406a89bf1fce270c0b1832707ee270422089ca82c700545f5893101aa26fc05289d3111e224c7f389c3066e0c4c03b89d1065e131c7a8849f139d035606a89d1014a3c3c4e940d5802a2fac49880a513a601dc37484c701aa270c19791b9234a273c2fc81630126271c1088277211218ca0b1c015014a274c37480d5065e0ba407a86a905a21a948dc89cf0f9e270c03b84ef11260a3c7388edd01a61eac4e583590cea1b0c0f7921b082e44ec2cb8b2f0e9503560b5873106d102261738280802b2fac4988289002a03540b189c100ee035400a828902c602244e584c30d3a1b841ef841713910226277844f09b642344e081250dc202220b1c07705e20ac44e584db02c644244e8902d0cea131c20c42b1866601dc56389be851303544e1873102d60bb41b2401581aa0a2417482b113861a7400a8729205a46948ba80f51fd1005615889c309de005481684e11d3e22541ad85b105a62e442e8837a85630b8c398816b06c90a2606a869d0512270c1828cff05c61cc4390890706c50a2606a893101ea0ba488a876922860d1434e80770512371439489d110f227048d28fe922e9084627c807682d303d4174812d022200ec49f41638daa1ca44f2411b8bf2107206ac9d3014b046c05289cb1576046c5f580a513961c3c4df80d51221046e4e18937023602944e584db00ee442407183f70cea27443c78321022e4092095c4cb06760d3a08dcbeb1262046c4e880a507ee272a08dc11b02d6270a08dc0770dd202944e5878f0942423488483750cea0c848168093138e11ac3f28e6c814b2fac498807709863fb44e080770926130c09589c309ee200c2c4865f02c6029436586d10d9e274475280d306b2117433a836b0a823004399888d0cf6273c0b4883c814b01dc24984c320da26fc052812b13860cec03b8493098613dc40086ff0e261a5434b869310060fec7f6816311220ba408d8313064e274433c86f3102e32e407a82cc823701dc24984c30256270c27b88010dfe0cec052867505d2223c38986930cbe17e41b6809d0996058c08d83530422207483f8e70842304941b889c3161a20741138b39193a0a044c281d101ea0a3c73880e101ba33ec248887321ce21141e08210850321b4272411b8256270c0b1826f1039029609589c3067601dc24984c309ee200437f87130d2a1a5c23b83170232046c40287df10060fec2c4836d0cbe058c48b845b01a600dc75289d10dda22342d3853d06d6124c3a680a50fee013c41786050c520ac41d987f882c704ac4e180770926130c27b880102c60a0416582e10cbe3fb41b685f9013a0dc427086a105d20b4c3618703138202741b88077024a024c193881f0e4a151c61942cb82c224c403b8493098613dc40185890cea245c069828102c603d47f682e90222270403b812501260c9c36d835f061d0a0603b812b138627440b18493098613dc400870f09e60a04170833b0cbe3fb41b682cb0bf20274349837113820ba4404886d0d861cfc2c9865507690b860b08930850327440b08675126201dc24984c309ee200c2c4845b0d960fec376853d06d6245c01b812b1386200419d865f06da1e3c16585a7013e028408c86970d2a22343a6416382c21c3c03b84930986154c498412b82d60a044e282e10256058c03b84c31fda400c4e042e182560b8407a811300d640844c280770926130c4e7827509ee1f3440642b18926130c15841638256058c498412b937e01dc24984c320da24c409589bf05d601dc8078beb12690bae4df869900ee124c2618448850301dc26184f510021bfc14082eb13823d144df42eb863e181c03b84c309ea20343af9171130a09d479e42818c3e0a0413782e31cd50a06140898500ee130c27a880d0ebe3cf2140c61f05d60a04735461f82c624c403b84c31fda2702303c9cf0e760bb490b4077939a24e403b89cc8c07131c18a88248b3319d43758b0e8317062c20185988beb09bc2fa8bfc8c03038c88345fd987206e46c345fb95e239520d6c2e9035a03d435582d089cf37542738dd68beb18b472840e581ca211a2f9c9e90bfa20d431845d18d3e249a2e7c4b7096215ac7a445cd9e92) (ReplayFast.packedGroup 6 0x4e21b8c45f06cb008451942d18136287a0d1c09b141906760108a108273026c4a380fd0346255c890803d12a2009c4aa84c702720c4c174819d10a2127c33a82710112213c2ce8928834703f409c81a30ed202220d1c03d12a2026c4a381390d52251407a802712aa131c012831307c209dc27c82d5100620140d182d107f61f7c10381a520aa24a433a9109129e1b0c2498b7b0af60e647bc8565129217e41b242938042252a09cc943007a2544189809b128e009c07e8955128a0fc4263829312960dc44ab8469100620341fd87cb20aa19d401e89510d3a131c189872305aa1b04396813888d300f44a88469129e4704848894888d300f4739895086e300f44a884c7062619942fb88610cea1fcc8848e73129d0a4e04d8947004e25544a183e90baa0a4c400846912ad0a4e01e8951129613140128313004e03f44aa89450baa200c1fd9055181219d4044869d0e5a1afc1b886c10c2a0a4a2eac03d08d62542193c6db064e24120c1c0310305174e14a802a852318dc844829082af0dec0ab44e789ce17d43178bfc8ba30f7c88145cf8b3a19722e6c69b0d3e0c5c169870a894b1b0c4278f98846f04f411b427b8e6a09ea00ac4a50029008e01180148b5f412400a42c18582005222dc45b0029146628c80148b532bcc00a45a3965a0052228c4510029088e11180148b2329dc00a458d958a00522c3cabd00290f061e080148b07355c00a4571a33a00522a9cdcb00290d8e1b180148a87453400a44e5a056005226bd0e300290c96192801485a70b4c00a44638bb20052125c24b002908ce1198014847b08f400a4245848a005211dc23b0029025604a8014845f08bc00a421f843e005210ec21d002909fe13f8014831b063400a43ad8bc2005213dc843099e00f4233868b0c2224941d6827b0e0a012c36c84011fb2135c23144d189ca00521d6c03d21021a3c87c422b89b6119475f8555075a1a1426840b1816208aa2a0cf37053e145c28f869b0b461b0a29ec0250609062e01e9109211a038c1b0818b179514c61ef86c28a5f1384385419f9e0e067a295c4591c41148e4a88a6f0686285a0b4c1432209006e00d81688a13006c2d7436180360d82252c01b0949140e00d85ce89cb006c2e644d78036160a011c01b004502be00d80ae89a7006c2c844d1803615c2121c01b048510b600d842c8583006c16040638036018a115c01b0455057e00d815e88b7006c4f944518036176a111c01b0445112600d89088833006c28443df8036305a1d6c01b07590f0600d85d4876b006c7a343b380362d521d8c01b21790dee00d8f6886e7006c5a54371803644fa1b7c01b16a50da600d8b4886cb006c2d4436380361c621afc01b15910d0600d8ee8830b006c0c2433f803630d219ac01b0ba50cbe00d8f60865b006c2c64323803644d218fc01b107d0b7e00d82de862f006c7a44305803617c2123c01b048d0a3600d828c85ef006c35142ed80362f12175c01b1d350b8e00d8ea685c3006c75442d3803639f2166c01b0a6100ae00d802a8437086c00a42cb94322a242e48a7e85630eac2d142818a9e179a006c207001909f629281890d2109ee01e84d282cb179400a4025813622d4012824d115e05944678beb10ce04747f6878f098623241fb88bc82cb05945f5886682cb09344578165004a05e4291827b119221e4301826f05aa1cb42ef82d309a2222213dcf1b02c9093607e91de82cb093445781650626477a0b2c089049a22bc0b28025028e233c1d880211171051e07e8146849b2fac01288670666059426383150273127c09c4165919205945f58f0f004a233c42f886682cb22bc04cc327013100964608fb30049051e3709202804b026c45a80251182051c4678c4b05a6229c04482391192199443187cb114e3cec444816384f600520a3c8cf02fa05fc460803d0612026c0a388ed067e0d0446c8c2510e9051e0be817f007a0c2419d8339066a21c461288d4804b23040be8179007a056c012816d09aa058a012c02502761692012c5a5028e00f40be817f0266250439a817902fa00f40ad8019004a178c04d817d02fe233c45a8867115e02244ee827705ed058e294851b0a02140c20388f282b7093400a40998db6480a048c0910029022600d808912a6231409c8a6b02b6051a044c163027229ac13e80890b4a29c2044c01b04fa0a040b2833b167204e4535803d19ce135427588c50dd20c545158015024a372c04880990be20a2468080890dd633248ae8cfc851303cc35686b9108a044a140c1390aba29aa13ec13902da29aa044c01b027229ac01e88c504e2086c11389951f161a8404442118bd200520f2cd9b00290596539813909ae29aa0a3c4d5007a05948264139813628ec5f58953027228ac0f28a73042229c443c827d028e286213ed115162d08465f5895303ca3c3c539414797d6254c09c8a2b023a0cf47cd87911d6e2994400846b2122051a0f2c139145607944af8a3a83cb04e4515896303ca04e451585d723f1079609c8a2b219a29c209cc139068a058a09cc13903ca299209cca3b07ee29c42638211027229ca108c4f3150e297400a809914a611ac400836d0fda02742fc821083cb124c51d84f302d629c4833880103ca29cc543865f06da29742fc809d002a0264108d1451b35079626181398dc21a7409c416ba266))) (q (q (ReplayFast.packedGroup 6 0x20044018f251d6e1f844cc811920462c7a105c1650415029e05380212215029e5f5818d00c62aa40b28017004a47041b080a704ce082c4a18a871425099e50e895714c20cdc4f540a78b3613b41ce84390a1a029c08185d08417018c8358beb041611d44aa420b80c61054332418d8352018c5548165031a125c2498a4314d228545338beb06721b2c4a789eb0c16414c52c418d82ca018c5b88517155213dc40088031d6e1f842c483fb075a0ae40c6867524720b9c1058a6904ce245a173c16500c62dc400b8a1b0f2a282c13f837085730dd40b2806316e22aa427b88030fc20ae450e8a1b05ce250c3c78021094239b450842e7804228441ba8fc31d2a262c50942b980c62dc455484f7100616243f088011d6e082c534845d04cf0ca408cc8d1119a39d48f581190447008452b420b89ee200437f906d0cca2fac4aa418d82ca018c5b88aa909ee0eb440687cb10021bfc2c9855b031a082c50d8a750f72265a105caa9044619944cc820b1e49088e5548a1d131209c45f5894306763d9c1a9869305aa1b0a105c337065106a6346910882cb009400b8164822f13843998419243a145429283b280c7312c5f58951155229bc00b802504fe059453686cb0446018c50b8eff1d7a182c37e8a290fc602740518117093a1284010821b14b6294430c8267033206a415c857105160634170406384463fd4111859d04fe0b9c7f58025041640c4031420b85ce1a8433680151679018e111859d04fe0b9c7f5818d004a005c0b2841b041600fc0d286a11552312c5378a6d17d6254491c860f0cba0de40f28a29062a1edc145809100c50de626d84b100422114240818901220c8a111caa9189629bc012801702ca29b413f8beb12a20cec4c9827122da28a410d8363142e079426b8b790dc6088c07a80fd0b0d0d8e19d8ebd0f8a3c920b2c4e10e66059438287090d121a0c36c844906c5023e047905b02b50466250811908d20de4736446988e61d82233c5c90b4e172c8a08604851b136c14642c984360b2222fd06713de11bc7b7445b892e3caa226c0250a610a6e0db829a84fb145413e439385d20e4a07fc0ff22cd110631d90ba885700e48e542a182f60a821f9c4db0c010a5e8ef82e3061a089c14b82cc82ff05fc33682cc87cf0bac26041e9838207a2160c09505810abe10182ae872707ac1c943b5a3be116a1d9c3b5062e1c220c5c16d03150ec60dd8bf886e3086c0ad406980d200aa164c2c922ce174c1844369984630fc3758c3a86430ddc1f988e68627333462480bb17b10c2e3ec835685ff33dc63b84591a010a8604380610055092e20f83e6846f0bb439342318392303a095c8970256074c699422b81c20c1442283b082832efc3168bb8827b13b48db413989120432095c1d9112d03f61d6893d078103e617b8b14804f081c74982a1004e1b02042c729152d009e36185170b15005e01e8027002e0b5407c8beb12a208dc50b80ed010a02247d88a6f01fa2c7207cc03d004e026c51c8beb002e254411b8a17156603b42ce8089010b03f401e8027013628e413b8beb12a20c4c3b98a28802f009c01e8beb12a2026c51c831301fa28a4199811d002e462450b4017804e00f45f5895101fa28a408e809b14720ccc18980f50d420ba407c8089010a29bc82e8a5b0c46471400b8726810b009c01e80fd14522fac4a8809b14720c4c04240f9804e00f407e8a2917d6254404d8a3906261da4537808586663032013c0fd004e021422f809b01f204ac51b8027147e05048668a3c8257130c013809b01f228fc22f8fed010903e604d8085004e0c4c07c872d0e52022451e812b146e124c1b8412b898e0c4c88486751f92415207cc13d1e1e03e4044809b004e28f4010824b1eb628ca07cc0250c2e0da413f824b0cb502161688027804e0214115812b01fa28b4263826f01f2119c09c8301145a009418987690c2e1cb450583690cb603b42e1830b0e5504ae0428027025603f4516412b810a119c09c83130256200473980fd145e289c53e8320825708c425186ff098e009c042822b01f2119c09c8345007a0c4c07e88ad116228bc0958321099a1fb42b389ef1ece0b5433a86f30b4e2024427880508da11dc34b8695221218ac39f857b0b361f7c29d8a271e562882118c4c7010a03e42338139219210aa042c0f908ce04e4189811d0462131c864808505fe29a424c910885ff08c423381390c060b5411580250602185c1d94231804e119c09c823112be29d2118c4670272047411580f9004e0c4c17f8a1b01da08c416b89970bbe0c0613b808885ff08ac0138769011209cc88a8996845703e401384670272009418982ff023a21e43b9835106022a94074876b14ea286c5b880e304550c2e16a8fae85ff009c17f8a2d01f2119c09c831306a2132c53a869d082e27ac52f42ff81f20c4c1a889f10f91046e068802a81f3119c07e83f105d2119c09c80fd23e20fc408d86231f0e1b7435080f9034a005e36e84b70d420c2c07a8b7b1d0645e47ac80171f55046e23380fd07e204e48f887690112009c1998a2d098e0c4c54a880307f6046c7c386c90de617240108a22823703f423381390666046c51240858d9a047419984c7092639cc2209195089a200475b87b522020ee417e82ff010a03ac7a1870d21a5119e0a5845e82830504233445f97d6) (ReplayFast.packedGroup 6 0xc04162401d803a3ecc01382e920ca1acc5f581250a22037426a803d02da038402f8101004a3abc2758066803b02ac00e812300e502ae013802520ca1acc164816d0156025419740ab804a05b401390650d660b24086830501c20ba45f58fb301561354757877100420a3c59d405f804a00f42758087015e02e402f84b70619019e7c58225060a019c25b922d1dcd019e24883a500ce0e9c755826d045e09aa039c51101ba038419f402782da0ce4089834f00e601d41448027131a01ac51884d502da3abc04482750afe18dc120883a804f0a240b6833902260d3c03984d51d5e08e404480271356172401089a4804f009414480b102da0ce4089834f00b601d403980970292037426a8eaf047202240c584eb04ea0084013854105962d344228b5f15a22b2c56f857f06b90a260b6803d103a02c63b88025069e00740b68339022601d44d0809702920374058805700b60174039813509aa3abc8328fb3007a13ac122822f047a008401384450a820a6c4228289105a1ac42ad83de853712dc18880ab17162d445a3829b171d0d3e0b6809702920d0e06e833f804a055219cc16d012e052401284eb0906123c115c09104550526012816d09aa00f40a4810f01e60baa164c16d09aa00f42758109007606ac0a4428f803e0e94287844482a71acc7d1402782da0a3c06e82e90d42054c07a8339004a1354757803d09d602441648509004e10b207fc1e121a9006e19382250db61a8417480ff060a006a073c4db0026039c190433981ea0ba4070810e866b02bc8a9802a86574424846836117950ca600b81488643052482b82ea84f7018c13d40d9827e3bec06c821881f3049411380f8838f071c68e423f880608fa0d7c17b035e0cfa18fc31f1ac606e4601431f83a606ec5f84301860235fc0dc8c268603074c1d842c5858a353a173c1c719290b1669281c717d10ae619c8337125d0a0e061875b100e11aa13fcd5b1a56071c5f741c5838a076c5ef427180c60c02133c5bd0b62056a114c01719e9082e02b802a835712e442282ea830b3b9418d416583ae1eba0aac091005505360a6827104ea2b720a6c9a704ee26d20a5c1db065504de8058e66826337c40e28d7880d3120c23f845500d1029e1e486b103b9025e01d80430229018e04d806306ca018c04b80a70e7228e2053c063014e2fac4a340a7898a018c09b8a0d014e287c7f68769147d029e09880a7013a186428c413780c611ac4008eb7098a11d47cd8a3f0052287a053c46b10023adc2628063026e287c7f68155014d04de09b8063026211ac40287df10023adc1f484a107aa0534472847901da28c48858a0d146e08a422d82e90cea15ec42741378262186423588030fc220042628063002e09fc0488029043616bc2d18a3f0ae23af45069147058e0b1402282c88263052c23588010fd23adc0318a35083a360c2fc811d143e00a40c286f1147d025e031809720ca28e204bc06317d6251c04b8a3f1d16404450f8a0d1f360cf475b89eb100228d423581371465025e0318097147a131c5f589471fda287c0988a35083a11d42fc8185141904c60318beb128e025c51e84c702ca0d0c5068fed143e1c3c09885eb11ca12ec0f24131826210d4686416580c628f426389470e1e340c09884751c62283421c85ea812f018c00b802509c20cd451f8beb128e227c51b900f012e283208bc31f1e7e00aa053ca3f0ed2283204bc2e9022d018e0b28beb012e0a4c5f58aa9012e255c4aa8063098e11ac40088030dfe0fec0d584130416029c031827f0c3207942a185190976069404e88e5125221ec4a4420b92aa1b2c263886510d240e489092311ece1c5434a869708cd06ae031846b101a1f2c40183fb10022fac04b895507d22aa44ab86cb098e029c35084f3129a21642fc827f030a40e4890834f06a248c416a82710b860a0c49484430b9d061628c85a30356429a04bc0a70d42018c5548017012e29d40c288010fd2008452b826714c23acc20e80a323e217e476184d703ca082c2d7426780c62aa40108a57030a20343af880307f620043da8eb7014e0a9413382e7145e2aa415c81e5149612ec47242e78c0621e41dc811d062a4684366847a8573029c554827f0c32086c1348543013a069455b899884cf029c5548017004a47c42d7821b04fe186414a8269012a02ba105c5a3073212dc1628490830b11ac8488e7314ae292c8e08a68812f029c3508063004a2a1c1058a5f09da025c23590911ce62954524818514cd025e1058801012e0db43f68a2d013a17e428c420b80c6131c7f6833b150e082c235909108be027458c80210a321864526420b80c61e3c25084c71fda0cec26686cb1002200c37f836d0fda1f847b3809d0bf21a5434b8519144a22c445680211d5a288c51084670dda0fbc33a837506ee41bc513418d868e371a08cc0211499029e0318aa9002e05940c680a70232287445288a9142a286c36584931ce6200c1fd80211422082c209861904fe099c4b384610b8619dc15c838f141e0ddc7028e0d1c16194c233855f1c0d0ae62cd8cde84cf082c0318165014e046450d80211422285473988030b121f8430c827f0642283c2cd86f50872143416e865c8417018c5548119143a284c5438beb128504660108aa900c6029c5f5820b14d2295c4ab8267092639cc19b80ed09c6)) (q (ReplayFast.packedGroup 6 0xb82216c0171a45108e00b8b4e8843005c6bb441d802e385220cc017173d105600b8e0c8827005c6dc43fd802e33a21fcc0171c090fbe00b8b9487d3005c38543dd802e316a1eac0171c250ece00b8dc08763005c70d43ad802e33c21d3c01716890e6600b8c9a871f005c5f34379802e34f20adc01702b50dc600b8b2686cb005c5ae4361802e31ea1aec01716e90d3e00b8b768697005c5cc4345802e2e5a19fc0171bfd0cbe00b8c88865b005c6424311802e2cd2187c017166d0c3600b830e8613005c70742cf802e36f2165c0171ad10b1e00b8d34855f005c6dd420b802e35d20fdc0171a8907d600b8ca883d3005c66341e7802e2f520f1c0171bdd078600b8c0a83bf005c18841d9802e0c220ebc0171b25070600b8cb6837f005c6d841b5802e30520d6c0171c2d069600b8e1c833f005c7134199802e37120c8c0171c0505de00b890482630ff424a410581de00aa07fc01719d5001e00b800681ef34fc6c88df918b2320c86c8df680031584762874900023ac2057c017210e36f40da8d468103165419680ae80e30c1489540338042005c07b8c5d010236fc08282331b2a0d3c05d8c2100e2387c0198e1919de14cc711864317362e74223844b213a10841d58e090a6e03fc6bc810b0262158461788190b0903fe2ba80ff0d420ab2082c01700e2387c0408dbf01ee31741a7815b01160a246a48cef017630842998e230c86026c5cd8b9d0042112c1d583c9078a04cc09f813b0016386470485b9190e073439f837d0dee14aa07bc01700e2387c299834f1c46190c010904a8103005c07b8c2100e2387c1298d95010235e411e8d49037209642838c5c81ef005c0408d79002e08f46a4803b00e2387c1298d9517362e7412c8c5d01ee141c0dd82af1c3103de00b8d491be206dc2834081802e01c412b8e1e80e3005c7088017033e07046df8071010235e40ef81e31be23864700834b046605dc6ca879f0f3616b43a28ed703ea084c71082f11b1a06945774081838206642fc819f04660992038c01700e230840e08dbf059602046bc91e70f0a1f440cf830d002e01140ca8f051e16386470489fd1c41020600b819f008a3fbc71080810596026c07b813b1d7e321c78289a708b23822040c01700e230840e08dbf017631741658e01033e01840bc8b9b173a0d2c6f8810523060aec16040718136005c0cf81c10bf201c40fd81ad015501c600b81911af2020402b81c11b7e075c6ca85ad033e00fc2fc81bf00e20eac1e28e19035a382429b81e88323005c0cf81790382075c040820b00ae00fc6df80f717362e740f09149032203bc1df8df1230612441638e01061236341a5899e8103005c0e081d71b2a067c01f8dbf01ee317404092071af207848a482cf07560f1470c8e090a6e42d440c8ed7216d075e119819e838308f40cf40f7833e08f40cf80f70bf208cc13440f7802e067c07b8c21002e070411e8dbe8383005c0d981d91e12386207bc017033e06cc11e8dbf010e05e410580f703ce386207bc017036600fc077805700fa2e6c5ce81d7038237c46bc810b230603dc143839d2145079e784819f802e35240f3834f033e0cbc6108057002e06cc5cd8b9d00e238640dd81d1067e35e2197c017039606e4197419f802e0d3c0cf82cb068a3084700835d1af2158c6df8d49004214d470481870eee3c1c570810b1be10d1600b835d068a35e21aec01703ce067c12d815a868b005c0cf8dbf069e35241a291e6833f005c6a4819f18420d3c0f382551af2430c1a2c7850ef20d120cfc01703ce015c1a7819f1c320804038419f802e352429c81e71e721ddc00b825504a235e40cf8d94869f005c708432f9b7e09546bc41e7802e31740f38dbf065e02ec6104345802e1d440c38e190c1a3822197c063065d0cfe0c88df0865f005c708801703ce36fc6a4832f03660d140f78e190a72008429a8e09030e1e043ff90b507560cfa1a2c017065e06cc62e8d491af2014c85587850ef2005c0c38e0908060f1419fc53308950cbe00b81e71b7e31746a4832f1af2014c0da90ab0f0a1de40c38e09078a2682197c0170076079c0ad808b007a2e6c5ce805b229200ac1df80ef202a460a0f3c01718ba35245cd8b9d067e308401d822f1b2a19fc3c98ec50e9238440f383451af210448a581911c320f146f885391c12074401c8e6483cf005c0d981e7065d0d1600b8b9b173a42c40db81bb1be2081470c433f80d6005c62e8d49184238441178d950cfe1e4c76287511c3218342158e0886730bc4749432fa16235e2186c13b190d0c062a4817e8597005c67742c9802e33b2162c62f01550a6e079884502210a3e00b852e8273113c7e28f2302720cbc2484149a0ae0dba095c149051d044e0958112851f422c147897317c90a3e0e98736841700ec043820a85030a0472d8e590c56377a144c3f904950a065838de10c5218bc6f1426b8a3614a42f7803c84830d1400e416f82de007211cce531c9e18bc6ed41c58d0e1a3c16641ad9b7e38643168e1e83171a1475f410d9b920434317862b1c6904360868e3282db13b42114149a11607440e24123891a120c8c6842e822730641ee8be4821b18b471c40b988ea127424d40b18a961a02057c2f70e4d02ae031808880e71bec14040678cba139c044405f8d1e1a1c0d682cc807b05e40be815a804f) (ReplayFast.packedGroup 6 0x5c1e8850d010e10341a68551090a130477d91550bdd03263268b330191034605382450492017c107834f06ba0b3c16382cb027e04cc77d801d0756032418380170a1a021c20684c1056e189c0f640c9827e04ec09984070c9a13f40648f9280bf029c09f813b0266091402f834f06ba0b3c77d80d1003a05cc2468ecf07a2103430985510c9a280475f4173814e007409f81331df605ec0b983a1079e12442a883de82e7029c8c1813b05d20442068c249048a0b1c053813b06c200d41ae834f0216016c0df81d102063ac48c1877d054a01ce3d982da80bf05ec05380d10076016c8a4810300be19341df8b3302aa0b0422a840f2305017e068805b014e040c085817b027e04ec099834b068a00840aa82c12306017c096818900e6129202fc05b02f60d3416e91831df605cc02f8ebe82e715440318efc81a3029c00e813f027604cc054817b0092005c1a58345010e018404a87fd0c26154477d802b091a0e7c0688ebe815304fc09d8133080e193459980a90193184c40986fb1d7d02a6203864d09fa39da00ec01b05ca007400b840711c5029e122824903d20e64053819301ae079c07f8031080e193411d81c101920b2429c8eb10eee1e0478387fb0ffe05cc0fa8261075a18b485a80a91cfd032612280a701fe025420380d7032609241cc8e9d07fa06d41d583bd06fa0c3c18886b70d6211bc01287d7092203240aa41b58c9a14643c140a7861e0c4401d81b5014e03fa0dac1b501fe05bc2038798836b06d41fe824907320b2429c824503d212641d5802101220df40c387810ffe42d41d685b10c72072c23786fb0b75072e31c830f062204d40a180ff051216e40b486f922de0c6487e8eaa836b0b941e280fe81af092406b86bd036a072c0f081cf058d072e0ea81c9071d06d60da8379039606fa057c0af085a108228cc40707ea1cd48b7449987320734164401d8932007225fc62b0c520b3a1e9c4ad097e0ca200bc3d3002e006a288c185101513060ad808f0df21302287c329221a167c175450980122eac17a8344876b04941da83a303ca12ec91e44f780c60c62273c319000d138e1ce801a89bf3d6400d409b8136266a0a6c09b029901de04d80768863026c2184131813604c2131c09b04c511a604d846889af026c4d444d181362a22266c09b1465132e04d8ad2895f026c51a44a181362b6224dc09b12d1122e04d8a808913026c56a447181362b6a230c09b15c9110e04d898c8877026c4954417813628f21c6c09b146d0c6604d873e85ff026c4b642fd813625aa173c09b12e109ce04d894682ff026c51f40d182fe03420efccad03a60b9a09bc4611cad026604d85c309be138426d84d5095e12b412281430476184c055806322b648cc04c813707ca1cfc238827303be09dc04d80ab147228cc51e8a1f15f639cc51a88010a4246d475b8833128d09ce04d84d500c613841f2873f0d3a02ac26f8273147228cc44d827516c626343b2802911b909ce1a482fe826f026c26d824509c2137c03184d5015612bc25684ab14c628dc5338a4f15f609dc5518a5919ae027409b86230e7d026604d80ab03d211bc13b8a3681270f4c00d407b80f6006a00ec4890c9a005a00dc0ab003600a4510801b013200745048a44803b006c7878a490126007419884c7062a127a04cc949003602647d98a448133006c34e8093003a0cdc4f58a4104ee02641398417144109ce049887914910266049801d066e27ac520838d00350076507801d0037006c525401d81323ecc00e82a5012629141398029144109ce43c8333023a0c54366860304e6261c75b87b509160ee200ecf0f1491006e00e82fd00361694522401b803602665f589488037006c04c83f7003b026c00e809b00c61c3c39f82fd0042112c68642fd85fa09c404942fd85fa006e04d8093003a006a17ec1610126252417e83f7144245b452442fd9292026c00e8a450133026442f8ab48133026c00e8a45218e2882049c09b1461006e522801b012639cc4008eb70dfe2fac17e8a0f0136006c38780630e7e0c62049cbeb024a2914521910b0886024c4a4401b8132006c24d8063011202642708a45094222641f980ad013a2a3421d8a408943126c52283f712ea02e4546449b948a138404c8063011239cc40084a1113202b424d44a18942026400d44a1941e39cc4008ebd1291126e04e8b0314810bf63328e6f12ed02b644c80b308ba02b4182428b85fa0a2c3804155812a05521f0c3e1015511c666a847118e512663238649035910b605782cb039a10b224bc2bb1e6206c224ac0910235123e08f815e82370bac08d42e1824a0b821b3c09b14710d4e19d84cb06a5005e00b836684d7005c13540e7802e039a01ec0170079085e00b821684cf005c133432b802e0caa190c0170641006e00b801a81f3005c07c4369802e0da214bc017052d023e00b808e860f005c1834489802e275a240c0170b9911ee00b84d087e7005c1f94479802e45d2011c017004511de00b85ae844f005c11340d7802e035a0c9c017032511d600b8dc28093005c024446f802e2afa0d0c01703410ed600b83b488db005c2c642fb802e0bea234c01711bd051600b814488cf005c8094461802e445a22fc0171141117600b910688b7005c5de4449802e135a222c01720bd110e00b864e886b005c75a42e1802e)))) (q (q (q (ReplayFast.packedGroup 6 0x7e1a281e9007e15bc0d9852d00ca096c664815d00e20aec12e81b10b52007c750807703e61c9a032c345165e2cc401f814505760192038c21b02720bcc038412f8a2e144c24b403f868a0d740d981e9199e04bc1548ca50376325c2ff803f19aa3c5c66886eb046632cc0e685ab05e2061410941cd83d204e417a8cc8825f2cbc598835d036604bc1b282bb001e3c141c9835e825f0c3c0bd8ccf03d20d74097805b046a0aec6618145039a0bcc09c822500760b7c908802a846b31cc64b803500b62cbc59881b321aa438428f8cd306ca08d415180cd019d08d664b82f1043632cc11a8ef521d90d9623b8cc303d204e41798cc8861f0d740d9830f021204ba1b0c47702710c3e0f483610576330c6648477061d0d868be85131e0a003c86a835f881202ba1aec345199e33140ed8bd1068a2a6c01f81b306ba07a46598cc91fde0bd466a903119a2202c375818486bb08cc54d434584ea02aa077c0ef02a905160a2833183b204e2038c25b02f60cc402d803b011601c401543319886330c05d8bd2839b33ec64e81cd19910c3e179813885a30c3c081801a822f1aa4277811684630bdc118427780b601f209cc13902de28a209cc331027201ac010805f0506288a09cc06b00f64244406875f05a2018c04482770185006600c813886630b44198813b06890cc627982d10662109c505434f81220c1422e434d8c4e139a1a5c3af015d0d160b783311ce2282a198c331068a0fdc516434586622fac4a28a29145a289c787900f145d0cc65148331098e02ac5f5827709f2251405c88011006201c43b8a2f1d6e0fec41b82d50d3a39d4251859900421bb451183418b9202aa198c33107e60d021a1c02100a90d065148945066e018c044849f093a1e1a198cbeb144e0a9451484c301560fc424f432d8042293a059c0b30a790c8600d911f06150606271842882e705cc0c0413981c604e2091c4ed0245077e2428572835712cc0d541c180d6077a038c12100e1051e26d8320820b124c08240018376000207cc14701f1039e02381c080330064073407d875601f2188c3ab0721006e1e8801a861f0f2c00d430b879a006a183c38700350b9621c801a85bb0f0c00d42db878a006a169c38100350b3e1df801a85970eec00d42c9876e006a163c38500350af61c4801a856f163c00d42898b2e006a140c3bd003509fe1e3801a84c70f2400d407580ea006a03cc079003509861d0801a84870e7c00d4241804a0d7a102c203040908c60bd824284570e8c91e407f80fe1e4a0e1c1c3186d083e13f85fd03a610ca0fac47f230907b62d0801a83cf090422141e1862e0b4c1f4410380821fac03a834300821fac27081030216041c012850e8207138402087eb00ea0094175832902060b0468a81e107ee458c40f84a483c30fdc16e41dd845e09b20eac2bf0579072e20092048387393c1d78e408383100c3ea41bf9cb206d661d83af1c8906862418b2082e705cc6938d5903861af469f4173839e06e46c286bd1add053621b801a8297087c04c41438d86213c33740998a521474292815b08a20f042318515013204d40a1814b02e611540da84f11df902660a6815b027e02620a6c26704d2056c0d08133012a14a428e852508a20f0423182670a2a05840a681b5803e115485384ed1df90686194812102e70254133814b029b0a84132414b84ce09a2089c1130296225c1188bec822b3424685862b199904162618f6a81b30c544cb40d786620cf421d4097812e00ca068cbc718ce0ebc63740c9850202aa062c5fb011102360468288817b0c2c78f40af879e006a054c4e107cd029e38e8318812f12fc1d9862f0761017e055827504ee110a02ec69d207901264ec8318803b15840dd9050802f0074188813b06e2113c00b8033012a008488f83ef0d6e10640d0814d06ba17041a283a709fa23e4225401d803a1af43588025061e025c11581151d1e0f2407f401d8276025401080910d7a1adc3588025239e05bc00e844708963d6444e8104803b1af401286b1003a0d2c14d81dd0b0200aa00ec6bd004a0d040778111069614fa00bc0a7026604ec09f80170c8e0074024805d0a8e191c01087351df901763238245089e0d7430980a90299012605380170c8e00742a3813f027604cc122824900ba101c1fa860d018a0eac0c480d700be053404a804901531adc0d040498c8e0fd420385471dfa012437c856d004a0dba02fc35d058e104c77e837d0df611d202ec245055e029c00b8647003a151c09f813b026600841a2832d1dfa1bec4ef864b083a053422c83f8803b2ccc1a54017802e007411d8364803b005c053813f00c605bc00e805d00420dfc0eb405d880e0fd41df837f0012032200ec017014e02a411d81d6802f005c122805f041e007488e816f15420fd41a580170076007403e805d02de029c09f83f5068a032200ec01700d60914124805f015e029c09f813b003a193427e83c5077e2ccc0c480c906ba108c1f783a704c605341d480bc81930ab4024c0490d3a0c62024c6fb004a0844240401d814e04fc09d813300c60d2c00e839d23260f2c206834d0c961bec77e401d8042018c1d5816f048a092402f834b041e029c09f813301220abc1a2830903f6082c06c84c107b60c64316871d07a9005e02f820f014e04fc09982450492007406880c90092) (ReplayFast.packedGroup 6 0xc40a5815b04d2099423e80910aa2184c03083231d7e23c40034031804e008c0048403007a0b240b18063088e001c018804909ce12dc01484870272035c5bd89888063018c0b1802700460c9c09c803100da04c406b9209131100c601184e10806018c223816304de00f4164826d085e07d40bd84bb048a0fa4023818f0195008e004804d0806009c01e82db0046058c0318259088e001c3118319004a00c2011c40302b618ec220861300ba023422380070326113c27680d48013013420180090046052c0ad85510c761104309805d011a111c4f084d9045613b418b81c5124604d44ef40238012008c0268403004e00f416e82db02c6018c12c8257088e188c012801d063200c61938131024e038c748401d9a6230146d48c531aca00c4027801c8013008c02580250806018c223808902c609bc004803d05ba0914023809b01970334013803d0592444402384ed08060b6c07784910222032c16380d9013a02d405f811b0eb60afc4038989014a135c19b892c81b313b4136842f050e12ec4c481e502c9032e01e82c905b6039c065864a819b018c03684d2819713b407784910d5e45aa04dc13b197a32fc3148cc080970134201803d05ba052c0ad826904ca11f404885510c26011c03088570646277c4788d8b1a6236ac8218da88047008c17a8139049a11142248477009a100c0168125064e05dc25b86e30096056c134826522e6011c15080cd01f9012e0bb84bb049a11dc2018027007a0b240b18063088e10bc05b80b502aa0a544c482b90135008e17a8139049a0134201803d005a049419381770dc601740ad806304b2111c1da8091057a057c0138023009a100c193805d02b609640318257063209bc126803d05920b6c025813b224e03bc0aa8111025a0b54494852308860d4c4cc404b84b205dc25d8125044e11142248477009a154c04880950196012c6588bdd19463134159859080bb1544153404b84ae06bc2a8815a80470934026803d05ba0b6c0b1919f034e08240ad85750aa2011c0114027807a0b7416d804d0096205410782170cb20174129840301f6009c22382f50c4604e4193831880bb00f416e82db009a012c06c803d05b6012c16e804d102a083c32c80df004e085c12880fb05ea04e402e802d064a0c6207dc31f17c2071c697405d81f600f416d804b05ba01340138b0b02560b2425c8125200e1a8402e40df807a0b7416d804d009620541078659161604ac16480d901be07d4359900681f7013401e82dd05b6012c40a820f0cb201b4585812b0592068409386b3004a1244071c0fb02a901b605b8403088d012e071806d007a0b6c164824f04ae0954031817b009606cc010844709da10bc25584bb097a0c341948139008e0dbc08890071d421acc0d840e380da095c12a806303ea037e010844680db018c026803d05b60b74589811302f60b24044827501be01b469d86b3018f03bc248406d809a00f416481b305b60b745898113011209d406f82870806012c0368c0f179215f401a83ff0efa1d9c06d80c708ae038c603406d809a00f416d82dd0226022413a81d31bbe1ae4026803d05b60b2416e804b011209d406f81d318fe01b40d98b1302260a1c2018ddd1d7e07c43be8767018e36b4071c9fb025e1f5206fcb831682074c588404b80c6008409d803d05ba0b6c026804b1a2647545ee404b81c6111c276818f0096072c06e803d05ba0b6c0a986c30202012c01e82c90922182425484b507d202440108319088e40ec311851b0669036665681c11205020e06c8442807b018c01e8021058500f601e855100f100f601e855500f3011c1a1403d807a01560108047062100f601080251d7e012c02a8517007a018c0418e9d01be113c275823f027605541d2814500f2050a01ec0630806011c18880550aaa3afc09d907b026a113c30684d5011205e40268403008e0c4402a85551d7e04ec09a860d09d600f4044851702b6086c2df88e9011a17b201ec03d04f505e62dc85ec80ef02ec61c404d8ab20134782817900423e9402a80e300f601da0e4c6c71e260c62032c0650451070e1708138837b00842f741b7827206c617d8185830a0cc20cdc1c30125061611082f505e6363a0b2c0d7027101e60ea829e805701e4015415d805204e208ac4a11e8a122a015c075005503fe10d813881e712ac25d83e881df03cc077408187c6071203bc5dd01de3e9a038c06322b9014e121801a807f343400fc063003e32ec07f8cf905ea00b409c8327088a140418c402d85ea11e409c401f80ee333400f823b1a1208cc64f803f005a47f43bc879d00a6097c08a8070807f01dc666823b0466017c00f805302fa052c10d825f04b60dcc685811500ce32ac67c8563011200fc2938081207d01de1288053845e312400f8ccd0626017c119823b193e34248fd87770ef23c1c3ce80771956014c852819b1a0e080c67082ab19f101de07f81eb03de338468389f702c901c600f8279007f03fc1a48cf8803f00fc0d9807708da06cc124801f007e1af40ae401f80e2007c0d88ca680ef08cc01f8077030a1af40d8c0711e5232620c2c23302bb007c48c40778466007c48c823300e2007c65386bd007d01c600f8071194a072464a4071837a06dc64b40658dd6346a00fc03f003e06cc784401f868a00fc64b801f198a073c5e884111999)) (q (ReplayFast.packedGroup 6 0x49e0108a50824b18d405541238c6e02aa090c02114a9046e23f8b1b17660d2c5db40f188aa0552059c16101e204a4059411784b2008a089cde503321bac6f0406d89d613bc036411184a6008a086c6270ad1029e31380a68207189c0e441018c4e0b0a07ec627088d005e31380168163189c05840fb8c4e09aa006c2f1001903e631381de81ef03e409c40f3852e04e2073c1770271038e113813881bf0bc421840d98c4e204a06bc2f1040d03563138468819f065c09c40cd962a04e2065c62721410316313916e816b139409c40a982d604e2052c1e50271026e1718138812f0c9409c40898c4e1892041c125027101b6313831880d313bc87d40639cba069202ec491006b0a241ef403183460d9c0bf80b904e500a66e98c11075e377a001c1730005009e178903904e5008e0b78005800a00c401189d90dbe00940138079056d008e0048023001e094400280290272018c01a808880630014011800f04a2018c04480090aa2152c018815c800b008c03180010632003c12880090042040c1938139008e02240028035848a00c2002c6bd223e009400a40018046003c1288005001201346ac81ad1b0a39547188da71cd21e4c762874900020e5c7278dfb0d76395c0f880351a1a04ec647405b9ab236140dd8e4e809f35646c28c6d0a0e369a024c0210205003e00281dd00450016011824f02f6011c031808902c60024122800500b609dc13f82cb006204e422481d905be0c3425b800f21aa03d4207400f82f603bc06740058046091412780630112058c004800f027200c42a5856f056200240bd805d000a0bb44ec403188ce1d0417a8da31b4218a46d24005804200240118063008e05ec1278245001e04e401880490faa002428084ff0046093c0078139000a091412a80630112058c026813b13be1ae435b84670e8203dc0f382f503b63682018c0310632008426e83170faa1a2c1f440318a8a001a007c009009e05ec007805d0061003e0118009009e058c2a5803f0276006c092817b04c2003c9088154809f01e402a85552211012620584cf0fa900f633080c48047002401e8265004608ec0334023809a052c004802308fa00847c2807900120adc024804e80c3018c8ad403d808e00f202ec56f00a500f6004803d009304ec01f403d801200fc010800900461f54227807902f601340a5804f0af215dc2b7805300ce08ec5a182ac80630b8c0f2402785ee08da011c5510a96019a00ec1d9036d00260b78008802b03bc8b54009801208ec011803d05ba002402e840304be00740649163002a0a3c0318048802b01340118403007a0b74004805d04be0b6c12d8209043605f401382c9002a02dc0184015896212dc03080152029018609c898901ae0434055405d809a008c2018009043e05f401e82dd05920b6c02e81a70412097403080690aa20af406482eb00da1c9c2a684ad0976048c018406d801200f416d804d00460b7402e821f04120184034855104ba0324359820c80d305f41184061801200f416d82dd009a008c02e820904ba100c00e82c900c6111c21784ab0976039c2a8855501920fa418c405d880600c4011801d007a009c004821b0806011c0e587d50aaa04e416e82c905ca022402e842f012e03cc041405d807a00740118403004e002410d80470faa145c10e817d05920b6c12e862300d2123c09880cb00ba04ec89380ef053a046a02eccc917ae02ec6234023845e002200ec009045e00f416d82dd009a008c10482d300c6111c04480270012087c10e821b058e0c1c00e813902fa0b2411d805d016e02d4086813101ae045c4c4405d809a00f416d82dd09b6009c004821f043a086c16382d3003a05f40318447059210bc25d9109031e08ec06481490d720442011c03d05a6018c22384ed009a0b6c16e80270012087c10e821b058e0074227817d0592096c21784ab0976018200ec17d04a60974125820900c604e422386210c460b3400e83170106139a00ec4ed089e05a40c54009807a0b7416d804d0806008c031844709da107c310800902c6069c838815b010e154402e8047089e0c5c05440098046100c0318009007a0b74164801d058e113c223802509da107c30e86210c460b340368191030a19c433681690c9501b6166844f0632091c0c5850b089a0c9c0ea87f0803b009c0268403004601b4004803d05ba0b6c043806304ae111c3118091004a026c02380e700d2123c28b801d06320294065c0150d4204f2052c327053a029409d8144814b0294090912a803b360400e8e3b18c630a41598d50814b032c14f84768137013412280878c26056a036d04b11b618ec0ad40238012100c0138375004609bc0b18063010e0274036809b017e1d643ad87e1100e02944d7892d13663ae42648f80819704e44c4892913223fc44c9409b8806018c2238087016a00f4164911105b6113c01283231d7e03bc0b686af0221021e012826d007a0b242018063088e10bc25d808900120b7404385510aaa03cc0248e371c7a18a471d4087807a0b242018063088e10bc25d84ab03ea2dcc27680e700c344240a480cf092219a41664023804609a2027c18b0599012e03181bc80470134201803d02b6154430982dd0012008a018c063088d008e043815b0296099423e806106463afc4788dcf1c6e38f48218d508013013420180090046) (ReplayFast.packedGroup 6 0x4045d783f917620ba46fa86a1054a04ec04a8427053601f40d9831d0f620b62022c01d0e1e05bc020810102c2003406f8e3109ee0fdc01e837700aa38a2020c041004a0662020c03d02de0d9c006885f007639cc40086ff04e61c3c006811f1132056405b8114807b05bc006847110be00ec17e9047099500ee00e84c507ae057a006c083012e05bc04180410e1e003406784f7007600f2006c01d06821ba4020870f010605bc01284f7000e00ec68b80ff001a0314030835b01ba0a7c0e1404182de02a438784f702c2020c01d870f006100f623082e70172134201dc0f505d21c044048f4101c621cc180402f84221a24147401b8202137c07e400980360024057401f820200fa00ec085003a1ba4003816f003e020c0978127152a20040ae84f704460cec0a880b90e2e0db408c819d0bf2027427680f506c220247a081f50a0a038c180401f803e007600e81610525007e09783150d9a0ccc08e827101560d4455287c5025a1ed4145401d836e04bc01f8009211a0cb424984f3020209c43748007001a034c0708359020a19d433c81031f9615ec0f6819507321bac0cb400d804a03bc087400785aa001c006801d031e05bc27b8271003e057418a835502a5007e16a812707c20c540ae401d805241bc00484db13be001c09d801e801b001c014816f09ee1acc1b39109071a2fac139812f1ce6201c41b82ef05d2017c0d181551fe217e406640078052001c006802f003a01c40318e611aba345c09b800920de3914215877f1db600ec09d8c908077391422c8357025606d40fe8990803b00340038029003a3984089813704e20024837808d1c8a0e3409d8166803b00a4003802f007a007401d82710216042475f83e5071900ee6e98d3b007210ac66b877d0ece04ec640871f01b50076003803d005e00a400e8ddf1bca374c60889d51a76074c05e8cd70276320200ec03d005209c400e906f0076390a01ec5510012052c01e401d84e20314014906f003a30b401dc12f071a470c1bb80ae803b066c09c83450176007401d9075189e31c40688c67027602f4620403b888210947d9810c803b00747318e471abe346405e813b192500be0148007001a08f4026802f0226470c02f81f7037e02ba00ec9d5027230f2006c029000e170c09b800902de01940858058800f00a400385c3068200340898271025d00362e081ff0052001c2e1845b0682019409f813b026e05cc232832d053208141b4800d033e0cbc0b58414801b0d0409886eb1ac23924094806f1f95001e0b78007005200340808136801b001c0148bbb08b6009435a81370502031a003c007019616dc2bd803b062a04bc006836708d6201c41b8123003a07e402f401d84de0262006c0cb0b6e00ec2da85b309d61354006801c8077032c2d985b701cd00a602280290a9e052c025802304f900a635c86bb008a00a401d816502de016201dc0250d761ae43468189008e00ec1a1814704c2002400d403b8d1a04cc004807900a606c45da828c8053011401286af0052062426d8041035601da014c029008a022c38881bd03fa009435786bb0d72042c1e9803b020e23f40d58329094e2114248807d04860b3c27180890361022e25484b900ef042c1944059838a066a022c6b90d7604240a1402980521ae435d854f029600f400480450a9e012c2da85b3083605a413e404582822e22014c6bb0d7200a400481ae80531aec35c81af0d721aec357804502b6032413380290116016403b80891f6603f203bc6af0d721aec03b80c9020e04f2046cd1719ae0b146894077970e2edc1628bba80b3009428982850836062409d83230aba016409e80fc8053032412f819b0236032483a8133027e00a4057815709c63ecc07c4029805206fc06882c500ed011602686b90d7617fc0e0819b038e03240c4923b008a00940e48029058a2ee404681ba83931aec057848d04c20b020e3c55d0389011635c86bb0bfe07040128e53001206240df923b015e01142468261092907062ff86b90d76050e0a1819b038207160808156838304ec2ae41bd8a9e012a0ddc557009a08b20c6cdb3031a0aba0abc0fd0012138c057412189c603f2021c11f09c202441948043017e02740ab4085824202140db8beb1e1e0a4c05c8222810b02140dbc16f024d04b60b7812c810b02140ce417981fa00fa042c121015202145f5829310be088a042c085024102ae08e833302f101b603680aa821b043405540a7814e02aa0d8c43f015506be11c80aa8207040c055402180423e12080c021020202aa07ec0ab004203f20d3c02105a106960108320802f005c05541a1869a02aa058c0b1015503ee055802101f503e607c80aa83330084195408f8042023a0a0c1410155065e14880aa832717cc05541918b3202aa0c7c0210809062e21e80aa830b008410c40d98156008406c417d8dde02aa0bdc395015505e63c380aa82a3054405540d581aa02aa0bbc39b015505ce01091ce82db008432540cb8042032c055416b80422a0a062c0ab004203120b2c02122c501860108060805f02ac010802e80e30084038415f9f4202aa0aac6330155054e48580aa829702ac01090a88293302405541458f4e02aa0a1c021031d04e631680aa826b171405541318b8e02aa097c021099904b60108a9281130224055412b8afe02aa094c021131d))) (q (q (ReplayFast.packedGroup 6 0x4003800b001203f411e8021058e3434025813b005205b2010c0fd005a008412b81b0805b03f4016804f84a60012016c0210362016c12c804e8003001c2a8814b0001001e00480fd001608f46ac8e41035a08bc215877d0f821514003400b8016003600481788017002c004803d01fa376c27b82af047600b2005c009007a03f45c08ddb16fe13dc0488069011e002c05380670d7a0032034c2af046600b66c4802d1b8d00360c6800c803b0a0c00e406586c60032031c1510019017e0bb801c80bb3c9400640598716003202acfbd003901467ea801c809b44e4006404b886a0032024c3d70039011e262801c808b0b5c006403d84e2003201cc333001900de19b800c800f001c18d4035800e2bfa019c0071611009e0038a5e8047001c4bd4015800e25fa004c00d002a000c138814d09c6008c019800909ee0714035801901861d5c75b800d04e2138c0ae86230666047475c809d029e07d4074806880130074006800704e2335c013800900d6042c1418db713720b5c7a08a9e8067024404a802301f60dec76a4023803a001c006800317d60054138814d09c613b40b1802501de0024035807500320a0c07889b9092201a43508b0906c62a7a00ac00304c60054059885c802b001c04a8015000615ec0a684e309da00cc4bf891d004607d42178b73095612ec01a836f092100ce006801d0af609c427184ed098a13e45518283100e20dc0a284b507c60094077805c804700740068007000609c40a685f9024a20d441d87ed0fe611ac3118b08802b003400e8007000609c40a6809d017e2a8c3ab897f1d6e47ac1c582b705122a7c04180f28007000c01184e3002a0c2c823800d003a05bc03582710506254200cc00d000e00741388018802b0034003801d004605bc2718271000600540238021034a069c035904700330a0c4bf4015801a001c00e910907e605bc13880030032220c4bf8029050601ac00a40198122008c1639109089e138c27681a70092009400c80ef026615ac281808111d1008e04a802300b20152011c00d003a2fac0b78271000642340128951129e03bc1418fb900d601bc0698fa71251005e0b0803e80230e0c00e4003807e04ec0118003047a003400e800704e20abc5be8dd718fa01346e8836b07d60fb401b82331b121444006817509d2047417c80170e8e028404f876d21a60ee43c980eb0021008e8188002802f0034274811d07160be48c740038006091400b4003801a00fc019813b002e000c011811704ae00e425d80a5066635f47168d9918c235347bf8c8a8073060403c80550aaa3afa019c0170222000a00bc007001a000c01f8271055e34dc00b823b001a154413884ed010e136c09d813302da036437d8dda8007001c006801d007e09c42748003055e374469b836b02e200e4019823b1b1204ec63e842b0eee1df476b87670f820c6c199811d05f23ae404f8473042a03ac1ec83b90eda446406d4033800e003413880031a6e0abc01f80179bae04ec63e84fb0efa1f0418d83331b8d000e0018245003a005c1fc81fb07ba00cc04f8135045e075c03f8214802f00fc00b8d5318ca38fc04f801d026a04ec1178c8d2032367a00bc017000e0c6c3df87bb1d8a3b5c215803c802f00341998c611a9a38b404f842b0eee3b5c11790d31b31000e006809d04e2000c199811d1d71000e006800307f207ec19f8337002e3c9c12a820b037201448758186802f003401f833f066e07ec1fc810b086a078c00b830903a210ac039877c802f080400b4003800e003401f831b0f7e1eec7628ed7007a10ac714833b00060d1c0858df4800710ac615818303660954001403d8b0608bc4058d2c8007001c041815d012e0d8400189bc800f05bc006804b0dd2001c022803d08bd012e00e8045068200f40198245055d0116006801d068200f401986e9008a052c138804b0af605ec07b81a08097003400e86e9000e0d0401e8033008a012c2da814b008203f4217809d04e20714081806b0cea030442a817c808b00741a0803d0066151c2a786e9000e040a01ec01d001a0d043748315000e057427b8045007a0d6c6fe83471c75011600e800d0dd20c540ae84f7000e0d0434f80c51ca6040415b86c4807b003418a802501360292013c041020200f2006c01d00ee0114031846b10060fec0a4800d1e1e001c366869d17d6009c032803100be44540d14077801a3c3c20b4071820207b40e24065803a0d042628803100e0fec41b86ed03224862031c00d1f660d9a022c15d001b00340bf40418202048201ec07b001100c600e833d0f5a11aa006c70f02de0034020816100610036022804102de003438780f50d42014c03184f71e8220240f6806509be006c5da80b1211a00f403884ae80cb0a2420d4063803a1c3c0068041008a014c35080f5004a13841fb803d099201c403284ed09c646a43048063005e11ea038c01d02de01040b0800d031600ec17f406582de01040b0800d09123fb424d4063803a1384387800d0082011402986a101ea00940b786d30c1200bc03084df0036069c2bd80d50b86064c257406188aa114c0f083390e01014e35080f5004a05bc12182b71e8213dc0d381c5003601d406b82c0808b011407a82e900a6136c84680e500b306a41a14053803a010401e837702de04043878055008a390427b86e902de) (ReplayFast.packedGroup 4 0x94270800511321174048805706090016001816f12a1000e00080050152011c27c880d0ebe0024787800312ae00ec4a6400380023c3c0b78002800b000402384f9101a1d7c0048f0f000a250c00889568013000401e8161004a010a003c16f000e001442f8039006227ac0008f0f14c22874001c00301220022003c16f0002003415280ed006e003c01e8007002a00644dd805d008a1f1402687a9016a0ad40054019801a001c0328992802b00dc00a87c500ba26ec03189b0802b00dc7598ebd1601001e00780150006001a00ac10100f601c2007cf0f000100360008f0f000e000c0488009142d002e0018001016a0094077922d0035002600081010082009427080a901ea1a84174801b0c12115425a802f005609040298060800f296c0318a6e800b02a4000c16f0002001c00280150202000c01a805100c6028c3f780330eea01640ae40078002040400180270002040401f804709ea20043f4804900a2017c7b98055013a17e40b08023001e4232002c00102de058400f400182de001c00084f700da002407e800b001a0014027815d014e186c2848184800f002407e8007004200647d5830a8033001c010806b000213dc005826f00120c0c0ae801d003200d408e8039167d0086000800901fa1af4049810b007d001e09d800c8003)) (q (ReplayFast.packedGroup 1 0xc0b784e1004a00240058013000a0984006800107ee0692002c16f0202005c002400d81fa02b44a8400b804a000c0b78951000213841a740098002) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26337 : (runProg 6 (evenMask 217) (s26337,get4 s26337 0) p26337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h40 h64 h70 h76 h78 h87 h90 h95 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,(R Z5493 u22 22),Z1034,Z1034⟩,⟨Z1981,(R Z6812 u40 40),Z1981,Z1981⟩,⟨Z2804,(R Z7772 u95 95),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z206 1),Z4240,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1232 87),Z5665,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2233 107),(R Z7237 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u76 Z594 76),Z4566,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1497,Z5846,Z1497,Z1497⟩,⟨(R Z2483 u108 108),(R (R Z7375 u16 16) u95 95),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3202⟩,⟨⟨Z883,Z5306,Z883,Z883⟩,⟨Z1768,(R Z6472 u40 40),Z1768,Z1768⟩,⟨(R Z2650 u60 60),(R (R Z7545 u64 64) u95 95),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5599 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2028,Z6852,Z2028,Z2028⟩,⟨(R u87 Z2832 87),Z7792,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4364 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1305 u90 90),Z5701,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2310 45),(R Z7302 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4708,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1549,(R Z6148 u40 40),Z1549,Z1549⟩,⟨(R u113 Z2513 113),Z7401,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u95 95)⟩,⟨⟨Z960,Z5364,Z960,Z960⟩,⟨(R u107 Z1819 107),(R Z6597 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2674 124),(R Z7618 u40 40),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u70 Z1135 70),(R (R Z5618 u26 26) u90 90),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2092,(R Z7052 u64 64),Z2092,Z2092⟩,⟨Z2873,(R (R Z7822 u40 40) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4450 u26 26) u90 90),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1394,Z5743,Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R Z7329 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5221 u22 22),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1588,Z6302,Z1588,Z1588⟩,⟨(R u49 Z2530 49),Z7448,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3317⟩,⟨⟨Z996,(R (R (R Z5432 u22 22) u26 26) u90 90),Z996,Z996⟩,⟨Z1873,(R Z6710 u64 64),Z1873,Z1873⟩,⟨(R u113 Z2726 113),Z7657,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1193 87),(R (R Z5637 u26 26) u90 90),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2201,(R (R Z7146 u40 40) u95 95),Z2201,Z2201⟩,⟨Z2891,(R Z7851 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4496,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u76 Z1445 76),Z5778,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7356 u16 16) u40 40),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5258,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨(R Z1672 u95 95),Z6422,(R Z1672 u95 95),(R Z1672 u95 95)⟩,⟨(R u49 Z2579 49),(R Z7488 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3412⟩,⟨⟨Z1018,(R Z5457 u22 22),Z1018,Z1018⟩,⟨(R u109 Z1925 109),Z6780,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7684 u64 64),Z2773,Z2773⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R Z5508 u22 22),Z1038,Z1038⟩,⟨Z1986,Z6819,Z1986,Z1986⟩,⟨(R Z2812 u23 23),Z7778,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4262 u26 26) u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1253 u72 72),Z5670,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2237 107),(R Z7264 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u76 Z605 76),Z4584,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1513 u95 95),Z5868,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u49 Z2495 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3208⟩,⟨⟨(R Z907 u26 26),(R (R Z5340 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1773,(R Z6492 u64 64),Z1773,Z1773⟩,⟨(R Z2654 u60 60),(R Z7572 u40 40),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R (R Z5603 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2044,(R (R Z6862 u64 64) u95 95),Z2044,Z2044⟩,⟨Z2841,(R (R Z7797 u40 40) u95 95),Z2841,Z2841⟩⟩,⟨⟨(R Z326 u23 23),(R (R Z4423 u26 26) u90 90),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1362,Z5711,Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R Z7311 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z5195 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1559 78),(R Z6202 u95 95),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2517 113),Z7406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u87 Z969 87),Z5377,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1833,(R Z6602 u95 95),Z1833,Z1833⟩,⟨(R u49 Z2687 49),(R Z7626 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1140 70),(R (R Z5623 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2100 u72 72),(R (R Z7062 u16 16) u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2878,(R Z7832 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4462 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u95 95),Z5755,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2334 45),(R (R Z7335 u16 16) u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3105⟩,⟨⟨(R u78 Z720 78),(R (R Z5238 u26 26) u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1627,Z6332,Z1627,Z1627⟩,⟨(R u113 Z2550 113),Z7457,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3322⟩,⟨⟨Z1000,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1000,Z1000⟩,⟨Z1882,Z6752,Z1882,Z1882⟩,⟨Z2748,(R Z7662 u95 95),Z2748,Z2748⟩,Z3618⟩⟩,⟨⟨⟨Z139,(R (R Z4203 u26 26) u90 90),Z139,Z139⟩,⟨(R (R u87 Z1198 87) u95 95),(R (R Z5642 u26 26) u90 90),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u43 Z2210 43),(R Z7159 u40 40),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z512,Z4508,Z512,Z512⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5784,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7363 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3158⟩,⟨⟨(R u76 Z810 76),Z5270,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1676 u95 95),Z6438,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2602 113),Z7503,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3418⟩,⟨⟨Z1022,(R Z5474 u22 22),Z1022,Z1022⟩,⟨Z1943,(R Z6785 u95 95),Z1943,Z1943⟩,⟨Z2778,(R Z7704 u64 64),Z2778,Z2778⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5590 u26 26) u90 90),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1990,(R Z6828 u64 64),Z1990,Z1990⟩,⟨Z2819,(R Z7783 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R (R Z4319 u22 22) u26 26) u90 90),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1278 u26 26),Z5678,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z7289 u64 64),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4616,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1517,Z5982,Z1517,Z1517⟩,⟨(R u49 Z2505 49),(R Z7389 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z931 u90 90),(R (R Z5346 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1779,(R Z6540 u95 95),Z1779,Z1779⟩,⟨(R u124 Z2663 124),(R Z7591 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R (R Z5608 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2076,(R Z6870 u40 40),Z2076,Z2076⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R (R Z7807 u40 40) u64 64) u95 95),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4427 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1371,Z5716,Z1371,Z1371⟩,⟨(R u109 Z2320 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5209 u22 22) u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1573,(R Z6248 u16 16),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R Z7422 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u124 Z3297 124)⟩,⟨⟨Z986,Z5398,Z986,Z986⟩,⟨(R Z1858 u40 40),(R Z6632 u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),Z7643,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1177 87),(R (R Z5627 u26 26) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7087 u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2882,(R Z7837 u40 40),Z2882,Z2882⟩⟩,⟨⟨Z455,(R (R Z4467 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1411 u95 95),Z5766,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2357 109),(R Z7339 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z5242 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6370 u95 95),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7467 u64 64) u95 95),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3351⟩,⟨⟨Z1004,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z1888 u108 108),(R Z6767 u16 16),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R Z2759 u22 22),(R Z7667 u40 40),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4210,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u8 Z1218 8),(R (R Z5648 u26 26) u90 90),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2216 43),(R Z7172 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4520,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1466,Z5801,Z1466,Z1466⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7367 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5275,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6454,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),Z7526,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩,⟨⟨Z1026,(R Z5480 u22 22),Z1026,Z1026⟩,⟨(R (R Z1965 u6 6) u40 40),Z6793,(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2782,Z7737,Z2782,Z2782⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1068 u23 23),(R (R Z5594 u26 26) u90 90),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2020 u40 40),Z6843,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u87 Z2823 87),Z7787,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4334 u22 22),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1299,Z5693,Z1299,Z1299⟩,⟨(R u45 Z2299 45),(R Z7297 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u45 Z631 45),Z4686,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6012,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u113 Z2509 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩,⟨⟨Z936,(R (R Z5351 u26 26) u90 90),Z936,Z936⟩,⟨Z1784,(R Z6580 u40 40),Z1784,Z1784⟩,⟨(R u124 Z2669 124),(R (R Z7606 u40 40) u95 95),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,(R (R Z5612 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2081,(R Z6877 u64 64),Z2081,Z2081⟩,⟨Z2868,(R Z7812 u95 95),Z2868,Z2868⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4438 u26 26) u90 90),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1386,Z5725,Z1386,Z1386⟩,⟨(R u109 Z2324 109),(R (R Z7324 u16 16) u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5214 u22 22),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1579,(R (R Z6262 u16 16) u95 95),Z1579,Z1579⟩,⟨(R u49 Z2526 49),Z7429,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 Z3307 124)⟩,⟨⟨Z992,Z5410,Z992,Z992⟩,⟨Z1866,(R Z6688 u64 64),Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7653,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1184 87),(R (R Z5632 u26 26) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2175,(R Z7131 u40 40),Z2175,Z2175⟩,⟨Z2886,(R Z7845 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4474,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5773,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u109 Z2361 109),(R Z7344 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z773 u95 95),Z5247,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1664,Z6410,Z1664,Z1664⟩,⟨(R u113 Z2558 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3393⟩,⟨⟨Z1008,(R Z5448 u22 22),Z1008,Z1008⟩,⟨(R u45 Z1898 45),(R (R Z6773 u16 16) u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2769,(R Z7675 u40 40),Z2769,Z2769⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4220,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5655,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2223 43),(R (R Z7187 u16 16) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2963⟩,⟨⟨(R u107 Z554 107),Z4548,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1475,Z5831,Z1475,Z1475⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z7371 u16 16) u40 40) u95 95),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3186⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5287,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,(R Z6462 u95 95),Z1749,Z1749⟩,⟨(R u113 Z2617 113),Z7535,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩,⟨⟨Z1030,(R Z5487 u22 22),Z1030,Z1030⟩,⟨(R u70 Z1973 70),(R Z6798 u95 95),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2787,(R Z7756 u40 40),Z2787,Z2787⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1035,(R Z5498 u22 22),Z1035,Z1035⟩,⟨(R u70 Z1982 70),Z6813,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2809 u23 23),(R (R Z7775 u64 64) u95 95),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),Z4246,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1234 87),Z5666,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2234 107),(R Z7251 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u76 Z596 76),Z4568,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1498,Z5852,Z1498,Z1498⟩,⟨(R Z2484 u108 108),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3205⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5309,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1769,Z6474,Z1769,Z1769⟩,⟨Z2651,(R Z7552 u40 40),Z2651,Z2651⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R (R Z5600 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2029,(R Z6855 u64 64),Z2029,Z2029⟩,⟨(R u87 Z2833 87),(R Z7793 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4368 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1306,Z5707,Z1306,Z1306⟩,⟨(R u45 Z2311 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4716,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u78 Z1553 78),(R Z6168 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2514 113),Z7402,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3261 u95 95)⟩,⟨⟨(R Z962 u23 23),Z5372,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1827 107),(R Z6598 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2677,(R Z7619 u40 40),Z2677,Z2677⟩,Z3555⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3854,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1136,(R (R Z5619 u26 26) u90 90),Z1136,Z1136⟩,⟨(R Z2097 u72 72),(R Z7057 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2874,(R Z7826 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R Z4452 u26 26) u90 90),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u40 40)⟩,⟨Z1395,Z5745,Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R Z7332 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z5235 u26 26) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1591,Z6304,Z1591,Z1591⟩,⟨(R u49 Z2531 49),(R Z7452 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3318⟩,⟨⟨Z997,(R (R (R Z5433 u22 22) u26 26) u90 90),Z997,Z997⟩,⟨Z1875,(R Z6712 u64 64),Z1875,Z1875⟩,⟨Z2734,Z7658,Z2734,Z2734⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1195 87) u95 95),(R (R Z5638 u26 26) u90 90),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R Z2202 u108 108),(R (R Z7151 u64 64) u95 95),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2892,(R Z7852 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4498,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u124 Z1446 124),Z5779,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7357 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z806 78),Z5263,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1673 u95 95),(R Z6426 u40 40),(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u49 Z2588 49),Z7496,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3413⟩,⟨⟨Z1019,(R Z5460 u22 22),Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z6781,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2774,(R Z7686 u64 64),Z2774,Z2774⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1040,(R (R Z5587 u26 26) u90 90),Z1040,Z1040⟩,⟨(R u70 Z1987 70),Z6820,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2815,Z7779,Z2815,Z2815⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4268,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1254,Z5671,Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R (R Z7266 u40 40) u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u76 Z608 76),Z4586,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1514 u95 95),Z5972,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u49 Z2496 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3209⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5341 u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1774,(R Z6502 u95 95),Z1774,Z1774⟩,⟨(R u124 Z2659 124),(R Z7577 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R (R Z5604 u26 26) u90 90),Z1122,Z1122⟩,⟨Z2046,(R Z6863 u40 40),Z2046,Z2046⟩,⟨Z2844,(R (R Z7803 u40 40) u95 95),Z2844,Z2844⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4424 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1365,Z5712,Z1365,Z1365⟩,⟨(R u109 Z2315 109),(R (R Z7314 u16 16) u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z660 109),Z5198,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1561 78),(R Z6230 u64 64),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u113 Z2518 113),(R Z7410 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3292⟩,⟨⟨(R u87 Z979 87),Z5380,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1837,(R (R Z6606 u40 40) u95 95),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7631 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1141 70),(R (R Z5624 u26 26) u90 90),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2101 u72 72),(R Z7064 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2879,(R Z7833 u40 40),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4464 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u95 95),Z5759,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2335 45),(R Z7336 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z724,(R (R Z5239 u26 26) u90 90),Z724,Z724⟩,⟨Z1630,Z6350,Z1630,Z1630⟩,⟨(R u113 Z2551 113),(R Z7460 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3324⟩,⟨⟨Z1001,(R (R (R Z5437 u22 22) u26 26) u90 90),Z1001,Z1001⟩,⟨(R Z1884 u108 108),(R Z6758 u40 40),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2751,(R Z7663 u95 95),Z2751,Z2751⟩,Z3619⟩⟩,⟨⟨⟨Z141,(R (R Z4204 u26 26) u90 90),Z141,Z141⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R Z5643 u26 26) u90 90),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u43 Z2212 43),(R Z7160 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u43 Z525 43),Z4512,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u124 Z1457 124),Z5785,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7364 u16 16) u40 40),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3176⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5271,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6442,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z7507,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩,⟨⟨Z1023,(R Z5475 u22 22),Z1023,Z1023⟩,⟨Z1949,(R Z6787 u40 40),Z1949,Z1949⟩,⟨Z2779,(R Z7708 u95 95),Z2779,Z2779⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5591 u26 26) u90 90),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1996,(R Z6833 u40 40),Z1996,Z1996⟩,⟨(R u87 Z2820 87),(R Z7784 u40 40),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1279 u26 26),Z5682,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7291 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2999⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4636,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1519,Z5984,Z1519,Z1519⟩,⟨(R u113 Z2506 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z932,(R (R Z5347 u26 26) u90 90),Z932,Z932⟩,⟨Z1780,(R Z6572 u95 95),Z1780,Z1780⟩,⟨(R u124 Z2665 124),(R Z7599 u40 40),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u70 Z1127 70),(R (R Z5609 u26 26) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2077,(R Z6871 u40 40),Z2077,Z2077⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7808 u95 95),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z344,(R (R Z4428 u26 26) u90 90),Z344,Z344⟩,⟨Z1377,Z5718,Z1377,Z1377⟩,⟨(R u109 Z2321 109),(R Z7320 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z5210 u22 22),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1575,(R Z6256 u16 16),Z1575,Z1575⟩,⟨(R u49 Z2523 49),Z7424,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u124 Z3301 124)⟩,⟨⟨Z989,Z5403,Z989,Z989⟩,⟨(R Z1862 u40 40),(R Z6650 u64 64),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2712 113),(R Z7646 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1178 87),(R (R Z5628 u26 26) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7106 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2883,(R (R Z7839 u40 40) u64 64),Z2883,Z2883⟩⟩,⟨⟨Z459,(R (R Z4468 u26 26) u90 90),Z459,Z459⟩,⟨(R Z1412 u95 95),Z5768,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2358 109),(R Z7340 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z749 u16 16),(R (R Z5243 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6384,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7468 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3357⟩,⟨⟨Z1005,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z1889 u108 108),(R Z6768 u16 16),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2762,(R Z7672 u64 64),Z2762,Z2762⟩,Z3635⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4212,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1219,(R (R Z5649 u26 26) u90 90),Z1219,Z1219⟩,⟨(R u43 Z2218 43),(R Z7176 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2942⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4524,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1467,Z5805,Z1467,Z1467⟩,⟨Z2435,(R Z7368 u16 16),Z2435,Z2435⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5276,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6456,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7530 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩,⟨⟨Z1027,(R Z5481 u22 22),Z1027,Z1027⟩,⟨(R (R Z1966 u6 6) u40 40),Z6794,(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2783,(R Z7740 u64 64),Z2783,Z2783⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1070 87),(R (R Z5596 u26 26) u90 90),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2021 u40 40),(R Z6847 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2828 87),Z7788,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4336 u22 22),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1301 u90 90),Z5696,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2300 45),(R Z7298 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u45 Z633 45),Z4688,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z6026 u64 64),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2510 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3238⟩,⟨⟨(R Z957 u23 23),Z5353,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),Z6586,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2671 124),(R Z7608 u95 95),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3831,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1131 70),(R (R Z5613 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2086,(R Z6880 u64 64),Z2086,Z2086⟩,⟨Z2869,(R (R Z7814 u64 64) u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4444 u26 26) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1388,Z5732,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R (R Z7326 u16 16) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5217 u22 22),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1582,(R (R Z6264 u16 16) u95 95),Z1582,Z1582⟩,⟨(R u49 Z2527 49),(R Z7433 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u124 Z3308 124)⟩,⟨⟨Z993,Z5411,Z993,Z993⟩,⟨Z1867,(R Z6698 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2719 113),(R Z7654 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1186 87),(R (R Z5633 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,(R Z7139 u40 40),Z2176,Z2176⟩,⟨Z2888,(R Z7847 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4476,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R (R (R Z1437 u12 12) u26 26) u60 60),Z5774,(R (R (R Z1437 u12 12) u26 26) u60 60),(R (R (R Z1437 u12 12) u26 26) u60 60)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7345 u16 16) u95 95),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z774 u95 95),Z5248,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1666,Z6414,Z1666,Z1666⟩,⟨Z2574,(R Z7482 u64 64),Z2574,Z2574⟩,Z3395⟩,⟨⟨Z1009,(R Z5450 u22 22),Z1009,Z1009⟩,⟨(R u45 Z1899 45),(R Z6774 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2770,(R (R Z7677 u40 40) u64 64),Z2770,Z2770⟩,Z3652⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4224,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1228 87),Z5661,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2224 43),Z7229,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,Z5841,Z1477,Z1477⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7372 u16 16) u95 95),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5301,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z6464 u95 95),Z1754,Z1754⟩,⟨Z2628,(R Z7538 u64 64),Z2628,Z2628⟩,Z3491⟩,⟨⟨Z1031,(R Z5488 u22 22),Z1031,Z1031⟩,⟨Z1975,(R Z6800 u40 40),Z1975,Z1975⟩,⟨Z2792,(R (R Z7758 u40 40) u64 64),Z2792,Z2792⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1036,(R Z5499 u22 22),Z1036,Z1036⟩,⟨(R u70 Z1984 70),(R Z6817 u64 64),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2810 u23 23),(R Z7776 u40 40),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z213 1),Z4248,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1236 87),Z5667,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2235 107),(R Z7259 u40 40),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u76 Z597 76),Z4572,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1499,Z5856,Z1499,Z1499⟩,⟨(R u49 Z2490 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3206⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z5314 u22 22) u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1771,Z6476,Z1771,Z1771⟩,⟨(R Z2652 u60 60),(R (R Z7556 u40 40) u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1082 87),(R (R Z5601 u26 26) u90 90),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2032,(R (R Z6857 u40 40) u95 95),Z2032,Z2032⟩,⟨Z2834,(R Z7795 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z315,(R (R Z4421 u26 26) u90 90),Z315,Z315⟩,⟨Z1360,Z5708,Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z7308 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4720,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1554,Z6182,Z1554,Z1554⟩,⟨(R u113 Z2515 113),(R Z7403 u95 95),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3262 u95 95)⟩,⟨⟨(R u87 Z967 87),Z5374,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1828 107),(R Z6599 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2681,(R Z7620 u40 40),Z2681,Z2681⟩,Z3557⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1137 70),(R (R Z5620 u26 26) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2098 u72 72),(R Z7059 u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2876,(R Z7829 u64 64),Z2876,Z2876⟩⟩,⟨⟨Z406,(R (R Z4454 u26 26) u90 90),Z406,Z406⟩,⟨Z1400,Z5746,Z1400,Z1400⟩,⟨(R u45 Z2331 45),(R Z7333 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u78 Z716 78),(R (R Z5236 u26 26) u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1625,Z6314,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R Z7455 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3320⟩,⟨⟨Z998,(R (R (R Z5434 u22 22) u26 26) u90 90),Z998,Z998⟩,⟨Z1876,(R Z6742 u40 40),Z1876,Z1876⟩,⟨Z2737,(R Z7659 u64 64),Z2737,Z2737⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4201 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z5639 u26 26) u90 90),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R Z2203 u108 108),(R Z7152 u40 40),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z2893⟩,⟨⟨(R u76 Z500 76),Z4500,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1447 76),Z5781,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7358 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z807 78),Z5264,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1674 u95 95),Z6430,(R Z1674 u95 95),(R Z1674 u95 95)⟩,⟨(R u49 Z2590 49),(R Z7500 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3415⟩,⟨⟨Z1020,(R Z5463 u22 22),Z1020,Z1020⟩,⟨(R u109 Z1931 109),Z6783,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R Z7687 u64 64),Z2775,Z2775⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1041,(R (R Z5588 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u70 Z1988 70),(R Z6823 u40 40),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2816,(R Z7781 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1275 u26 26),Z5674,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2239 107),(R Z7272 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4588,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1515 u95 95),Z5976,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u49 Z2499 49),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3210⟩,⟨⟨Z922,(R (R Z5342 u26 26) u90 90),Z922,Z922⟩,⟨Z1775,Z6536,Z1775,Z1775⟩,⟨Z2661,Z7584,Z2661,Z2661⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z1123,(R (R Z5606 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2047,(R Z6868 u64 64),Z2047,Z2047⟩,⟨Z2847,(R (R Z7804 u40 40) u95 95),Z2847,Z2847⟩⟩,⟨⟨Z341,(R (R Z4425 u26 26) u90 90),Z341,Z341⟩,⟨Z1368,Z5713,Z1368,Z1368⟩,⟨(R u109 Z2316 109),(R Z7315 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u109 Z663 109),Z5203,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1565 78),(R Z6242 u16 16),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u113 Z2519 113),(R Z7417 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u87 Z980 87),Z5381,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1840,(R Z6622 u95 95),Z1840,Z1840⟩,⟨(R u49 Z2694 49),Z7638,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,(R (R Z5625 u26 26) u90 90),Z1143,Z1143⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7067 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2880,(R Z7834 u40 40),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4465 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1409 u95 95),Z5760,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2337 45),(R (R Z7337 u16 16) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z746 u16 16),(R (R Z5240 u26 26) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1636,Z6354,Z1636,Z1636⟩,⟨(R u113 Z2552 113),(R (R Z7462 u40 40) u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3325⟩,⟨⟨Z1002,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1002,Z1002⟩,⟨(R Z1885 u108 108),(R Z6764 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R Z2756 u22 22),(R Z7664 u95 95),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4206,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R Z5645 u26 26) u90 90),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u43 Z2213 43),(R (R Z7162 u40 40) u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z531 43),Z4514,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5788,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7365 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5272,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7511 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩,⟨⟨Z1024,(R Z5477 u22 22),Z1024,Z1024⟩,⟨Z1960,Z6788,Z1960,Z1960⟩,⟨Z2780,(R (R Z7711 u64 64) u95 95),Z2780,Z2780⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5592 u26 26) u90 90),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2017 u40 40),Z6839,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2821,(R Z7785 u40 40),Z2821,Z2821⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z4322 u22 22),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1292,Z5687,Z1292,Z1292⟩,⟨(R u43 Z2244 43),(R Z7293 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4648,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1523,(R Z6006 u40 40),Z1523,Z1523⟩,⟨(R u113 Z2507 113),(R Z7392 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z933 u90 90),(R (R Z5348 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1781,Z6574,Z1781,Z1781⟩,⟨Z2667,Z7601,Z2667,Z2667⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R (R Z5610 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2078,(R Z6872 u40 40),Z2078,Z2078⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7809 u95 95),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4430 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1383,Z5719,Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z7321 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5211 u22 22),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1576,(R Z6258 u16 16),Z1576,Z1576⟩,⟨(R u49 Z2524 49),Z7425,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u124 Z3302 124)⟩,⟨⟨Z990,Z5404,Z990,Z990⟩,⟨(R Z1863 u40 40),(R (R Z6672 u40 40) u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2713 113),Z7647,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1180 87),(R (R Z5630 u26 26) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7112 u40 40),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2884,(R (R Z7841 u40 40) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4470,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1413,Z5769,Z1413,Z1413⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7341 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z750,(R (R Z5245 u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1651 u16 16) u64 64),Z6402,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7474 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3388⟩,⟨⟨Z1006,(R Z5446 u22 22),Z1006,Z1006⟩,⟨Z1890,(R Z6770 u16 16),Z1890,Z1890⟩,⟨Z2764,(R Z7673 u40 40),Z2764,Z2764⟩,Z3637⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4214,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u8 Z1220 8),(R (R Z5652 u26 26) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2221 43),(R Z7179 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2946⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4532,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1468,Z5810,Z1468,Z1468⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7369 u16 16) u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5279,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6458,Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z7533 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩,⟨⟨Z1028,(R Z5483 u22 22),Z1028,Z1028⟩,⟨(R (R Z1967 u6 6) u40 40),Z6796,(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2784,(R Z7748 u40 40),Z2784,Z2784⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1071 87),(R (R Z5597 u26 26) u90 90),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,(R Z6850 u40 40),Z2022,Z2022⟩,⟨(R u87 Z2829 87),(R Z7790 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z300,(R Z4340 u22 22),Z300,Z300⟩,⟨(R Z1302 u90 90),Z5697,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2301 45),(R (R Z7299 u16 16) u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u45 Z634 45),Z4702,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6108 u16 16),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2511 113),Z7398,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3239⟩,⟨⟨(R Z958 u23 23),Z5358,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1815 107),Z6588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2672 124),(R (R Z7611 u64 64) u95 95),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1133 70),(R (R Z5615 u26 26) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2087,(R Z6882 u64 64),Z2087,Z2087⟩,⟨Z2870,(R (R Z7816 u64 64) u95 95),Z2870,Z2870⟩⟩,⟨⟨(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R Z4446 u26 26) u90 90),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u6 6) 8) u16 16) u40 40)⟩,⟨Z1389,Z5737,Z1389,Z1389⟩,⟨(R u109 Z2326 109),(R Z7327 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z5218 u22 22),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1584,Z6296,Z1584,Z1584⟩,⟨(R u49 Z2528 49),Z7444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u124 Z3309 124)⟩,⟨⟨Z994,Z5417,Z994,Z994⟩,⟨Z1869,(R Z6700 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2720 113),Z7655,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1187 87),(R (R Z5634 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,⟨Z2889,(R Z7848 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4480,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R (R (R Z1439 u12 12) u26 26) u60 60),Z5775,(R (R (R Z1439 u12 12) u26 26) u60 60),(R (R (R Z1439 u12 12) u26 26) u60 60)⟩,⟨(R u109 Z2363 109),(R Z7353 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z775 u95 95),Z5253,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1667,Z6416,Z1667,Z1667⟩,⟨Z2575,(R Z7485 u64 64),Z2575,Z2575⟩,Z3397⟩,⟨⟨Z1016,(R Z5453 u22 22),Z1016,Z1016⟩,⟨Z1913,(R (R Z6778 u16 16) u64 64),Z1913,Z1913⟩,⟨Z2771,Z7680,Z2771,Z2771⟩,Z3653⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4232,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1229 87),Z5662,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2225 43),(R Z7232 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨(R u107 Z557 107),Z4560,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,Z5842,Z1489,Z1489⟩,⟨Z2481,(R (R Z7373 u16 16) u95 95),Z2481,Z2481⟩,Z3197⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5303,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,(R Z6469 u40 40),Z1755,Z1755⟩,⟨Z2641,(R (R Z7540 u40 40) u95 95),Z2641,Z2641⟩,Z3493⟩,⟨⟨Z1032,(R Z5490 u22 22),Z1032,Z1032⟩,⟨(R u70 Z1976 70),Z6801,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2795,(R Z7765 u64 64),Z2795,Z2795⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,(R Z5504 u22 22),Z1037,Z1037⟩,⟨(R u70 Z1985 70),Z6818,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2811 u23 23),Z7777,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4252,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1240,Z5668,Z1240,Z1240⟩,⟨(R u107 Z2236 107),Z7261,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2978⟩,⟨⟨(R u76 Z599 76),Z4576,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1510,Z5862,Z1510,Z1510⟩,⟨(R u49 Z2491 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3207⟩,⟨⟨(R Z906 u22 22),(R Z5317 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1772,(R Z6490 u64 64),Z1772,Z1772⟩,⟨(R Z2653 u60 60),(R Z7560 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1083 87),(R (R Z5602 u26 26) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R Z6858 u95 95),Z2043,Z2043⟩,⟨Z2840,(R Z7796 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z318,(R (R Z4422 u26 26) u90 90),Z318,Z318⟩,⟨Z1361,Z5710,Z1361,Z1361⟩,⟨(R u109 Z2313 109),(R Z7310 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z657 109),Z4732,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1555 78),Z6198,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u113 Z2516 113),(R Z7405 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u87 Z968 87),Z5376,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u107 Z1830 107),(R Z6600 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2682 49),(R (R Z7622 u40 40) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1138 70),(R (R Z5621 u26 26) u90 90),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z2099 u72 72),(R (R Z7060 u16 16) u95 95),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2877,(R Z7831 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4456 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5749,Z1401,Z1401⟩,⟨(R u45 Z2332 45),(R Z7334 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z5237 u26 26) u90 90),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1626,(R Z6318 u95 95),Z1626,Z1626⟩,⟨(R u113 Z2549 113),Z7456,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3321⟩,⟨⟨Z999,(R (R (R Z5435 u22 22) u26 26) u90 90),Z999,Z999⟩,⟨Z1879,(R Z6747 u64 64),Z1879,Z1879⟩,⟨Z2745,(R (R Z7661 u40 40) u95 95),Z2745,Z2745⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4202 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1197 87),(R (R Z5641 u26 26) u90 90),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2204 u108 108),(R Z7157 u64 64),(R Z2204 u108 108),(R Z2204 u108 108)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z503 78),Z4506,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 Z1448 124),Z5782,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7362 u16 16) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3153⟩,⟨⟨(R u76 Z809 76),Z5267,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R Z1675 u95 95),Z6434,(R Z1675 u95 95),(R Z1675 u95 95)⟩,⟨(R u49 Z2591 49),Z7502,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3417⟩,⟨⟨Z1021,(R Z5473 u22 22),Z1021,Z1021⟩,⟨Z1939,Z6784,Z1939,Z1939⟩,⟨Z2777,Z7701,Z2777,Z2777⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3765,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1042,(R (R Z5589 u26 26) u90 90),Z1042,Z1042⟩,⟨(R u70 Z1989 70),Z6824,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u87 Z2817 87),(R Z7782 u40 40),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1276 u26 26),Z5675,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2240 107),(R (R Z7282 u40 40) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4614,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1516 u95 95),Z5978,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u49 Z2500 49),(R Z7388 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3211⟩,⟨⟨(R Z930 u90 90),(R (R Z5344 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1778,(R Z6538 u95 95),Z1778,Z1778⟩,⟨(R u124 Z2662 124),(R Z7587 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1124 70),(R (R Z5607 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2048,(R Z6869 u40 40),Z2048,Z2048⟩,⟨Z2853,(R (R Z7805 u40 40) u95 95),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4426 u26 26) u90 90),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z7316 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u109 Z664 109),Z5207,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1567 u90 90),(R Z6246 u16 16),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u113 Z2520 113),Z7418,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u87 Z981 87),Z5392,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1853,(R Z6630 u40 40),Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R Z7642 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1175 87),(R (R Z5626 u26 26) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7081 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2881,(R (R Z7836 u40 40) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4466 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z5763,Z1410,Z1410⟩,⟨(R u109 Z2356 109),(R Z7338 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z5241 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6366,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7463 u95 95),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3328⟩,⟨⟨Z1003,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1003,Z1003⟩,⟨(R Z1887 u108 108),(R Z6765 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R Z2757 u22 22),(R (R Z7666 u64 64) u95 95),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4208,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1201,(R (R Z5646 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u43 Z2214 43),(R Z7166 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4516,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5800,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7366 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z819 78),Z5273,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6450,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7525 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩,⟨⟨Z1025,(R Z5479 u22 22),Z1025,Z1025⟩,⟨(R Z1964 u40 40),(R Z6792 u64 64),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2781,(R Z7735 u40 40),Z2781,Z2781⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1067 u22 22),(R (R Z5593 u26 26) u90 90),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2018 u40 40),(R Z6842 u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2822 87),(R (R Z7786 u40 40) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4324 u22 22),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1293,Z5691,Z1293,Z1293⟩,⟨(R u43 Z2247 43),(R Z7295 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6008 u40 40),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2508 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z934 u90 90),(R (R Z5350 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1782,(R Z6578 u40 40),Z1782,Z1782⟩,⟨(R u124 Z2668 124),(R Z7604 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1129 70),(R (R Z5611 u26 26) u90 90),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2080,(R (R Z6873 u40 40) u64 64),Z2080,Z2080⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7811 u64 64) u95 95),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4432 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1385,Z5724,Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z7323 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z703 78),(R Z5213 u22 22),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1578,(R Z6260 u16 16),Z1578,Z1578⟩,⟨(R u49 Z2525 49),(R Z7428 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u124 Z3303 124)⟩,⟨⟨Z991,Z5408,Z991,Z991⟩,⟨Z1864,(R Z6686 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2714 113),(R Z7651 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1181 87),(R (R Z5631 u26 26) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2155,(R Z7129 u95 95),Z2155,Z2155⟩,⟨Z2885,(R (R Z7842 u40 40) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4472,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1418,Z5772,Z1418,Z1418⟩,⟨(R u109 Z2360 109),(R (R Z7342 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z772,(R (R Z5246 u26 26) u90 90),Z772,Z772⟩,⟨Z1663,Z6406,Z1663,Z1663⟩,⟨(R u113 Z2557 113),(R Z7475 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3392⟩,⟨⟨Z1007,(R Z5447 u22 22),Z1007,Z1007⟩,⟨(R u45 Z1892 45),(R (R Z6771 u16 16) u95 95),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2768,(R Z7674 u40 40),Z2768,Z2768⟩,Z3639⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4216,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u8 Z1221 8),Z5653,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2222 43),(R (R Z7180 u16 16) u95 95),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2952⟩,⟨⟨(R u107 Z551 107),Z4540,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,Z5828,Z1471,Z1471⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7370 u16 16) u95 95),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5283,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z6460,Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z7534,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩,⟨⟨Z1029,(R Z5484 u22 22),Z1029,Z1029⟩,⟨(R (R Z1969 u6 6) u40 40),Z6797,(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨Z2786,(R Z7755 u40 40),Z2786,Z2786⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1072 87),(R (R Z5598 u26 26) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2025,Z6851,Z2025,Z2025⟩,⟨(R u87 Z2831 87),Z7791,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4356 u22 22),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1304 u90 90),Z5700,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2309 45),(R (R Z7301 u16 16) u40 40),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4704,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u78 Z1548 78),Z6118,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2512 113),Z7399,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3258⟩,⟨⟨(R Z959 u23 23),Z5363,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1818 107),Z6594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2673,(R Z7612 u40 40),Z2673,Z2673⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3845,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R (R Z5616 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2089,(R Z6883 u64 64),Z2089,Z2089⟩,⟨Z2872,(R Z7819 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R Z4448 u26 26) u90 90),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u40 40)⟩,⟨Z1390,Z5742,Z1390,Z1390⟩,⟨(R u109 Z2327 109),(R Z7328 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5220 u22 22),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1585,Z6298,Z1585,Z1585⟩,⟨(R u49 Z2529 49),(R Z7447 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3314⟩,⟨⟨Z995,(R (R (R Z5431 u22 22) u26 26) u90 90),Z995,Z995⟩,⟨Z1870,(R Z6708 u64 64),Z1870,Z1870⟩,⟨(R u113 Z2725 113),Z7656,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1190 87),(R (R Z5636 u26 26) u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2178,(R Z7144 u64 64),Z2178,Z2178⟩,⟨Z2890,(R Z7850 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z492 78),Z4484,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1444,Z5777,Z1444,Z1444⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7354 u16 16) u95 95),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z776 u95 95),Z5257,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1671,(R Z6418 u95 95),Z1671,Z1671⟩,⟨(R u49 Z2576 49),(R Z7487 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3399⟩,⟨⟨Z1017,(R Z5454 u22 22),Z1017,Z1017⟩,⟨(R u109 Z1918 109),Z6779,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2772,(R Z7681 u64 64),Z2772,Z2772⟩,Z3654⟩⟩,⟨⟨⟨Z194,Z4236,Z194,Z194⟩,⟨(R u87 Z1231 87),Z5664,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2232 107),Z7233,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u107 Z558 107),Z4564,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,Z5845,Z1490,Z1490⟩,⟨(R Z2482 u108 108),(R (R Z7374 u16 16) u95 95),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3199⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5305,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z6470 u40 40),Z1756,Z1756⟩,⟨Z2647,(R Z7541 u95 95),Z2647,Z2647⟩,Z3495⟩,⟨⟨Z1033,(R Z5492 u22 22),Z1033,Z1033⟩,⟨(R u70 Z1979 70),(R Z6805 u64 64),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2801,(R (R Z7770 u40 40) u95 95),Z2801,Z2801⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26337 ok26337)
