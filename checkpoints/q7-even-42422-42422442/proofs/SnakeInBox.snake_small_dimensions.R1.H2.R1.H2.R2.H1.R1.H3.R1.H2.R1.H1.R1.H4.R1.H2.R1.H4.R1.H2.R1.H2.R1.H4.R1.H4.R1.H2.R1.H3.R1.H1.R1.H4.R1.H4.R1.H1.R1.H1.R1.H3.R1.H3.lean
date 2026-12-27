import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s27894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 900806796556959774) (lf 31338833158153) (lf 31338833158153)) (node (lf 954873085387358340) (lf 8265069196502723313736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 11476983951) (lf 7379409281792660979736) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 1062965521677123622) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 130857453863016) (lf 16040911055) (lf 16040911055))) (node (node (lf 82814444134824463330082835) (lf 878301993096364056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 7379535385880762466334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 6789149491433807593480) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 140748628918310) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579283) (lf 1080971125435793466) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843423) (lf 765688906493804556) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 936849882932019256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 1144006673993547816) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 1144046255204073548) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145161) (lf 107763548586026) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 13087408163) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 9371765728147973521432) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595473) (lf 140752455073840) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 7674611236765148987428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876933) (lf 837759151492251678) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 8265042151815214858270) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 7674638242969750470664) (lf 15101272277) (lf 15101272277)) (node (lf 1153056760108089528) (lf 1153022671085568042) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10551960982613777399830) (lf 954873077803057187) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325111) (lf 864793388137316410) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 140746884087820) (lf 876647) (lf 876647)) (node (lf 3326223) (lf 140750239547452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1080966174814896186) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 14966669354) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 134152230699056) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794823) (lf 107212988088350) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289920815357227327522) (lf 7600959361861928157208) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 140753327874156) (lf 1728707) (lf 1728707)) (node (lf 141303419314385) (lf 855774093315112996) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282175639) (lf 878304193193394216) (lf 12282175639) (lf 12282175639)) (node (lf 12416524441) (lf 9371765736944066543656) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 140746615652360) (lf 1007691) (lf 1007691)) (node (lf 1711434936395595868) (lf 1153052357899960362) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1351717) (lf 131954482479180) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 8855364999165921312826) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1153011674090078222) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1153035866567475262) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 7315267597) (lf 116557896908876) (lf 7315267597) (lf 7315267597)) (node (lf 1695823) (lf 1004396186398179364) (lf 1695823) (lf 1695823)) (node (lf 62129856897103) (lf 16375513148) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 79724190736521) (lf 113260637585486) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416491669) (lf 6715371534432717832222) (lf 12416491669) (lf 12416491669)) (node (lf 974937) (lf 127552476479496) (lf 974937) (lf 974937)) (node (lf 2007269) (lf 1153049058962374692) (lf 2007269) (lf 2007269))) (node (node (lf 101715094462601) (lf 954863187500105782) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001528610987) (lf 9371846801737359360040) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 127552744914956) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 7674728336952530599984) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503646887) (lf 711652313672171544) (lf 15503646887) (lf 15503646887)) (node (lf 581699) (lf 1080969471202000960) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 9932603412) (lf 15638241477) (lf 15638241477)) (lf 3162419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 1008893187614048286) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8855392028460266979400) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 96768163708966) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040419471) (lf 7084306412609045069848) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434569) (lf 122606955495466) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 17181818990) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 900809545872900120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 8855274911780210950174) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 1153012773199069192) (lf 1826967) (lf 1826967)) (node (lf 16577798329) (lf 792726996932493354) (lf 16577798329) (lf 16577798329))) (node (node (lf 12550627467) (lf 105564055633984) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 7600959378354602573878) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 792710504258076684) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 140749836877880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 100065222426678) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 9372026976508780085344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8855486620552901755048) (lf 130853293113386) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476770955) (lf 107214597963811) (lf 11476770955) (lf 11476770955)) (node (lf 11879653521) (lf 7822257240352062128152) (lf 11879653521) (lf 11879653521)) (node (lf 132506252353681) (lf 127558314950716) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 6789194542823244169252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295441557) (lf 900806791725080606) (lf 14295441557) (lf 14295441557)) (node (lf 1405158271937216536) (lf 1080950779504328734) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 15101272265) (lf 1153018270757289992) (lf 15101272265) (lf 15101272265)) (node (lf 1007731) (lf 1044928579018129450) (lf 1007731) (lf 1007731))) (node (node (lf 999903581552459926) (lf 1008916280780783688) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 8855301948771138011194) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227925) (lf 1071964470836232252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 7315267627) (lf 927847086018904128) (lf 7315267627) (lf 7315267627)) (node (lf 5302231115) (lf 1728572) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 129754318340146) (lf 7584194637) (lf 7584194637))) (node (node (lf 113809185431691) (lf 100066498052150) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282388627) (lf 9371846792941266337816) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 630578718649188360) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014928) (lf 1062939679261163556) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282224791) (lf 927848736896958504) (lf 12282224791) (lf 12282224791)) (node (lf 12953526425) (lf 7822257249148155150376) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 8707908112678497615880) (lf 1827037) (lf 1827037)) (node (lf 1711431637323710524) (lf 8707691961886615994416) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15369314469) (lf 1080977173353726030) (lf 15369314469) (lf 15369314469)) (node (lf 106115691389105) (lf 8855446063959214129210) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 6789194530728616263694) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1153051260133146692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 7315365901) (lf 954876380364570702) (lf 7315365901) (lf 7315365901)) (node (lf 61028197523471) (lf 122606552842276) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584177088541573222) (lf 130854635290686) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 97316510998665) (lf 123156242235488) (lf 97316510998665) (lf 97316510998665)) (node (lf 101167016476820) (lf 7600815249972386922526) (lf 101167016476820) (lf 101167016476820)) (node (lf 679959) (lf 6272631650169745866760) (lf 679959) (lf 679959)) (node (lf 8523800691) (lf 8707628905994274553894) (lf 8523800691) (lf 8523800691))) (node (node (lf 972878684850667668) (lf 1080963977066709046) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1126004372998013082) (lf 9371900844932887904296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 6493992581253686394892) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 8707800048277673082928) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833174565) (lf 864774701003046936) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1153018271562596372) (lf 15906676901) (lf 15906676901)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 837761899331797032) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 9372026963314640552008) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960348811304) (lf 129753513033766) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731369638) (lf 6863008534118911098904) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192781) (lf 1071979318270083114) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 6789149506826970382372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1243006692703223812) (lf 954870333587488792) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9076653869361651925158) (lf 7600923336363444011038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248887001) (lf 1153018273038991402) (lf 17248887001) (lf 17248887001))) (node (node (lf 120956615032972) (lf 954870336271843392) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691405471) (lf 954863182198439990) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348688) (lf 1153018271025725452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034123428) (lf 1080963975791640630) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 140752454746120) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 101166881374256) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 139651063988259) (lf 13624500363) (lf 13624500363)) (node (lf 16174686353) (lf 7379562404179991855128) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898670224) (lf 134155384815676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 141303419363537) (lf 8707655926492527198244) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 954870333990141982) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 9372026940224896368670) (lf 1515703) (lf 1515703)) (node (lf 14564270233) (lf 8560117987306438590472) (lf 14564270233) (lf 14564270233)) (node (lf 17114816755) (lf 7674728333653995716650) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 1144024264971190339) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 7822320309438543102010) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 1071971067906097212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 4093992973) (lf 1144019868133081152) (lf 4093992973) (lf 4093992973)) (node (lf 59928820162629) (lf 14966980688) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 129754720993336) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124972175) (lf 107214867136570) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619585683) (lf 1080947480969445400) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 90169080578056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8560145024297365651492) (lf 16443662515) (lf 16443662515))) (node (node (lf 13745439023113) (lf 1144021519011135528) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 7600923341861002149928) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 90169349013516) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902398014) (lf 936845484885508144) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10847144912192706764834) (lf 1144030866671910996) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115624272048) (lf 7600959383852160712768) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 882783596854083598) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 1153051260938453072) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40134926082057) (lf 3408241) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468651) (lf 1080980468466057300) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644900102929432590) (lf 1062972118612672548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 127556503011396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 792713258540826760) (lf 131951059927107) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134152767963284) (lf 7379517371482252951582) (lf 134152767963284) (lf 134152767963284)) (node (lf 974871) (lf 7010501413119470108680) (lf 974871) (lf 974871)) (node (lf 7986798647) (lf 8560081975002093977638) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 837769591349788726) (lf 4362575931) (lf 4362575931)) (node (lf 761933) (lf 8707601870102859120652) (lf 761933) (lf 761933)) (node (lf 141304358904033) (lf 8781695110963702595632) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 26940786663433) (lf 954846693550620696) (lf 26940786663433) (lf 26940786663433)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 96768029491236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 927833891879370792) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 1008922871206674508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 97867943788586) (lf 16175145189) (lf 16175145189))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176328683662) (lf 7600878297068635340824) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595529) (lf 1044957720908464176) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 1153012775078117412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876947) (lf 1144021517937393688) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 9371810767442782191646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1153014972222357512) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760913527000) (lf 8560118005998136262698) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14765162636) (lf 1144021520621748288) (lf 14765162636) (lf 14765162636)) (node (lf 140200686117047) (lf 8265096208204882935862) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564942040) (lf 882782497342455820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 882809985133166652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 102264245682234) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 122605076447246) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 114361021104176) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 107212585435160) (lf 9731940485) (lf 9731940485)) (node (lf 132504104607889) (lf 8265006119719660945432) (lf 132504104607889) (lf 132504104607889)) (node (lf 680003) (lf 1062977069569114216) (lf 680003) (lf 680003)) (node (lf 132507057856689) (lf 7674674287159932289060) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691241495) (lf 819747494782369827) (lf 3691241495) (lf 3691241495)) (node (lf 12416639129) (lf 819747496258879528) (lf 12416639129) (lf 12416639129)) (node (lf 761883) (lf 936823494652952584) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 1153035865225297962) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351843) (lf 116559171977292) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 954865381221695546) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 17181032462) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 140753058463804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 3288637453) (lf 1008916277358231624) (lf 3288637453) (lf 3288637453)) (node (lf 100344827885064449117683724) (lf 15973736558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906717924) (lf 13959299132) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671480967) (lf 109960827043907) (lf 10671480967) (lf 10671480967)) (node (lf 12416606357) (lf 8855392002071987912728) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 8560226089090658467876) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573028832560988180) (lf 900819991971561526) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558541550600218) (lf 9371810772940340330536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403)) (node (lf 141304358985975) (lf 140749300006960) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 11342766215) (lf 1080987068958376032) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119024) (lf 9371846814931498893376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 1153051256509267982) (lf 7852564549) (lf 7852564549)) (lf 3244331))) (node (node (node (lf 9740205152083657170950) (lf 3178869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819243151) (lf 1144046256412147824) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 1004399485067329574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 129756331606096) (lf 16175194319) (lf 16175194319))) (node (node (lf 936845489248256136) (lf 139651064135806) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508531) (lf 8264961087021922041886) (lf 65424767508531) (lf 65424767508531)) (node (lf 1777863) (lf 9002749773083725561864) (lf 1777863) (lf 1777863)) (node (lf 2023607) (lf 8560118003799113007142) (lf 2023607) (lf 2023607))) (node (node (lf 1302683) (lf 927848738104918074) (lf 1302683) (lf 1302683)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 794719) (lf 8707610877302113878028) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 1153052358302613552) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241161) (lf 756691608480841758) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 927851479636213832) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 107763145932836) (lf 7986798631) (lf 7986798631)) (lf 3506491))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 86871082893342) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 8855365006862502707272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 134151425392676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419495) (lf 8855148807692109463576) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 1071979318001647654) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 130857722298476) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 878304192119652376) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 837756397210255390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 747672308961034248) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 8707908129171172032550) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671579275) (lf 1144021520219095098) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 8855301946572114755638) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 8560054939110678544396) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 1044936275599523896) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 837769595913191478) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 8855446074954330406990) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145129) (lf 114360618450986) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885804043) (lf 10939924547) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446953) (lf 7084387477402337886232) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 1071979319209607224) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 8560054952304818077732) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253525) (lf 878304192522305566) (lf 1253525) (lf 1253525)) (node (lf 35737953443865) (lf 8855337962174994251806) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 8560081958509419560968) (lf 14564368585) (lf 14564368585)) (node (lf 1153055660596461752) (lf 855777391849996330) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10551960982613777399822) (lf 954873077803057219) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 7600923351756606799930) (lf 105015911309471) (lf 105015911309471)) (node (lf 942183) (lf 8707800028486463782924) (lf 942183) (lf 942183)) (node (lf 3490067) (lf 936856480001851452) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 1144016569598197818) (lf 3288686629) (lf 3288686629)) (node (lf 8560262142083443769480) (lf 14161412144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 17181311024) (lf 15772246187) (lf 15772246187))) (node (node (lf 1216014781350232070) (lf 92368640958504) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11289920813158002606098) (lf 7822320290746845429784) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 140753462091886) (lf 1990867) (lf 1990867)) (node (lf 141303419314353) (lf 882795691481989156) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 1515689) (lf 7084387486198430908456) (lf 1515689) (lf 1515689)) (node (lf 614427) (lf 8560145008904202862600) (lf 614427) (lf 614427)) (node (lf 1711434936395595836) (lf 828759092486406192) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 2751766533) (lf 139651063988300) (lf 2751766533) (lf 2751766533)) (node (lf 1441187619047702576) (lf 8265096210403906191418) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 765690006005432334) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 8781713133058793504830) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3260777) (lf 10134610055) (lf 10134610055)) (node (lf 4093943821) (lf 123154966773836) (lf 4093943821) (lf 4093943821)) (node (lf 61028331806735) (lf 950356289404665892) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 2097212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 113259361976387) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443187365) (lf 6862945487022662680606) (lf 16443187365) (lf 16443187365)) (node (lf 729111) (lf 129751499767816) (lf 729111) (lf 729111)) (node (lf 2007253) (lf 1153051257985663012) (lf 2007253) (lf 2007253))) (node (node (lf 101715094446217) (lf 954870335600754742) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 954855485617045544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 129751768203276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 8560172052492199690288) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 756688309945958424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 1144019866924712000) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 129752305074196) (lf 15638241445) (lf 15638241445)) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 1080950781652107294) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 9371900862525073948744) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040680) (lf 101166210285606) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110510650499205) (lf 3441021) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819161231) (lf 7379454317788934766616) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 1004407181917274154) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 17181868148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9371783745845017919518) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 6789167505832317108232) (lf 2023623) (lf 2023623)) (node (lf 17248985321) (lf 7010555475006696325162) (lf 17248985321) (lf 17248985321))) (node (node (lf 10403094669) (lf 107215269232704) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672799) (lf 8265042165009354391606) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 7674638245168773726220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 8707718987882426777656) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 927841588460765238) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 14966390792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925227) (lf 134151828045866) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 107214866432035) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 8264979098121896673304) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898670280) (lf 129749620514876) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 792723698397610020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220741) (lf 900827138461597726) (lf 1220741) (lf 1220741)) (node (lf 12953526455) (lf 8855364983772758523934) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 828737102253850632) (lf 1843417) (lf 1843417)) (node (lf 1007723) (lf 1062942977796046890) (lf 1007723) (lf 1007723))) (node (node (lf 999903581552459918) (lf 1080973874818842696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551866527) (lf 9371810782835944980538) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892581) (lf 90169483231246) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 140750642249788) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 4093992997) (lf 954868683783176256) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 1826876) (lf 13893197963) (lf 13893197963)) (node (lf 925805) (lf 12348522552) (lf 925805) (lf 925805))) (node (node (lf 87420906365063) (lf 100065222352950) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 927825091357147160) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 1071946878650122276) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282159239) (lf 954870334661230632) (lf 12282159239) (lf 12282159239)) (node (lf 12416524441) (lf 8264979106917989695528) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 1153049057083326472) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 8781478938181588418608) (lf 2089087) (lf 2089087))) (node (node (lf 15369281669) (lf 1144027568137027662) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744825) (lf 9371954898024021098554) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1153018271159943182) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8707908152260916215888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879669927) (lf 1008919575893114958) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 1004407181514620964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666995278) (lf 134153170223166) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 114908697043081) (lf 123154966773827) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152768077988) (lf 9371702681051725103134) (lf 134152768077988) (lf 134152768077988)) (node (lf 778263) (lf 6493992579054663139336) (lf 778263) (lf 778263)) (node (lf 7986896951) (lf 1153014974235623462) (lf 7986896951) (lf 7986896951))) (node (node (lf 7969822186296669536392) (lf 1080971125167358006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126002723126591642) (lf 8855446054063609479208) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 794717) (lf 6789140486433576091660) (lf 794717) (lf 794717)) (node (lf 17249067249) (lf 8781587024572645507120) (lf 17249067249) (lf 17249067249))) (node (node (lf 22542605918217) (lf 900803498022076440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 140747420958740) (lf 16443547845) (lf 16443547845)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 864783497096069160) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 954876376337989708) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960214593576) (lf 134151559610406) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071953479747289230) (lf 7084369463003828371480) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192777) (lf 140752455024682) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 747687702123823140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981044251920580612) (lf 1008913529116033048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (node (lf 17248886969) (lf 828755793951522858) (lf 17248886969) (lf 17248886969))) (node (node (lf 14765211796) (lf 1008913531800387648) (lf 14765211796) (lf 14765211796)) (node (lf 140200686117051) (lf 1080963973643862070) (lf 140200686117051) (lf 140200686117051)) (node (lf 1585320401457315920) (lf 828739301277106188) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178761) (lf 1153049060304551992) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 1144014370574942262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 14966423564) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 11811651632) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 83572547674136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751733905) (lf 864774696439644184) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906933904) (lf 17181597756) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419363505) (lf 1153018272636338212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 2080579607) (lf 2080579607)) (node (lf 12953526455) (lf 6863008542915004121128) (lf 12953526455) (lf 12953526455)) (node (lf 1777817) (lf 8707691939896383438856) (lf 1777817) (lf 1777817)) (node (lf 17114816747) (lf 8560172049193664806954) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 8265042167208377647162) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 9529950222) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 140751447654460) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 7315365931) (lf 109960827076680) (lf 7315365931) (lf 7315365931)) (node (lf 44535388872717) (lf 15571083368) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957302051044) (lf 130854232637496) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892722831) (lf 105564056191040) (lf 13892722831) (lf 13892722831)) (node (lf 133603213631667) (lf 1143997876692156440) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 91268592222216) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 7674728330355460833316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 7822284270745919422504) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 1044931877553012784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 1080987063388209187) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1153027620231119024) (lf 7822320312737077985344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852630117) (lf 1062927584633257998) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 8781713156148537688168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243175) (lf 1144030863249358932) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644899552838074382) (lf 1071979317867429924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 936828446616682632) (lf 131954482741360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 819741998700740638) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 7231862342004387381256) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023667) (lf 1153018272770555942) (lf 2023667) (lf 2023667))) (node (node (lf 2080595987) (lf 900822190994817082) (lf 2080595987) (lf 2080595987)) (node (lf 499771) (lf 8264979114614571089974) (lf 499771) (lf 499771)) (node (lf 15101305045) (lf 1153011673955860492) (lf 15101305045) (lf 15101305045)) (node (lf 141304358904001) (lf 1153049059767681072) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 57727649128487) (lf 1008889889079164952) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 8855446067257749012544) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 101166076067876) (lf 7449944167) (lf 7449944167)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 954855489643642920) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1080980466318344268) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 101166478721066) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 7822239225953552613400) (lf 1450033) (lf 1450033)) (node (lf 114912858284177) (lf 1062965522348212272) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 6494019616045590200356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876947) (lf 878294296917508126) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 900806791993557022) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 6789194527430081380360) (lf 6510288969) (lf 6510288969)) (node (lf 1153056760913526968) (lf 8707691958588081111082) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1302559) (lf 109964249628744) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8855446061760190873654) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 936825693676208140) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 927843787484020794) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 14966620196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 127555160834096) (lf 16846282987) (lf 16846282987))) (node (node (lf 79174300680324) (lf 86871082557470) (lf 79174300680324) (lf 79174300680324)) (node (lf 1080969475564830864) (lf 8855301930079440338968) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 942163) (lf 1071984269629177960) (lf 942163) (lf 942163)) (node (lf 141303419347153) (lf 8560118002699601379364) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893331) (lf 819747502097350696) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 7600878305864728363048) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 1044909887320457224) (lf 680011) (lf 680011)) (node (lf 1144052310303654074) (lf 8707908131370195288106) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1368227) (lf 116553870311491) (lf 1368227) (lf 1368227)) (node (lf 35738356260913) (lf 1008908577555447866) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 6272631653468280750094) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 140753326932028) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 7315267621) (lf 1080973871396290632) (lf 7315267621) (lf 7315267621)) (node (lf 100344827939109294114947084) (lf 2097375) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16108069092) (lf 15570108476) (lf 16108069092) (lf 16108069092))) (node (node (lf 13892706439) (lf 109964250185800) (lf 13892706439) (lf 13892706439)) (node (lf 12013838485) (lf 8855446045267516456984) (lf 12013838485) (lf 12013838485)) (node (lf 9002984002601856041108) (lf 9127297032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279188) (lf 8707800041680603316260) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10330573028832560988168) (lf 900827140072210486) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911276715) (lf 900812289551695912) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 9395732492) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 7674701315354766327856) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503532199) (lf 1144037463741677664) (lf 15503532199) (lf 15503532199)) (node (lf 140750441873584) (lf 927847081589702720) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778560549) (lf 90169885884436) (lf 6778560549) (lf 6778560549)) (lf 3309867))) (node (node (node (lf 9740205152083657170948) (lf 3277173) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040583345) (lf 6715326495137909162008) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 116009617293350) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 130855843250256) (lf 17114718443) (lf 17114718443))) (node (node (lf 936845489248239752) (lf 878288798956634136) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 34638441930791) (lf 8855256897381701435422) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023641) (lf 1153011673687425032) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 8707691956389057855526) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269907) (lf 954865386523361338) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 864791189114060854) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 1153012773467504652) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 1153055656837546032) (lf 17248821441) (lf 17248821441))) (node (node (lf 31339370061861) (lf 819742003264143390) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907571875973) (lf 954873077803089992) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 114360215797796) (lf 16040927463) (lf 16040927463)) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 57727112224777) (lf 927828394321231902) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 9371873840927309676616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 17181212708) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819193999) (lf 6715371531134182948888) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 140752454991910) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017742) (lf 134156257230956) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 864780748853870616) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 7822257243650597011486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 8560036922513145774088) (lf 1827015) (lf 1827015)) (node (lf 17249001705) (lf 1153051258119880742) (lf 17249001705) (lf 17249001705))) (node (node (lf 12550660251) (lf 900825489529700416) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 9371810780636921724982) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089183) (lf 8707628891700623392780) (lf 2089183) (lf 2089183)) (node (lf 3252619) (lf 1062950674377441336) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 864791193677463606) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874249) (lf 8855446078252865290324) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 127554758180906) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9597722763) (lf 107212987195422) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154984) (lf 7379535382582227583000) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085524113) (lf 122608297689148) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107241) (lf 8707628904894762926116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295441557) (lf 878307491057238046) (lf 14295441557) (lf 14295441557)) (node (lf 1405158271937331240) (lf 9371846796239801221150) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777877) (lf 8707655911099364409352) (lf 1777877) (lf 1777877)) (node (lf 2056315) (lf 882798990016872490) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 954873085252239432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 7822284280641524072506) (lf 140200551866551) (lf 140200551866551)) (node (lf 843843) (lf 1153035863212032012) (lf 843843) (lf 843843)) (node (lf 3178773) (lf 1044942872669356092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 4094042155) (lf 900825488254632000) (lf 4094042155) (lf 4094042155)) (node (lf 8560262142083443753096) (lf 14966718512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 11945869362) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 107213659177000) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357025861650) (lf 8265042148516679974936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 140753864745076) (lf 1728659) (lf 1728659)) (node (lf 132506789224625) (lf 936838887815741476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 12282159251) (lf 12282159251)) (node (lf 1515673) (lf 7379535391378320605224) (lf 1515673) (lf 1515673)) (node (lf 1007643) (lf 7674728314962298044424) (lf 1007643) (lf 1007643)) (node (lf 1711434936395464764) (lf 7674674293757002055728) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 10773348921001831055364) (lf 954876383787122766) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047669808) (lf 8855392020763685584954) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 8707628892800135020558) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 1153051259730493502) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 7315365925) (lf 131951059927116) (lf 7315365925) (lf 7315365925)) (node (lf 43435743043599) (lf 1004399484933111844) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438324303) (lf 127556100358206) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697059469) (lf 116559172468820) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187349) (lf 7084306415907579953182) (lf 16443187349) (lf 16443187349)) (node (lf 680007) (lf 17180983304) (lf 680007) (lf 680007)) (node (lf 16443547861) (lf 1153052357497307172) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 1008906383028650038) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998078634) (lf 7822347321140702724136) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 6125057699778824273932) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1153029268558086192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1384489) (lf 819738704729260056) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7822347334334842257472) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 17181081620) (lf 16443613413) (lf 16443613413)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1144001176435408926) (lf 57728185999369) (lf 57728185999369)) (node (lf 6912860231) (lf 8855446071655795523656) (lf 6912860231) (lf 6912860231)) (node (lf 108807456308923179341512744) (lf 11140562982) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583335) (lf 7600815246673852039192) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 1004417077522071594) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 6272640672762163413028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46730922074131) (lf 107212584878104) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802102669479) (lf 7379562407478526738462) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 765686707470549000) (lf 1630359) (lf 1630359)) (node (lf 17248985305) (lf 8560081977201117233194) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832279693) (lf 927847087293972544) (lf 14832279693) (lf 14832279693)) (node (lf 106115691405495) (lf 9371846809433940754486) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738600517712) (lf 8560081960708442816524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 8707746009480191049784) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 128105521225897) (lf 954863186225037366) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 122604673794056) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 17181261866) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476787339) (lf 113262784528419) (lf 11476787339) (lf 11476787339)) (node (lf 12953460881) (lf 8855274908481676066840) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 129756532932668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419363561) (lf 7674638258362913259556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 107212987531294) (lf 14295408773) (lf 14295408773)) (node (lf 12416639145) (lf 8855392005370522796062) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 7010591485112017682440) (lf 15101272217) (lf 15101272217)) (node (lf 1007675) (lf 140748897353770) (lf 1007675) (lf 1007675))) (node (node (lf 999903581552427150) (lf 1144024264971190307) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 900822185156345914) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 93468018163726) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 1044949469739221052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 2885984269) (lf 1008911879311720512) (lf 2885984269) (lf 2885984269)) (node (lf 1053955576127045770) (lf 14966833214) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194637) (lf 104465953177656) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956871) (lf 107214598701110) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 954846689524023320) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 6272532570977943535624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464106941382832) (lf 1098968476816998436) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6715326495144419672198) (lf 1008913530189774888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 9371783751342576058408) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 8781713103371979554824) (lf 1810635) (lf 1810635)) (node (lf 69826975227967) (lf 855780690384879664) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744817) (lf 9372026955618059157562) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 828740400788733966) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8781695128555888640080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 12819243179) (lf 1080977169931173966) (lf 12819243179) (lf 12819243179)) (node (lf 100948774286038799349235726) (lf 1044957720103157796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 17181425726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114910844559501) (lf 123158389719136) (lf 114910844559501) (lf 114910844559501)) (node (lf 134152768077972) (lf 6863008537417445982238) (lf 134152768077972) (lf 134152768077972)) (node (lf 974919) (lf 6789140484234552836104) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 6789194543922755797030) (lf 8523800679) (lf 8523800679))) (node (node (lf 972878684850667656) (lf 1144021519950659638) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227823600260169882) (lf 9371954888128416448552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 738667308729532428) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 1153035865627951152) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727112241189) (lf 83572548010008) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 91270471270436) (lf 16443547813) (lf 16443547813)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 900812294115098664) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 1008919572671742028) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 17181229094) (lf 16175145191) (lf 16175145191))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176731369614) (lf 7379517368183718068248) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12396716465226540220488) (lf 116010288382000) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695761) (lf 8560036937906308562980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1243039678052057092) (lf 1080953530968047640) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 8707628889501600137224) (lf 6510288981) (lf 6510288981)) (node (lf 17248755897) (lf 7231952432688632627242) (lf 17248755897) (lf 17248755897))) (node (node (lf 14765211788) (lf 1080969474624847936) (lf 14765211788) (lf 14765211788)) (node (lf 12953575607) (lf 7822347328837284118582) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 8560117989505461846028) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211529) (lf 8781713129760258621496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123400) (lf 864793392700719162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 1004396184921784334) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 104465416306736) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 89620399390744) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 7600923333064909127704) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898621072) (lf 17181696060) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347177) (lf 828752495416639524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691192343) (lf 1080971123556745246) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 7084369471799921393704) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931)) (node (lf 17114816699) (lf 8560226092389193351210) (lf 17114816699) (lf 17114816699))) (node (node (lf 352291) (lf 113262784528460) (lf 352291) (lf 352291)) (node (lf 9371810785588751548574) (lf 8855337977568157040698) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 1062977062656868412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 7315218445) (lf 927851484065415240) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114947140) (lf 15839420524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957302051044) (lf 12751192124) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10671480971) (lf 105562780491840) (lf 10671480971) (lf 10671480971)) (node (lf 8929061901273685835922) (lf 8855364980474223640600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 93467615510536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 864791194952532022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 8265006128515753967656) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415)) (node (lf 14093884494345342271550) (lf 1062946276330930224) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120682653817520134) (lf 1080987066810892384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 8265042170506912530496) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693637) (lf 140747018305550) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1153051262549065832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879637135) (lf 1080987065535823968) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 1098994318561935396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 17181474884) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638247921714299016) (lf 139648916652158) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638441930803) (lf 7600878300367170224158) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777875) (lf 8560027915313891016712) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 828753594928267302) (lf 2089207) (lf 2089207))) (node (node (lf 2080595979) (lf 900827140340645946) (lf 2080595979) (lf 2080595979)) (node (lf 532541) (lf 8855274924974350483510) (lf 532541) (lf 532541)) (node (lf 1843421) (lf 6272640659568023879692) (lf 1843421) (lf 1843421)) (node (lf 141304358772929) (lf 8781713125362212110384) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31338833174537) (lf 1080947483117223960) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 9371954901322555981888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 11006345252) (lf 7047274535) (lf 7047274535)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 1008898685172187176) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1144030862041055308) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 11408998442) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477609) (lf 8264961083723387158552) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353743) (lf 1062972119417978928) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 6789167521225479897124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220755) (lf 819744752982736926) (lf 1220755) (lf 1220755)) (node (lf 35737953558569) (lf 7600959365160463040542) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 792708305234821128) (lf 6510288921) (lf 6510288921)) (node (lf 1153056760913395896) (lf 8781478934883053535274) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 34636696870927) (lf 927851485340483656) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114341567) (lf 9371954895824997842998) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564909264) (lf 1044912086343712780) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244303) (lf 1062953972912341052) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 12550758539) (lf 954865385248292922) (lf 12550758539) (lf 12550758539)) (node (lf 7969930299079227113608) (lf 14966636582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 129754184122416) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 89620802043934) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9371810764144247308312) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 140753059438696) (lf 679955) (lf 679955)) (node (lf 141303419347121) (lf 8707691955289546227748) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671562903) (lf 819747495654899752) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 7822239234749645635624) (lf 12953526425) (lf 12953526425)) (node (lf 1007699) (lf 1062924286098374664) (lf 1007699) (lf 1007699)) (node (lf 8255348845) (lf 1153049059365027882) (lf 8255348845) (lf 8255348845))) (node (node (lf 1400995) (lf 116561319460940) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 1080966172667117626) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 738668408241160206) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 140753461166140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 4094042125) (lf 1144024266179592264) (lf 4094042125) (lf 4094042125)) (node (lf 100344827939107644646129676) (lf 1004393987374891044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 15838576700) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 9664299075) (lf 13892837519) (lf 13892837519)) (node (lf 16443138213) (lf 9371954879332323426328) (lf 16443138213) (lf 16443138213)) (node (lf 9003002017000365523092) (lf 107761266884616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007283) (lf 1153035864822644772) (lf 2007283) (lf 2007283))) (node (node (lf 10330573028832560971784) (lf 107214598144054) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610995) (lf 7600959370658021179432) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056395) (lf 104463000387596) (lf 2056395) (lf 2056395)) (node (lf 140204578824383) (lf 8707718983484380266544) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 100616656707719) (lf 1144046255204073539) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 954868679756578880) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 93468420816916) (lf 15906709733) (lf 15906709733)) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 16040468623) (lf 6862900447727854010392) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 122606687060006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 17181573200) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 878294296514854936) (lf 1543675923) (lf 1543675923)) (node (lf 65425170178103) (lf 9371765731446508404766) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777815) (lf 6272640657369000624136) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 882796790993616934) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 1008908582051905594) (lf 1269899) (lf 1269899)) (node (lf 69823350956091) (lf 7600923349557583544374) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 6494019602851450667020) (lf 1040479) (lf 1040479)) (node (lf 1157564758318907584) (lf 855785088431390776) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 26940786647049) (lf 837756401773658142) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377182341) (lf 1008916274136842312) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831)) (lf 3375425))))) (node (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 31339370061833) (lf 954849992085504030) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276495052932) (lf 8265096218100487585864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 93469628776486) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583339) (lf 6862945483724127797272) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 1004399485335765034) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 17181802604) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 878307490654584856) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8264979101420431556638) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023647) (lf 8707610875103090622472) (lf 2023647) (lf 2023647)) (node (lf 17249001657) (lf 6789194546121779052586) (lf 17249001657) (lf 17249001657))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 900819986133090358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826975) (lf 1153014972490792972) (lf 1826975) (lf 1826975)) (node (lf 3260675) (lf 1071957873766400056) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 900819990696493110) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 9372026969911710318676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638012073) (lf 129753781469226) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403029131) (lf 107213658325027) (lf 10403029131) (lf 10403029131)) (node (lf 12953460905) (lf 837753098675372056) (lf 12953460905) (lf 12953460905)) (node (lf 132505178546321) (lf 127557509644348) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363565) (lf 1153014974101405732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 900806791724818462) (lf 10268876933) (lf 10268876933)) (node (lf 1405154423445192728) (lf 954849988058906654) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564368537) (lf 9002803816279254106120) (lf 14564368537) (lf 14564368537)) (node (lf 1040507) (lf 936842186350624810) (lf 1040507) (lf 1040507))) (node (node (lf 999886538786652302) (lf 1008916278633300040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 8265006138411358617658) (lf 12819325087) (lf 12819325087)) (node (lf 876611) (lf 8707908114877520871436) (lf 876611) (lf 876611)) (node (lf 3195157) (lf 1062957271447273532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 3288686605) (lf 105562780565568) (lf 3288686605) (lf 3288686605)) (node (lf 1663051) (lf 14966784056) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 104465550524466) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 100065222246435) (lf 9731956875) (lf 9731956875)) (node (lf 12550856883) (lf 8855337958876459368472) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 1044925280483246116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546503) (lf 107213658619944) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 837761894768394280) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 1153035862943596552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711434935858593852) (lf 8560118009296671146032) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 11342749829) (lf 1008919579315667022) (lf 11342749829) (lf 11342749829)) (node (lf 1441187618913452080) (lf 9371900854828492554298) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8929278100447367282850) (lf 1153014972625010702) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 1153052359242137662) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 7315169293) (lf 139647641436236) (lf 7315169293) (lf 7315169293)) (node (lf 61028197556239) (lf 116009483075620) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 129755123646526) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114908697059465) (lf 116561319952468) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443023509) (lf 7379454321087469649950) (lf 16443023509) (lf 16443023509)) (node (lf 974931) (lf 6125057697579801018376) (lf 974931) (lf 974931)) (node (lf 2023543) (lf 8560054953404329705510) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 1008913531129298998) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078618) (lf 8265069178910537269288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 6272631652368769122316) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 8560226095687728234544) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 26940786663461) (lf 837753103238774808) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 8707655917696434176020) (lf 15906676933) (lf 15906676933)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 819747500822282280) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 9371954905720602493000) (lf 13893181639) (lf 13893181639)) (node (lf 13282128667113555558440) (lf 127554489745446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040386703) (lf 9371702677753190219800) (lf 16040386703) (lf 16040386703)) (node (lf 62127843418185) (lf 1062965521945559082) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 6494001601647080685604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46730922074117) (lf 927848735823216664) (lf 46730922074117) (lf 46730922074117)) (node (lf 7010591510958326464662) (lf 864777994974527518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 7231889363602151653384) (lf 2023575) (lf 2023575)) (node (lf 17248985273) (lf 8707655929791062081578) (lf 17248985273) (lf 17248985273))) (node (node (lf 10335977612) (lf 927848738507571264) (lf 10335977612) (lf 10335977612)) (node (lf 12953575611) (lf 927841584031563830) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348696) (lf 8707655913298387664908) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 8707800052675719594040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 6789194545579406164104) (lf 1008906381753581622) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 1071979315988381704) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 97868346441776) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 123158389325859) (lf 11476885643) (lf 11476885643)) (node (lf 16174817457) (lf 9371783742546483036184) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360086160) (lf 129757338239036) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192074417) (lf 8560081973902582349860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1745045) (lf 927848736225869854) (lf 1745045) (lf 1745045)) (node (lf 12416639129) (lf 8855446048566051340318) (lf 12416639129) (lf 12416639129)) (node (lf 1777865) (lf 7231952413996934955016) (lf 1777865) (lf 1777865)) (node (lf 8523833403) (lf 8707718980185845383210) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 1144024267454660680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 7600959380553625829434) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 96766553096206) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 1062963868517138492) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 1080969473349779520) (lf 7315218469) (lf 7315218469)) (node (lf 59928551710789) (lf 14966882372) (lf 59928551710789) (lf 59928551710789)) (node (lf 893005) (lf 127555697705016) (lf 893005) (lf 893005))) (node (node (lf 10671497359) (lf 102264245608506) (lf 10671497359) (lf 10671497359)) (node (lf 16308986035) (lf 1008889885857775640) (lf 16308986035) (lf 16308986035)) (node (lf 102762089264516544363790356) (lf 6493920521460625080328) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679219) (lf 140748494700580) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 1080971124227833896) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 864783492532666408) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 1153051256106614792) (lf 2056413) (lf 2056413)) (node (lf 14093884496544902529118) (lf 882802288551755824) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10846928731713944436742) (lf 1080980471888609364) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 141300197695665) (lf 900825483691229248) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 8707691943194918322190) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 8781713142954398154832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879669903) (lf 1008922874427998292) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465358) (lf 1062965521542905892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194347) (lf 114362363281476) (lf 16175194347) (lf 16175194347))) (node (node (lf 114910844559497) (lf 131952335257712) (lf 114910844559497) (lf 114910844559497)) (node (lf 134152365310100) (lf 7084369466302363254814) (lf 134152365310100) (lf 134152365310100)) (node (lf 581655) (lf 738665109706276872) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 792724797909237798) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850651272) (lf 864793393975787578) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575931) (lf 7084387493895012302902) (lf 4362575931) (lf 4362575931)) (node (lf 761941) (lf 8560027917512914272268) (lf 761941) (lf 761941)) (node (lf 17249067201) (lf 8707908134668730171440) (lf 17249067201) (lf 17249067201))) (node (node (lf 31339370061863) (lf 927825095786348568) (lf 31339370061863) (lf 31339370061863)) (node (lf 55530505183301) (lf 8855392024062220468288) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 93469494558756) (lf 15369543845) (lf 15369543845)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 101716705222823) (lf 92368641032232) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 1080977167783411788) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 96768432144426) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176731336846) (lf 819738700165857304) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709085573321) (lf 122607358148656) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 8707610890496253411364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243039678253408260) (lf 1080971123154092056) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 8781415865796572561416) (lf 5973385289) (lf 5973385289)) (node (lf 15638143161) (lf 7674674290458467172394) (lf 15638143161) (lf 15638143161))) (node (node (lf 120956615032972) (lf 1080971125838446656) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691372703) (lf 8265069186607118663734) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 8707691942095406694412) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260681) (lf 1153051259327840312) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034107016) (lf 900822189719748666) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013001) (lf 116008006680590) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 107763951239216) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731940491) (lf 83572547936280) (lf 9731940491) (lf 9731940491)) (node (lf 132503030800529) (lf 7822284261949826400280) (lf 132503030800529) (lf 132503030800529)) (node (lf 696403) (lf 1062972120357503038) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 7010591500505180471332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 2080563219) (lf 2080563219)) (node (lf 12416639145) (lf 7379517376979811090472) (lf 12416639145) (lf 12416639145)) (node (lf 1007709) (lf 882780298319200264) (lf 1007709) (lf 1007709)) (node (lf 16846315707) (lf 8707800044979138199594) (lf 16846315707) (lf 16846315707))) (node (node (lf 417827) (lf 116553870311459) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 9371846811632964010042) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 130851414065166) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1071984262045827132) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 4094042149) (lf 954873081829687368) (lf 4094042149) (lf 4094042149)) (node (lf 100344237589254090412032012) (lf 15839518828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16108069098) (lf 13153894460) (lf 16108069098) (lf 16108069098))) (node (node (lf 13892706443) (lf 107215269789760) (lf 13892706443) (lf 13892706443)) (node (lf 12416606373) (lf 8265096191712208519192) (lf 12416606373) (lf 12416606373)) (node (lf 8117540287063797563540) (lf 96766150443016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679253) (lf 1153029267752779812) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330573011789929414664) (lf 878307492667850806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 8855301938875533361192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 96766418878476) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 1071953475719888944) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12282306727) (lf 1080987063388209219) (lf 12282306727) (lf 12282306727)) (node (lf 140750441922736) (lf 8855337980866691924032) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 8781505941087655018510) (lf 7315693605) (lf 7315693605)) (lf 3162411))) (node (node (node (lf 79791760605869319544422404) (lf 3506545) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040468647) (lf 1144037460319125600) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 140752454975524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 127557308317776) (lf 17114734831) (lf 17114734831))) (node (node (lf 936845489248256140) (lf 139647641436227) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772796967) (lf 7822239229252087496734) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 8707601867903835865096) (lf 1827033) (lf 1827033)) (node (lf 2023655) (lf 7010591501604692099110) (lf 2023655) (lf 2023655))) (node (node (lf 3959676955) (lf 107214866579514) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 747674507984289804) (lf 1810645) (lf 1810645)) (node (lf 17248952545) (lf 1153051258790969392) (lf 17248952545) (lf 17248952545))) (node (node (lf 57728185999399) (lf 1143997877900525592) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 9372026958916594040896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 104464611000356) (lf 7449927719) (lf 7449927719)) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 101716705222821) (lf 1080956279210246184) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 1080987063388209228) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 104465013653546) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7583703081) (lf 8855256894083166552088) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573265) (lf 140751649767472) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 765702100633337892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408787) (lf 878301993499017246) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558553) (lf 7822320294045380313118) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7231916385199915925512) (lf 5973286937) (lf 5973286937)) (node (lf 1108019664322756792) (lf 9002839863767970807850) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551960965571011592206) (lf 927851487487967304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 7379562422871689527354) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 1062926485121630220) (lf 843877) (lf 843877)) (node (lf 3293455) (lf 1071961172301299772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 1008908580776837178) (lf 15772115115) (lf 15772115115)) (node (lf 8560226109437932765320) (lf 14161362986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 130853695766576) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789794827) (lf 86871082819614) (lf 43432789794827) (lf 43432789794827)) (node (lf 11289668611578869858322) (lf 900803493458673688) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 140753326932051) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 1153022670682914852) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893319) (lf 837761900606865448) (lf 10268893319) (lf 10268893319)) (node (lf 1581241) (lf 8264961092519480180776) (lf 1581241) (lf 1581241)) (node (lf 679963) (lf 1071931485487333384) (lf 679963) (lf 679963)) (node (lf 7852630077) (lf 1153051258388316202) (lf 7852630077) (lf 7852630077))) (node (node (lf 1466531) (lf 123158389325900) (lf 1466531) (lf 1466531)) (node (lf 35738222010417) (lf 8265069188806141919290) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 8707601871202370748430) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 140753863868476) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 7315365937) (lf 113259361976396) (lf 7315365937) (lf 7315365937)) (node (lf 100344827939109294114897932) (lf 950352990869733412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 15972810812) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600770206283894702214) (lf 13087408204) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443138197) (lf 9372026936926361485336) (lf 16443138197) (lf 16443138197)) (node (lf 729159) (lf 114358336749576) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 8707908128071660404772) (lf 16443547861) (lf 16443547861))) (node (node (lf 84122774184073) (lf 927848737836482614) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911211163) (lf 8265042157312772997160) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 114358605185036) (lf 1663131) (lf 1663131)) (node (lf 140204310388927) (lf 1153025970023153712) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282290311) (lf 1144046259834699888) (lf 12282290311) (lf 12282290311)) (node (lf 565315) (lf 1008911876090331200) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 96766955749396) (lf 16443580645) (lf 16443580645)) (lf 3178801))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819194023) (lf 7084261376612771282968) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 1044957720237375526) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 129757942218856) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 819744752580083736) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 7084387480700872769566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 1044926379994873894) (lf 17114783975) (lf 17114783975))) (node (node (lf 1532059) (lf 1008913531397734458) (lf 1532059) (lf 1532059)) (node (lf 35738356211743) (lf 7822284278442500816950) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 6789167508031340363788) (lf 778271) (lf 778271)) (node (lf 3162371) (lf 882806686598266936) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 864777999537930270) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276696404162) (lf 1080973869248512072) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p27894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4142825c32f209544561bd81330782413c8355113a0da1ffa883c735220d44461c483658afa0d9283cc57d20f1443e141830ea21b04ac013510b8b0e05240c281aea2130bc418382eea20f05fc85250ed8af215ac39390ec86230b1c1b1826b061f0c3c287831086cb0d940d051058a9e15441b3507d8b0e41f2881c3710781440606680f8a0870e9482150df8a5a437a87fc17f0325437e0a0832f21bd43f60d0904f078943ee82683c2a1f30b1c19782eca1ef023c7fd50f5810e01f401340e78b0e05e40d3900d018a039c08c8166a03f12fc80f47f791121fda879c03f01751fa644a87e8a10715dc84150938cf6420241cc895107213ca840c6fb0dfe171a3dbc37f0f6e42fa80ec4bf203941d62a29080900f160425185290b291ede3db837120e920164038804909f213c1b89092a1e3226c415c875105543462bf838b21a143be19e8164a1db1d44846858ea1d712a42cd50e98b02438a83fd00120fd439e1c683d0872f05e41cb458b8a36124c2c5507f87420d9c1b482d320fd43967eb8026a1c705241d68fdca1c3128423d50df824605a286ec6f90e39436e39390809cdf0fb47374fe38b0e3f8a868c72721a23f6a86cc5070a1e3f8e1c88fe2a1631ff4401889510a21edc42790b1034141ee83d813310a606843dfc8070f7d435e16386f907420c4a3f5c87f0fd5435642586f790fe1eca379c6f70de6171a869c5752181418644a9060a1a305bc8405051a0a20682849d0930781221e44488870e8d433e3fe8803112a21443db884f034214e42c75077870241dc844504da09a224a866c587208f0e9c82350cb8cea11d2864c585073e3f7284fd09f0f6d431e39987310b8d431626187310da51ef63de90930785430e2c2873507561da2860c4bf09b142fe09c906aa17b15ac2bc87fd108e22141e185910d321d1a726ce4d077e38d285dc1491fb9135625f84d4a173214442750b78a3205627f6cfed02b142d6099906aa16716141d9809f8cee1d9a04ec09d0016027a82cc61920b142c6271858ea15f19ec33f85c6a15b1b7437085c6a15719dc3b050a9858e0d8a853c72d06e21d12852c2c706cd428e33686710b8d42862998168a13b15f484e509f912a211a830c57d20c10e5e2c38397029206a284ec58f108e2254830c7b71126418284dc53320ad418e2be9062a01b051c8064183830603140d350998aea064a84bcfdf07824256427909390a2200a848c52f0c421c82834c5810a5641a2847c7271fbe4204846c8472117225444950898afa1bbc1c08750a10f211c7ef50858246064a841c125032542062be86ef07161d4283fc23f0b8d41f61d181491fc541ee28e858ea0f31d4483bc89320eb22543fe83c0a0e70e0c2bf90638ad64124831888709c22224424858e82431bbc1c090628233048408c8026a0e316042ba8598a0df3fdc3a2506d9112221a835c57f06f605dc0d050698aea1dec2cc506791122052419c87f1065419625b851509a23fe47ef50638afa1c9c82487511063221c44488968f6320c444487b0a0c306842788750a0bf0ea43b1505d8e6a1bd42c2876f07261d8a82dc13d02d13fde7fb8886a0b31bd42c286150b8e1ccc3368760a0af05040b45055858e0c4a829c8510f7941461e0904f8f6e413644a87fca09705043808312a0931c9c3a25047827a3f8a32dc5810cb54116291857709ad1f2e03a86018f9622043c945ff8c0217fc28850438e6a4106380876280d306ec30080688f8b177432a41c5837a1f120d8c1b103891f160548240815f02bc2b1459f8dea1c7a0e8c1b10fde1fcc440886b0f961f140e881cf0b3e00040e2503f8df240f629786270e3d20464228810a0771f3c3e050398bea183a813c0a9204d1c8e1ef84cb07e901a603481e28e371c6c27d872290c321f443050378c66194a0c4c189030e009a3bfc77f001140d60c383668f031e0400450338bd2194a3efc6410ac50a963ef82a4a0631f9432c487b8c6a19623f0c8810fc11ed60ad87918f221ed2032c0650a21101e1f2840690b7203c435887a8f9f22043e547858f0a1f3a3c7c5a90f1e216a817c6510fcb18d431b85628fbf1f2c44087de857f03fc15f47898f121f92816c17f06cd40ae3f088810fdd40a61f280510bde100a813c63904811eb60d981d08f1b1e343d647d791021f5a812c6390ca9408e37c831509fa1c7a810c4fd062d407e291901d8aee1362406c87d1019406e0dc80510bde073280cc6430162090280bc049032d196e2b985210b2d195e32b85ad0cb5405644a87b6a027015c2fa81d2a0230cec1ed500f8b0214a42528596a01b032c803500b83e6079c67a50098b0214ac3bb8598a00f05e40d350058b063fd231dc63b0d09400e1b590018e721cdc2e344458306009a21fc44509f210fa31ec3e50bde04bc203463b8c7a18ec2b14fff8a6205aa7fec17b02fa009a7fdc53102d93fe64248613911220c2308c6130b3e18427fbc8891091115e224845689d713c427587509feb103c23d4ff38e6a1d927f8c28906d13fbe67f8d1b03ee348a7f6c7b7112a1eba7f5c3391fd314cc0b643658ea205be3de8851113905960b784fd02c90d8e1b2856106c53f9e2f986310cd53f960a18181035d3f8e0c281a89fc30dfc7ed4fdf8af214542b3858e9fbb05e40d44fdb827206827ecc51d0b153f5e05380ab0ac5) (q (ReplayFast.packedGroup 6 0x47461d991cf8e6a1d8a8e6c899026a13ca88fc6d5223d472e1a1871ea393142c39051c7865a45f28e2c6050881470e1d6917ca3831bf416584c2a37f15043a751bd8a8a1d428ddc23d06d146e67eb80baa36f40548459075a0ea3f6a805c521201546d60c281ae8f231e4444f51b38d0611e28c7c145231d46c62078476a35f14bc286850f08761c7c2f58406a35b182c41e885ea29f453c3a0459d8a561ddc2ce4895829622522cac52b0eee16528d5c0d301f146a633c84789ff33fe426651a78122469a846d08d0b1d469e297862722c9469626786131092163a8d1c3ed099e115441ac8211069466e80380e5016e02e48cd51a1a1e21d4a8cfc4cf0c2621242c6519d81720662833c42720ce11528cdcff32333050c01351978e4e1d428cac4fd1fe5464e297862722c34584220519180da055a8c7c2c9021146362f58402a31702f42058470a31314ac8c3c5750b2d4616397838506c9460e224846ca303050c084483f8f1620fa8bfc5e108051ec63d88156a2fb075c18b517b83ae08d28bcc63f048145de224846aa2eb0b6c10a8314a2cf0b1c18751618a161c7a8a6c0cf074545060eb830ea27f198c23550e18392071c20350cf816a115a3cac02d021a01d43c08794a1630c848b050658daa1d0282cc0610a21404e2f285e70e32142c21d500b8ae6165244ac145004d2226242864911071154235888182ba206a43fc64908a921f6299914c90eb1dac89f486d8af6459a435c533228121a62bc90ce90cf15e485848598ed6416242bc56720c918f6024863c906f126441b48558b064382428c1f120150afe0db82be908b07e480941a38afe068a0e7c1b3039d164e2bc8592858706dc16142c1836e0b02162c1b70589074e0d981d2847706d411d43f387be0fca1fac3df07e90fde1ef83f688db15ec23644d1896e1342266c4b7099916462bc85908ea315f43a8419f8afe067a0d2c57f03491d4e2be87528e9f15f43a747578afa1d5a239c57b08e511c62bd847088d715ec235446f8af611ba2a3c8510a8d1e1e428878682032144080478390fa1e0a3d4c87d0f5120f6441883c8f03220c3c0480b9106202a3d3c8830f4d1f0e44187c2904321d441044f390fe13ca3d1c8890f452076444881c9077225441d47f5912a1fd23fdc7fb10d9210e3fd886690271fec409479f908a1e7a3ccc8450f311fce43587f28f5721ac3d545a9910216a23bfc8810efd210644088688b5321542d4483f90b216a241ec8570b51151e4218546907720fc2a347a39082151a279c83b09e51e1e41e84f282031e8c08040098f0e00223c1c783001144463978177222145ce2fa81d5836607522c5c5790b1545c609c81a18afe0682898c51d0b1b15e42c6512d82f204f40d447558afa1d527f0c57f1fc1442e299912ca13714c48984ff589323fd2822c339213540fe25f9044a01b0cdc81f50078b0e40327f9c587200d1b4e2c28ff287ff0f941ff440587ca1012261c4c30da504262628108839b06e40e641e38376078a2cdc5810b3516662c085988b2f16042cb45958b02165226ec4bf09b9135e25f84d689b712fc26d444d87d21132200c3e50801100e1f2840288ef160c23b459d8b02167220cc3e7083109060de824088f3160c23c44758b0611d223dc58308f511f62c1847c8ed316143b447618b0a1d823b2c5850ec90b560df82d49fd705047f541ad8b0e06b20d3c587034d06a62c381a88ec716143b147678b0a1d9a1d1c3a32215431637d90c4a04f06f48135019837a40627f2c5871fc945be01381190276059a875c57521d545b60228094a2d71ccc398867120b242b438d41af8b0e06ba04fc58506ee027a871c58721c53f762c38fdc89b314942bb84bf025e13628b4c587201a02dc07080270286401a8b3c19f0a8611b28b2c40f0936110a8b1c44908a9136637184d8a2c304d47ecc51d0af2056c86a8fd8a2bf1ed4429515d8c421c628adc183004d45660679157830a0e9c0d5c587035542ee2c283b12175455601f8094823f15dc0c98195025a047c8a9c0b7004d45463a587270efa1d14310914f8daa1c7a8a6c16902ca143c036871f0c0a10b28a5c1f91d25032e2c286f5019545263fb87b88307161c0c15147911e208e4288822904b20944475067a0ce20728a2c5e30c51450e37a876b20bd435e1a2814121ad450637a8345227f1c7439086dd20b1417e2c280cb8e6a417a062c0c50196009a2c7c5790b1d44f62bf8133034144ee243842aa27341341e251378ffa0f0a40bc87f102d44d686a8154a267147c0ad47b38f6621fc40083c0a26304f404781669feb19e47fa4893912a15f44498750a157161485547e390fa1f8a897c72f0afa0e1c3778750a13b427427184e106c944b637c83390e4144ae1a2871aa1d7160487550418b0e0ec48204ff58b0e03747fa44cf896e133a87ec57f21f910ae205842aa25306e417551278dea1c72892c3ed084d432e17590cb05d91e2e00488450f15412e1d2904aa0f715fc83d5123826605627edc57f07163f6a821c585208544861068cfaa23f12dc08584d0a19701340e64837881e432a412c851106d057644a882482ab05742718154a08f1604823511d90a620141e3487390ea21ca88dc4fd0a1e1c72825c2c7209544660f58d1a9cdb39b41dd8e62a22f1ff41e24fef9de208347f750518afe) (ReplayFast.packedGroup 6 0x1c7430a90aca4c31454930533996aa2d442418b4ea66f074c99ac60d2667210c3ea4ed180b6037a6a1c52d0b3133c6299872086030c0410182011a850c06768820d19e10bfe18084f105fd4cc60ff82051a354a7629785330135057e0af929ca65f17a432c532d87364ad2995c40b090e11b2994c0dd07454c8e15683d0982f4c8c5ff8487182d4c962489324a64f12142448bfca64b122c2498bf8a647120c2468c02a2c314bc8b053218bba179438c531f8a36121c2c6531d8a36164a98dc48b0cc64c643a784e109da16348fd846aa633226c44e882b217211ac26f858ca3db198c89f86ef23d94c5e28d849311254c566c48eab04ce3d52989c61f0e3d3a067418e3f0d2e3a02988c12509ad4c3e2de85b10ca94c369868ebb1d2a07d467a530da61a07a41008d04a61b34c40f58ef8a61721cc42652f185720f5a67fccff03fe07cc1058ce699ff4bc410281ed19fd4c26984930b1eb14bc69788ceaa6173acc1318d90a6134c2476782591b414c2612b825d1ae54c1e020809aa60b092c7315303a6063a9c6c382631e594c0e97b8251049635ca97bd2f71d9d4c06178810505a94bce98092f31b02093c6b652f384aa4bca980cd9f1d92093479552ffa5fe09441318ea4a5ff36141258d70a4870cec92152fd83da07cc75552fb8bd2073297cd2f925f626ac248899aa5f7124c24689c0a5f327644d48489138d4bde6d0824d1e594bd66aa824b1aa14bce1338e9ea5e307e474752ef93ea12444f652ed809e009a975c7650ece1bfc86352e98ad21632973c56909221632972c57709a94b8e3278e86a4e349c42c752e182fe065a949d29310914b7e0bf8194a5bb150423548238892198c22d88230e9d4b6e2a7855106d14b66253862508854b5e2258026a5ab11ec23c850d0abe06ba969c52308854676023804b09ad04b62bb812d23394b4606680f0818b4b0c06242338bba08ca3efc24120321f7a08fcffd023d03160628445a58606b40d58147088942068408766a59f031c06680268333022403f8026831f063c2a88198a59b1cb43a250938ec6424c3b252cb8a3a163a8b4c0f701f202e48b447c98362183442187c8a593122c449525fa4be45c2952c09125494b1e37790eca29345241ab52c58172454a8c0c18123014b0e0a18fdca58305e40c952bf8c1a4af603a92bb8f32219295cc44908dd4ade2ae8764a333051c8cc513f891e1124205913ea56b033c0d552b387364ac606781aca55f19243968746a55b03740d551858dde4612955c39d0ecd151e2a3888ea553090414487330ed14a9e3278746a54b1894253843ea53f4a7c95392a51e12098c6be52a78486096412b8d80a54b092c1268d88a53f4a7c7558d6904a23a6a94fd29f1ace097474f52a38486096c12b8f2aa543092c1278f54a53f091c1228d6ca53b040c0a64fed82663fb489e529b8a6e163a94cc4690ead4a5e2b684d0a52b159c2685293903a116a948c24b04ae3c42947c6ef1127224c2c6528d826a0562662ccc10e7e3312945c3ed099d20964129048a51313c40ac459b893a166a943c40f0932110a923c37f027221a41e0503f82fe491a1fcc3f9025a40fa942c621067e4994941c71b0a161b84221926d08754a061639104a4ff0ccc37c92649127224c423527d8a5e188421d516b8dea1d8c8b58766a4f741b43dc5279801a025a8d1c517234549de0568026a4eb037423e5055871a4152939c6392065415637c833320aa0b1c38f830f05da0bac02685e3042a0732938d1b7108d49be02f9154a4db0114203526b87d2158a934c6770ecd499e3bc8333055e4902932c77921210f4e19f83d2a4c70abc1c783d2a4c3159c2c6525fa13e3f7a92ec61f0e35495e1999256a4b70fb47d15259873a1a0c3b352578df21dbc893839924a31c843b192510ecd49562fd90c6a4a7143c0d752518e661cc42fd85df0b8d41d68638760a0ab13f427d838d20a91fae3f687eb20a6226483a524f82ee0e24397909ca49b075c118524b839208c2893c76f224d492616392478e6a0d9a3c8c79102b5491611f8368a4870a9c1e951eb82ee47aa920c39507a5204e40987c89bd33d942658de8a47f188c38d523d8bce100a91dc6571cb9106620c8510a3a704e48e948819102116a411c823113948e6396883aa46f04e486d92358dde13cc44c52338eda449a918d0b90b1d48be1a08164a45b1cd43b4522ba3d2065a914c47f0a16110a913c14102d948962078474a447150422d5221911e487e85c8590a43b023c0b2521b889220ea90cc4fb0a1e059a90bc04b080148562878168a427102c8bb52118ace145424683ed233d483e0d7920d81aa0364013520b8ed61bd439048758dea21d242ac67910a948260ec806aa40f02340b24183827a060c8038118a40b1bd43b042d385a6130a901c6ef232d480630f85c6a3ff1a0c23e51fd8bde101a8fdc82b109947e62419176a3e7048c8f951f7870a05dc8b8516f827e45ba8fac40f0961039e09e80e6a3e70d140b251f190ba210433451ef8a1611f28f6c82b11361d528f5c389227947a60258402a3cf20943a047878afa04d43778787113a1d3a8f2c67908e943c623590f10e9d478e05280baa3c315d40ca51df8a1e06a28eec149075a06a23d8c7b109a1476e0a48ff2a3b3205c21451d788b615043a051d5817a06ba8e9c1772309))) (q (q (ReplayFast.packedGroup 6 0x504288444b938626cc1f689d081930324225847698a31dac9024c4d8ade479c2684c478ae6135a269c4d3080930f630b92008e9314ac3b686f524a248ca3a1c7430a6e1d2261dc64b0d4130d62ba8d42986714dc2a2907a985f30ac1e84c2d985a30bc644825718c130be1228c68985b325c632824b190d30ae1c7902695eb085c64246738016005405d42f585ea19cc12b8265193919ce632825f18e1191602585558bce101a18cc217063232122a9c6730cde171a18cc3190392085c6228c4b048a097c6208c570a9318e432c4319842e0c640e685e9188a312c12f8c568633152418c82e10aae405a18cc553063207322a9c5ed0bc64dea18cc049009a4cf210bc217063209b46208c4b04a2155210bc31904da0a9c1558553042e0aac15382230a0e13dc9a6872086330c6462645559882094c1258c3286330b2457a83190b0a160c5f5858117ea155c2a48ca105622fdc2458c5101da065218ccaf50c8a0ddc16485830aae15542c3831904ee09d41358369186a32446168c6b0712324c58886c708c6323218ccaf506ee0b242ab85550b0e30ac18c90a515de0d9c63b8ca886330ddc2838509062e31dc18c4c2b95ea0ddc16485070a1230ac198831698570e2c1bb85570aaa42941b4827118562e0c1588a2498570e2c2c1936116f92bd63228377055a30ac61d8c3d19322bd41c4838b14452bd61bb8c3d19320abc15385830b0e31041388caf15c22bd457d8c470cc60f3c6418c2f1945311e2c1858715ea330c57d4c3b9856191461d8c3d84d6310261dc2ad06ee161464c8c3b14860e145194c3b8b0a161c5064c2b9856155c2aa837706d209ac63c82ad0b0a316c51983cf195130ae2ab855506ee0da4135827118f20abc15382ad0b0632c41c58ca518b231cc59d8c47187a07d40f481f7185630ec9be8c5298e7198c5184c2f83ea07a40fb8c2f18e64df465d4cb18b06161c6588caf15e932c62c38caf26c22bea657cca51953311c17d8c3c994b0f3c62d46458aae15541bb823906d2312c322824b04a60944619cc3b18664bec62b4ca18b0a2942635c5830b0e0e245888663162d30b62c1858517562e8c51a82b126c22ea2322c3770a0e14240f282a7270e429216fc11d004d0b660248c6a85930b6462d935705920edc616937305be1912645c1bf037a0daa642cc451896095c61d484583662112116c5050a12482210bc1e5045a08ac10b821f187a30ec6158c53036600bc2e88845207606c2616c5570aaa321216cc2c9185a155c2aa854903260b64642d37706cd31f6074926e98bb017c04a4c2d985a0b2462e8c7785b2191262ec5570aaa0d9c13f836a9863328463b8257196930b66168c31185a155c2a4871318ba31b61708192985b31b4389870f076e16142c0877d0d0e30b261cc869078930b69ba837518fa32a465881b30bea1734305885d0f9e074c4228059185a3b4461c4c6d86ea32d2618cc851942079c0f881f318ee30c49be8cbc95d706f412085bd004d0b262c38585076e2bac1da8331059131a61218c6885930edc164935705564d3462d4553a69a31b2164c2c926ad0bd66578c9704b631a2164c3b715d609b42a982c9194a1b0c9a642c9a6ea154c2c38585076e2bac1da82f5059206fc35c85dd26de03a49a88645008e19542de91528aa70edc57582f504da322c2a9937118db32d4649824b18ed19162ab85490325154e2838aeb076e09cc282827b0c060bd40df8c6d15d60edc13685530aaa09ec3229375194a4d3415890ad196f008400980ba994b32d46498253198131b61db8c6c99174dd41db8049039a0b742f48c6da6e631b2575cc4b15d64d8a635c5ed03992bae6258aeb03ca4dd4652938d196e409c645824b18d64bee02492faa71b094c1328c8b18d64e2e0548241009216b40e64ca5876e0cc48524aeb876e141c284938b194a42945759387a70e45f29c5d38b26c74d8c626538b876e4e1c62653898a2a49c29c3d0a5065a2baa9c2c5e3270701240e6511da23a3f7a9c0c6cf05890a5614a802104814dfe0bb913ca6fb178c1149378a6f7141c27b871ea6f3010c0e6537784da0daa17ac5070b0a14242c382f4a6eb155c2a48194a6e7141c2c2858109ee1df4361871ea6e316142c086bd0ef94dbe35c82baa6db118c524535988921c9c98d53518a0a14240ef80cd00d54cfe506837b148542962c2858726b242949aa8b19a6a22c62852d3590b0a161c5778b851fcf0e245b74cc580be078a64cc5070a124cfa63fc4631fcd31e62ab8555214931b66628cb498bb31e46368c5d03fe31fa636c1f303ce31b263ccc65193207b463c536b80aa01d29b4c7cf268d474e37791d2a6cf106c2555365a0764d1a9b1c3b9188d4d863318c589987198c661535f8a362f4a9aec56b249d4d662c3935926b70e0c1c0837d15d94d662c2858726b22ddc1bd8afca6b316142c3837906fe2c2a9abcc4b188a0efc6234b4d8ace493a575c5850b0e2d342c2858715d62b941c48b5895d716142c3837b06fa2baa9aac38b070e2bfa9a9c05726854d461c28baa85eb0ed4139831485830d5417a82c0a69f015c0ea534d8b0a16043be4ed18b06161c05280e11da14d2e34893498be618329a3c05926852d365a18ae307062d329a2c05903a54d0e2fb81d2a68301642fa81d2a67f0cac18b533d8aae15240cb533b8e42) (ReplayFast.packedGroup 6 0x4eae1ba93aaa3af207483691d6a33b0cb40eb9392832f04bc2ba8197188f14848ce8c46a8430dd472e541f8e020ebc3b4541d8cae3942a0dc701075e49a22cdc7710b3532f61f586d51979506638083af0ecd505e1218ecea82b1c9c3968baaa82741b49de5411889201eaa04c02d28111f2e42280570f951b9609786e4a81f0a741e3540d83e20f1280ec57106ea4072a05c3c120a2221e3ff8545110d40761e0940b20a11b96372901ca8171ffc2a2864f110d50263c587d2a80f0e8414b540589364012272c44902ba20ec272917698d7153c635540380e2056aa00c5ff03c532c62e085bd07d232c29ffc22105b14ff60a08316a7f701448fe53f987da39c29fbc3ed15514f6632686a2a603011c9ea522ba6020baa8c6c5ad0b5e1cea26ec57709ba407c9ec922aa1a716cc2df8654988f1484869918d188d4fd60c5856288bf18e4120445988b214d422f517f886645fa9f9c6870cad4fc60bf873506d10fd601e85db07ea20443e381b0a1cf0e3418890e6a7df13ec27e8312a79313f427d831526f64f22042c413010a11029f6c05b01294fae72893e99bc6054c67153e78b5a09029f2c1df062d4f8e01f93d4a7c317ac0258406a7bf095c77153dd8e021d9a9edc585203202a42b1873304814f662f285e709b948e62bf9238a7af120c97453d5815202ea9d4c577203e4ea29e9c38f25e14f467968f1104ae3a9a9e7c41708f94f3688290fea7970ae41e853c983ba009a9dec5712779036e06d8026a69b46dc442449989324d329e3c4110c051bee37d9268a04313ec81053bd8e5a4ef29e2c17b231d4f0e1ce9268a783126436553bf8daa3fe29dec373254d4eee0bf82c7220a0d8c1748197276702a49d953b9855e0f5a9dbc33b07a14ed6091813d1fe643bc0c7909b81c200fc8f141838306426a9d9c04901754ec60bc8fdd0356029499753af92d225ac01351f5888247d421f50ef824643ba064c40f0191420e02f809882cf048c0b34ff9891a0fb47fc858c82cf149c9b8908302ce3ff29d6c47908fa103c25a53ab8c9e1d0a9d4d02909b94e9e0dc82e8a74b123452d4e6f891a39ba092c52702494e8e1ca9322a74330cc3a8539f8ad24b2a9ced12327374354965539983ba08d29adc13322212dde90b8dc508012c2e1bf837b16ed2bf69ad8afd1615278e15189e2a72f0e0c828854520f14e561b79114a44714dc91153938742459a928c5750a4249426e9ceb125423c3a6e2c12b031d36fe6e98dbf049637129c8c3e7098214429c7c64d0d41438687082369ee74e3c7b986b71eed4e3e36086bb1edd45be27e916e9e9709b413583169e8b0b349c74dc99e8a37242318f4aa71f04ec084521589f648529c6c13f00d506462a7856103214e1e15884a123554dee0df81bb06292bf61bd8afca6ef110c21e93758bc2101a9b8c123190615dc29381250bd6100c8ce818ea6df05ec0df82d50b823ff2535c491090a29aa03dc4b70ada1e8a03cc079000201ea91cc17724710cd60a0808d066a05b29b1c3af0e02050419a917ca40f0d04903491f85e20ba436882d4923b247448f802682cf04fc0418166a6c305fc8424125824a40729abc123068205a29aac57702fe4d460978192a363034c24d91b0a69b19e4802533d8a52125c2cb50c18daa15d4290812f21814cb69968a430702288a998c49f0b2e13e427e84770abe069a945c56d25154cbe0a38103004d4cb61bc837d14652bf61bc837d15f94aa605692a8a0271774809486b8ed621aa995c38126a9305e9928c16a64f122c993531184064cc297cc639265d4a8612192a0a4930e949244101897a0402900c5852401134e2f584d2a5cb1c9c8444c7d843231f20afc05d02bd441e1d29106a46714ac91948378b0a20da96ec13d1fc54b5e2ba900e988f148462350c5859e431295ac66325ba1d4a64cc727070642723fcc3570ff21fdc829889719314abe23d8479082e4b5a851c58b0926213443986a28df71bfc37d90c721461d9293ec487081611aa441c449110522262248571111149be0c281a6a4b70f942bb9251825e135a904c4492655480626083e70a661bd428851e78e5e4c6a726c371255d0eee72683b9077638c28a9c1792569449e0bc932ca14b03dc0788091095540ee79b8f69048a3eba80bc51d0a322732768c2ad1da13f3600983e90b7a170401283e70b62048c0c78165243a481c07480e101d6073432c83db07a211dc1749069208a1de497c82d519863ebc76d835b04963cda7e5c50f0e3d3b461c783d09a8702d40c74cff8a4a4b92661c64f0c962702660c1232089208e32484851045320e2bb8c82997b14842b984d499770fa41f3849f01a611da65ac3490dea1dbc6784cb18e76158a657c3490a66449a654c123031d32967e58f670d1a3f32651c0130b62328611081cc98d715840c9485199fe31ac4288e9503fa341264ec3e507ce14c42204c9982ee325e1c48c938ea2324627881a0991b188c11a42b5856a0f6a644c1c125e6099497f435f86be158a643cc2b07ad314e3808c52990b3214241848d133d32164da84871335320e293931098f315a424184492526498263bc821109931ce1f283e7011e14c421e4c718902496a635ccff1a463abc0f58ef098d30f941f3927c98cb088c8654c6184464e1262dc52518b315dc26b4c578a6613041f386f918a7)) (q (ReplayFast.packedGroup 6 0x4bcc97f826904a6359a1fbc3f70229044e07f81128fb71b3c161479f81861e7c3ed534f85ee4d3a8dfc149237e15840d7551f87661a0c06e92d4aa3b0c7c881528d863e4a32a8dc13903494ab61cd92aca6630e2c8f641818302069a66ec14901ba06b2407c4c707da2ddc66e43f9893e4cc20b3d37107f2059a1fbc80f07ed044607f8110aa3307ac0fe8ef2aa2f35042118faaaa2b1044220401f803e004405d55138a5e14ac25a51e78892479aa6ac4490906192494985909c07380ca6a534f8f9e1f849a785a30585544609e90c8aa1f0e6c1ec550d8b9617d421286950c19542e2e7884507e6202c3e655098bb61f0a6b8cdf5048638726b4cd711ad13fc60c287351fe2430aa83c641048154162c3817924d552b642388530fea20141ab83c1057a52b2237c15d211611baa81c3830e4e1d4c0b7913caa0318e431a8368a9ff14cc38e54fd80be084c04d54fb9d523aec0f98e90a9ab37c46f982091bf94c560bc81aa9ae335c498a825704b2367a98acd711b1e098c98a4d7184ca099c12d8d889ad335c4a6a8d6904d24c52a6ac25f29a935c67588d7104ba3b22701ce0303fe07ec7274e039c76080c7184ddb9c06376c2658df8a9f31bbc182453590de21dc0ae90b90b22164c29a84df08d553de2bd8569243546fe380876888df11c423784ed237d4cc606893310a9a154423b850d034d53d639a8760a9e7108c1f942b5868e0ad2a78c34919e153be1c090fb25c9440e1bc91028b3b12a42ce54ed8a561db42cc54eb8706068a92cc76f0dea4962a74d0c72885068e84590150345524e5d5866317514dbe2b58590961705fc9b74afd96162bf2809c52f20254a5628a9294a5171454a4942d38dfa0b4a942c517251532662979284825b15ac64c411f825a047a8b5c76b22d545d61139174a46f15f491b47b18a321ec2726c5711c994f0e37a876f278547be8f78766a9cf3f7c2b3910ca93b52742c951c989f247221e9c2af07a549061999240992f05dc84590150e5e325aa72c3830cc63242a71c6f529b929a62c88fdf14d1538634194dca9bf46dca695061870641820d1c1a3034a151427546818d0211f2a6ec3a92459536e2459436a9b319dc62854d78c461c82648d01521161d4c3aa854519214a6e1c187fd100621a484590b9253613aa851c607214553561308d6ca9a7211c2c8509fa13e1642a68c1db0469533e86a8156a99b1c9c3a354cb8c4608daa64c6d52091512e1ba944aa98f0dd47a654c58ed6410aa61d0b9287145ee311917aa983147418f9246a97b1ebc37b9015109652f2a5fd0b920a652f69658539227952ee28e813307161bbc9388c330a720d928a8d0910a5e4542a5cc621087d4e7628e939ca43f487c44e54b780e242c2a5ac7790666498aa59c1330349523e28e943887a71de41e9507f8742523c83f4edd84ae3b727ffc29d07890d061a08ffea96302fc333883ea95f124491140c989360322a56c31b062552ae39292a6a953193c22d4a69891629a2935c4c124d5529e2b58746a947528c52254a5890e2922a51c493149d52862b59048a93f077c9c953a7837e4e9aa4ec84920da526e2b590e0a9331cb4a4bc56b287252567fb8746901f1eac40754938ace1332886c84920da4386396864b21c13ffe0498ffe81b708f488640d781ae036aa48c50b00d5523e0f08296a91b18341f9948b9016217a970c57725c1522644a8316a78b04749e254878e02075c14b92a905214b8609792e0a8df103c42a42d185a204228ecc48723b24c7a880c2a922014396281813f21c946ee0c491bb004d20a605a946e8a7b123c89f86630892102c41490f10a7a13caa42c49309222f3a645c17f19154f6614f93d8a907093c70e4e159c0a079c70a540783ae501a56bc3ed15ad5206036823489a7013c269547f86de512aa3ec80321724c72a3dc867078551e63fd87d4a8ef102c98e884702ba47e2a3ad23110054fde9fb8aa6a8e7339470281eb1c29061e08d8186a8e304e41bf81a48f871f0c0d8546f81e203ec05e847f08d92c2e1c18b0aa8db0dec1c18bb6a8d707c49a9546985420a745b55467a72a2f221dcc3b9077a38caa32c0b91b89518e1dd8e54a8c306fc0de8362a8bf092c71652078246481a42ac0d310a951762a78762a8b70ea43695459847a0a62a2bc5e70bca1352a2ac37328a7192c72e5451840a3812a27c38520f551362af8194a1c30dcc3a342b78122189495282b721c141ee2b5907aa73b15ac9ce4f45865a510202dc0f701f6031c02d8026830f061c7a248798b5221e29a8c57726a145261ba940e81fb03f407f9148a8970a841e1544986ea398aa23c2490e8d415e14e82a1143d0cbe1979056a88b15d487f4c47825e15d4623818e997b115465e87408f7b1ef40d0459b8b3619d424e854d0a9e11d42858760a42712049095149a29241aaa21d0af283d51060eb8701075e0c5aa1fc0bf107d50f62b790a6a8770ea481f5095a12a50e28ecd1d9109550e62b5858ea86f0a8461d54358d06507aa19c5710e8e150422a543185460f1a8c1c48323053f9e1c58fe6a85f15d49b0542d857a40faa15c3a103ae0aac14b50f9824643e21d2c701074a48b21ffc5e707fd50a6207849b26ed509e83692a78ae20dd4953538f85424e3aa12d11307811136321844ca8470dd43a3527ba4f647da0cbc17f032d) (ReplayFast.packedGroup 6 0xc9c81587da86531a441df860b06521fcc431477382ba422c8bb84ed0e9d0e3619986f9062506a628e90ec81fb06140d4931502564ec49978195015a4b6a019c0fd0066292c47388e5067e1dcc1c682c722ce0d8c0f0823f215a41523b9c03314960cfc07e87af14de41745398a2d0dde1dcc4f8851d1436295c503838b21d9295e1c883d4943728b43b989f10066292c19f80fd071e0f441538a1b06421de4538864b28391dce07e80331496295c3b94a61892216423b9c38f0ee5295e5308033149603f482e8a7325ba281c1c586ef067e1ebc53787790e1629c4393856b262e295c31381231ff632a2530c033149603f496e8a070a660cfc3d78a6f20ba29cc393856b21b6225c836953f0a1e53c438f87790daa29c43a0864914c128f6a61888e81fb03f453787af806641a452540fd8066292c3d78a73147a1dbc07e4a3d8f5e29cc019839d149503f607e8a710066292c2b5877313e24b2c8868a3c8ee70cf41ea40fd8f5e29cc51e80fd0ee627c2823c12b27611dce0198a4b208e281c1cf877324d2143c86450478066292c3b9817720f60e14a9840fd81fa1ebe8238a71147a1ebc516912f112e41b4a4d8a3ca08f00cc525833f0066292c1578a3d0f5e28b4a978d7b87360f42534c177071241ea43cc51b091a4ef47fb92e88f5f15ac0198a4b147a493ca9b46db8e5e05dc1c487f88a2751d41e142c389c248c2090c8790db500ce1ba87af13e2144c50382c314e600cc537856b249e28f483981210daa43e451647af8a26281c1618a73006629bc2b58383249e28f4a5d8a2d07420dd472a45138f5e0b0c539803314de15ac28989f10a3a163c423908b25ca0cc451647af8a2627c41618a73006629bc2b5851d0b1e211c84592e5145a0eb40a486f9062e075c50d85958646214c402914882430b0c5398727006629bc37792e520ee0e04876889f06360c7428d88051436295c09083c28a2744b487183a7229d0b0e1618a710a26165451e467b908e40540bb837b20d604c4a564595806629bc2b5949b111e224485c880514d251fc1bd8a068a270b0c538803314de416c4f8851d2872214c402837505420f1c18f83232a7228b2161c677245100ce8238a072a3e05dc0198a2d0cf6413c7f04033806629cc1618a1b0a264d8c4f84513806629cca8f8371208e281c47388e5222a0c6c3a442c3aa3e0dc48238a07058627c41919114858700cc07ed05b14e500cea8f8371208e281c1bd8c970ffa0f0418d83c305361ebc289872d02ee437c4f8813306460d9450d84e103ae00cc0ab806d046a188ca3f8a708067411c503951f06f61cb428982f321be27c49bf837102ee1ee43fb83590472325c3fe83c30536540c32e83c10646286c0eb829306361fe415e86f9062a04cc1b286e90dda239c47280fd05861f9c3c4878d0fa204543d6802900662254052947f1af61ddc538449d893a1652a8fca3d2a3e29cc8238a072a9228b486d889f100a0e0ca1789f1063e55361ba83c0aa9328f48ce8a3d06ea0e8450d9047140e547c53983830662437c7be832313e1547e51e951d8dea1db482f527b8e4e54d2823d51d147a411c83e8a2ca08f0dd493d8a730e4e547451e9535208e27c2a8ed0e90a254d5e2959070a4f742ec37a876d23a2453a914c76b0ece0ebc3b586f529ea453e2898a3ca09721643988c508a2728b41bc851314e6480c44f88050cf5144e28988758aea53b233dc513145a440ca8e831b063a27c450d852d0cf629cc8e98a07027a4d5a33dc8e711ca1bd4919876d0dba33c461e87330cf64812289ca2d06f20dc4537856b24ae27c48a7851322060f0c18e8a1b0242295c28d858f108e422c897904b14e50486299856b11ce23943138093054229c44358a732406048444e86d5217240f491485908a2715ac47388e50ffa200c80a908b217247dc8979439140e29cc289887514d229c292bc56b0a3a51d4a8e514f94de28b418d9103100642e4a1c851d068a27c23a4c3af0e9129a62c88a6908fe547a82dd05b2096292a82dc53311ce239482d92571459416ea888a0720ba28f4657834911ce239482d8a6f073a1d2282dc56b0e5a1b541b9927b0e890d2e1a5903ca097551c537853311ce2394091886b068a416c5388a070ad6453c5168141209628f40bb837b06e2219c1e182a32a91552e8fb872d06e2405485e514f868a14cc091905b140e239c472886b14e2551c53786f5054229841bf81390ad61244324936f108e2124426901520da21cc0d086a30a8a18148a75549a882286aaa3c76d186955161d9912caa8714b48c35541827a54fe091953d868a428294dc46f108d46f63fe929b10ce422c27091bcaa7705247ee5539a33a286a66ec3ad19b93fee9c282f0810704fc0418ffaaa6f0e5c5035535863e41daa99cfbb1d9e093c7965253a4a61da2a98d41b145954be8e98a06a3b3146c20591d8aa5b1b842ee871aa8c7120c97494f7108d0eeea3183bb0772392aa95c38f04811d9e37a8766aa5327c450d807114ad549e228842107e5216e265872310b61b6a24ac68b08c61252185c4fd0616019aa2fce0528be398a1aace1f1caa0d3c1aa8e1caa4b39741258e268c5316d4314552384aa387270fc34f06a6387a033c06903c6019c288552184ca38f29b2d3650361003600a800d01314bfe00a800d01294bce12082929acf)))) (q (q (q (ReplayFast.packedGroup 6 0x38cc10f901a861b144418694008c1f012c8dc45a983ea4d3a2d1d21519e1134e40487e11aa9044e0fc8112844300fc07491e2801b014412482531fae191c82d8e33001a07941108223041e336c72d8e0d022717d421180310baa542c422864d266900363238fd720b60ca4024805104a60924719938505b2396c089800d1bc10b0636382ba801b3984160841b0846003466d42c180761754263885b1022192c2d188650c1106d602e953e8227094c1248e3305b239849c28e5b05c20b6c7258e450226106c2118cdb01d2048c04e411384a6092471985d50226192c308860903ee17cc70682771cbd044e36785d507be18bc0da885d0fc216a416085f31caa09ec72f40519fae191c6f780511c360ca470e825f1c2e087ca0e40518c8e3f5c6f7945d02263884028841b1fae37bc0f28e1d04be385c110820f19aa381c01880572905131e01d872282273f5c6f785ef0226335465093a88227131c70d8fd71bde406c0f280510836044c71582e705ba377470e8e19005a054c12f80ff1c2e083c70380570f25131e7eb8def2036087c9d441139fae37bc80d81131c0e083c9d441138ba63f5c6f7901b03ca014420d805702263774016815300ee1e6c4218e1d04be385c11190391c49044e2e98fd71bde406c0f2805108360b6c70e8e1904be0bdc70b82231c4a17d4307917280a33f5c6f7938119aa4ea4a3e81e5041e087c7038e1b295a38849ff80510bde101426384d305ba377470c802d02a603fc089934f0f4952b69d48fd71bde51f41118e25041e381c9c08cd500ae087c70d81e50062108ca41ce1d0e7e38ac17382dd1bba38640a980ff0f2701dc9a78792a8fb3f5c6f7864728bb0ca4a0ec2d927ff38ac39f8e1ca7034e049d4ce1704be38729c0cfd71bde010c323822106520036074800d0175058602e816101294cde0f685f500b24cda9bfc5f52667016483b4d5581fe4e02194c3291ab635541298d62a0b737bc6ff82531be939d62658e74a03f012c201901f080d400ea928fd784ca520a6d6c5f520ed32860218ca09ae335c46f782631c3935c6128824d1be9183e999860e989704bc9d44c419cfe108c739487b9c4a094472d43298652389c1288e5c865309a4a9140a181420ca43d4825d10c3091c70e47a99ab609146aa432981420ca470b4785a91618423bfc5bb0cb10ca66ab82511c650286050832920b609146b843298142385c6f782571c39028699780490bd202ec0be80a1065238849a884068653028499780490bd202ec70e86570d0e02946d68e1725f607943bf82e705c6377470d86590c6638a43118e250b9e17cc305832910ba054c3e78cd5268e084c703477f814238ac02480bb265e32dc00f877f1c320b6c6ee93a927611dfe7158c3f188202ac0be85e925f60af432c85b50c6a400c2b18577031a377417684cb27fd028602480bb265e17a4050818d0f0a09146228c430efd1e162f48c4918961dfe43d8fd6814306d402480bb014a05f4050932f25f607942f486570cb21a1c31586330f0a0b740c9857727c2188c3d483df10c237846d98e5f1c8a396c01d80ff0b9e17cc305885d0f9e1dfc9a380551c1a084c66d4861848a38fc7178e3b06a6173c2f9823b0c1621843ec4785a65e17a402480bb0cb218cc31a862b275247f43c287a99c6e091472b4785814a028497d941d26fe36bc6ef8e3f1c8238bc01d84cb05ae38cc71887850fb20dcc11d478583ca1e143d49347022e38240a9821319ad50760be82bd26fe377c72084cb06d638cc17693ff86ea0dcc19d8ba4a6ff09146f093b11cc14cbe997937f1c4e091472e53b1899600ca9bfc25f04923872997ce171c7a094c7195317a00e047a974d00725894ade80d84daa54303548cc517d8df245f294dc383192113a627484e706c94a2e44b87b90e5e13ac83552698706324488b523f89c2056a8edc0cf23b544de1c18c9706e244da414c17706e21ef222bc40b089220a422b52318e5e1d4a917d29b24c148a6a3e83c4a12b0dc484a83c2a3df04f406e8ff2a39f1bd48e751bba28e1d1a8b7c6f523a1453e95b91eea25b1bd43b691d082d714cc1a2816a97371b549454b93819e3fca5c1cfdd04f23fca5bac13d1fe609e4896416d82da2e0c1ba8b930cae2bee3278e5c953f1c9c9534a318efa51220b6c96915f605b454f906917361474a1c8847202a28c41bb937f16e928c619f93231461428615683d696eb0e3c5ba496b82ee41ea4b4ca31073625a44b59465018905b6518896912d60d24654807d8a6602dc05c816d00fa43d408c813b214105b68b7816ca29314bc22151358dea5174a76510d837e06ec18750e58b9e53ca83bc1d32666182a798c50b09f20d143904d119e62108c688505b9c2e38cc1258df0a0af412c364487d876603743b4855d0ac211f428681ae823704ec08d953c8a2f0fb428b856d0b1a4844425810b102e21f2194c2090651413e89a858e815f406431c80af048140ae11b8235038e07648dd4ffb868648fa755d05714260a7c5274e9f824648ba629c37b06fe2cca539c58518a529c60f6936494df06ec0de8292949704ec87243358a5a0cd2516c0e3034d286e50d92a325423c2250dceab1d92092474f4a07824632a487793ff05d127c600782d491cf08040fa8e9291cb143ca9f47dba9e2177c657441980fa023c0b084188f5f) (ReplayFast.packedGroup 6 0xfb41d68f989943129c63448c586fa17041a685bd0e7654142bb8575202e0dc4a1c9257109241b446293bd12b92316429880507820c8c429880507820c6c1d68ca122a62312697c46d0292475240fc337055645ea214c40b090e207c0ad84290b9e0c8c8d649cb826a48d489749c986ee454c47c49c7866e32824e2c72f0cc61d4a456c32327290556396837102aa04cc1bd90b502ee20a43dc907b0fee41b41ac887509b227342b7944682ab22b40aa88751265055637a814d0a3a15aca1c884920da429c36a833102aa446c3b590e11269055637a814d07ca15ac28e9439109241b485386d519fe24c4198884b0dee1614009801b272214bc495944112364a7419180711a5e132c0aa414d829e004c01280210036053487389c5123a495c49949c586e20dec0bb911520f60c7c4b348ad90ea224445683b322a626d44e2888f21721464a1c88ec938b15bc1b8872d19861d1a4dac6f5131f1dac859494b8eda41c2456c94b26ae252c45689cd202e1bd492b943912c6211c0a48fcd20820ec40ae852f0ac24f744d281af0cba121c8c5494b915a1bd43b5876d139e273480b837124ae50e44b188531f9a201438a8ca11296257e1919430915b149492d48919122272c43a88ac92931b54a1e492f8b0215d40bf926a921f1be48734891915a416c4c7890f12922214448908b100a4b944af86f90a563f3449783832a99252682d898f06ea25244e2856f299a22b4295864b1392267e3bb907092930f9492888ac921f22b41f2890f24a22712487d157121e416c4c788ad0a560c7c4af86f91f9a24bc1918949207227242b791e312f30dc464b913702ee2214a81868d299922b68ab890f20b6263c45683dd138e147485d89cb0ad650e439388471092212c429908b20da205c40292e512be13644e291cb125e1be483e8fcd12f214bc1be8371214e267c876875307820f0ca6686d90dae13b437683230c5a1a3441e885f0c1626d46429124a39742ec4e5905b131e455c48789c70a3a50e4423908b25ca257c64b8979058e0cc41d0919d27260d8c4a4913b84d60dd4191829d1e8542ee4e3913b22ae243c49790bb12f21cd437a858520b6263c28e856b2872211c4249015103a05fc9358577138a26d4883895f0f3e0c7c7f092470a5e150c4cf8c851ff20fb439f8454a277271c85d89790e6a1bd489d91d121861dac32e89c922ae243c28e905b131e15942c7884d10e626d42489436a177455c487905b131e472c49792572176257a8e5d157121e416c4c7817706f641ea8e1c17f0769455e8ab89c70aea472c4af9541125e470c4e591d326c225e28f1d19d12f1472e8ab90df138d470e8ab9547138d455e1f28c83138a416c4c784c107ce14cc8ab89cb240229cc09e895f125e0dfc92f8fdf0a8a212483692a71369455e82d898f22ae257c8b9c2c918ad455e1f28c83138a145482d898f07024b1a89dc587030a49aa899c33b0399136e29384daa1cf16042959390a0b713644e29069138e0cfc899897920ba272c82d892f211e439c4af505ba26625e419f80130b7a16c41c88a57262a0f443bc82a704de07343299003a006416a899c4d9138a41a44e385670a2a0cfc3969133125e0e5c4af913b13961bbc1c38893136a11fc642849118d2272289dc76f073e0f52899c34d20d2271c19f85c1004a05dc899935d139644ec4af82d5070a455c6578a0707b5455e83d890ea27741a44e3935d139644cc19f839907a944ce3b7877b13964d744e350678df23f362c38149272137261a48fcc903f146c89d408b811603ea3eec37b1799162e3fd87dc899b173421184c682a3146425b86490ae21124242857b08c21a1c20583ed2346222422a90670cba198c40d881f103a1814303869102ba205c41988490b1611b421484cd017a05440a986d510721b9c8998a4d09562d5415483431b9144ce8998b590a56472a899c52b0eda1c62444c40b07da2222715c04d039920ee2bd8449107638aa88bd43909c2465a865d12921950ace15993b6a1f7198c3b950f783d23d1a81cc6f9066e40e2872c6f90c460cdc39047718766454a2cdc7710b35136e09484da8a2f159c28d848d277e145a843d29b210d1fae09c87eb29f143563b5941aa0970e048db831f222d40e6295877729ad3fb619993a29faf12143248727299a198c3b988849c57206c22d4e1b8aea4022703c0dd22ad377613e827b2629350e87d875299e30cac8734ca182921be48e148078a56201c2518621212215cc9414c6587624f72432c3ed1cad211670782031bd9210e0858d4290130abca87436d847e0db209dcc6505d5020e04790f70106059409d92ec8fc300c4872479f803600940a693908f373be40ff8eec8f33239c681479382464e9a391c6f50ece49543b146cf8dea412c67846a580e244ca31ecded03fe383a317c1771fd9182602784008bdf4354946421f8bba1a94329407580aa108c03a92bb0c2107562e7841f0d1e0fcca458608801b3f5c006864720b5029e2f091e880ef028c231879f047501462fa81f72665003610f800d00a2092412986470652395c7198e4b0bde406c65081e50446083c66d8e5b1c1a17d402b80a71cb21094a86885d10ca1f3c3cc81d505ee391416d8de102a600b403b40a7809203b48fe80bb0c7a15dc0538192843f0034028824904a63f5c323905b1cae)) (q (ReplayFast.packedGroup 6 0xe5c4b448fb8a2a3fe2414c6631f3d0be672a8e1f1c8d05364e78ca1134901ee03d88fb029a23e417c882911722244476851d2786246c479414d80f623ec0a685bd0b6219641b98afb138505363b7839d214101ee47d814d11ae266417c814d1326262c2b48891089225244c384871052241c2bd872d131e24940bb9131109201ec4a5498f92921bd44c7814d131622444c38829120e265c0a8894b89b226424a4c829029a241c17c89930a3a224465089971237122ca4e48fb90520be40a6872f11f6264c48388d70a3a246c49290e312ae1bbc1c389931122262c2b492c9132e328464289489263211c9eb491b9052053447d890705f229a44c948fb9122004c01280210036246c49888fb1352252c893891d055a0ccc1ec87790ad624d48f3892c935323341cb88c09297004c012802100360e6c1ca891c91f7246c47d8931129623044d48779067e20224d4c91b11f624c44a588c107364c5405e889111e6122c331922f12f31364019494b8a3a22441c386ef0e5e449c4968483129315a4449493192360be447691271265246e47d81770266246c8c282f914d2259a48dc33311f60be453493a311d923ee3a588290b7a16dc45c82ad12361a143bc912711f6474c9208900923720a448d890123a6449c47d491b855a20a44488333072a246c33189170ef20f6248dc82923b623ec1c482f912260e5439787531f8e225c3bc906d2936245a472c6f50ede4aaa462cc891acd20a648d88c51052048c1a4834d004a170417982d502ca4df4174482992360d241a680250b82231417982d5105214cc00985bd004216dc2d8801b196a2394342953f0a1e04f438f80df21de048c1748a07039a16f4010821325e523963bc88e529e1246e414814d11ad243e90f912e918b20a40a688d71052231448740938126189c64e490f921e20a44668349028245f2487c829119a004c2d88c57039a2bd2462c395119920a617c814d112237244c5899307ca320c4c88515096e1cb4a3181772a82249217cc14d069a22442de85b70b62160417c8c5720d2235c2ce898b132e1944324954709d226643428925076a0e243318fc285f3053417c9069069a13a449242f9829a224417c90690af605dc224890710521ee429591eb12962662414c72d07ca01ec251d25113210be60a690691315053617c852b0b0223142518177029a224448d882912021e7c37a90d1123120a648683710b7a16c422485711052245c3288fd71c9a192448c88850eda32fc91c482991720dec0bb890f02620dc4009801b0eee055481c84a9121623f404d8481105241441038d4692370be4448891b06e2160462b83e5186a320caa3877712c605b44b6856f1fae257248dc2f90b02315c46284a302ee0edc1a68c352a8e0ed448d90d11221246e61a877706e20dec2de85b10c96194c7ce49118eda1ddc4ef42f985f2053448988c5094645cc4b3813902ee0dec1b89051063a253490388ec918b0be40a6834d2a82244c274c52b0b0e13042ba817920e21db465844db8ade5332251c89105f224cc0a688fb094624d400d8021002600942c08c57123a0de41db834d0b7a16dcaa389370d0a0ed43318e6889471ddc61a42f99122128c274872d0ad60be426d837b02ee4274462813922e625b226dc2f900260094010801b122224dc423908b225e45cc48e42f9a40204c41f384c10a6629cc37a856b06e21cb42bd83e500260094010801b118a24741bc8911108e212442987f502ba41b44028747214e0f0c1e086d506360c74a7f891b0ed6136c1a58935126224ac34684b70a2a102c93e88390a860be41ab49118ad64c7c2c8892b08fe31cc46048c58ad60dc4396837b02ee41ac41488a58f721fdc836867ba88e0d62274c4a3029a224447d81770e5a0dc42b5812d12321bd433d884709d240547f089008cf74c7c452859089d30ebc33d44a3829a2244274856b09461bd426c8911118a2124836949b131e245a462d31f24c22296485847f091631a448b47f9890653dc39dc84726dd13a60a6834d112216f42e0872d0ad61cecaa0891906fa05e4a8285771222243428a848308924f5c9478893108e240427683ad02ba34ba251c13d240105562518c68829b055444888c513520df41b8872d2a6a053437c84e912f20c6c19188a502ee1fe464b950320f60af44428663129a075c18a89d909b213f431189cd12921c7a452c97906460c6c39683712a6a05341be83dd114a24cc48d851d287243b483188471096214c27886ed0dd21b5484588170dee20148068753138a0f0c4958665126a0a6c21481d70c4652024bcc37d06e21cb49ca83c120f224cc40184e1298513a6260834d02aa16044488575196205c429588c513520dc4396857b12f211242b88fd709d2267c49a44e986fa4a2c27487a292f313041a681550b0222442ba8cb102e223144d48979125a4e54a8183230cc6272426c89ce829b004c01280210036053448e86e726b525e62b7892d272a25e419189c1139340e44a349a9926e0dec85a8177272a41ec3dc831f0646276c836896d12a240e44ef8e4d138523162e08155069a16f439d8371112254142b285750aee23144ed89d11386495c4b690670a5e27244d9844b212e48440a991d8918b05542e0834d0b7a1ceca8285770aea0dc439683e506fa23144e689bf2a6a259c833852f1352) (ReplayFast.packedGroup 6 0x3f844a98c57283e240c39281330ff21d040cf84bb097a1764060943e87b3057437a857b073a1dbc47287631f8a4ae4392819d09c90e4609680090126068c37a889109060f941f3905d29ba197432483910a6651dc29a8301130e1a7404791c487231924241856907ca0f9c2c894770a6a211c42586a10d3a057437b860523f213bc26f8301120e261c297844100da02440ad820912850c0624182958a6a536a049c1a31122053403d898120ba265c24185690b22214c40286f50b0a0ea4a6e905f0cba51dc4d5852f0126441c3cf40938a5e0f9426083e70b6e006c539808f012605b4220894f03c60dfc389831d1dee503469641a39122053403d85bd0b6e1a140d1898113be0a544cb83011b92245a180c295132e120c2b4857b0a3a04cc8988847202a422c7f6816d07163f6c37781a50a7e151494c8838852b120c2b483830b2246f442394eb236e02f40b69173122e10ac4a782a9280d068e0d185b10b7a19542c4877d0c923a1a0d1d30f0c9a224424185690b22212440e844908b60ab472e825d1c79053603d8923125a22440a681a329c624da0d1c9d1126905360a685bd0b6e24d4448892d0cba1a142c286f511be120c1f283e728ee14d4495869d0a5e18143cf808f0881053649a8891125a120c03d8923029a24940d1865d0a6a4e3a0d1c3a50ead053649a889100f6248c82e8756801304b403d889100260094010801b19420534004892d124624ac639851b126e0ac49eb884710920574845906d241202f40d1891d07420a5c54f8a691249068e639893703464b9449241a385620e3c57d406f931637244864009912201ec0968ca1190a05341ec857b052a264463981a30012261c4c5899912ae102c28d813907161bbc9eb8847202a20e429f9170801304b46508c8500f622442bd83dd00de270c45889b312da15a4205851b02720dfc2c68847109640543f4815d0dee21b48b880c1017e14fc0b982b110721bac1808919296e0c7c946815b005a1e0400487cd0f124d0c16282fe860326cc28d89c30ad21634424881d108e05741f28c830896115c03691d880df04b46508c850d0e224403783011336256c2b494de86030e0c6508c85263a211c84591b712ba2404158830109e2465a180c5330ad24c74424881d108e057480a851b1122102c2bd83e5098216dc0d0853f190620e44b186e707da145c627841908ad01be1c186650cce0f7428e8133297630cca5f94bd0b262574454895b113a211c424884b089215a420593a129d6418440e88170dd203040b9842900e201ba0d1cc7319421a1c0d1851d02660c0423388a70b26211c23494ea80df0e44037842707de52c2453c9c313664f5c2058847202a05744368469817a50aa233c13308ce270c4d989510ad201c41918fd888cf04cc28e83dd0cce19941c18c330b2621a4a5f94bd108e2124425889d29d6418440e88172742030405f846908ce14e40b986e90856251c4a288a7072210a4037883f07de109a215c3231ffd0c06099851d029e004c2d8801b130e262c205856927ae211c425901502ba205c158886d017a50ac4a1809b039a01c42158fd90412080c67541a38346435c48341a398e6328400985b1003645cc4858919263a0e0c42381a305620e8405e940711fa026c0e6829d24523d7c7ad86c106012646650897712ea25c42b4851b27ae211c424884b211641b440b86f7056226444c186670cca49c44a98c6922e6240a634c3830a3622ac34383dd02664e84374842900da01c44a081d7066e32324c8d4ab18a10a569e1877919420a549e98974852b15ec205851b132225dc4c193d7108e40540ae9209017a37244818133052a0ddc1ca913d12a614fc3778838852b0ae42de829487b3328465f8c731ace31a415c87791a8e102c28d9477071e0f64486943902660e3c423901502ba34bc4364d478ef20ae4650899b0ad20e3c1ec890b2262211c0ae92b91a5f02f457d4c6998d2266c4d989870ad234bc2c84c69a8ee31a46a3898a9acf32846b3414d9942321403d88910cba32fc0a68d67925a51dc495414d994205344cd865d190a01ec6348d471322262a6a3d31d1a5f4a6c423414d99423214448814d13231de49e9414d89b219746508687132234bc0ae884727ae498428d814c9a5f197465086872426053433b9087136526464c38991242647ec9304cbf92ee25d464ec51b242605744984c738dea1daca7a4c6992ee450c4e14a078ad2112498c87730e9e211c270858c91bf1924496475793a224da1c8d1ad0b9e172c22a412d80f6237c4688a0711e604b43bc875707224ee23abc8df1122120c2b4909f11be281c479812d1122120c03d88d120ba23e446087790ad231a432e8c73119a1bbc1c591710a8a498c3ab8349113a22e485c913098e7120c93f947711b531a6157807b11a20e3c00d802101be2bee14b8a698ef216dc00d9263296a0d1c0f1412d9122120c03d88d111ae29a4460936f109241b40968af58a8a4a9a096c12d228623e2534c07b11a222444d488f911ae120c2b48591108e422c972907d1199281e44888df090616242de85b10d0e12c432886491cf127462b49358939f198c377874e91cb197433188e513052726303842a87b30d241ec49a98dea1dac8e849a58d7a39f2418c8312999263e0a481ac92d33cb47ac82491f75252e1d891be9293))) (q (q (ReplayFast.packedGroup 6 0x1a160a480cf035d198624f91aa8cbf0e9c90742c38e5e0df41e090790586200a328c3432625193631c87c48c670c943f987d08aab12fc27f84f50aaa0ffc02284428c0317dc3d645d98fb21f8c6aa45b7808a15522c6c1eb26c915962f290368a7f14fc637825318bd14fe132824b191d125622884948a7b17dc9a38517a8f219aa039c60100e513c62108453142e189452944ef89de13c428b825f0492360228bcd85048a367a278c4ef04c2091c12e8f2a89df13bc2788d7d04a63622278c26904aa3c22277cd8f1e1e09447aa44e9a9d6211a263c50b0ebe11d21b0c3c5209a1d4a1afc36106bd12562638421101a20b424a44e5870646f2185c50f0615137e1d58ff0807300e4a8444d78eee201a263c5d52a4d130637a87da856b1de415a44bd8ad223ea10fc633043d12ee19e879289471db489a446f8bb2131a234c04329f9113665d8008816302c42264467a4ca454222bca6f20fd112e2be853c88531de464c44278ae252a220cc56d23450fc628e912287df024496c43dd80fe44021ecc3831fcd0e6e0bb856b06e251ea1c8c1e1062d0b4e39b82d2860315dc20342c980961914969923c857337a47bd42958bb2216a0fdc1fb052a3fbc10482071a090a560fd8d011dda082c77c41fb83f60a540f881f31a610a560fd8d1b03f23d1a0fdc1ef03ee07d469141a583f60694a7d81ef03ee3aba0fdc2950f3607ec1018ef0852b3a4474782091d2906960f381ed21ed065e2418a6c82ab3a040aa868d0d2239fa0aace3d0d1238ea0a8ce891b72118c73e413d9d1239f43458e86825b1a0c43e410187661a0c06e914f10fa1d6492940c189160a5205fc013004202ec654407b830a06ac86c8ff080df135417384d6806f04f49584009801241a4037807b006e248c004852b1122249470d8935017e24dc331892f0e4a461c23f892d0ee622149534037806e03040968101017e2662096c0090aea00dc0048891020204b43bb899711ae16040a88c57201e255c4c39331131505461f284a3120e4b5c4c38151131504b69ab8008820341a400440c1806e002403d906912e100de004807b018200dc43a8982806f030400480371122040405f88f9231212940cb868707ca112c9878cc31ce504062c08c5707ca004c00d8911208624644ef81552072270c4d989510136120403888f90952402c2258d448183030400480370b02315c03d88910026006c08089031302055481c897712ea250404d848100e223442548cde8203002401b8383074214ac4cf930f1986399a060c38311225394049c7fd289500de004807b1122004c0128021003600dc4a98093275e02fc4b683830cc61c9c3a9889720da4a9c4ae40bfaa3a0022049c59d119900de004806f00f600dc049898306fe160426092e5113a414c2ba8cb102e245c2049c52b0b021bd43b68c350f3d00de004951d001214ac2c0806f07ca00dca17879f12320c7c26c88f925ae41c42ce930f1986112c3838f8c806f0024a1792e5113e201444e905311321bdc44b906d0e4e0dfc09c889107ba3f6c0d285390a7e05d40608037114222e426c8033063e14643f583c5246e4a340ad840b03e21e5201bc0090a56461c2548cc328450026004807b12fe024c4ed83a9001201ec4bf809313b641744c986f500de24cc44891cf245a1dac32e89d90e6a161445783dd07d213040bf8563137e330c2b28577089212141ba89cd271e21bc438887702ba207483692b922ee116ca1992a72756030405f84ef081a00dc1f885450e521cac265883f285a0402049c00900de24cc03d897f0b7a00842db85b100361d2c096899305920c044ec86850722024c1cd80df264626fc32883330c92259c1c58fc2812727642de85b10572259c1c589bf0ca2024a1cdcdd70716259c1998ed111d90e46004812d132601ec1c7897e86030024096899300f625fc1c78009025a264c3bc92f111d90b26004812d132601ec4bf806f1122008400d865d0cc627643bc838f14d20abc97880df052d0ae64ec85bd0b6202f447682ad280e194c4a6864b053e3dd2096c00900de01ec4bf812d05920b1c1988c5712260e848ce939306c644ec4a6412d9266259c39391b7110a4a9c4df406f801204b415c806f0a56419c03d889111a2233489688f90602386c4794301a5ca226c43986630aea165c23f9436857301bc15c906911ad0ae6004812d80de23b2049c6491f8501be037915909d101be03d800922b225fa004c12d001201bc04941a38dee4a32049d15900f61dc44c1406f912204b4004806f0ad201ec0d182b90126198c4c08ca112ea4c7c423908b23b64b944a94093890615a4224931901261d541c0895320ce14bca3b89748573224403d848312e20ae43938a068573161c26085b70cba198c4c0839b05721de406792b310120a5c28783470615068e09691590011053623794d28127120c2b484e109da16348fd917680df01ec8ac8976801304b44488009029a024c4e0848b0346270c180898b00de211c8db8fed12b901be2c9851d00dd0c0624594e50e75068e44889c1091601ec4bb86f520ba53744c5865d0529024e0968009029a01ec44881a301260e442de85b10ca21924241856908921644a6a8847109220748368455006e0f644b883010cba197c3308af5090611242b485911092207422a906d108e4054455858507ba) (ReplayFast.packedGroup 6 0x398240cce591032336c2108e569033395c6f0846f1cc11ed686183ab0a1e46d23d9ce091c7607e466b41d58be607523adc3310ed61c6c30a861910b2431c8e04749a0de50e2391c683001242ba37ed0c724091a86870911328fd1a7e0ed90c68a77124435044c1863e1ecc94644b18c921a7a238c3310e9110a648380710f6a2062189c6fd06250db6800836d0b8d0fe64429064873f4eb425843958aba157c1b3438d872a0e32090c37d06e204821ccc75b1cbd0e1e2f185ed0e3d0cd63b591ce81cf11f400440938dea1da2041c50f09fa0d0c311871e80f70e0428e83c100f654d201bc0831772039c19a8b27006e4ed45664037806e30740418bb9066a2c9c1cb8b91070e1bbc04981a918310cd60418bb9006e3074049935d1831020e0418bdd066a2c9c1cc90cd15990e660498c19066a2c9c83e8b91006e30741c086ef0351020e1cc8acd030e14cc19f8093183226f44dc839f108e50e49b7851b08fe2fec2148c1b0916304c01980c9081e43d4041843c873f0e6456692dd164e00dc60e91b70a750e6619f8037183a024c60c851d073e211c8458399164e061483e8a5717221de460d8727139e4ab4609439f812650e460c4399806e30740498c1919e252ec5c8407b8a6e51d201bc037164e11c45ee807b20ba2ee203dc373006e2c9c2388bdd00f62b3465a876f137a26e4260872307322e4465786d5012630642b591f70f7241b4966407b806e2c9c2388bdd067e024c60c856b02ee26f44dc907b25960ddc424916b20da438460d4037806e2ee403d80e790562f7203dc07b28ca00ca03dc9bd13720e7c0bc81ab2542432201bc3ab00f62f741ba80368127039c9ab877517ba024c593912d1135039e9ab80e70ef62f72073cc1d07f2039a44dcbb910570dc401b47878daa429a29dccf11721024e049906917b900de19a8b27006e30743b88032806f00dc5c88727066a2c9ca9a9541159914b60a083391e950cd62968b9108e20cd2296c093183211c460e838329761bbc5668123068a43b428d8bfb243a00ca238c4711836024c60c852d17220dfc29d954b177114ee37a8093183211c460d853b29b914b60498c1908e2306c2968bb9074a14ee32e86830182304a296c093183211c460d837b02ee0e6c83d82a30a5a2b32238c471159a26e44de886a88e3024c60c851d08e24054423943888e342d423840938126306c3bb90eb006514b69b18b628127024c43a8c1c812700dc5c88383236e024a238d14317710cd660e80378a762ee41be8471006e2b340198b27226e14b460c833516c60a8c2ce8c1a8a7714ec2968c188a7743a4593837507420e0c72a452d936e26ec2b5852d164e0e0c9278bb906ea41cc09086d521f22b32296c037177245340194037875a0df42388acd006e00ca238c033137626dc1b8812118321cbc8ed8b27226e4454945817705360c8c3fb950306b22d8c32e82392072075c1498c1b01a6198c60940db87420cc49e287cb2776036c85440e78aea14ac8048597183600cc393849f1826198c0738b2707060dd46a143f9806616741508c1a82431c9c2b5851d20c650e4876884710921ba4376908b20da1d4ca6685d30c5a04820c1d089063e44e2073c9bd137214ec44e90b901ce30643c39439159a146c0c18bfa81cf26f44dc83f9159a14b4073954287f30fe460992d717f6102c29d889b10561c9c28f847108fe46223c3c53b113a42e4a47453b8e4e4b943a98b9106ee54ea238c46b08e214ec05e87871fe605245c849119222244c76382691add244e13282671b3924466d38edf04c63ed2037d02900dd2436878853b0f0d1dce33187270ae2192422487731036221465e490b87122712483c51f00e22722481d14b19dd24060f68ef491fb350476782051f7123ee07c803f01ed23961d3867925a9237e28e904e916315441b5428b851608d2457c33b25f522a60f988a89157015c2fa92be91530a949a04075806201d2059c54d0aa202ca453c4230055228645088a70496095c70b48a79be209146f748a19bea38741218e3291234f4444894171eb1224694882451d6521f61f383e908ea002243bca1b10ee21f4122825f1d4921f675882531d3521de50d92a304ca374a438c227270921b6166903490cf0f9c1f480090942479242dd3f71549211601e85db26c920fe41f8eb51e26090c7a1483f907e3c1c12b8e9c907f092c1228ea880ef18c403b482d854a18022a9c6790012154a40ac57b2821203670a8e42901300347284445a41a1112403c48f07da11623fcc00d1c4d1faea8385628fc7140c28083128fb7112420c46ff9cfe39cc20f8e7886d305fc1b4467f8cfe1bfca6e47d98fb2211470547d98fb2393c0f48dfc8fb307b40fb8df28e570ba448f8193002e2c2a1aaca1f0922285a17cc2f906aa1cac1a88e188fa31bd43b147cb858e077c18744c3859e130a3cdc52b0b2d1e562b58e4d092248823c9c4cb0e811e261e187fd10061e0684590b9222d1d7e0bb837b10ce0f023acc52f0dea1dac8ae402b83f200ac3e547578a8615148dd845a885b205421647318e621ccc85790808e570d5472246df8bea174483b45258e56340a26ac52509aa1b7c38c45e182ee513a2efcff70e8113562f085df09a91d562e5862d23e2182a39dc6f50a5648cc2ef87208e571cac77f42338bd208ca395c2051d25)) (q (ReplayFast.packedGroup 6 0x28f651e92cc9a771dac7fd43b18762263a69cc3af290d34de1d991df216534c60068e869a5f1a0ca0c4d2d9e0a07ac6a7488387da15b44414d2b8642500a68dd14708b534161908a2487e700b41f948838816220a34fcde51cea3a2a27dc69f09f533661d7873087b32bf41ec43ad82920eb2643c56f190d1a8666c86a09a0304bc0194cd98ade00ca4ddc64b1375222e393875290671cbc1ac467b8f96325c4ad88850fee19ea418c83125c920565bd8321169d15060bb8814883315c49428419106615044458746997f221487049cb8afa272a65ec15319ad2c6666b8e3b040a37c21ecc3d916322e1265dca5107130e244ff43d987b232ea0b7c16f23d532ee9958aee910f4a1420c88330a82222c95347bd8c960a84a2587bd0a72221a65ad0c1006532c600693ea995f444ca2549bf870626fa650cc4119c532661bb80dd26290eb61d691c68f9704cc3e54389871228d2647ccd71c6e108c71d4c8d8afa1bbc8e692e4990f15c401b48258ade2092642c575232a165a641c56f299131fe0068ce280ef015403b4c778922291a634cc87112124ce2b4893298bf2fec62f45b58b5616d20cbc19714e9308e60d8bde8b6b16d432c4c1b983612342418bd0982f13e42859320981b305c6068c1f0902308a62fcfad1a72108c7d149dba64a276a62ec0450875315e04e91550a5e018421d418182860602627c179238524be1f383e9125d1b7e02c86de983b005493c44c788ea131c20a907498372f542408be6849b3b1c6ce824d1e51145e6b88d5a890f18b424385168fc3143ca4842a5854a51aa3c2c4230f0a1f8202ec05d20b1306688292de81cf17041f4872301cd304e074803f2105239e7898f85049e3ad23ccc8e70f323bd2473cc1303d6239c75a4c1399de07a46954bfb97f6304a60ac6dd12d9304e7d284251a6d2fee20f84211a752e465c88fb497bb33bc69e824f1a192bee57d8fae97732ee47638cef041a3ad25dccbb90402080c69d4bb99f0608146954b2785c2063a292cb270a492e46763824f1e512c9e59381ed03f233ba5b1cdbd049e370a593cec71a7607ac77f4b0b83d614f257dcf27049e3b12566c42312b91d96327803680df1484037431583722bea0d7d1991fe5037e8cc81ae815b010c62e4065912a0c52031c0ad01be018c03246d38da6541c3b244fb89f213ec3019074943328644f7807114a91c5e316853c80c7018c06f470983be2b322fec5fd0e2e1c22405c25b1f690c3602f803f01d60c323f5cdf50c1b096c72e40e787ce039a201c41b080510de211843686bf0d7c3f545178bee145c9a945f5837a4004a8343f382a604420b0c03f01d205820e9c2671b4100062fa860d10ba217c3e7880b03a600041f94afb8bda154a0b1c163260d2b5e0f881d2886710cc8144acf860240c221bc0310b9e10c69b592bb26950c360b08099086210dc1864197832e2992566d3c5004d2a7e1358f00951f1a249a44a7392ba3c02537c5e3044617ee0e6804d031d08a62fd8229228929b65368491274915362a6944c94db29942498a5294d3179c8f447098e12019a52bc3ed1429292e7d58d411e02044c7dc4a1b8cea31ca503d2ff21e5277ea8b8fb885bf519416f49dba64e30042478c1493b3123c53149cd83d63c024e4ca3700e228424e2cacf15ae2b124e1c2dd0629270644293bc8f9705dc3e549bf86fa27f24dec571299926464c889e89377193c59447dd937a26ec3ee8bf6937b2c5c598837d161126ee1c18389175126e62e58dac936f16b40e2490b801a3a0a40ac72f102a225c48549b3801a397212cc2591be926ae6c98eb5049a3c4a3c7ce5d0f1e37d24cfcd931d6a099c7c2499b8c96193c60f477f83e23a62381c5af0efd0e4638183909333192c3278ad0932f192c3278be0932735a494f94572049264650980711489262ea498ba2930f0f3c731490d8912147c377890c8ee712143b9490d8cc6102c486465f830a197a334c5f703a651e433449839c1607ac6f94981854229e21cdc37b073525fe2b88fd692cf1dac4b3429580760a524bbc87d255d194637086508a5b1be429648e581ba239224ac031092925d63478c7e8617140c1854919850a4aa239bc3e71231130e39b84c28d0b0eb434245658d4e159239dc76d0e7525c6025917e92db19c433686750012171a117c22f205503f6a3080fc901f106c4074535891614d2367c76b0d9d259e43e905692c71424525495d8ba24cda4adc389251514f6231853c92af0ebc8a04953859a46020b7c16f12150db61b6857a923316c42e0891892a30f9c1f480e68e631cc484947cb86f61ef21b6c4e70ea10b4e1d0910d05a507760a581dd06290b4e16983a127261f2c0f0818906d9253e63b845486db0b1c9c983a103760db24a6c071064633624a3d0c5128b1c8ca6e41838702060a4a1c67518a12506191940e926f1be4198871e926b12fca2b902e92671234a5b492f88ee002229dc6490a7524b603891d892570024967457b8af6486a489c91305d52496246912492471bcc99d491d87020e0c57c49198aa60fa493a80088f1f099c6ad46678cca199c3c74917863e0c74547407b863e01ea489d11f05d1241e3318b96845f06ec0dc822e904b209426844c18a32130244dce6d1c8511161d98859258600242224859876604b406e850f035920ae6f08e570996) (ReplayFast.packedGroup 6 0x122c53143e994d6297a1f3cf0d1b06097479443e5801a39e21a4ccab0eae20ea1a3c56b0f7a0a84271851286671cd4645432b8026038c0768c84856706f40dc929e8347068c44c428d8aea4b0213ec10d28e1039e00481bd24ed02fe1318ea2812f48ac86589f10399009628e813306fe0c7ca5e815a80430dcc51e401b86560b52009c17923c1002605f85bd0b621954004809704fa02fc2e280e719861df47434009812e0ab400d80250042004c1998aeb012e11342e2892b125e03ac00483e707d211f489380bf0b7a16c432a8583086a21dc0e68347240e0acc9d1828d07c90cce04b91270012160c768838f06920ccc1eb87150e0e1e7a226c0bf012e16f42d886550012004c1f480250b8a008400d84ef15d646c44958ed101e20d1c0b1c163031d0f9611a87110e0a1e7a13ec44d012d02fe4338097817e025c004822311d902fe04b80bf0fa60f9446b827d0e6e23021f2c8f9012e02fc3e980090b8217142d8876b128625b439a876706ee235c468925712d6233463288c084fb14741c194bf186622743a9865d10fa254423f80bd09d2164a05fc0bf1171088e2ba849c812f16f42d886530fa6235c3e98cb704fa16c4009879d039a1bc405f8009003612d424b809715ae088c1f28cc306ea34f47d38fb50846236a56bccc31c7912d665b87d304fa544c00985b10f3a073437883e5004a1714010801b096a189c8fa8ca309de2bac4a28cc30efa3dda4b4c28909dd23ce7bb8f59109f099475947d38fa632dc00985bd0b620a9c0e686590f391f4e8348009002600942e2802100361f4c05d84ef15d64964970833f03c235ec68447d38b7a16c432c427d925e21f4144827d09dd1e764628d2b1ad11e2e1ba94ee8de323cc15088d68dd7192c0b64435886a25a478882531eed111616a82ec881b24ac07843a58dc20e1c1784305874242a2162c84f287106de19b83af03ae4084380832d0ca20aa41d282cb228106ce0238444821f06cc0db82fe821b0154086802d096e04d4087878b0f3a1f4c02a87e901860b1441c8305081a2b5a162c7e70fa61bac37882c515ae0bfa70cc4a729711e4e22c92230f251396272838307810c4619883a106220eea169c331058e0bac1d082d327de0e1a6c0c1c91b01177e28a85670bbd385619f8ed09bdf4b0c6c793149bd351948038149278a456a609cc130a4d0e661cc8e62982b0bc49be893689f71dac7fd8c7309f630526f2c3430c3e492a6cfc3710f95352685482c70662443a3afc56b06e21d7a34dc3431b3d144614d869b194910d64b4824504be3cfa217c42f086a144269cd5331a723b8c1298ea69a73092c1328f3e95973c0c0f58d488d2b1a547b38f6f0d163dc234acacb0d2a1a3c7ba4acb95963da2652cca50d261a647e9469b8d221a6c7e74c239a72308a6ddc2531b7535466a8826504c6358a6a8cd5104d237fa3f5c3cf0fd637266e482572a4137266f8825f1bfd35c61348f769a97355c6ad82571aa11fae3f589868e473f441348fb2874b1c8c1d245179ae24bd428b4d2b84e209bc4a84a6d8a3e34aa437c4850bfa198c437869c820b003c012810500c924ae069892a93b329b452c89d914e9185e30b94d09a1323b446688f9118200cc3bf93889087443438494888f07201c4219284821f043c08687828bbf19242ef92e699a70bc408282ea96333b847c982011a951dfe2b48567006d1b8e72c869b1cb507f658c81fd19a2082c6fe45278dc6149ca8c877e8dc7149c67d81e71a11149e69495191d650fc628c84d086974e6c1f8434183e6334a0fecb1903fe07f467041298252149c37193711b920d04287834a9b930bc46e482ec9baf1474099915f2595374e28e8133299e4b2a073c00901a6039a6e4c2db256d370e1c894e89b7309847a8438d82820e32073c5b101cd36b609381650086010417841e1871e0cfc8b390a903c20a0c82a8281047e25448564da7837e06e44894d818dc20bc269cd4a51489304e3898850981b06fc8944acb8d123daa487c90f02d92a3e54784911b012a3e568848b1595276e1588d6886270b2c1894987930e38ca1d2c3a51a7117f624290fa871326fc1c4430d84360c3210ec21d0bf91d562f98754910724bc8b445738902220a29ac9db181901be2b9806e886f082c21b45098b962a3a115c6630a69086610c8c12815b084c056416184560582185c50906151cde2e287368e5703ac070892f017202dc0d744d7a1fe1caa233c4d708cd10a628f842888af254422b48ab83f222aa3abc5390ead1d5634487549b3f130c61e871e9b1f0374004920c8e731ce49224d89a53e117c6b44d858c0a45826c0c48315a935f619f83d09acf392c72a82fb1c1914de1c1853691f700347334855891a2912272c38309c9022e846912e80b7129c158808b00b5105e250885501a64e1c47d84170135355631691ac9a8f1de47fd4c938a2a00ca3c0c8850f02223a045c4a7011519ee0bb83830e4e19ea29bc3c309cb1ff42729015211614e429b8c928f5f3f7c56c475d81a6501237dcadb240e29d227dc3430dc249721abc76b0dea0d0c69d862321561b8490586fb0eba13ea09bc35709c604dc3d78a3c9a8b14549af49458dea251436e89469a87132c71b4d2f8ace192ca4a8fde8e9315ac3a44a3d8ad628f23adc76b06621c043ad911b26f5336666c8d2f0011))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3552259c4b30a223d741228f2e8a23097c52f44b39f3a3c8c1248f4c889f17a481b43878d464c2c2c9436d8d2a144434b8ca486bf188c36543498d721af438d43038b9e107c2f9948c85ff12cc7cd40c981922aec1ba865713323972064c2ff155a0dcc0648adf0cae26643b78fba85ff032482e8ade81a30e1c37082ea81931d2c0d380d11506032455d817315a20b7e1c181b78e4e1e0495341a78b120b020a4c28d05fe004a068c0d1155a45644fa40d1836e05e406881a7029205b4897889d21724d443d740d195a206dc2b4817901a2477448740d1a5de034454741b78e960b02064c1b7019205b44a48a830ad6245492781e1155903264fa81b713322b442b58727122a0c0c547848d158e14bc06491271506436c44b906d09b20cfca3293bd0e8250a455686d501020b7c01382cd05d90c0e0db8303224e2a0a181c6ef0ad61c9c1c588930a2a136456c400986621be416382ed05d6013400442c1836e05cc29581a3058215d496b918708fe127c181899517ee2f845eb8be9038e15c42248727162e0d248f092df031e05c43ee810b06da20bc94284d917dd0d263938be10ae202d405c8997084e206c410908b111a436c9de874102da2ea436a86f900110c0e0d1852b230e127c23f830315be2b4456a872706be15c41c1844f016a195c1ba89990691113e56885710e4e14ac8c3849f15aa15d48f092df02e22ab41b689c086070c0c61083658cae193ca10430383460c0c1afc57d0a56461c24f85750e4e0d7c00991e125be2cac5948171161211241b8836486db422c1b643658ae2195c32792a71956151a1afc49f08fe02d407681dd10762cac594864f0ae24a9c2248d1a860714ac8c3849f25ae15d42c0838328ca13642008303032a195c05b80ed265e0dd40588c4906be3952181cc870e4e04cc1c1857d02e205fc0d083650f72139c83687a30bf20dc41818e57299a113c01b45f9978211245de42c182e606dc33d81bf837e06e4091834505d1068e477867b14f217e426c80330aea293c295879b0b3251140d1816d06620e848ce82c10775068e08589f50a32068c97245f994f223bc5278a410e5e0dc42fc816d0cf654d44fa467b963230d22fcc5f921be27d22fcca4f14f21364019830321d2282a181c56f06e219ea17fc3a710f907760dc81bd21a621da0e3c83b002506de834817394ea05cc0db8fed02d906de53a8173036e0dcc70a8bc8836f266c0db8b2f183e05cc32b8fbb0ede30a49a689bc836f449c0b9cbf3036e51a45b582ff165e05cc4ea81c717920dec1b788ad15b601f415d91371e9a0ebc61441c782e60cc45f981b728d20e84854910727261df413583751eb106de37d81730df22fcc8ce8bc906de0bfc597817706f6075c19693c513aa1f2c85a829b0f721efc53a87f7113e06dc61486db0e5e20cc15e87530472077432e8293117224ac06381c71b110bfe0b981790d0a29d20b9c173165e0bfc5e483a722a629d217fc173165e05b45f989d506de29d43b88c29120244bc60f8c25112e15b4836899b299905ce0b68c6517e62b6c18f946717e62b6c18f813902e630a43778375272d05ce5f98c85053a05fc18f837f13a6275c39a83a906ce0af4aa6831f02720dfc3fe8801202a1fa437b9471227a0bfc181817502e617e402c84e1268a0564a04815a990b2fcc1bf904b18520ea49f886f529ba0dd41388f4c98cb29d44ea807d99520d1403e4c3d87424f92476c123074a0c4c4764b199952048c3be8575213254fc8f98561007e2332121cc3f163209141218c66963332541258c62803705fc0bd801a95d7011c8dc4ad7858e0baa535cd5704be358a52fc2531e1527c617385ed26f205924b1c18d27e925467d78ec504b63d4220bd46f082d0b4e6e48e5d1bea096c719400980120b4a497c0091bd1248e00492e89203002498b48438012210a06bc00901ad23e60048dc291db0024a74405b8012016a3adc0090eb50d5e00483568d37002434d44c78012131a384c0090e110b7e00482de91b7002497545f5801217d2032c00900c906be00481ae81bf002406f46fd80121bf246bc009124511c6004847081b7002406d46f380121bca32fc0090cbd1cc60048730833300240cc46cf80121b3a117c009045d2346004919880fb002403e48cd8012258a07ec00901f9059e004816691830024a2148b980124b1244ac009279121f6004904690d7002444a4867801230f20c4c0090311047e004811e818b0024062483b8012466a405c00910d51f4e00490ac8233002408c479f80123ff23cec0092001171e00485c6804f00240134783903a184c3c144bb867a002465484bb00f91e3e97d932e8eaf09a475e8e9703ea33da39bc2650e6e34cc0f48d068e6f08040f58efa8e3b0e1c71547118e22099466582011b2d1c466638d6503ea35aa378c6f11dbe092c79d46f184ca094c75146558caa080c48046559d2607dc75a46539632194c10182051a69194e8908ebe8b8b1714763880b1ea517162e2825704ca3dba2e2cedf04be3aba2e0c28501f116f613282691ad516c60b6864916f5160ea518a4c8a0f14cc38f44f789ee141c38e44e98d7a3afa271c20f270512d60e98ecf1ae609a477141d3896a074c7dd44b584ca098c6d4449d809a011c24bcd510f1d113672c82691abd0fa6327864b1779065e0cb8a6b07d2) (ReplayFast.packedGroup 6 0x2821a8c77917e50c9643d8e5a85ef1af4801421f965e364a101c24d1222080c1068cc7177209a467b42199f0a09546c942019a0e340c1298cfc8157399c1348d5c80070abc15680030ef602ac138826f03d311fc0cb900513b102ae15782ad054e07a450f80ab079a0f3c00681cf04320bdc28b82010442087c14c42018f322c644c1820109c507a632581e885ef0a9c11d421984761f620f4c3cf055e0ab415380ab00061dec17b8657039f39447088219039e07a49be8dfe85ef0d5450e42d980ba455211dc5e903a1000e612800283a301340e640599c4639641258dfa8007074400182a7079e1f6c6d681cd0bc6048c90a85068007074400180ab079a0f3c02c41f580ba025202cc2a7055a0abc02c804918c208649ea800c80b3063c24e82db039a0c3c2f181f500b2266419086ea83eb07d47284097848216b42dd80968433016472841f59c9609a46ac41cf9ca238440fa8ce280b338440fb8e7e809b0134024818e8007074405583cd079e0a6c1db80031366261c7068d6704e209bc1928e5f1b664da43f74003800620247288e0b04e209bc1348e531b62356402c8c611c9e1a244dc4003855a000c0e782fb05ee391c73382dd0e7e39aa0e7ce11001a09a49d98d5280070a9c1db83250fde1f3c3eb80031c2209a46a982d90e7e384a001c1cf0f5a000c02c85a10bee08643fc823b06a223ea10cc27104de36da0e8c0ab079a0f3c1db900304e209bc298865503a208646fb8e011b5637b417d8633268d08661db82651cce086470841d181560f341e783b71c1a359c0e88df48cab0f3c29880ab0caa0f3c05587d909fe125c15382ad0872027480182ad079e0e3232ac7990e6e138a27fcdfb1cf2099472c44c58a0613fc262865480d713e427e806a8a6337cc72882651c95138e6f681f519a10e3659593d484330bec0e8c1d1064902b66df8b6304ca1dd2055c2ad055e0f3c135827704ea309427180ad0432231459580bb01564eb41cf8197065f2bec197825304ca3a82197cf3704963b6a10cc27509c6309413b826b055a0abc1e6832f054e02b41e787db1b5a07342d58c2504d60ab410c40ad89c6309413a827704d60ab415783cd186a02b4197c9b3121623ec3fc8c7f065200346da835100ee01241f280bb01560e7a10cc219198a14c419782db071930d6612826b20051f8e674825319ed1dd66dd8dbe89c70f3c1e68c250eea09ac194858104d615d480182ad0ce606ec153804909c61e7c2d5819303c60b6c67887e3185346348dc42198432420c02188c4984b0abc32b4c21831e2e462f48e2a933f0814685487b90f638946b0824b25f637f22decf191f0609441258d9525f63aea126c5bd133d0076126801d04a22e4260fce9d1afe098c7894bf38cae400a5e4c87d05192e461258d6e8de31bc45c84bc1848a36322dec5bd1b2e098c75e4b6b84a636a2597cd7f049635aa388c26b137902fe3888798803b02fc6c1400f803a003c05d4b2b807e011c0b247579eb235c46c847118e221cdc3ab4495892a37fa58cccd50496334256fc6c50d6e35a256dc48322c52b663cf819295ab18849e045ef8a3a17bca474ad19cc63a1c1328e0494db0c8c3524967816e02e441ac0cf035d201e9428835100d250e0c99301032912261ba911c88eb250c2ae876b0cea259c23a8c17091129861bc8aac93e315a45304813919e22fc465932911c51a3e0998383078a43f43fe88010a8a422c37b923f0ea1170e2e1881286071a3c18149258a36249238ec2e10e39041600e8104930f261c725414b829630f23edc2e313e1120624087da91b70e846a447bd826a29b2291c3431b0104a61a2812887df06e40248a690176191429192fb0cae0fbc20985050aee17a432c8637097e18d43cf8562845f21b411744c786ea1ef2244c4c711b510a624484288277303409d44178562105a384c1bb0e110ffe1ff93fb242e35a24edc3ff27f6485c4ed4ac78d7e12d255dc37520f122c62a788b0955b0dc472a4a8f8b6606e42df865910ed2a0e94f86bd118923be4778d1e8cab01ac01342679d6a3e2436186bd17723e0c7c2865504ce31f46c948e791ce2a0c74e82651e352a0e12582531d7929d61ba8a5f86e628d24fac9f518c631bc12f8c6693eb27d412b8265193527d6656825b1929093e29f8c3f195a093c63349d7986e31ec4ae8ca693ab10fc21d91550a1601724e9cc7518de1cfc63348138fa6130a237cceb1a3e333c6938d230362107c409846e929325247b449c18256047401349bda61a19544de873703f2083474849bd8e6e4c3467681f719cd24564de89c1122a33aa4e0c25b04be33ba4decd2519ee095c69e494984ca3ab248ac2651a39243e12b8ed491df095c67948d79f46230612b8ed284b323046a5825d04b123066a58e3304c637c244ec63910ab177432c483b868a235a073c11d0256039a318cda304be362a051c631014608ea41bc375128120ce72c8d5f04c637ea3f4c41b0135114e22981d48fa300cc52283ed148d1b3e49586ce8f97215452647b98f721efe5268491149d1ee65ef8c7717c11ebe526848b149112567008df91b56334424a8dfa8df709bc13693148d9f075c15482928d471af435c910a8d2b1f942f386588d0b1c94460467b8dea48b22fcc76b0fa1164e41b855d1285151e33b86ce8213042401345118dda)) (q (ReplayFast.packedGroup 6 0x6744f9812513ee1bd41d480c083c303240b589e9033a27cc09289f70dea0ebc0f089e7018319eca70865d018227ba0f0c16b13d2067406489f30e5a0dc426c8d2f00650676092887513ed05ae0b5906913e505ae09289f720ba279c09289f7073a22d437a876f24b24f0c3b1873113de03242a7891b09aa324a092c12513d205ac1b989e7071e0cfc098416b82d6193c4f6416b82d622140ce89e7211644bc4f2812513d2325c1cb89e0833b05ac0ce89ef03c227cc2b5888f21722214845812513d21c9ca1c859109c2146c3a789eb0cba006c97782af15a90786092906913d106760b58885211604944f4838f0e4e22d41e980c903c2273c4f2416b8e4e529ca668743033a27ca092c0c313e6386c064816b13ca04944f0838306ea192c26c80330ade32bca66419d8ade32d20b5d2e5113e20141c080c313e6386ca2580c882630f5400183d0824b030c87489f28187030c0ce837502d604c41c19073036e1b540928033211e28a2098c13113f505ae19c853306221e040a0812309b205ac0198375190630521d1c55b00ba1e7a188d0d7137d06762b580c313c2493c4f384d90066423c18889e48187030caa089e502630e04963851512f1032e1b88e62818741f4179856b0e4e0014aa089e711660dc41be82c309b2418c3c0878900661b5c36c94a70a2a3f7c87688470dda422c3a9862d107a1fc414e8326800f0ddc6f740058196001c47b8131000a0f7c26c80330ace14547ef9271249e212446588cf0c262e6c87c40078196001445183df07c615ac40588dd11e227c43248491129d001600388cb000a23dc0658131116e1784467905d11aa0dd4a604007800a23dc0658131116e147425c83e30ad650e4423923907cd001606588b7076222dc1d18007000a0f5c06187a10ff602f409880cb0b1215e42d385a507be12e41f18847109220742b587270f460674648865d0cd61a1c46e81e910fd0f5e09880cb2976232c45183d7108e53ac64b88d503c2233a1ebd48f01950e8e0988133019614741f0857909720f5c41c8c97119e40541d180bd2976232c1ef84530e9a19743318869227a23c429c942b118624b446c927f08562352229c131019652ec46583e107c6057494d846b11aa122c93388f08747032c098851d0af212e41f083e307ae05741d1847287af032c42383b1a73e23721d1c133202a20e43a694b28263032c25c83e1117e0f5c471813111aa0ec447b8469119e115445b851d291e323442388cb02ba114c1d1446988d2115445b4469826223541b883b111ee0df406588bf0a3a01ec16288cb0646271c4614455aa8222fa1d8c8bf0762551445b43b1826223541eb88e3117e032c1f083e3291e211c0ae83b111e2122c235846d0cba02f43da894b119e495c46543b18196523c423815d07ae238c1f083b108a702f48c188dc876304c446a80cb117e26a446792570762232a098c131119e22fc06583d711c605e422988f72a221dbc45b8d370a3a246c478445381960e5c46584b907c24ed445b851d139504c645f80cb072e232c1eb88e30af212e41f0905d25ba3f8c47b88b711ba04c4377851d107224c21ebc8bf02f20f5c95688d487af22fc42c88f708c222fc06584b907c247bc45b851d07ae32341be881287af032c8f788b70a3a23dc9638cdd1195032e45183df11d60f5c46a857508a623c406588bf00260a3443e94ed0f3602d41bb88f708fe1c9c23488dd0c92116440d8821211622349018e4d1025032e22988f111d60f5c46a80cb11ee0e0c22a9543116e11be09984c688ab032c47b845311e20f5c46a88a307be12e41f1847f11ba15c432484551036422c91c92e5119e036c465446987c20f8c33191a108d5032e1eb88d511d6228caa3876d116e032c467939506360c7c39d8cd91195114e70d88ea87cf441c46743d7a0d223aa1aac3cf07ae0d521e6c6bd07990f5e173850109ea0f5c630871e87af152c2ad8c6c879f156c2a5819486ab156c2a58192843f087c1288c1e8037195c157801a867b114c761401b8036096497c8c2500364a7c19e82e7031d0cf619e865686a30f9c12882471ea50cf6612801b253e0cf46a38b90867b006c0c742b59b062f046ce428b9dd6371c79c853d1e8106c621f86450592104c08f401b984a0a2c4578c6900360a2c0d8818d03160f2c15a81bd0152250c07086570d4e0a5c02f89c08363006c0c6818b008e06c415a81bd1286195c35d80f9023a24aa15ac28b115e0d420d8c28b115e31a200dc2b50c720a2c45787030cb2179400d835505160ad4813817f0c7219642f284dd0676179c2ee85c90cae16d461581bd115e44141eb86a70d760f3c33981b1052e0c1c0f141b1815206f488283cf01760a044288029087e0cec19e81b119be285ca948e3914ae235a0d8c851087e0cec23481b10f821f1c3e788111032095c704846f26a638fa234ccd11bb654a21e7c0b901f20b34495435585160ad4813833b0cae16d461593e301c243fc97891050d4e0a5c15bc3071989006e0c9801b05dd0ad6145833b25f62282145c657056a000c617835509764f2c15a86bb0d4e1ad400183cf06a2312c97d82b708d20384145446981f211a4149435586aa0ad615a9263204d0f3e2f286590c72195c3bc82b5856a4beca2f43cd89ea14046598c3f0e42091412586b90c464bec63143558006) (ReplayFast.packedGroup 6 0x7044738c1f0d72281c4cf85bc8253058405683e70386074c70d81c1071a0ac415782ab068a04a410e8f89049608841f088e7183e1ae435586450b7a3c7421d81d51e2908861c68161068a02b40e082af037a09b41eb8547047e18e41e18b7507b105861f380ad03820e3415886bd0d8605841a282d882c31b1c1f380ad042e0e340b0822087cf0f9c0e9ce1b015a0e3415581d304021dac1ba84d9053610be1e38803217210bc5b68fdf16d110be3c58b3f1fbe2cf2100c201068a0dd47c4420183820ac4155820106ea4bdc69c842b8d0e1ae43558fbd1f7217cc2e88a070c16350442f802f0f850806343826f04d6080435c83751baa3ee436f8f00840309c4135826f04021a1c1ba8fb31f763ef46ea87171e0108060e086870d7e1b1469c826f04d60dd47dd8dd51f723c042eb937e83a7080410e86c70d8a1afc05681c1042e0e3415882ab072e114c1ef8a0703a50e5e35f83970855087635f847f015a07041c682b1068a11542154201815a07041c682b104020d1410e86bd0d860b6612688e704d64f8c4de421d868a3e2412582651e420d140de83d70c723e5a100c0ad0382085c1c6822104ca058416c8201085e1b240f5826b1a5907ae132824b0382239c29f8d15043a07ac774442f84961ae4217846a88db11b477381eb1a2511b610281ed19f911ae79e82051a3110be0e0826b28e50b66132824b05620aac04e852f0c420b643558a07085e06f413586390de61c649e387d2885f070498142d98d9209c479f416184c609940e082b105561af436183df013a11a4297816103da3bec6408d790e0e0b620b0c09d1f22244465c870718ae058421743df84ca0f7c1358acb040a07b468343df84ca092c0e086f1040a3452110c0ad0382085c1c6826708a61af436183df0e0e1b0c35e80ad042e0ac41558687013a11a4235841b18ae08840b089d7085d11ae35e80ad0382125a234c26b18fa3222229c1c105620aac3438cb308a6027420d86211f7211a40f68a9f260511a61108c7d14e63752229c1c111fa350410e89cc87bf14941358bdd040a1bc2056c2b1055602b41ef86c30d8a114c7678fb320364e0c9bc8fab1b4213c46a04453815a10421efc0ad071a0f7c208c37507cd0f7e1ef83e70d0e3ad42088ec71d9e1c3c35986bd1d9a3b2c76485cd0be618b43aa860b10ba1f3c420866b08c636f413a82791d263b041c087ac815b0f7c0568e04872f0ac41558a07049902b61cb812b02460e341ef821705620aac35e80ad013a025429785310d7a1c3c38389d300b902b635e8453015907e635e86c303f10e5e1c683df015a0e5c70286bd08a71b0c0fc8ced19ee1c3c39f8cf8840309dc357820083ab1f2c0ea442b8d8a1afc23f871107c10e5e1ef83970856114a22ac3e127c60932215c345071a0ac435e842b27c6239a229c38d07be0e5c1a28ebe887714cc3108f3108750e5e1cb86c708a50e5e15882ab013a18841c683df015a136410b846908aa0e5a234c2b10556281c563445585620aac04e86210a5e011404a818f0032191436482710cde14fc379805c88a7136493682b105560274310839798ae063a19ec26d04de06b2056c21705620aac75a841118ce3b3c1a286b30d7a1b0c38387151d963b1c056805d22aa02546b68029008a0cf2056cec71d9611fc677839704d609d403480ad08f645242318a1883f3400c6fe826b03f237b2215c4e90499104676286c71d9d0f9e15882af0556284a1f1c9750b16028a1f0c8e70d7e3e0475c824b1e2d0e3618d838d07bf0aac0e840ab815639521c6c28b092e0a2c158838d008e4f54801438d8562003c48f82f105d21b44a22828b20060ac400f855305160abc155826b071a08fc2e386f30c2a180c2088415095a13fc0f08c2287ab1e2c48b43cd8d8a1b1c38d428b851606f413586390d561ae435e83492a5a0da68e486f30c061f4a145c28b0d7a0aac610930285171ae435e828b0246168a145c21705560ac41ea86730b6a078c00792fb0d7e1aac35c86bd0d0e281c1a487d3079a18ac31a865307be063448f836904f20a2c9828e0487bf18d400787e515d605fc48f43d78a6620ea1eac5b30b7e196210fc21f13550f4e48e8b9c87873df47c582651d6d0ec6611839c80ef0f940068c7f0ff2242c03b8db4873b02744c88cde8533088414c420190a21aac13886f1073a08140f68200873b09541ce81f90fc633ba1cece8d04a60e5e481820503da340a12ace971dbe07e467b4219872e086412a82691e2508666bf825304310e5e78d8d9704a23e121c2c0a904da1b4a19fc3e90dd60e144dd43118ce615d456c42ff809244ca0f0c0c106460c7c50741a39392279a0cecea922323bb20b5cd05018104b61ba899081bb0374096816b0eda0dc47d0837b117a11c20b5c0dd0b1205ac5068e1b05820df426c86a082d70dc41bd8e54825b03741a6812d15fa2ab2096c0dd0eda0dc45308fa106f627ea06ec4a321d20edc2c0857502f2386c009828d1fba06ac0d1887d0a0603742dc88c911ea238431d837106f220a2092cbc9002503060b589e9024a27dc06091430ed6032c4f340c183c22794064816b13d206744f9856b024a27dc37a80c113ce1cb41b88379217a405485f89e1076604b44f7848b26de2124429906d100a1d141e191030daa278c18d903d05fd0306064816b13d2))) (q (q (ReplayFast.packedGroup 6 0x293c61d919d1d5502ae51289ff14a2434429c91d3146a1bbc5248a510e4e15d496f80b51046291a003c8d3000d02560048a350ade294419889ff249e293404a8777149e325c65f40a381ae4f3c013409994a2436c9018c9913fd025629590dc80b337145268a470ad2147405a864f21c6289402c8a490906112494993d680b329443938a4d148e15a428e86ef1932224c3df8ff50f95003e006800f055608ea006c05904d609b400782ab001a0254051830f05b60262051c2e1013307444db818e812b0b1c8b3910505c243fa006c05904da09c4006876b0ecd01de3b58e6280cf4e0c0248c2880b326cc15782b114ea0c14006801f87524fc200ec389267e32ea007c00f0d7a0164801400f803e019c351801f0246019c35580770562007400685af0bca516c007406780b234e2007c00f00cd016602c852d003d016602c8077015209ac1378271037a007c00e800d0b5a0714a6e850b271a058202cc077056209b4135827102d1007e04a8ad101320ac403b801f04da409c0bf92811285007e15582b100ee025404c86b90d7e0164731801f0ce6281c58c80a3087e1554164804b0a0a1e7c56740a385620abc155899106de0c140d1405980b20c9473185e7140e2c6421f842528a2285204cc095055e0ac47318077055600740068677070a400c35c86bf0bce281c58c843f0259025617b8077012a012c15893d4812b1af4801826f04d60aac15886b30d8e1af4361809500da1a1c21f84ff092a02b404c82650dfd025635e807705620aac5038094813309946da8e1112ba39fa04accd119b60994671407783820254138826f0132028c35f807705620abc0a88a48814712d404cc6bd092d025624b86bd289101de2a6847880cf0b54177400d9c36003201ac6c709690036006801d0b660ac415782ab0156028c01a80670d661af4361809504da09bc135833d1fca051c37085f122da01dc06f8a7480ef007436186bd0dc217c4025841100ee09540fc8269198d025635e86c3049e23142c3801d0b6616bc15882ab0dc217c40e7804b0e2a1c1c0fa80770fc607e4208406780ce2e0c0064067814602ac00680990556140c2c3801d0b5613f42878067028e16cc1588687096a34e48aa80a904de234402586190129026628784fd2642007201ac0a3015600342c3801d0b9216ac15882ab028632cc01a809909fa143c0a380671e024c8476784b51a724554138826f1a823ef46ea802f0b1900d600e85ad006a12d40e28d38806b3b3c00e85af05620aac35c86ab0bca3ee47de922b006a114c2154099803a16cc15883a7030a46d413780d501b234e44e080990bce13746f58fbf27623eaa0a1c00d170600742d785b3001a02ac36186e10d7a17c40e787070e2a1b1c051858705620aac281850d0286074c16a82ef009e07d48a486e50c11074e00e85ab055616bc2d9800d01561b0c15786e10d7a17c40e7830b02860c6c36386b301460ac414d88e501be01141fd83fd0762149421740df830a0e9c6c7945901bd073e91582f119a6013c32f84fd1f9502ae15782b1003a00342f485b3039637bc13683a714ea26ca051cb75001b0abc158801d0b5a003405185e9039e02ac0c783d905b630620e7c1cf03a643fc9d992da83a705fc16d818d12860d8a0e7c3d9038a23ea0e1c1912059028e051849705560ac400e80a30d7a1ae435f930304d61794a96912b20260c6c04e81c28147028c35f801d0bce1ae415582b1001a1aac2d5867303c605a421f85e50d7a54b4895831b03870ac415782ab28e638146728201132105a69f18298814700742d985ad0b561f4c801801d056204a430c85f080ef007430c83df0821003600e827b01460a2c0068077079a02662d985ad0b561f4a03bc01d0c321ddc364400d84da028c14582af076a0d3413d8279003a34c436386c3038617b4006809900ee3e0c7c38f131f020f8c6e640999e363e547c88dcf07c63e3a03bc2530e7e3c7a006c2ab055e0ac400e826d04f209ec051828b1a62070c2f6937306aa1b0c36382730b660a6c0e583b5189e00340c7819505b622c2006c3b5069a00341768123140e01da006d01b19fe0ed416d82cd12ee19cc0b4809923e632c41d8800d039e0f5454241698a5e46bc0b489d483870abc158801d04da028c1458d310d860ed4462824f042e1b8417585f105e20d740c6860e8147386c00e82af0dc20ed41a6827b04f209b400681c320061fe47418db51d0a0b8416b80a31bc6176472441c384f609e4136801d05620abc35e86bf0bd2404c60b805908f6512461141c195064c0a0b0c119243102b62928bfb1429025604a80ad04ca353c6ec8f051faa2b347e4412980964f52056ca4b1f7502567708ed71d3233ec0898ee2806b36849818ecf04de09ac01a85d11baa29c4780401d85620aac1c68217015a074c1f381610252070c22981d5003a1ae4310809d03d50076132824b0382007435582770de207b4774401d84c6092c15882af0556007413a8069012a0f7c35f847b229226441ce8d1726da333204ac2b105560274234805f0a5e1afc62e8094803b11b450381c1003a07b46ba41d58a9209ac131826503820ac415782ab03aa0f7c503891103da35e20eac621132202746a741c383820ac415582670496070c138826b072e075436487370c4202720eac1bd0d7218e41b483488387) (ReplayFast.packedGroup 6 0x18e4129c5e50cb1094635d86a90d6e03ac127cfab1eb237547dc8fbd086e3502125c0e301d201aa11bcddf197a38c202cc0b7200e0164491422d9cc23a1412f8e4082c306fc03e400d8c2a18643118c0d045a4e14178800d0e0a1b0c17a887713ea02a42fa818b031a258c3ef86430b86171a006c4f7045a188c9c282f1001a21dc4fa80a902c2062c0c68ad70fbd0586311822d270a003443b86150c3202a42fa89f509ee0bc4606809705d60b3c0b085c6845b08b46b4822f8d8612d2116c6190c4617ea115ce6304563cfc1348d86845709445b5422586ea0d1a111c8d124dd088630f85f083b708d40ed823703921e74117421d8986171a0a3c1470ead080602e802683f3519406241d5837a2a3a0e9c45908b611245f283ed17a1073e327881483832a245728b5916aa52ec59a41af844a4de20d1ce1104be38220c2c1d3188505461ca901880af0d4415a40518006014402b83d105c2054202bc0510006015c6218c45030a068c054952b0c820586321896280a3068c0c2800302c201440ea83d080a3000c0c281a302c206bc024805701520f2ca9585ad0c5618fc9c18e3f03ca0144343828504fe36bc70481c10a7a1b0471c41c18d9608d407593d480a306140b081a3015254ac2d693830c7e000c02b81af1c7a07049be82131c76055470485cb0006015c1e58e3103460a140288dae8383068c0c2800300ae0f2c7188161035e38f46ef8cbd21de266202bc1c1030a068c00181cf00360b4c9d981d507a217040c280030346073c00d82d3015207541e8952b0b5a4e0c9d984bb0382015c13f823508661b0462d80c927d61c2c0f5c25f03c720ac3b241d587960bfc2d681c521fe0b5c8824057853e0b4c05483d12a5616b431f938302aa10cc10a81d51d0639cc67193eb1c224d4c018805683ab097c3468e5e839f06140c5818d0382068c05481bd000627040e7901908be0904a8382d303a616b4170856327060f44142822c839f000c1c781cf07a1074e62a825f1891073e170801b0fd5070600181510346061400181c107960bfc16b82e10b5a4f340e241c1835e4df405483b707a254ac2d6863f2706055410981c104be39fc7088285115236d20e0c0a907a254ac2d6938304264df40d7863f02aa0edc72d8e0d050a22a46d941af985622bc1e841a38006006c99741918322068c12e82511c2d068e4308e3283231ea46ab41858006006c0b4c1691cba38f412e8d6282d305a41348a6a82d338cc1308d5a82c3000c0a8c01b05a5053639a9506805b00b445540b3866e408a039d00702f206bc0c088b90166065202bc05700e5051e0a38da904be36820a3c26104ba3eea0a1c271012504b6a1d93da81bf395c72f8cdb1cb638cc21b8db281b311243318485110245da06bc1b9037a21da06ac5750246421465483452a7e4e9c2b08b2b119902b61098cc4815725444a4825f04ae3b6a04aca4d148e15ac512800711a613644058033018204d404a80ad148a1d6405586dd0dc206444b68c50815b001c469880b0182289425e89330daa34ec50940ab800e234c40580c10ed61bd452387590a5e18842c990910dba1b849f08a49063625b424186fd1fb201b4a8a4095800e1dac37a810b242229143ac82e52121018e52684d90066145400386f5144a234ca1c8847202a018c1a28533024655041d289ff23ee251451a4063949a1364019851528722134439884b0dee21248368613096e001c37a856b0af22894060813500c6042c94a8159099e055c36a831b02d60fac0368a13232634ec5228583149e107421184f305fa192c3a3869d186619744ff90c3293228d2031ca4d09b200cc28a9439109241b400380630e86192c03b8a4e80c7018c51a80070dea234c36a80950a46251a04ac4d900661b5c36a8a25018204d428a943910961bdc4248007142605ac3528159148a0a543ac8a4f1a5e1cf4836881d148e31dca194063944a030409a84d900661454a1c884b0dee001c3968a3d0daa0254509816b0d4a29143ac8062812b001c69d80639a5e293a003c97900c6293428a856714a20254512927113fe55040318a4d0a2a29442b38095144a49c44ff92c7000e030204cc0b5084d01664e08952800f018c02c8006812b018c5268fdf1092184c28a856714a20cc487189ff012a493c36a8a3510ae0b1c085891321fe063c9d988b080c7018c1118a4f148e15d432484d9006602ac512933d013229143c188968157136401980630446293c52386490ae2294439388d321d227fc04a86d50e82221464b80db1469018e5248e1b00c62944527866308c21c9c52687af0ad616440a6931b108e02f4232815d2116273c95a8a2506ee02b44c789fe80c703545098461149e294405590e921be018c4ff40ab89b200cc2308a510e4e289405589cf2a820a3444c80c102d6042c37b8135216d03565288a4f0cc6234c06b89ff01aa0a34009887d01b20e9c52f8e5e80c703040b780631469035e527864b01aa035c51285750f3611845278a510e4e291c25785710bfa0fe480640d991a60a34009887d1bba0a1c05040d7949e0bcc230819b015503565288a4f08c21c9c52687af0ad61644423908b139e28944e380ad13fd018e0bf83a10b02467418282c7057640b429586f90662236c2ac806301a2115a056ca51149e198c2308a4d0f5e15ac927822b146a)) (q (ReplayFast.packedGroup 6 0x58a008c51d09b2004400b877f0b1e2124429906d100a20dc8ac806e802f000c0b6831b15de2bdc15184888023004428e84d90efe163c4298805109241b400b883700df000c02dcb6f277a2dea00bc0030a3a13643bf858f10a6201442586f7063626a441b8955170a07e402c8377031e43b408592888023000c0088aee802b000c54b8a9328722124836856b053a0dd4953864f1cba14dc28987250cae2a841bb85f880231654a47400b89b2000c005805b02c2085c0088aef17022a4c5bf856f02660054965884910962074309906d0dee005c5bc8b7b00de1244241816d082e2df2037c00302c22a4c28e856f16f6085c0378157099e01b4103820d07d638640b685b1070d01be001856f0216063c05a81cf0f25005e0018161152615bc9658849103a085c0388dd30216063c05a81cf16f60fb42468458802b000c5c0800316fe51942b7834b1bae042c0368071031e2de405a852f16f650a43278c7916f90046005805b02c2085c00a806f0ade004400b406f80222a6a00bca9d0a2a2a7414e83750a6e0e6c719851315422a441bb801f0e6a050a00aca7b00230c8c1ba8e4a8017058410b857525ae002c0368011002a000c43a918901de03ac1dd8c4f23c1005600192d716f22a4c28f8b7f1c36000c5bd83ed02da16c4303848f0f0610b2008c65b0a4201bc25480ef01d6264a005d2d702c2002c6238003042e2de4549807116f6203c5bf400b8022005c2ba8015031e064c0bf800b270616bc2f6844480170054008800b0aea135a00ac011002a4b5c2ba85810216311c05f91e125be0f3c2b080c5012e087c057824c812f0b9c5c88097043102fe96b82170022311c085829d018a02fc97d9189095203b43758f48818b4b5c0b082170646386c8c48a9715362a54375847f110d02fe05f80ed00a2461c473826b049502fe14e83bb107e09fc0ce401182c24b5c00880bf28ca1e7a05fd2d702c200442ba91e10326006605b89c08023000c10b80190022255447f89590136253202dc161042e401c02d81bb002223fc9d38c0d09b2321c08586d512c20fc43098849291e259496b93570656026c38581fa80b7000c8038161042e095405f872b260e010400980c5019e0ecc0c0807300b61bec0b6877d0cae0a7c3ab40bf842e259c067931501e603c413082030cae09cc05f420395be1afc1014261819e259c078804d0df601ca12ac967031d086e5ce83230d1e49a4038865d04361d745c54217842e283a121c1330706131a10bc217167e21d45a0852b048605b496b9187166e2ce424f8b3b0cc61dcc4448b3c8487085c70d8b3e842f000c1218261166a095457091431682085c0db8b388487000c59a825515c22ccc629896b04862a12130c00302da2cd412a8ae106ea0a841a3853706ee314c5a0801f0cf609c471942559276095459983a703f2283a12ac003166a0dc42b58939127a1364aa08b3d150a14547ef9499147a211c424884b0ba61b5c845906d102e09545a082c306fa48c43c4831b035218b434686e709da1bb48d6816d08ce2cdc4928b3884ab1dc4507424382c2283a10bc003166a0e0c8a18b4083d34af4284406787fe47a42d69355038901460078656803713f4287869a8007006c8348003071e35f200dc2ad0035011e29a832e805300a4023401b80a2019c00d8ad0833316b4314404791e6011c3068ece808f011c9ef4131848635a2033c25500ce04c411d83288263019c593813104da0662033d3b304ca099c09881e904ca099c098826104aa085c1aa804903720c440c6838f00cd099e02481b907920b8416b83630622000a132c2550f1d098e52e8a59258e289a130c8750726000a12ac051054e4042128c8670c2e1bcc2e1421b920e2e720f4c38f0007006c128821b04a2000c0f4826d038a490c2d6938315a1094602883db00a210d419d805103d24e2c56841e984a2000c156822b04e209bc80c800f03d20e7c3918da484a301440a34233846609446dc8d9a84a309a431842339cba3da412e8da28437000c698419980a20f6a094c37316e5011e12f884e8053093c0cc80291122006c02390eb02521b3410d82870cf2203444d93388253011c127819926122244354826102520394293825104663d947598dcb1de621147bc4047a6122244813817f033200a400d93e327aa149c025804704aa179426e82ef06b6226c34f8b5284ab1524448424f913a224210dc2551f650666448863910aa2244140828326121b3413081290332093a094ca69094e04a20ccd30911220a0c366826105021a1c32382331eca3dcc7598f79043634a42ed803d262217cc0cc421b91220a0c9848c310d0e191c7b28f73193e3acc7bc85db007a0c342f98d29040a066621187c880534c2444890270c7206f4054864703ca0664140828303b219642e485e50bce17744e082ef05e20b3410d80270052098c4ef8dd51a823ee47de84311eb1098e36682331eca34a47b98eb30572108c1fa423384ae3b5c67d8ee11dca10dc6e04199a04e18e40de80a904c608cc03f81990cb2270416685e505dd098e31c93e3046708cc32c426181d64f8a12acedd1ed9094e19c93fc84271c9ca4b41ef81aa0322056c3bd015900062e78000815b07bc17d882c8087010c05682130b560732121c2e70486095494f424385ce0954616824304a618d431b896284ab) (ReplayFast.packedGroup 6 0x3cc5e985671a8a26149279271173e2de4086c6f9074242a419881a1047a02e4421409f8006002c07986f509b22f4c2b58fdf1092207404f8bd7021a2e7c5e794850c92000c39a94e1003e0ea432b84ab03a6050c05a8232821b000c00580f309b2539c5e9409f8006002c0798b0d02c22ac437a876b22862e7c04f896a81334f5ca0988488017000c43a8bd90a562f3c08680c50892002c58680d5156215d452291870b3a11fc5eb816f0e4e2e7c2fe92df10360262086c0030a562914084c49f230d002e001800b148901668718b788017000c1468013130a401c00c400981e6136400594c520fa435c02c800915020e0c07981b7157d002608486d500110426a47884920da0dd4a50405998162b248ce8b610ad614542ca858e801703cc084819d001626a456489af171a17bc0858a5d00b2063a005c109001604340948a1b1649043626c834d22860dfc2bc8ac9135a26c4605851d291e009418f85ef017e41ec4238175202a0434a8d400b971a256427d800b144d0676079810909b206740e78af10e4e0e0c3c092a7170d073e377838103f64b1a0cec0f3021245640e7819c83f706a428a8ac2839f0e0437781a9018106768ac8a26821305840df880b14ba058426c80331fbe211c84592e5144d03ce0018bd501e62ecc0e7819d16420e9c08441cf80062f540798bb30e6a53640b981c386ea192c91d40f394b2000c5ea83710e5a03cc590817706f613640b08c07158a15bc85a88a51b3d03ce0798c0f0ee22962079c00317aa269c52c81c3164224046038bfd0ada24bc5c5837101e5070e001817714b21cbc5ea837d0e96269c0e18ac503f64e541b788ad226e474c4ad86db06362d7c1508b8b0fee0af40e78173278a0d6417682e9011208e436e83150d9d07ee562810b181e06745d990b50f761bdc0998383222213843178157064601b45af81cf833a2ecc60791d3171642d480a87fd070651fc40f8172833b067452c41c382c229620d0c2c706620e84182949f038608f44e0419d981e2ff41c18161158a04cc0d083750782250418f819c83430e0c3fe87ff202a41b457a81a0833b2e2c8ce8b5e83030a8452d4163818a058c1ba8003030216240ce81c78efa398a0cec0c503022c8c0948af109b2441c58f8b010a2a246a0c0c56b02522bc40628a0102c22a04a47884920da0604a628b010f0e1d6a0c0c37515e20584540948f108e422c5928727109241b4343856b124e24a482494cd0daa174c26c8b1f0dae0024580837d05861d443a983230dda19943338ae7235a1f5431181d70c023bfa094ca01018a04a40b1cb2110ea386c5928b1b16460dd44bf4129818a04a426c8b1e82532c6c28a856b09064f5c424881d20da4eac36b8161150217bc0858295219e063a084c9a703f22962062c0c51802267470d8109163a025c25791888213000c5e880c5180203545608875180a386c1218c0281e7193c41840c581e62ebc0628b1d22b22952079c00317a2031458e95411582495ca478b8910a620144e38108818b03cc0628bae821320dc5ae40f3821203cc602410980062f4439383830f024a9c5fc40f3a286300c0798ac10212000c39a8bd1003e0ea40a182a1298d042600186f50e6a2f441bb837f27e2024c5c4828304a503ce0018bd101e60ddc1bf903f058e2e22079d1431806000c09984c717a103160018bf90ad22f444ce837b02ee493c602879520f6300c4058ac0817f04e428e831f187102be7208d431bbd005e35a86b7002d01be7a88d1d08423d3a02dc6bb0cad005e7d58d4108423eca00ac79f0211004635484ee8017000c10b81610016004400a84d90636005c037856b2596375c429884d00da01c44028873015e05b402d829f106e2de45bd852f092214ec9ec865d0c0a45945be89d129c62e1202dc0030ad64b2c4298805109241b441b805a815f000c10b81610016004400a84d9002e01bc2b592cb10a62014424881d0636375c038806d106e2dec5bc864f0a5e188470c928707d62b6c5be406f80de000c5c0831b272a2dcc09980af171629b437b8801106d02be00184d9173215bc4b28b8103360c6c31084a7015e0f4c5ce8727001e02fc365864706ea502a05fc31b0cba0a741b040af98e601ce3ac86710cda1f4a037c00317020c6c9ca8b7312ca04cc0b682a304361bd439a806f172e10a45c589450752007ca6e83750c3a40b414181431dde0b5c97e8f5280df000c5c082a304364e54a708b72802f0c6c96b935710ea386c8c48b770e2605b424f8017172a2e243038e7107da2e3a00bc00325ae005c5bc8b8d05461c9c1c1866306c1005e0998428802b005454e92d710ea386c8c48a95152e2a840b6849f0c0e1c9c324886f1531005626c8a9b0a2a0052008c00302c2004453d8a97001623fc0fc837709b22a6c549831b042e005c0b682a30c920f143ff88030f0642e454a8fdf25ae2a7200bc00302c2002c0088a7b11fe07e41bb84d915362a4c18d801706ea425a008c00b042e004403780171c362be200bc00b0b3a51944b2801680df13640b6806f15ee2be496b935715e22ddc57987130c0e4fe2037c00300de01cc5c08097838e4622039c00300de07e40b694650546033c8ac83b3030201cc49186fb002604a43be8f5880df259419581dc8023002c0088216802f401c067800f0302220c491840d094e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee03d9541018101ee1ba801b24f601ec00d88f514ee049414680fd06ee042c260803280f7006c09a831f00f61474a47925711ea212c4298a430dee20140ad83c1078e01b41bb829b1302250451083430c46076a07ec57702f2161c70d852101fa29e2086d5450181006e87182f70036022e70d808b0709006e87182f706ea0b0c87182f7145e13640198fdf10a62014aa080c1119205e4109816d12be085c086944b0c9628cc1bb8e5d0dea45bc33d84df0aca540400d81ac8427136401989a91466550406085190426193c51442c3a1c60bdc51784d900663f7c423908b2a82030428c856f118e00145118371293228f42e986d729ce05b41c78a33265a222c16190ed0c5a078419186ed0723188c8d68e5a871f136401994e7136a05b21c6c24d1cc50e26004803314c62ddc43243878686532a19cc40f001105061d7833902820e44299870111d903f649a80fd14cd0606294800880f701ec06140c5830203121becf251e4e108420f8d0d1e524df435a837c870b162443a82c086fb21dc07488c4838325a43654003800607020b5c00302d50076001801c800f000c003409580060252031c00300c50dee00187d086d3000c3dc436180063aaa1aec00310290d6600183d886ab000c99c43518006313a1a4c0030fb90d1e0018996867b000c4c5433b80065052197c00313290ca6001898c864f000c5aa43258006234a18ac00312090c460018be2861f000c5a7430d80062f6a185c003161d0c160018b7a85ff000c5f042fd80062f7a17dc00313110bde0018a2485eb000c51a42f180062932175c003148d0ba600189fe85cb000c50942d98006293a16ac00317c90b3e0018be8857b000c5f542bb80062ad215cc00316a10ad60018ba28563000c58842af80062922156c00316f90aae0018be6854f000c5f842a380062e9214cc003156d0a2e0018bec84f3000c5ab427780062b9213ac003156509ce0018ab884df000c549426980062af2133c003151109960018b4284c7000c5b7426180062e8212ac0031545094e0018ba6849f000c4b7424d80061df2125c0031629090e0018b168473000c589423380062bfa10fc00314fd086e00183b48433000c5f7420380062fda0fdc00317e907e60018baa83df000c5d441d3848e34320e7c6b5049d071e0478008838714548cf41a18fa624da0c1c2e3138505be21f800882c7000c1ec83b5096504869c592fb001e4cba079cc9d0011025e912800880fb14ec32e867a8027277c35d8c5e801713bc819929e8013004c0d089b500fa025c540800916020684009800b06e2058c2cd80f30a3a495c51e8af10daa1d6a03ec07d0341025e00980090242002c04b8bb5030603cc3af839b06360a6c0b7816d075e0eea0b7c0970242002c0c180f300122ed40bb837b24be05ba0d9c1bf1015025e0058e1b01e6004c00481b312e6202c1ab84d9154a2d142ca80968367386c03e81b300160dec70d80f300260e6c4b58357053a2a2a0d9c00b06f603cc4b5890880fb06fc405801380fa03cc00981211c36304203ec01300122edc0d9800b28da26bc4b58ac900fa29720d9c01300162c9452e9541159200245db91db24ae2e32004c183001206860908bff06ca002a0c1ce1b0242004c43a8c1080130024005418186fe552a09bc37f08dd048600581098d0e070a07ec6491cb9036e39280da818b0e6c1bd817706e21cb43af82a312d642f480a87f5026e41aa04cc13906fe131a009c0130016031402c808b8aea1e6c29581210b31004e04c80130116031429585750b321e6c005812102d9004e04580c50a56004c0848727001606040c14013802605fc062857503260e9c07e41218c960dd402d8e5c818b000c005808b0e9628c204cc1290025025e7ef948f1585022e009800b1c360022009c08b013215d43cd80130a5603140848a01012e002a084c5890e96002c08482c10486058a062c0d5001601645528abf06e225fc062849f13d5025e1c18133001606042638d9f1769004e04580990aea1e6c0098099011628dc00583710e9616241608a530c9248ea009c013012e03b40ee409980160dd4001808b0e96071a045c00f0016022c1ba8e328117002c70d84d901e6022c5d889a3134215ac090924f1586550458f408b8016386c07984d90d0e02640f2862306860eec1bb81a113b6022c0db8bac8117002c1dd837700160dbc39785150ace3f7c0458e4b1cae396c423884b0c22422c37b886309d61d443f986e9064e00840db82950f0a055a0d0c0f30a2a1d2c51b8b4d04c6438c50040998016386c0798515053a28545a2816116b6105c04c80c4833b04a40b641958d1a136c019416f89b23022094c3a128c2027a086c72701b70dd4697409f821a036a02cce1b03dd002e001800b01e604a45ec80590aee2f3c6a2856b013e2614aa0816f173e022c5bc892f0df21f2c0018cdd075a12b41ce416f8006027c00580f302522f6402c857717a63f7c423908b130a41f45bc920306ee07e452240598006027c0bc8985032a064c43e83770006002c079812917b2027c26c8d45258e0162094c0030252027c4c28179032606cc0ca41298006027c0bc800b01e615dc6a28bcf0252031460d93d7108e05740b7865d257202f41d981aa82df027c2a783b3012504a642c809f800629140018b0d013e2f6426c80030016) (ReplayFast.packedGroup 6 0x2abc43c8adc803305f4026817f048216b40e880d70f3e07640f2862b02f645e40298019046a0b84171818f000a24ac80f806b052e02141a880090e96011c647825f1cfe31046a68d070d2219a2023ce5d008e0174334868d0d123d4a02ecd3f1f52108c7db40479a063bf42118efe80330cb49cc4015802a0a1499740158372033408f93fb017224ac0bd80e101ca006c05b801509fa1434287886b0206041c8c3843d032644142a78019008e0a249c5891906b20d7c29a824d1f81011e14884b302c619dc29a833f2075006614782810ed2058a00ac01505024cba00ac1b9019a047c05c892b02f6038405b8019002a064c2ba80b5059a0b5c0b283bb265e011c144938b27d608dc0f2805c803306e4066801880bb0d1c12f86871cbe38341528cda808f0aec13a829904e6193c63c4033887e317c004401b816e02e441a81bd0372006c450401d894e002200dc17926a206f40dc80b9145a03a407680e3065613f428681ab26ee003c13d90d308f6011a003c37304a9001603b801d000a006c4fd8033000e018c517948f108e0574049816d011641ec2a1807309b20dd402e4073919231cc50d80730cba28ac93e8008811700740028063012605b403b801b13f60ddc19a808a812700740028a2f000e01dc00d89fb0126022c1ba80948127001c00e801b000a08944fd4077803a006c00289fb0066001c51190b5202a211ca478a2f10ea086c06e400580ee024c04c8033000e0c7c0028875272a28fc012897880ef01dc049c09901421cd400d88bd10ea282450180931416286c0798a0481271a1c04940a18066001c00d89fd24ae21d450440998066001c18f80990e4e0e043778aba8133001c019831f003628343db8a4300ef05fc019935100ed00ce00e80070036030404c80a1018628cc506837f09b200cc5338fdf24be21242a294268143030400e80d5145e001c04c8a7725ca225c8368727254e298a04ecd69204a4a7a04cc1b30127001c1ba865706ca39743258a6480ef001c1ba8076804b0c7c1bf85190afe497c7ef80bf297e17bc0128175108e1fb480a810f04f901de00e800700ba01dc04980991446031443a8a2e813301dc04ac735000e0ea400f82a1028638ca049c099000d01de0038093298221d403b81728127007403b816c80bb00cc28c814f003a001c002808b00ba024c18f81e10646231c519816d0c461c9c70d8a2f0e92525c0d490871cb61b5c36c85108127022c00e8007212e0f0416087fd1c3628bc8db8a7680bb022c099805c81170074003837f070628ca02ec4c7000d0076003801d09b20cc466080c100c601740458e4b0646287480683888117018c00e800706e204a451f405d800e0dd402e86d51982030400d801d00c6282409984d9006614642b78331000e392c66d8153104a0fc453b882f220e40548358a3e80bb1b5466080c1003600740318a09026623a426c80330ade4f1418c86f9000e01b403e87b10216063c045817301260e8c0c9854b03ea0174872802701520dd44d986bd0141024e03e8cc100c60cc49e2801d000e14bc386809d183a398c44a8371058e28fa045c01d00c61a1c07e800680fb04ac01f818e80c7022c003401d80c6136466080c100fa04a400d8a0d1176001c0198fdf109241b4423908b0a2a001400e89fd058a42540d4923106e228f4a4c8323032a1bb437486d90c5a27e41c88a0a80fb33040608007003613640198fdf108e40540318129003a42d452181b71471018e0038375000e13640198fdf108e405466080c100c642d42b583310a2a21243098da7220e1be47318e4b0ed60c8c5208a111e8a255c27e82cb0ca21a146974063800e13640199107003627f41b88e630ed6539c5054007864a001c175806308fe21d41788369090611d4157406385d615c4192800700c60bdc0a08007220e0bd443a82f1018244c442490d520da438416c4063800e21d417886f505d615c400d82e905e61364019851524c2212430980630216048c90884d10182002436a80db2739018e003887505e213640199261108e405400d82e923ee018c17a407b8e521b5c2ef4063800e21d4179809505e213640199261109a21cc17582d9064a0ea44a2807d0a460d8200dc01b05e601ec0038875012a0da403d801b05e6001c43a809505b20bac32482f109b200cc930884d10e6212440e9541018204d4049806302020bd41d5807d021a177c12e94ae821b132c12e8458820301ec00d82f3000e21d404a82d905d619241789541018204d404984d9006615ac0bc872d0bbe132c56d8101055d024e0038875012a0da426c8033000e21d417895410182025416c856b00c649840e188490c260fc436a873f01260dcc17a40db863605ac81e82e48127001c43a82f109b200cc930884d10e6212c37b83eb0a3a1bd41d5922d0cba05640ab869d06f60c6c0368d8480f701ec43a801b00f6024c06d810d147e34041b883790216048c26080c0821b0a3451f810d06f20c7c14684d9006615bc4da837102e6509487040db81b601ec1d58333024a024c07ec36514c5036e4d4807a812701ec04989a900f6024c1d5867b01fa030406d836514c9036ea47865d109a21cc2c48859032e50da049c0fd0182006ca47884d10e6495c03d89b5148221641d98a3b09b200cc06d80930cba536a079cc510cba01cc07940fdaa8a)) (q (ReplayFast.packedGroup 6 0x5600a8004803302a401640158026003c00a804b009e063a00ac4d90802136400a8e5d00260a6c96b852f068e101c3b2899b26ea44742f5831b003100be154802e8033167c1c6401580a2004e00a803d0026191425f8a690096195c0ea8019008e0b2435a8625270a00a2023c03d002a004c0308a688033179c180850508261e7c34a401788820022009c0150cae001400a80131c32002200ac005002e00640239029006600547314017807a398c00b91a7003200f404782d2808f002401e89150156011c21280a70b89006601e8019094e015443b802900ce013202ac019094e40a40268e62803300f402b8e6300aa312499782d3000e0064126818d05b604b202bc057094a002404582d280af398c02ac03d002e25c416986270029011e48a8e5d00e601ba00ac03d002e013400a8cdb01ca035c4388049042a514c05b9207098a03247258e5d007a21c471982490632178c06b815300c638740c68047047e094200accdb1cba0024037825b002a01740554015807a002472e806f0492024c054801701ae21c42f1801500ae015200ac5e3007a21c40048e5d00de0924049801701ae02dc00a80578c7e09448bc4015807a005c0268215001239740f2801502e6015c7d18fa9090e3bf2049cf2508423c9a00ac03d01f2198400a408f802a03e2026c687001200f400b81e51cba013436086ad00de096c124837d19b6015c7d18fa91d8618b443882151efe3bf4056853d1f320a146e8405788423962026c03d0066039435880de807b05a4026929f013640a404d8009009a026402b803d011e108c049409b812a001425386568133025435b8656812b03ec002409383a63322047cd99048e3c92026c657113a0014026808f094e002401490290025023e07a82890d99013644e80050d76013401940478152011c3ef408ba05201e666d8e5b0846395a01ecd1d007a3d4a030c4a70009013607a81c10bce1522018c18f00f20104159811d024600c449593ec806300140c7803101ee013435d8168809b03dc0c78123011601e4020804d0a9a023c030871b049a1bd438f84f90a5e47fc25540618872066404d84ab0f8a018423e82291ad1023e37082e70139022e0c782e104b1021608e812b010901e60c7807909de2e4494f4079831e016c03c80e6810b24ac0024079a5a2001203bc2b3081a001202dc0f1000901368f0817f02fa063c6c4804d172207349f384ee80634c245c88146805b05341264017805e01dc02d8075037a01e41698017005e016c03a8077037a01e41698df51c6600e407586e31cb2006c070806d1cae008400492d7011e0204018811f005a09e203cc0eb1cb202dc05c92fb039a406c72e85ed1cae008467f8451001200dc04089c1105501d63c788a080b700bc02d88a125f626ca02dc02f00ee016c72e82d3203600cc0728e3319b6396c72b8db30d2e082c03a405b837a016c01981b114d101de9c288a105a61ad4326405580aa1a643458f5680ab3d443468fb0805f03b472c80e31b6603a466d800f005e31846fa86571cba26cc138826b1cbe3834316868b161500be0748cdb01c636cc02a80ed1cb200cc72d901b0cae10948018df51cba09c4102802f03d2397a039c0ab04b601762108ec2807b108c7a740399bea07fc72d4031811e020497d8e6301d20384075806d00364b5c14e8e591bea22840de811f0c8a395c32b802d807a176c6d9841b0d4e1ad424c8e5f1cb64d2c231830310be2a345748b6716ca15b401c8dd28043396472b841f1cb5005e53485b70102047a009c0170025001e0c7804d0152011c0c980bb0aee4fec003834d0042018c0398e73006208b4265802d06b60b5c1dd816500ba0a62016c06327f60bb4438802c8063338c9fd8e730062397403182e305ba059402e8e511c9204441df82070f560a6413a879707da01e2039c02100c64fec12f8e5719b600c403982e305ba17b40b2805d1c9639140e88999022203fc95287a5001216a42118e0d042a396a039d3fb03d5018e6f1825f1bc100b60f58e7319c639fc72484d3099900867198e3d00420b8c39f822c804338f466b8ddf1c664fec0b282371c6226643b280af05ba17b471781d107e603fc95287a5001216a464782150345001e0238193031e013405480bb0aee4fec2ba917927163a7c0108e371c66377c71e802d046e266400392a506de216a016ce3d1c6e175466b88710422323c71d8155005a3822010ce9f27f60d0c010405384be3282010c05d0042397400383bf1ca1008612f89990eca395c6f092a50996132442d80211389011e02680d702fa05fc3cf82410b5a074400c804700a6063c4b883dd0009011e0238053831605a2023c17d02fe09042d681d10032089c02680d70f3e07640f2805322f2011c11b8e091c6e377c66b8e3f268600c43e687a70222045c71782dd015d011e0be817f048216b40e88019008e189c004405da7d6097c031404782fa05fc12085ad03a200641138e9f008e39749f5862301920a84003404781ae01342af856102f605fc3cf817d22f2028c12085ad03a23a7c00c8227008e1d2c12f800501ae01343cf81d902f605f4495806b052e1f8462c835110d6060c0f1404780ba097c002804700c7392c6f0815319b501769f58005008f106c0ec892b07ba1f8402380c909560a8443a8268808f12a4360876115a6) (ReplayFast.packedGroup 6 0x212c06680dd0cf2207483686f7235211d423d8447067613e40558740801313641518009008e0ad40378255001608cc00885672596213443980250916098406d818f021604ac1a58dd3023a01dc0658265041a4f6206dc0b507d231e2023c2b5004a15d443a852b0b2e0cf4023888904c1002600480c58aea14ac06d85968013136415180250ade192c066806f04aa0044965884d10e6031414d80cb04ca428c04e8339014e002423d86050cba12c413040c5854615bc037825500224b2c42480250c960014053878304c1007600e816e8177007401240a18cf20092049ce1b0049020e1ba84d90016020c179801101262c144bd80a106fe02ec10d880b044a009205dc08301262c141bf8e5481270c7418f831b0022159c28a809301760dfc7ef88490c26369c062802503660d5c54340c580220a8428940bb85e6086c1ac8e54812729f457180731d3d020e008808312f61454923800b1241020e041800b0022028428a9247012629f2050c0111552530458240838022002c17980a10a2a491c05d83591016020a05dd09700210286008800b0ad62c14272837f0272392c72a8e63178e502c38983991016396c3448024807b003c0124011802200f2046d0d5004900f65a58253011a2aac191800b160e04cc01e8b7306fe40745dd403d9696094c0468aab06460cc401e8e4a811b02346608b72811b094c0058b0706fe0bcc5a5808d001e06cc10d803d053a3d32046c0a104a500460088b7312fa094c01e801300da01cc0488aab0a3e022c046835717950046129803d0196004401282a11c65004619b80df012201fc044897d09b2032c0eb8de501764f1401380c5007a02dc5e186230462038c00892f902d1038e4be8bbb18e22efc33c897681bf023c12940c9866e14cc0399226817b01fc01340a186ca2eea04dc33908f5026602385968117009409b808380160d94581407182920e9ca304025801601bc06f8173013215ac012808b0192147409992cb10961bdc050816d220e0cc40f7896b06ee020c27e809d20423d1418981df04f2026c03886e102ae042c88481cb06e61fa400940838116032409980df02e602642b592cb108e405401284d9043202840b6910703de05dc0cf80bd096e48e4223884b102e0cbc07182cf0d0650d404191b308fa1ccc053840903420bfc302892481c7026406f808b02e615ac06492cb108e009426c8219014205b488381ef0e5a05dc25b857b05fd028606f808b02e602642b580c92596212c37b80250dea0cbc2f081ef0e6a05fc1d4867f29ba007c39c8945050640fc3e980c11bca09e43de8321013a02846eb871f00da0b5c60940e1867211da055c51d08b6117423f848d07d6132c19c91910155037e43a8024800b03e400240a7814e001200ec01d0009024604880048103020400240dd8942001206dc49f0009035e077800481a703a400240cf81d60012044c08900090336069800480ff01fc00240cb85520012063c0cd000902e605c8004816f02dc0024087810e0012062c0c70009002e0058004818715c48eb40c184da050a02bc0571cb5012e0258e58817f155c1d1409b875e026a016c515005901d603a81908047008c08240bb88361012056c41b080100262218008815710f400440a789360022051c6250011024604880088143187400440818102002204ec52f0011026e88688f88133009443a8173013205b4045802500de0324a478847202a42d4883836517790266012887502e6026418f806f01910266002808b06ea023c92394c10a36071c0644093812601b40474093a91e147409a831f22bd022e0458242804b069c012408d863e0232047c3750025023697281350f21022e1b28b28804b09340b9808b004a2cc404680cb1611023626c8b2d1fbe211c84592e50339009604584d902e601bc064808d02da52ec18f89dd184e1d7c012408d80de032426c817302520d24046896b178902360b9806f019204a41a4808b1fbe211c80a90b5179a06dc5de408b840605cc2b584d90432090c847924f02da04a40f74083882a1a0203cc14505a101ce046800480df0584002406780760fda031cd11083e109468740619e6a3ccc2108d12805710fc004806100c600ac6904063883e109468f4061887e01840044055887e0024009806300aa019c2108d2304ae33d2033c90f1ec5018e21f80090026018c0338425118200aa033c8ef0025018e20f842319bd01867b38d2308423d8a02ec2571bf1015e6fe82571c75015676c82571ecd013e20f8e36809b0a1c816404b9bf6095c71c401b85620e2c15e4011801e0044149400b8ee2006c2a680cf22a62e4c286804b009a002c23e404b9726006c0c7800f0096020c173813080170a1c33e8ddd001501368a980cf02f2006c8f0824d009a09b432b822a809b05e400d91e1214a012e00d8030807b0dd41b98252806b1f4c379821c80670d147f4402f82fe0daa016c567234900ae7b084231ecd005607680048027001400a802f0025005601580150cad00ae0158496802b00ac009802d006a00ac0168013002a08bc019402d802a00f4009402b802a004c015802d007b1afc35c8032805b195c015ccdb005a005401e8e5d00f2012c6cc8efd00563e92025c04b1cb6229c706404b9b3a044c6bb404780121294002403d94de004a016c01304d626cc009820f1841))) (q (q (ReplayFast.packedGroup 6 0xa4012400d801a0092052c1cf0049028e1a6938a803f007c00440a18296002204cce07001102361998008811350ec004408791b60022042d4e1001101f6436800880f31a1c1a34077a5be0022036c67f001101a6a6e800880cf4b840044063830e0022030d3550011017e81f800880bb441c004405ba492002202cc34d204d015e11f800880a31cd4004404f8d820092026c6bb0049012e33a80248093188c01240478d6a0092021c17f001100fe343824c806709dc193896b04cd00be019802e8057004c0158245007d01060278e3a807f05bc0318060807708f4004403987520022019c13f036a00ca017c3450236009c093808702c900864a28008803b0004719400f803a01440078025027a09c4698401d8002390a00dc01d00360f944d28656803b00740108025001e006a00ec01d10650086343801d089a49cc73c401d803609c473d80511cf213fc6308e770d1200f200dc0011c71005e144806c8003006c00081d50042005c0b4932f015202440028077000d005e000801b004200e497c80170322028c0488005003a02941f7402191420b4c31c86570cb2028c2f3809100a9006e00080390042228416986390cae196430d801a804300e4000802102d200bc02481c90805008601c92f90bd20644024840300760914010403b9c42107c2108e2526fa335201cce590096097c1228e7925f2388a017c02f04be0086010937d002500be37f8e7326fa108467140178bd20094812844f0d26397c1228e288003000445082d30c721964000804b05a6005c2ee801b8bce015c010841f00b9005e0008031016e02e40ea88a105a6195c8138639039e19642f285e702de020401389c1059a0bba000c01100624bec00b80011cba39e472883bf003600bc1939385061e0d5403684910141006e97d938520361bfa000c03100024e1480d825f004100060188001003500be2ba81810b2d006e9c2825f1cb50006008803125f6181434b806d00ea406c141825f1cae396470684510001005e16b803125f6006c036801705c231ac017804d271500be7248e5d1c4e00bc1a98008802f097c00d8e5b1c8a39642e582e305c2378407f901b1bc2395c415845100cd00460f28075002e00440f2801ba70a00c200bc01105a618e40e787c48023005c1698011002e00e431e81e5003601d201cc1f303ce37f200dc01703fa017c31c81bd002200e403e81e504b20a7414f825705020a0c0e2803f019e02a40128dfb1b563804111818904fe009c2318df7003616d415b401b86ce054439a91a900360ab408e8078802f01f40f2801700764bec2f48075050206bc02d403b802e01f40f282e100ea0a0c0b4806d019e001a00bc01100fa005c01d825f034607cc73f403b8076010410583408083383c0f88ce0802f38340f98e5a802301f471d80110f6638240f68df1002e00ee2f481ae802f01f40088e3b1c1207b46f882e31c8238cc39f8e3c802301f400882d7008e0104008807d03ca00ec03480432036323c04e801680770d346ef8e2f01fe079417982bf0fce406c171878d1c6e02bc01d8114802301040dd8e3300fa07f402f8085060e0c24717805900220d3c004823d04b200fc0c48079004d02160f28cc50b6a0b4a023ce2f1c6607940048075069e09fc71a40418376310c622807d03ca0b840fe805f00820214662929d0bfe057c0238dee810b0cc403ec1e51c0601f497d803080fb01f471d8e31041a335c0fb8e0903ca05a403a8283019e01b203ec07d04be39441048e7e80db0db4036407d9c96082472d406d8d96009202cc2f906c60022023c27f00e900467328df703fe38d2004c07d0012079400580590062063c085804700da035c8c48011010a237c6e983230465021603e800903ca00c402380d7231215ac008407d808e00240f280d300ea409c9c582d2801301f40058009011a02dc05c80850466248457693c5017a023a042c08d017202dc044801100b2021428f84d90efe163c424906d06860024055810b274e02646eb804700fe034c01393c504c62dc41dc8c33254d02ae044801100b213643bf80aa811b02240088059010a147c26c877f0b1e2124309818f02160234055cdd3013301b4023408d80162c149428b028113386c8c48047011201fc06780d723c207743cf408b8aea01ba042c091008d01f6042893f0012085c37c808b0022159c9e284d900b2002c571808d00da01f46e9809d0216063c0678b47008a39ba046c08f04c901f618c806d00fa02fc6e9810b031e064c05b854b0401022e29580472312033c03e80bf23c1020e40f80248013002c041824f01160164119808d10ea0d5c00882650ad60c846eb806d00110236041823300b207e404694bb0021023670d808a8107022c70d80828117026404680590116004428e8083287221242b5802504c2192424884d900120a8c3c1805900da024485882648117066c01282f300b215d443a8359018a01bc04581f9056a47b4130409981160162046c00b0465011602280ac80df060404c405980de2a9c055825500b2004404682df155d023612a805901062a44063808c80b30164063c2550d0e0d9455340ab801629f2042c4d91691011e0478009849e002400784d90546011c02d8085031d01de06389c0808f386c008800b046602d4130864f0ade01bc12a8133049e31e47ef82b51092) (ReplayFast.packedGroup 5 0xc2c0338c87031e478408582fd069602bc065835c801f0144060801e8007000c660827480070bec001851f001e15d4009810b008201dc01e8029017202dc435812f00ba00dc188879b0e4e005462682d30daa14ac37c871d22ea24da020c03d00e9004e2ba8193007a01d4021400f81520bf42b592cb109241b4022400381160bf42b5800b061601042a88003014e0c34007800d0622493c01580871d11003e17e856b25962124836804500b5000e17e801b001e004c001800c8083022c020400380060c32020c00b06160bf42b5808f06224b2c424906d00820172047c74b249e003403b800f0107005401e80c715a101fe38f871b0dea003203dc81d004a030c14a845880f3012c14c4001815a000203ad455000100d601a800080e701ec000401980320002032c0d90001018e403800080b327c400040558f060002029c5410001013e03c8000809b2434000404b8ee60002024c9d10001011e4448000808b43840004041a936000201fc44b000100f69f98000806744fc0004031853e0002015c663000100a63258000804b19240004023891e000200ec4910001005e24980008027122c000400d807e0002002c1090001000e34194350aba025a000c03d000202f404780cf06ea0072000c0030002004c1b9806080070034000803d27f6005c01180030176013c0098053191d000e000800d002e4fec01e8095000a000c0249384804700f40634017a7f600f497c8047018d00360008013007a00a41b9806105a601d4012804d00aa19140184003802e00aa000c093007a000406780ae800300cc011800b001a00f41b98061002202bc00d800121360104001830f064e0d54246804b0135010601e8091009201140204033807a0072011c03d03aa32a405b80b9004600cc03981b5004e01640314033807a07540b38ca90c8a00cc01480a5009a0152019ce9f0475008e65480b9016e00f40ea91f300e606d401382d30156018a006c00d007a028a006c09300fe00f40ea800b010600c405b80b910d60194384833100521be40068023062e069405083770065019637c82db05c21c24032408383ae012419b924d05b60b9c059407f807a07540c780b701720324041807f0f3e463c01340c9831e00f402c80a8818f398c721824504be38b497c8e86817f193c24040bd807a02be0b4819125f20962051c1bf1fd6032482281b5006202dc08c4047809a011c0154075814a0b4a02cc07500b2028c169402380464dec01340ad8b02161401f400d808e1c2c00640358d0e4d9a004c0350011027e04f800880331a1c00c407180e20022012c387004902ae1a68121004902a609480088053)) (q (ReplayFast.packedGroup 4 0x8c0678083002a4cbc0c282d3000200640588963000d008e00580770aee0a9c0078168802f000c00e801b00461bd42c480168047000c2c4800d25c5002637a808d010a007c03680570572194400440138006004c045810b017d005e04280348017000c005802d0046005c10f8029018a0aec0298078805b00b400bc74b01aa005a016c00300460094017826f005a087c86d91b7112e211c26c8059053209cc02a808a805b0264038802c805f0c5404f402d8006008c1398049057500ae06680e08047002c011808b0051008e001802d004600ac01a801a805700b400185750a3e00942b887270056004c099810b005e00cc26c82d48067000c2be8449081600cc01f8065104e139c05a87a302e24782017c003004a008c0318419016a0dcc03b402b80060ac4024802b0496011c0258238805b0314014c74b002f0034008c03d009e3a1a001c00505f6000c13a8ca9016e00ba001c003006e0bf2001c017007a01d40148003060a002c18594bb1ca20c441a1830f001e004200bc043005200f4001835d006e0bf4016810b27d2024406780171cf100de00183050aea01bc43a80c506220c34393804c805b000c182835d007a01d403080370052002c18582fb2976378c016885706220fac36a808905b608840104043807a01d402180030016) (ReplayFast.packedGroup 3 0xa0104001803d0002001c43a802509b20a2c37a808d00a202140078039003e008403482ab05a6017c03e803b05060a2437085e30396197416b802700fe15cc040806a800f1364000800b03f60a9c00580c500260af2000c03d0006001c05a801d00024984424881d0ad2013c22d8447002e0024053802a8013000c00380b5003a00049308849103a15a4027845b0892005c04e800b06520af4039800f00421bd4004807b05a61944018871d1bcd001e00180010b12007493088490c2614540c7810b252e1b5400b809d02d2004424b800d05c20b6c37a80d1027601fa000c003002e162400e801b014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27894 : (runProg 6 (evenMask 217) (s27894,get4 s27894 0) p27894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R Z4775 u8 8),Z1003,Z1003⟩,⟨(R Z1779 u102 102),Z5797,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z174,Z3866,Z174,Z174⟩,⟨(R u87 Z1186 87),Z4928,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,Z6386,Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R Z7389 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z429,Z4076,Z429,Z429⟩,⟨Z1382,Z5259,Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z6796,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),(R (R Z7538 u64 64) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4540,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z5667,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6962 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3319,(R Z7735 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,(R Z4798 u8 8),Z1027,Z1027⟩,⟨Z1850,(R Z5834 u102 102),Z1850,Z1850⟩,⟨(R u124 Z2671 124),(R (R Z7325 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z194,(R Z3894 u8 8),Z194,Z194⟩,⟨(R u22 Z1216 22),Z5001,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2085,(R Z6492 u64 64),Z2085,Z2085⟩,⟨(R Z2864 u64 64),Z7417,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4210,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,Z5280,Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z6823,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3103 124),(R Z7596 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4597,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),(R Z5709 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u49 Z2495 49),(R (R Z7008 u64 64) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3390,(R (R Z7775 u64 64) u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),(R Z4855 u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1887,(R (R Z6244 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z318,(R Z3984 u8 8),Z318,Z318⟩,⟨(R Z1276 u26 26),Z5022,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2883,(R Z7453 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z548 107),Z4272,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1453 90),Z5362,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2309 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7631 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z883,(R Z4636 u102 102),Z883,Z883⟩,⟨(R (R Z1648 u16 16) u64 64),Z5734,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7081 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1111 22),(R (R Z4877 u8 8) u102 102),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1996,Z6300,Z1996,Z1996⟩,⟨Z2793,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z380,(R Z4022 u8 8),Z380,Z380⟩,⟨(R u90 Z1347 90),Z5196,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2213 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7482 u64 64),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨Z599,Z4490,Z599,Z599⟩,⟨Z1507,Z5389,Z1507,Z1507⟩,⟨(R u109 Z2327 109),(R (R Z6927 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,Z7667,Z3258,Z3258⟩⟩,⟨⟨(R u87 Z980 87),(R Z4734 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5764 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1007,(R Z4779 u8 8),Z1007,Z1007⟩,⟨Z1784,Z5803,Z1784,Z1784⟩,⟨(R Z2649 u60 60),(R (R Z7308 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,⟨(R u87 Z1190 87),Z4942,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2055,(R Z6416 u94 94),Z2055,Z2055⟩,⟨Z2841,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z455,Z4086,Z455,Z455⟩,⟨Z1391,Z5264,Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R Z6805 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3087 124),(R Z7569 u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4558 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,Z5673,Z1588,Z1588⟩,⟨Z2435,(R Z6973 u94 94),Z2435,Z2435⟩,⟨Z3324,(R (R Z7740 u64 64) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨Z1031,(R (R Z4841 u8 8) u102 102),Z1031,Z1031⟩,⟨Z1859,Z5865,Z1859,Z1859⟩,⟨Z2677,(R (R Z7329 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z226 65),Z3926,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1233 87),Z5006,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2095,(R Z6584 u94 94),Z2095,Z2095⟩,⟨Z2869,Z7424,Z2869,Z2869⟩⟩,⟨⟨(R u90 Z501 90),Z4219,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1439 u26 26) u60 60),(R Z5288 u102 102),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2273 107),(R Z6828 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7600 u94 94),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R Z773 u80 80),Z4604,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1613 87),Z5713,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),(R Z7033 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3415,(R Z7779 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1099 22),(R Z4861 u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u45 Z1892 45),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u62 Z2748 62),(R (R Z7349 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z330,(R Z4002 u8 8),Z330,Z330⟩,⟨(R u90 Z1283 90),Z5028,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2170,(R Z6722 u94 94),Z2170,Z2170⟩,⟨Z2887,(R Z7457 u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z557 107),Z4288,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1458 124),Z5367,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2313 109),Z6874,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7648,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),Z4660,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1656,Z5743,Z1656,Z1656⟩,⟨Z2522,Z7108,Z2522,Z2522⟩,⟨Z3496,(R Z7829 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1115 22),(R Z4883 u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2015,(R Z6316 u94 94),Z2015,Z2015⟩,⟨(R Z2809 u23 23),(R (R Z7374 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z391,(R Z4030 u8 8),Z391,Z391⟩,⟨(R (R u90 Z1354 90) u94 94),Z5201,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2218 43),Z6780,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3011 43),Z7497,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z614 u80 80),Z4498,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1516 u94 94),Z5407,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),Z6934,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7674,Z3263,Z3263⟩⟩,⟨⟨Z991,(R Z4741 u8 8),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5770,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7237 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,(R Z4788 u8 8),Z1017,Z1017⟩,⟨(R u107 Z1818 107),Z5813,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u60 60),(R (R Z7316 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z186,Z3879,Z186,Z186⟩,⟨(R u87 Z1196 87),Z4991,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2063,Z6440,Z2063,Z2063⟩,⟨Z2847,Z7401,Z2847,Z2847⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4100,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,Z5270,Z1408,Z1408⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3095 124),(R Z7577 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4568,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1601,(R Z5681 u102 102),Z1601,Z1601⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6981 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,Z7759,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,(R Z4845 u8 8),Z1037,Z1037⟩,⟨Z1870,(R Z6028 u64 64),Z1870,Z1870⟩,⟨(R u49 Z2694 49),(R (R Z7333 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3970,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1237 87),Z5012,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2099 u102 102),(R Z6596 u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2874,Z7430,Z2874,Z2874⟩⟩,⟨⟨Z512,Z4232,Z512,Z512⟩,⟨(R u124 (R u90 Z1443 90) 124),Z5309,(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨(R u107 Z2277 107),Z6843,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3143 109),Z7612,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4619,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5719,Z1617,Z1617⟩,⟨(R u113 Z2509 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,(R Z7784 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1103 22),(R Z4867 u8 8),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1955,(R (R Z6272 u16 16) u80 80),Z1955,Z1955⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7358 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z335,(R Z4008 u8 8),Z335,Z335⟩,⟨Z1292,(R Z5032 u102 102),Z1292,Z1292⟩,⟨Z2178,(R (R Z6764 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7463,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z567,Z4312,Z567,Z567⟩,⟨Z1468,Z5375,Z1468,Z1468⟩,⟨(R u109 Z2317 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3234 u64 64),(R Z7654 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4692,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1672 u80 80) u94 94),Z5754,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R Z7138 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,(R Z7839 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,Z3827,Z161,Z161⟩,⟨(R u87 Z1178 87),(R Z4890 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,Z6336,Z2021,Z2021⟩,⟨Z2818,(R (R Z7378 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R Z400 u80 80),(R Z4035 u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5249,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2224 43),Z6785,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3019 43),Z7507,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u62 Z1523 62),(R Z5655 u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6942,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3298,Z7679,Z3298,Z3298⟩⟩,⟨⟨Z995,(R Z4745 u8 8),Z995,Z995⟩,⟨Z1748,Z5778,Z1748,Z1748⟩,⟨Z2574,(R (R Z7295 u16 16) u80 80),Z2574,Z2574⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,(R Z4792 u8 8),Z1021,Z1021⟩,⟨Z1833,(R Z5823 u102 102),Z1833,Z1833⟩,⟨(R u124 Z2665 124),(R (R Z7321 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,⟨(R u87 Z1200 87),Z4995,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2081,Z6476,Z2081,Z2081⟩,⟨Z2856,(R Z7410 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),Z4120,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,Z5276,Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R Z6817 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3099 124),Z7592,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4588,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1605,Z5693,Z1605,Z1605⟩,⟨(R Z2484 u80 80),(R Z7002 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3357,(R Z7769 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R Z4851 u8 8) u102 102),Z1042,Z1042⟩,⟨Z1882,(R Z6136 u94 94),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z3976 u8 8),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1247,Z5016,Z1247,Z1247⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6674,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2879,Z7447,Z2879,Z2879⟩⟩,⟨⟨(R u43 Z531 43),Z4265,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u124 Z1449 124),(R Z5355 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2301 45),(R Z6850 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),(R Z7622 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4626 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,(R Z5726 u102 102),Z1626,Z1626⟩,⟨(R u113 Z2514 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R (R Z7790 u64 64) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1107 22),(R Z4871 u8 8),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1966,(R (R Z6284 u16 16) u80 80),Z1966,Z1966⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4015 u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1336 90),Z5043,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2204,(R (R Z6769 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u62 Z2963 62),Z7474,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4478,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1490,Z5381,Z1490,Z1490⟩,⟨(R u109 Z2323 109),(R (R Z6922 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3238,(R (R Z7659 u64 64) u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z968 87),Z4696,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1676 u80 80),Z5760,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3521⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3842,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1182 87),(R Z4900 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,Z6356,Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R Z7384 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4048 u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1364,Z5253,Z1364,Z1364⟩,⟨(R u107 Z2228 107),Z6791,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7526,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4528,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,Z5663,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6955,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3308 124),(R Z7686 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z999,(R Z4768 u8 8),Z999,Z999⟩,⟨Z1772,(R Z5789 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2590 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,(R (R Z4776 u8 8) u102 102),Z1004,Z1004⟩,⟨(R Z1780 u102 102),Z5798,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R (R Z7305 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z176,Z3868,Z176,Z176⟩,⟨(R u87 Z1187 87),Z4933,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,Z6392,Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R (R Z7392 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,(R Z5260 u102 102),Z1383,Z1383⟩,⟨(R u107 Z2234 107),(R Z6797 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),Z7557,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4552,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,Z5668,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6966,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3321,(R Z7736 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1028,(R Z4838 u8 8),Z1028,Z1028⟩,⟨Z1853,Z5843,Z1853,Z1853⟩,⟨(R u124 Z2672 124),(R (R Z7326 u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z3895 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1219,Z5002,Z1219,Z1219⟩,⟨Z2092,Z6560,Z2092,Z2092⟩,⟨(R Z2866 u64 64),Z7418,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4212,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1430,Z5281,Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z6824,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3104 124),(R Z7597 u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4599,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z5710,Z1610,Z1610⟩,⟨(R u49 Z2496 49),Z7023,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3408,(R Z7776 u94 94),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),(R Z4858 u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1888,(R (R Z6246 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z3987 u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),Z5023,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2884,(R Z7454 u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z551 107),Z4276,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 (R u90 Z1454 90) 124),Z5363,(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨(R u45 Z2310 45),Z6858,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7643 u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u22 Z895 22),(R Z4648 u102 102),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5738,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7098 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,Z7812,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3797,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1112 22),(R (R Z4878 u8 8) u102 102),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2006,Z6302,Z2006,Z2006⟩,⟨Z2795,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z382,(R Z4023 u8 8),Z382,Z382⟩,⟨(R u90 Z1348 90),Z5197,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2214 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7485 u64 64),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨Z605,Z4492,Z605,Z605⟩,⟨(R Z1513 u94 94),(R Z5391 u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z6928 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7668,Z3260,Z3260⟩⟩,⟨⟨Z986,(R Z4735 u8 8),Z986,Z986⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5767 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1008,(R Z4780 u8 8),Z1008,Z1008⟩,⟨(R u43 Z1789 43),Z5806,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2650 u60 60),(R (R Z7310 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z180,Z3876,Z180,Z180⟩,⟨(R u87 Z1191 87),Z4943,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,Z6420,Z2057,Z2057⟩,⟨Z2843,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,⟨Z1394,Z5267,Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z6808,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3089 124),Z7570,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4560 u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1591,Z5675,Z1591,Z1591⟩,⟨(R Z2456 u64 64),Z6976,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,Z7744,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z4842 u8 8),Z1032,Z1032⟩,⟨Z1862,(R (R Z5968 u16 16) u80 80),Z1862,Z1862⟩,⟨Z2681,(R (R Z7330 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3930,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1234 87),Z5007,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2096 u102 102),(R Z6585 u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2870,(R Z7425 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4220,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),Z5294,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6839 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7601 u94 94),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4608,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1614,Z5716,Z1614,Z1614⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3417,(R (R Z7781 u64 64) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1100 22),(R Z4862 u8 8),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z331,(R Z4003 u8 8),Z331,Z331⟩,⟨(R u90 Z1284 90),(R Z5029 u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨Z2889,(R Z7458 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z558 107),Z4292,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u124 Z1459 124),Z5368,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2314 109),(R Z6877 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z7649,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z929 90),Z4672,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1658,Z5746,Z1658,Z1658⟩,⟨(R u49 Z2523 49),(R Z7117 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7833,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u87 Z1175 87),(R Z4884 u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,Z6320,Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R (R Z7375 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z392,(R Z4031 u8 8),Z392,Z392⟩,⟨(R (R u90 Z1355 90) u94 94),Z5207,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2221 43),Z6781,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3015 43),(R Z7500 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z615,Z4500,Z615,Z615⟩,⟨(R Z1517 u94 94),Z5408,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6936,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u124 Z3295 124),Z7675,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z992,(R Z4742 u8 8),Z992,Z992⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R (R Z7264 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R Z4789 u8 8),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R Z5817 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u60 60),(R (R Z7318 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R u87 Z1197 87),Z4992,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2066,(R Z6448 u64 64),Z2066,Z2066⟩,⟨Z2850,(R Z7402 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u26 26),Z4104,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1409,Z5271,Z1409,Z1409⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R Z7588 u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4572,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1602,(R Z5683 u102 102),Z1602,Z1602⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6992 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z4848 u8 8),Z1038,Z1038⟩,⟨Z1875,(R (R Z6040 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z3973 u8 8),Z244,Z244⟩,⟨Z1244,(R Z5013 u102 102),Z1244,Z1244⟩,⟨Z2100,(R (R Z6598 u64 64) u94 94),Z2100,Z2100⟩,⟨Z2875,(R Z7433 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u43 Z519 43),Z4236,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1446 124),Z5352,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6844,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3145 109),Z7613,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),Z5720,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2510 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,(R (R Z7786 u64 64) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u22 Z1104 22),(R (R Z4868 u8 8) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1956,(R (R Z6276 u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R Z7359 u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4010 u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1293,(R Z5035 u102 102),Z1293,Z1293⟩,⟨Z2201,(R (R Z6765 u16 16) u80 80),Z2201,Z2201⟩,⟨Z2942,Z7468,Z2942,Z2942⟩⟩,⟨⟨Z579,Z4472,Z579,Z579⟩,⟨Z1471,Z5376,Z1471,Z1471⟩,⟨(R u109 Z2319 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),(R Z7655 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4693,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1673 u94 94),Z5755,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2527 49),(R Z7141 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3505,Z7843,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1179 87),(R Z4893 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2022,Z6340,Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (R Z7379 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4036 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R Z5250 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6786,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7511 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4518,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5658,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u109 Z2356 109),(R Z6945 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3299,(R Z7681 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z996,(R Z4746 u8 8),Z996,Z996⟩,⟨Z1754,Z5779,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z4793 u8 8),Z1023,Z1023⟩,⟨Z1837,(R Z5824 u102 102),Z1837,Z1837⟩,⟨Z2667,(R (R Z7322 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z191,Z3884,Z191,Z191⟩,⟨Z1201,Z4996,Z1201,Z1201⟩,⟨Z2082,Z6478,Z2082,Z2082⟩,⟨Z2859,Z7411,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),Z4192,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,(R Z5277 u102 102),Z1413,Z1413⟩,⟨(R u43 Z2247 43),Z6819,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3100 124),Z7593,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z724,(R Z4592 u102 102),Z724,Z724⟩,⟨(R u87 Z1606 87),Z5698,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2485 u80 80),(R Z7003 u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3359,(R Z7770 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1068 u23 23),(R Z4852 u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R (R Z6236 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z3981 u8 8),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1253 u86 86),Z5017,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6680,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2880,Z7448,Z2880,Z2880⟩⟩,⟨⟨(R u107 Z542 107),Z4266,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1450 90),Z5356,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2306 45),(R Z6851 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3153 u126 126),Z7623,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1627,(R Z5727 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z7069,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,(R (R Z7793 u64 64) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1108 22),(R Z4872 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1967,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1967,Z1967⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4016 u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1341 90),Z5047,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2205,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2205,Z2205⟩,⟨(R (R Z2970 u26 26) u60 60),Z7475,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4480,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1503,(R Z5382 u102 102),Z1503,Z1503⟩,⟨(R u109 Z2324 109),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,Z7661,Z3246,Z3246⟩⟩,⟨⟨(R u87 Z969 87),Z4708,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5761 u102 102),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3847,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1183 87),Z4925,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,(R Z6366 u94 94),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R Z7385 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z405 u80 80),Z4056,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1365,Z5254,Z1365,Z1365⟩,⟨(R u107 Z2229 107),(R Z6792 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),Z7527,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4530,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R Z5664 u102 102),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6958 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3309 124),(R Z7687 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1000,(R Z4772 u8 8),Z1000,Z1000⟩,⟨Z1773,(R Z5790 u102 102),Z1773,Z1773⟩,⟨(R u113 Z2602 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1005,(R Z4777 u8 8),Z1005,Z1005⟩,⟨Z1781,Z5801,Z1781,Z1781⟩,⟨Z2628,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z177,Z3873,Z177,Z177⟩,⟨(R u87 Z1188 87),Z4940,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(R Z6400 u64 64),Z2052,Z2052⟩,⟨Z2834,(R (R Z7393 u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),Z4082,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,Z5262,Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6801,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3083 124),(R Z7563 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 Z660 109),Z4554,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z5671,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6967,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3322,(R Z7737 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R Z4839 u8 8),Z1029,Z1029⟩,⟨Z1856,Z5853,Z1856,Z1856⟩,⟨Z2673,(R (R Z7327 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3906,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5003,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2093,(R Z6572 u94 94),Z2093,Z2093⟩,⟨Z2867,Z7419,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z498 78),Z4216,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5284,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6825,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3105,(R Z7598 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),Z4600,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,Z5711,Z1611,Z1611⟩,⟨(R u49 Z2497 49),(R Z7026 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3412,(R Z7777 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1097 22),(R Z4859 u8 8),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1889,(R (R Z6248 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2731,(R (R (R Z7344 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z328,(R Z3988 u8 8),Z328,Z328⟩,⟨(R Z1279 u26 26),Z5024,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2885,(R Z7455 u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z554 107),Z4280,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 (R u90 Z1455 90) 124),Z5364,(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨(R u45 Z2311 45),Z6863,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7646,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4652,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5739,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z7103,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3493,(R Z7814 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1113 22),(R (R Z4879 u8 8) u102 102),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2009,Z6304,Z2009,Z2009⟩,⟨Z2801,(R (R Z7372 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z383,(R Z4026 u8 8),Z383,Z383⟩,⟨(R u90 Z1349 90),Z5198,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2216 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2992 90),(R Z7487 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z612 u80 80),Z4494,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1514 u94 94),Z5397,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,Z6932,Z2329,Z2329⟩,⟨Z3261,(R Z7672 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z989,(R Z4739 u8 8),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5768,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R Z4783 u8 8),Z1009,Z1009⟩,⟨(R u43 Z1801 43),Z5807,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2651,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z184,Z3877,Z184,Z184⟩,⟨(R u87 Z1192 87),Z4945,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,Z6428,Z2060,Z2060⟩,⟨Z2844,Z7398,Z2844,Z2844⟩⟩,⟨⟨Z463,(R Z4092 u102 102),Z463,Z463⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨(R u107 Z2239 107),(R Z6809 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3090 124),Z7573,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z715 78),Z4562,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1599,Z5679,Z1599,Z1599⟩,⟨(R Z2457 u16 16),Z6977,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3326,Z7750,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1033,(R Z4843 u8 8),Z1033,Z1033⟩,⟨Z1863,(R Z5996 u94 94),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1235 87),Z5008,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2097 u102 102),(R Z6586 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2871,Z7428,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),(R Z4224 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1441 90),Z5299,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2275 107),Z6840,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7604 u64 64) u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z775 u80 80),Z4617,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1615 87),(R Z5717 u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2507 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3418,(R Z7782 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1101 22),(R Z4863 u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1939 u102 102),(R (R Z6264 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2750 22),(R (R Z7354 u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4004 u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1286 90),(R Z5030 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2176,Z6735,Z2176,Z2176⟩,⟨Z2891,(R Z7459 u94 94),Z2891,Z2891⟩⟩,⟨⟨Z559,Z4296,Z559,Z559⟩,⟨Z1466,Z5372,Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z6878,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3229,(R Z7652 u94 94),Z3229,Z3229⟩⟩,⟨⟨(R Z932 u86 86),Z4676,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1660,Z5749,Z1660,Z1660⟩,⟨(R u49 Z2524 49),(R Z7128 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7834,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R u87 Z1176 87),(R Z4885 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2815,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z395,(R Z4032 u8 8),Z395,Z395⟩,⟨(R (R u90 Z1356 90) u94 94),Z5247,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2222 43),Z6783,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),Z7502,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z616 u80 80),Z4512,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1518,Z5411,Z1518,Z1518⟩,⟨(R u45 Z2334 45),(R Z6937 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),(R Z7677 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z993,(R (R Z4743 u8 8) u102 102),Z993,Z993⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,⟨(R u113 Z2557 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R Z4790 u8 8),Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z5818 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2659 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R u87 Z1198 87),Z4993,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2072 u8 8),(R Z6458 u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2852,Z7406,Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4106,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨(R u43 Z2243 43),Z6814,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3097 124),Z7590,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4574,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u87 Z1603 87),Z5687,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2482,Z6996,Z2482,Z2482⟩,⟨Z3352,Z7763,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1040,(R Z4849 u8 8),Z1040,Z1040⟩,⟨Z1878,Z6120,Z1878,Z1878⟩,⟨(R u113 Z2712 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,(R Z3974 u8 8),Z247,Z247⟩,⟨Z1245,Z5014,Z1245,Z1245⟩,⟨(R Z2101 u102 102),(R (R Z6600 u64 64) u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2877,(R Z7444 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u43 Z522 43),Z4240,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1447,Z5353,Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R Z6847 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3147 109),Z7618,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4624 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1621,Z5721,Z1621,Z1621⟩,⟨(R u113 Z2511 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,(R Z7787 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1105 22),(R Z4869 u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1964,(R (R Z6278 u16 16) u80 80),Z1964,Z1964⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (R Z7362 u16 16) u80 80) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4011 u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1306,Z5038,Z1306,Z1306⟩,⟨Z2202,(R (R Z6766 u16 16) u80 80),Z2202,Z2202⟩,⟨Z2946,Z7469,Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),Z4474,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,Z5377,Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3236 u64 64),(R Z7656 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,Z4694,Z960,Z960⟩,⟨(R (R Z1674 u80 80) u94 94),Z5756,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u49 Z2528 49),(R (R Z7144 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,(R Z7845 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1180 87),(R Z4894 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,Z6342,Z2043,Z2043⟩,⟨Z2821,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z402,(R Z4046 u8 8),Z402,Z402⟩,⟨Z1361,Z5251,Z1361,Z1361⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7522 u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4520,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u62 (R u22 Z1534 22) 62),Z5659,(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6946,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3300,Z7682,Z3300,Z3300⟩⟩,⟨⟨Z997,(R Z4747 u8 8),Z997,Z997⟩,⟨Z1755,Z5782,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z4794 u8 8),Z1024,Z1024⟩,⟨Z1841,(R Z5827 u102 102),Z1841,Z1841⟩,⟨(R u124 Z2668 124),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z192,Z3885,Z192,Z192⟩,⟨(R u22 Z1212 22),Z4997,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨(R Z2861 u64 64),Z7413,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4206,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1418,Z5278,Z1418,Z1418⟩,⟨(R u43 Z2249 43),(R Z6820 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3101 124),Z7594,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z738,Z4594,Z738,Z738⟩,⟨(R u87 Z1607 87),Z5701,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2486 u80 80),(R Z7004 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3385,(R Z7772 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1082 87),(R Z4853 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1885,(R (R Z6240 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z3982 u8 8),Z300,Z300⟩,⟨Z1254,Z5020,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6688 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2881,Z7449,Z2881,Z2881⟩⟩,⟨⟨(R u107 Z545 107),Z4267,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1451 90),Z5357,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2307 45),(R Z6852 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u62 Z3163 62),(R Z7626 u64 64),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R Z5728 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R Z7073 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R (R Z7795 u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1109 22),(R Z4875 u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1968,Z6296,Z1968,Z1968⟩,⟨Z2787,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4019 u8 8) u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1342 90),Z5050,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2206,(R (R Z6772 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7478 u64 64),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4484 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1505,Z5383,Z1505,Z1505⟩,⟨(R u109 Z2325 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3252,Z7663,Z3252,Z3252⟩⟩,⟨⟨Z970,Z4719,Z970,Z970⟩,⟨Z1678,(R Z5762 u102 102),Z1678,Z1678⟩,⟨(R u113 Z2549 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,⟨(R u87 Z1184 87),Z4926,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,(R Z6368 u94 94),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4060,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1367,Z5257,Z1367,Z1367⟩,⟨(R u107 Z2230 107),Z6793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z7532 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4534,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,Z5665,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6959,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3314 u126 126),(R Z7733 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1001,(R Z4773 u8 8),Z1001,Z1001⟩,⟨Z1777,(R Z5791 u102 102),Z1777,Z1777⟩,⟨(R u113 Z2605 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1006,(R Z4778 u8 8),Z1006,Z1006⟩,⟨(R Z1782 u102 102),Z5802,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2647,(R (R Z7307 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,⟨(R u87 Z1189 87),Z4941,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,Z6404,Z2054,Z2054⟩,⟨Z2840,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5263,Z1388,Z1388⟩,⟨(R u107 Z2236 107),Z6802,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3085 124),Z7568,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 Z663 109),Z4556,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,(R Z5672 u102 102),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6970 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3323,(R Z7738 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z4840 u8 8),Z1030,Z1030⟩,⟨Z1858,Z5859,Z1858,Z1858⟩,⟨(R u124 Z2674 124),(R (R Z7328 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3910,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1232 87),(R Z5004 u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2094,(R Z6582 u94 94),Z2094,Z2094⟩,⟨Z2868,(R Z7422 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z499 90),Z4217,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z5286 u102 102),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2272 107),Z6827,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7599 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z772 u80 80),Z4602,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1612 87),Z5712,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2500 49),Z7027,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3413,(R Z7778 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1098 22),(R (R Z4860 u8 8) u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1890,(R (R Z6256 u16 16) u80 80),Z1890,Z1890⟩,⟨Z2734,(R (R Z7345 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z329 87),(R Z4001 u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1281 90),Z5025,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,Z6716,Z2155,Z2155⟩,⟨Z2886,(R Z7456 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z556 107),(R Z4284 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1457 124),(R Z5365 u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2312 45),(R Z6873 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3182 62) u64 64),Z7647,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),Z4656,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5742,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7106 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R Z7816 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),(R (R Z4882 u8 8) u102 102),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2012,(R Z6314 u94 94),Z2012,Z2012⟩,⟨Z2804,(R (R Z7373 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z386,(R Z4028 u8 8),Z386,Z386⟩,⟨(R u90 Z1353 90),Z5199,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2217 43),Z6779,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2999,Z7496,Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),Z4496,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1515 u94 94),Z5398,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),Z6933,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,Z7673,Z3262,Z3262⟩⟩,⟨⟨Z990,(R Z4740 u8 8),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5769,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z7234,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z4787 u8 8),Z1016,Z1016⟩,⟨(R u107 Z1815 107),Z5810,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2652 u60 60),(R (R Z7315 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z185,Z3878,Z185,Z185⟩,⟨(R u87 Z1193 87),Z4951,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,Z6434,Z2061,Z2061⟩,⟨Z2846,Z7399,Z2846,Z2846⟩⟩,⟨⟨Z474,Z4096,Z474,Z474⟩,⟨Z1407,(R Z5269 u102 102),Z1407,Z1407⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3091 124),Z7574,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4564,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),(R Z5680 u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6978,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,Z7755,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1036,(R Z4844 u8 8),Z1036,Z1036⟩,⟨Z1867,Z6020,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z7332 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3954,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1236 87),Z5011,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2098 u102 102),(R Z6588 u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2873,Z7429,Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4228,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),Z5303,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6841,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u45 Z3121 45),Z7608,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z776,Z4618,Z776,Z776⟩,⟨(R u87 Z1616 87),Z5718,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2508 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,(R Z7783 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),(R Z4864 u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1949,(R (R Z6268 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z7357 u16 16) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4007 u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1287 90),(R Z5031 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2177,Z6752,Z2177,Z2177⟩,⟨(R u49 Z2902 49),(R (R Z7460 u64 64) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,Z4300,Z565,Z565⟩,⟨Z1467,(R Z5374 u102 102),Z1467,Z1467⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3232 u64 64),(R Z7653 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4680,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1669,(R Z5753 u102 102),Z1669,Z1669⟩,⟨(R u49 Z2525 49),Z7133,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,Z7837,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,⟨(R u87 Z1177 87),(R Z4889 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,Z6334,Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (R Z7377 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z398,(R Z4034 u8 8),Z398,Z398⟩,⟨(R (R u90 Z1358 90) u94 94),Z5248,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2223 43),(R Z6784 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),(R Z7503 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z617 u80 80),Z4514,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u22 Z1521 22),Z5653,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6941,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3297 124),Z7678,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z994,(R Z4744 u8 8),Z994,Z994⟩,⟨Z1743,Z5775,Z1743,Z1743⟩,⟨(R u113 Z2558 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1020,(R (R Z4791 u8 8) u102 102),Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R Z5819 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2663 124),(R (R Z7320 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z189,Z3882,Z189,Z189⟩,⟨(R u87 Z1199 87),(R Z4994 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,(R Z6460 u94 94),Z2080,Z2080⟩,⟨Z2853,Z7407,Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4108,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,Z5273,Z1411,Z1411⟩,⟨(R u43 Z2244 43),Z6815,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3098 124),Z7591,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4576,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1604,Z5688,Z1604,Z1604⟩,⟨(R Z2483 u80 80),Z6997,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3355,(R Z7765 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R Z4850 u8 8),Z1041,Z1041⟩,⟨Z1881,(R Z6134 u94 94),Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z3975 u8 8),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1246,Z5015,Z1246,Z1246⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6616,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z7445,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z525 43),Z4252,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u124 Z1448 124),Z5354,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2300 45),(R Z6849 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3150 109),Z7619,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4625 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5724,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7788 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1106 22),(R Z4870 u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1965,(R (R Z6280 u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z7363 u16 16) u80 80) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4012 u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1335 90),Z5042,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,(R (R Z6767 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u62 Z2952 62),(R Z7473 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4476,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1489,Z5378,Z1489,Z1489⟩,⟨(R u109 Z2321 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,(R Z7657 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z967 87),Z4695,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5757,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2529 49),Z7149,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩⟩,⟨⟨⟨Z165,Z3831,Z165,Z165⟩,⟨(R u87 Z1181 87),(R Z4897 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R Z6348 u64 64),Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R (R Z7383 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4047 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1362,Z5252,Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z6789,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7523,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4524 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5662,Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6950 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3307 124),(R Z7684 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z998,(R Z4750 u8 8),Z998,Z998⟩,⟨Z1756,Z5785,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1026,(R Z4795 u8 8),Z1026,Z1026⟩,⟨Z1849,(R Z5828 u102 102),Z1849,Z1849⟩,⟨(R u124 Z2669 124),(R (R Z7324 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u22 Z1214 22),Z4998,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2084,(R Z6490 u64 64),Z2084,Z2084⟩,⟨(R Z2862 u64 64),(R Z7414 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4208,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,Z5279,Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6822,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3102 124),Z7595,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4596,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,Z5708,Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R Z7005 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3388,(R Z7773 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1083 87),(R Z4854 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1886,(R (R Z6242 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z315,(R Z3983 u8 8),Z315,Z315⟩,⟨(R Z1275 u26 26),(R Z5021 u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6697 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,(R Z7452 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z547 107),Z4270,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 (R u90 Z1452 90) 124),Z5358,(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨(R u45 Z2308 45),(R Z6853 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 Z3176 62),(R Z7629 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4632 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1636,Z5733,Z1636,Z1636⟩,⟨(R u113 Z2517 113),Z7078,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7796 u64 64) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1110 22),(R (R Z4876 u8 8) u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1969,Z6298,Z1969,Z1969⟩,⟨Z2790,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2790,Z2790⟩⟩,⟨⟨Z348,(R (R Z4020 u8 8) u102 102),Z348,Z348⟩,⟨(R u90 Z1343 90),Z5053,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2212 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2986 124),Z7479,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,Z4488,Z593,Z593⟩,⟨Z1506,Z5385,Z1506,Z1506⟩,⟨(R u109 Z2326 109),(R (R Z6926 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3255,(R Z7666 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),Z4720,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5763 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,⟨(R u87 Z1185 87),Z4927,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,Z6384,Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R (R Z7388 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4074,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R Z7534 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4536,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,Z5666,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6961,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3317,(R Z7734 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1002,(R Z4774 u8 8),Z1002,Z1002⟩,⟨(R Z1778 u102 102),(R Z5792 u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27894 ok27894)
