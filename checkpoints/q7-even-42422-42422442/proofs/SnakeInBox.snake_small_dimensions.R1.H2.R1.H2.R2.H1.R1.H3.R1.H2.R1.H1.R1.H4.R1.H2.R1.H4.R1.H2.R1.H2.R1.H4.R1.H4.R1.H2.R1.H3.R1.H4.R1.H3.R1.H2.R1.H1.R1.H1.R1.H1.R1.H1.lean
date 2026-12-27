import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 6493992579054663139336) (lf 57349)) (node (lf 56628540153895) (lf 878296496611885096) (lf 1062939679261163556) (lf 56628540153895)) (node (lf 68723570860077) (lf 6862945483724127797272) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056415) (lf 7822257251347178405932) (lf 2056415) (lf 2056415))) (node (node (lf 84122371432583) (lf 3277107) (lf 9002947931467330224136) (lf 84122371432583)) (node (lf 32438747504683) (lf 878307492936286266) (lf 7674638261661448142890) (lf 32438747504683)) (node (lf 614467) (lf 954846689524023320) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 116553870311470) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559497) (lf 3490145) (lf 104457765879820) (lf 114910844559497)) (node (lf 34637770711055) (lf 819738704729260056) (lf 1153055656837546032) (lf 34637770711055)) (node (lf 8560262142083443753096) (lf 7600896314765679738910) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389500973) (lf 102262903504954) (lf 8389500973) (lf 8389500973))) (node (node (lf 972878684850667668) (lf 107214598701110) (lf 8560226076996030562318) (lf 972878684850667668)) (node (lf 93696104703966975552176150) (lf 1008906381753581622) (lf 140753863868476) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 819747499211669544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 123153356161100) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597575) (lf 3244303) (lf 8707610875103090622472) (lf 1597575)) (node (lf 1384489) (lf 878304193461829676) (lf 8781587017975575740452) (lf 1384489)) (node (lf 69823350956063) (lf 8264916047727113371672) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 900814491527741484) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454313395251101828) (lf 3277117) (lf 936826793187459084) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 1008911880586788928) (lf 8560226092389193351210) (lf 8633913990596238000266)) (node (lf 117111478853765) (lf 1143997876692516888) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 139646433427502) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074131) (lf 3408241) (lf 1062963868517138444) (lf 46730922074131)) (node (lf 106114751766697) (lf 864777999537930270) (lf 882806686598266936) (lf 106114751766697)) (node (lf 100344827939109294114897932) (lf 8265042151815214858270) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076637231) (lf 900825486644019264) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1261716) (lf 9664659491) (lf 8707691946493453205524) (lf 1261716)) (node (lf 35737953558569) (lf 1008911879311720512) (lf 8781695121958818873412) (lf 35737953558569)) (node (lf 581655) (lf 7822320299542938452008) (lf 581655) (lf 581655)) (node (lf 8523833403) (lf 116556555026516) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630814725) (lf 3473695) (lf 7674638242969750470664) (lf 4630814725)) (node (lf 57727112224777) (lf 1144008874291871788) (lf 8560081975002093977638) (lf 57727112224777)) (node (lf 140200686117023) (lf 819738700165857304) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 9371900847131911159852) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 909820593553129611) (lf 3424585) (lf 1071946878649925644) (lf 909820593553129611)) (node (lf 33538393350157) (lf 1144024269602144328) (lf 855780690384879664) (lf 33538393350157)) (node (lf 15503777927) (lf 6715389548831227346974) (lf 15503777927) (lf 15503777927)) (node (lf 8121032805) (lf 7822320307239519846454) (lf 8121032805) (lf 8121032805))) (node (node (lf 1745045) (lf 3187075) (lf 7674584203072756809742) (lf 1745045)) (node (lf 12550856883) (lf 954855489643642920) (lf 8707800052675719594040) (lf 12550856883)) (node (lf 8781650092016033906830) (lf 9371900839435329765406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315726417) (lf 1008911877969543232) (lf 7315726417) (lf 7315726417))) (node (node (lf 8191210140077751713934) (lf 878307490654584856) (lf 8707610890496253411364) (lf 8191210140077751713934)) (node (lf 106115288719529) (lf 139647641436236) (lf 9003074085033454960744) (lf 106115288719529)) (node (lf 2023575) (lf 954855488301465640) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 882802290363760688) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 1044909887320457224) (lf 13355786375)) (node (lf 101716705222821) (lf 13087211566) (lf 7674701309857208188966) (lf 101716705222821)) (node (lf 35738222010417) (lf 7379562404179991855128) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876131) (lf 864793387331960878) (lf 1876131) (lf 1876131))) (node (node (lf 9961593105864873598982) (lf 3424597) (lf 1062942977795899404) (lf 9961593105864873598982)) (node (lf 129754184655012) (lf 1008922877850550356) (lf 8707746005082144538672) (lf 129754184655012)) (node (lf 114912455614601) (lf 954849988058660894) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181262891) (lf 1144014369366966326) (lf 7181262891) (lf 7181262891))) (node (node (lf 12282159239) (lf 10939924547) (lf 7674647253467540111374) (lf 12282159239)) (node (lf 16443187365) (lf 1144008873016803372) (lf 1044942872669356092) (lf 16443187365)) (node (lf 123159329751240) (lf 774711502937882664) (lf 123159329751240) (lf 123159329751240)) (node (lf 68727597867093) (lf 9371900862525073948744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351717) (lf 107212987285534) (lf 8707655926492527198244) (lf 1351717)) (node (lf 67624059232299) (lf 6346391613663047041048) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101272265) (lf 94566053429292) (lf 15101272265) (lf 15101272265)) (node (lf 17249059008) (lf 828737101985054728) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 7674584199774221926408) (lf 155655)) (node (lf 88859811120685952419553314) (lf 900827139132686376) (lf 7674701308757696561188) (lf 88859811120685952419553314)) (node (lf 1423205656064114732) (lf 7822176175558769311768) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1728667) (lf 9371783753541599313964) (lf 1728667) (lf 1728667))) (node (node (lf 110512261111943) (lf 3522871) (lf 1153049057083326472) (lf 110512261111943)) (node (lf 58827831894059) (lf 954870335869190202) (lf 8707664936990316838954) (lf 58827831894059)) (node (lf 1613893) (lf 1143997876692156440) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 139646433067054) (lf 7852564517) (lf 7852564517))) (node (node (lf 114361021636750) (lf 3260771) (lf 129749620326412) (lf 114361021636750)) (node (lf 91277957943850287122137102) (lf 83572548010008) (lf 1062947375842558002) (lf 91277957943850287122137102)) (node (lf 5167996939) (lf 837756400431480862) (lf 5167996939) (lf 5167996939)) (node (lf 15906717924) (lf 8265096210403906191418) (lf 15906717924) (lf 15906717924))) (node (node (lf 1269787) (lf 107215269789760) (lf 8781695092272004923406) (lf 1269787)) (node (lf 105015777091751) (lf 864793392700719162) (lf 8560226103384309628990) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 7822257249148155150376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 139646433427532) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3195157) (lf 6494019600652427411464) (lf 1335443)) (node (lf 57727112241189) (lf 878307491996762156) (lf 9003056033251550101540) (lf 57727112241189)) (node (lf 34638576082975) (lf 819738698689396760) (lf 34638576082975) (lf 34638576082975)) (node (lf 778319) (lf 954857684640301100) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3440961) (lf 792714901499052044) (lf 1138699)) (node (lf 33538393350187) (lf 105561169879104) (lf 9003074050948594499626) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 6715371534432717832222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 7822257256844736544822) (lf 7986798631) (lf 7986798631))) (node (node (lf 1243039678052057092) (lf 3506545) (lf 140753058463756) (lf 1243039678052057092)) (node (lf 105564995944616) (lf 1008893187614048286) (lf 1071957873766400056) (lf 105564995944616)) (node (lf 100949364644900102929465414) (lf 927828389892030494) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 1008911876090331200) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14765211796) (lf 13087408252) (lf 7674728321559367811092) (lf 14765211796)) (node (lf 66524279136297) (lf 109960827076680) (lf 9003074065242245660740) (lf 66524279136297)) (node (lf 1827033) (lf 9371846801737359360040) (lf 1827033) (lf 1827033)) (node (lf 16846315707) (lf 1144037459111116896) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1153018270757289992) (lf 11074183301)) (node (lf 57728185999369) (lf 102265520603182) (lf 8560090982201348735014) (lf 57728185999369)) (node (lf 140200551833759) (lf 819738703118647320) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1144008871808794668) (lf 843877) (lf 843877))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 91263491948556) (lf 9887797121270128132100)) (node (lf 59927477723173) (lf 123158389325900) (lf 1062946276330930224) (lf 59927477723173)) (node (lf 40136939708425) (lf 774706002426953758) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1008906378532192310) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 3416479) (lf 1153011674090078222) (lf 3691192343)) (node (lf 16308986035) (lf 1144006673993547816) (lf 9003056044246666379320) (lf 16308986035)) (node (lf 5436465229) (lf 86869741076510) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 927851479636213832) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 6510092313) (lf 83567984533528) (lf 6789167521225479897124) (lf 6510092313)) (node (lf 12953526425) (lf 1144027564714475598) (lf 9003083094431732973676) (lf 12953526425)) (node (lf 5973385289) (lf 9371954888128416448552) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985967) (lf 140751649833016) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208417415) (lf 3457325) (lf 7674701293364533772296) (lf 11208417415)) (node (lf 128105521160357) (lf 878304194132918326) (lf 8560226090190170095654) (lf 128105521160357)) (node (lf 11806208975238779568176) (lf 8265006119719660945432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 102262634922030) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 3359063) (lf 855780690384781324) (lf 113809185431687)) (node (lf 61026184060971) (lf 123158389522528) (lf 8560226095687728234544) (lf 61026184060971)) (node (lf 114912455598217) (lf 1144001175226794014) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8265006138411358617658) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410071) (lf 83572547674136) (lf 882783596854083598) (lf 3825410071)) (node (lf 134152768077988) (lf 109960827043886) (lf 1062963868517138492) (lf 134152768077988)) (node (lf 123159329702032) (lf 837761893560336424) (lf 123159329702032) (lf 123159329702032)) (node (lf 13724918087124272316500) (lf 109959485259848) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10773348921001831055364) (lf 878307491057238046) (lf 8707664933691781955620) (lf 10773348921001831055364)) (node (lf 94905178124558541550600218) (lf 7084261376612771282968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761931) (lf 7084369473998944649260) (lf 761931) (lf 761931)) (node (lf 17248813248) (lf 1062924286097981448) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 1153011673687425032) (lf 1106053)) (node (lf 100616656707719) (lf 107213658980392) (lf 1153025969217847332) (lf 100616656707719)) (node (lf 35738356244527) (lf 774702701878804504) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956932425629850) (lf 7822284272944942678060) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3309881) (lf 1153052355618258952) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 1144021520219095098) (lf 1153022671085568042) (lf 90068884532266470469812234)) (node (lf 55531042054213) (lf 8265096191712208519192) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1008922871206674478) (lf 15638241477) (lf 15638241477))) (node (node (lf 3422724115) (lf 3211625) (lf 936853181466918924) (lf 3422724115)) (node (lf 35737416622121) (lf 83572548370456) (lf 8707800049377184710706) (lf 35737416622121)) (node (lf 42336231399437) (lf 7600923336363444011038) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307833233580) (lf 1008908579166224442) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1269907) (lf 9664299075) (lf 1153051256509267982) (lf 1269907)) (node (lf 135801968418983) (lf 1008908580776837178) (lf 1153049060707205182) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 9371783751342576058408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543863466164280) (lf 1008919574282502222) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 872488965) (lf 3375385) (lf 7674611221371986198536) (lf 872488965)) (node (lf 31338833174537) (lf 954857689941966892) (lf 1153051257985663012) (lf 31338833174537)) (node (lf 69823216672815) (lf 954846689523777560) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 1144008871808434220) (lf 1827023) (lf 1827023))) (node (node (lf 5033271307) (lf 3178821) (lf 765702099425329164) (lf 5033271307)) (node (lf 24741897609229) (lf 109964249628744) (lf 828759092486406192) (lf 24741897609229)) (node (lf 6912811079) (lf 756691603917439006) (lf 6912811079) (lf 6912811079)) (node (lf 15638257831) (lf 864791189114060854) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220755) (lf 3309941) (lf 140753461166092) (lf 1220755)) (node (lf 864788446778294416) (lf 774711504548495400) (lf 8707718987882426777656) (lf 864788446778294416)) (node (lf 100949364644899552838074382) (lf 86869740716062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017630414) (lf 7822347334334842257472) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 4228112399) (lf 878288798956634136) (lf 1153051256911921172) (lf 4228112399)) (node (lf 66524816023577) (lf 109960827437128) (lf 8781695128555888640080) (lf 66524816023577)) (node (lf 1728711) (lf 92367030419496) (lf 1728711) (lf 1728711)) (node (lf 68727329366077) (lf 936823495659749384) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 7231952413996934955016) (lf 1006706695)) (node (lf 92919941079177) (lf 10939367470) (lf 8560118003799113007142) (lf 92919941079177)) (node (lf 1144019871287656606) (lf 7379535382582227583000) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942183) (lf 900819985864507438) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3359055) (lf 1071947978161569804) (lf 1171471)) (node (lf 97318390292645) (lf 13087244364) (lf 7231979457584931782704) (lf 97318390292645)) (node (lf 57729259970569) (lf 774706005379743774) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 8265069186607118663734) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268893331) (lf 3539325) (lf 6567833601843698991118) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 864785696119324716) (lf 1153051259327840312) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 6715389554328785485864) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657384043480219696) (lf 109959484899400) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 303139) (lf 1008913529116033048) (lf 8707628904894762926116) (lf 303139)) (node (lf 1531963) (lf 1144030863249358932) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 819749693805674540) (lf 8120967257) (lf 8120967257)) (node (lf 140204578824383) (lf 17181696060) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40133852209157) (lf 3178801) (lf 1153025967338799112) (lf 40133852209157)) (node (lf 128104984289417) (lf 900827140072210486) (lf 8781695105466144456742) (lf 128104984289417)) (node (lf 141300197695665) (lf 900803493458673688) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 954868679756480558) (lf 1990851) (lf 1990851))) (node (node (lf 711647915559436422) (lf 3391835) (lf 1071953475719790604) (lf 711647915559436422)) (node (lf 34637904994319) (lf 10939760760) (lf 1153035865627951152) (lf 34637904994319)) (node (lf 119311039013001) (lf 7822239229252087496734) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 7822320309438543102010) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410057) (lf 89620802043934) (lf 1098956382189092878) (lf 3825410057)) (node (lf 1499191) (lf 9664659502) (lf 1062977062656868412) (lf 1499191)) (node (lf 942163) (lf 92367030173736) (lf 942163) (lf 942163)) (node (lf 134706416615636) (lf 1008919572671742028) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11342749829) (lf 927848736225869854) (lf 7674674287159932289060) (lf 11342749829)) (node (lf 138001528610987) (lf 7822131139562495524888) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 8264961094718503436332) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 7674485120582419595272) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 6789149491433807593480) (lf 1597573)) (node (lf 1035927981128999074) (lf 107213926809644) (lf 8781532974780047196196) (lf 1035927981128999074)) (node (lf 35738356211743) (lf 7379472332187444281368) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 9371810775139363586092) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261177481) (lf 3522875) (lf 792711602964119564) (lf 110512261177481)) (node (lf 129204227498123) (lf 107215269232704) (lf 140748897353770) (lf 129204227498123)) (node (lf 97926090784102505085681668) (lf 1008889887468552216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 123153356161070) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3359083) (lf 936856480001851404) (lf 12013707411)) (node (lf 3288703017) (lf 774706006990356510) (lf 1153049059901898802) (lf 3288703017)) (node (lf 59928551661581) (lf 864777998195752990) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927759) (lf 1144016568390189114) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671579275) (lf 116559172468820) (lf 7674638249566820237332) (lf 10671579275)) (node (lf 9076653869361651925142) (lf 900825488254632000) (lf 8707800059272789360708) (lf 9076653869361651925142)) (node (lf 729111) (lf 8265006128515753967656) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 1144027563506499662) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 6567833598545164107784) (lf 2483134469)) (node (lf 26940786647049) (lf 94568939716652) (lf 6789194543922755797030) (lf 26940786647049)) (node (lf 106115691405471) (lf 1143997876691910680) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 9371873825534146887724) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403045515) (lf 3342661) (lf 882795691481792524) (lf 10403045515)) (node (lf 59926403964941) (lf 1008916280780783688) (lf 8707691961886615994416) (lf 59926403964941)) (node (lf 15503794375) (lf 756691606870229022) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 864791192066850870) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295441557) (lf 3424633) (lf 6125057700878335901710) (lf 14295441557)) (node (lf 11289668611578869858322) (lf 864783497096069160) (lf 8560172056890246201400) (lf 11289668611578869858322)) (node (lf 8781650092566125297862) (lf 927828392979054622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976881) (lf 954868682172563520) (lf 7449976881) (lf 7449976881))) (node (node (lf 999886538786652302) (lf 107212584632344) (lf 7010510435711887654948) (lf 999886538786652302)) (node (lf 11511308765289750265880) (lf 116557896908876) (lf 1153051260938453072) (lf 11511308765289750265880)) (node (lf 2023647) (lf 8265069178910537269288) (lf 2023647) (lf 2023647)) (node (lf 14020088513050675216444) (lf 96762593771568) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 1153022668803866632) (lf 4764852231)) (node (lf 128104984289447) (lf 116561319460910) (lf 936839987327369254) (lf 128104984289447)) (node (lf 35738356260913) (lf 8264979098121896673304) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 1008906378532012078) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3490127) (lf 93462515236876) (lf 9961448981879698046982)) (node (lf 96768634470564) (lf 1008919579315667022) (lf 9002866888664269963312) (lf 96768634470564)) (node (lf 99135754527527676485877768) (lf 837756396002197534) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108407095464) (lf 1008906380142968886) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10671546515) (lf 3441023) (lf 8707655914397899292686) (lf 10671546515)) (node (lf 12013838485) (lf 954857688666898476) (lf 936853181466918972) (lf 12013838485)) (node (lf 123709085573321) (lf 774711499985092648) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 927851482723237960) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 756694358199435294) (lf 7010555471708161441828) (lf 1351843)) (node (lf 33539064487979) (lf 9664692344) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 94563100639276) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 140753326932051) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152082650513412) (lf 3326257) (lf 8781532959386884407304) (lf 9740205152082650513412)) (node (lf 8560081976655523119240) (lf 1008906383028650038) (lf 1153051258119880742) (lf 8560081976655523119240)) (node (lf 140750441873584) (lf 900803496411463704) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876069) (lf 1008916274136809518) (lf 1876069) (lf 1876069))) (node (node (lf 927828394254614662) (lf 3375457) (lf 1044936275599491084) (lf 927828394254614662)) (node (lf 25841409253391) (lf 711652313672171544) (lf 8781713125362212110384) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 9371765731446508404766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 9371846811632964010042) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 107213659177000) (lf 7674728318260832927758) (lf 101715094446217)) (node (lf 34638307680295) (lf 864791193677463606) (lf 1071986461069115452) (lf 34638307680295)) (node (lf 1990867) (lf 7379517376979811090472) (lf 1990867) (lf 1990867)) (node (lf 8121147495) (lf 1008922871206674508) (lf 8121147495) (lf 8121147495))) (node (node (lf 8412490009117514285188) (lf 89620801880094) (lf 855774093315112996) (lf 8412490009117514285188)) (node (lf 1126004372998013082) (lf 9371657641756916432920) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 7084387488397454164012) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 666607515668217864) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 738665109706276872) (lf 90117)) (node (lf 30239724199943) (lf 92369915854888) (lf 1071946878650122276) (lf 30239724199943)) (node (lf 68723839311917) (lf 7084306412609045069848) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826971) (lf 8264979109117012951084) (lf 1826971) (lf 1826971))) (node (node (lf 92918464454791) (lf 3359031) (lf 1153035862943596552) (lf 92918464454791)) (node (lf 32438613270539) (lf 900827140340645946) (lf 8707655929791062081578) (lf 32438613270539)) (node (lf 1614019) (lf 1008889885857775640) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 123151745384494) (lf 7315693637) (lf 7315693637))) (node (node (lf 96766755192968) (lf 3514795) (lf 107756703416332) (lf 96766755192968)) (node (lf 61027123585063) (lf 837753103238774808) (lf 828760191998033970) (lf 61027123585063)) (node (lf 1663051) (lf 7822257243650597011486) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1144016568389828666) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822186296669536392) (lf 102264245608506) (lf 9002947934765865107470) (lf 7969822186296669536392)) (node (lf 93696104730989123407757334) (lf 100065222787126) (lf 7674728344649111994430) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 819747499480105000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 123153624596556) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 3293455) (lf 8781397851398063046664) (lf 1204363)) (node (lf 26940786663461) (lf 864785690750451747) (lf 1153035864822644772) (lf 26940786663461)) (node (lf 34638576148527) (lf 774702706844860440) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843421) (lf 900814491796176940) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 1062927584632881164) (lf 7379454317793297612932)) (node (lf 1053944578863022218) (lf 1008913531800387648) (lf 8707800044979138199594) (lf 1053944578863022218)) (node (lf 1026937276696404162) (lf 1143997876692549656) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 139646433460270) (lf 7449944167) (lf 7449944167))) (node (node (lf 46730922074117) (lf 3441009) (lf 140751447654412) (lf 46730922074117)) (node (lf 97318390276241) (lf 900806796556959774) (lf 936849882932019256) (lf 97318390276241)) (node (lf 1695823) (lf 900806794946347038) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 900825486912454720) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14765211796) (lf 9664659523) (lf 936830091722719252) (lf 14765211796)) (node (lf 35737953558553) (lf 105562780926016) (lf 9003056050843736145988) (lf 35737953558553)) (node (lf 974871) (lf 8265042157312772997160) (lf 974871) (lf 974871)) (node (lf 17114816755) (lf 1144030862041350228) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8560081958509419560968) (lf 10000343173)) (node (lf 31339370061833) (lf 1144021519279570988) (lf 8707655927592038826022) (lf 31339370061833)) (node (lf 105015911309471) (lf 7600878297068635340824) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564942040) (lf 1008900882584829996) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217674763) (lf 3457353) (lf 140748494503948) (lf 42334217674763)) (node (lf 59927477755949) (lf 113262784528460) (lf 882802288551755824) (lf 59927477755949)) (node (lf 1646665) (lf 6862963501421172195358) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 8265042165009354391606) (lf 8121032777) (lf 8121032777))) (node (node (lf 14295408773) (lf 3219847) (lf 8560027918612425900046) (lf 14295408773)) (node (lf 12282388627) (lf 1008898685172187176) (lf 1153035866164822072) (lf 12282388627)) (node (lf 1712209) (lf 1008893186003435550) (lf 1712209) (lf 1712209)) (node (lf 7315726385) (lf 9371954901322555981888) (lf 7315726385) (lf 7315726385))) (node (node (lf 4362330137) (lf 900809545872900120) (lf 8781397866791225835556) (lf 4362330137)) (node (lf 106115288719513) (lf 1008919575893114958) (lf 1153051262549065832) (lf 106115288719513)) (node (lf 9076798002143725928598) (lf 9371900844932887904296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902398014) (lf 1044936275599712312) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 1062924286098374664) (lf 10134610055)) (node (lf 97318121808009) (lf 10939760686) (lf 8707718977986822127654) (lf 97318121808009)) (node (lf 4362575929) (lf 864774696439644184) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 102259682132014) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3473749) (lf 140748897206284) (lf 87420906365067)) (node (lf 26941189349415) (lf 116561319755860) (lf 8781532981377116962864) (lf 26941189349415)) (node (lf 128106595147913) (lf 1008893184392413214) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261412394) (lf 7379562422871689527354) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 6715326495144419672198) (lf 13086605347) (lf 8560090969007209201678) (lf 6715326495144419672198)) (node (lf 16443187349) (lf 100065222246446) (lf 1062957271447273532) (lf 16443187349)) (node (lf 114912791167120) (lf 774711503206318120) (lf 114912791167120) (lf 114912791167120)) (node (lf 66528306045013) (lf 1008916275747618888) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10773096719422698307588) (lf 819744752982736926) (lf 1153018272636338212) (lf 10773096719422698307588)) (node (lf 34638576115755) (lf 711652307095502872) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 94566321864748) (lf 15101272217) (lf 15101272217)) (node (lf 141304291655872) (lf 74770817318920) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 8560027915313891016712) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1008898686447255592) (lf 8560145024297365651492) (lf 88859811084653856798556166)) (node (lf 1423205656265465900) (lf 8264898033328603856920) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2056395) (lf 7379562415175108132908) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 3178809) (lf 8781713103371979554824) (lf 84122371432581)) (node (lf 90067113590792198824411146) (lf 1008913531397734458) (lf 828755793951522858) (lf 90067113590792198824411146)) (node (lf 46734412161093) (lf 7822347312344609701912) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1008919572671741998) (lf 6778560549) (lf 6778560549))) (node (node (lf 936845489248256136) (lf 3309923) (lf 130849266171916) (lf 936845489248256136)) (node (lf 1450033) (lf 927825095786348568) (lf 140749434224690) (lf 1450033)) (node (lf 13893197963) (lf 9371783745845017919518) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233580) (lf 954865383637680186) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959676955) (lf 109960827043907) (lf 1153049057485979662) (lf 3959676955)) (node (lf 101717107859607) (lf 900822189719748666) (lf 8707800055974254477374) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 8264979106917989695528) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050111280365750) (lf 139646433460300) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597587) (lf 3227925) (lf 6789167505832317108232) (lf 1597587)) (node (lf 31339370061863) (lf 900827139401121836) (lf 1153049058962374692) (lf 31339370061863)) (node (lf 69823216705583) (lf 837753097467314200) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040479) (lf 1008900880974053420) (lf 1040479) (lf 1040479))) (node (node (lf 1006739467) (lf 3506497) (lf 81367887151116) (lf 1006739467)) (node (lf 26941055131661) (lf 107215269593152) (lf 1153051258388316202) (lf 26941055131661)) (node (lf 1026937276495052932) (lf 6862945487022662680606) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 8264979114614571089974) (lf 16040927463) (lf 16040927463))) (node (node (lf 1243039678253408260) (lf 3178869) (lf 1071986461069115404) (lf 1243039678253408260)) (node (lf 97318323159184) (lf 86871083253790) (lf 140749836877880) (lf 97318323159184)) (node (lf 100948774286038799349235726) (lf 954849988058906654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663206) (lf 105561169952832) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1802388) (lf 139648916652158) (lf 8707745989688981749780) (lf 1802388)) (node (lf 66524279136281) (lf 927851484065415240) (lf 1153051260133146692) (lf 66524279136281)) (node (lf 1777863) (lf 927833887450169384) (lf 1777863) (lf 1777863)) (node (lf 16846250171) (lf 1144037459111149664) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 7674647250169005228040) (lf 13221666949)) (node (lf 89462576903014139050622984) (lf 107214866432046) (lf 828753594928267302) (lf 89462576903014139050622984)) (node (lf 864796144299327646) (lf 819738703387082776) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 876645) (lf 1144008871808827436) (lf 876645) (lf 876645))) (node (node (lf 1207006484530044938) (lf 3440973) (lf 855775192826560524) (lf 1207006484530044938)) (node (lf 59926403915789) (lf 10939727948) (lf 1071953475719888944) (lf 59926403915789)) (node (lf 57729259986953) (lf 7600833264370896437278) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 100063611813942) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691175955) (lf 3441021) (lf 8707610878401625505806) (lf 3691175955)) (node (lf 16308920467) (lf 94567664042028) (lf 1153049060304551992) (lf 16308920467)) (node (lf 53331750412361) (lf 1144001175227400222) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479536) (lf 954873077803089992) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 158336117096472) (lf 107212584878104) (lf 765702100633337892) (lf 158336117096472)) (node (lf 12416524441) (lf 1008922874427998292) (lf 1153052362329145452) (lf 12416524441)) (node (lf 8120901717) (lf 92367299215400) (lf 8120901717) (lf 8120901717)) (node (lf 141304358985919) (lf 129756532932668) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 8560145008904202862600) (lf 13356032135)) (node (lf 128104447385737) (lf 864791194952532022) (lf 8707800042780114944038) (lf 128104447385737)) (node (lf 106115691389105) (lf 864774699392434200) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 102262903357486) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3424599) (lf 882802288551657484) (lf 113810124972175)) (node (lf 34637904994343) (lf 123158389555296) (lf 8707800048277673082928) (lf 34637904994343)) (node (lf 128107668906181) (lf 6863008537417445982238) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 864793391090106426) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677893641) (lf 89620399390744) (lf 1044913185855340558) (lf 1677893641)) (node (lf 134152768077972) (lf 9664299054) (lf 1071971067906097212) (lf 134152768077972)) (node (lf 1728595) (lf 864783491727212584) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1144024264971583560) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10773348923200854310916) (lf 900809546275553310) (lf 1153019372147982372) (lf 10773348923200854310916)) (node (lf 94905178124557991190806554) (lf 7379409281792660979736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 819749695282135084) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 140746615259144) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 6272640657369000624136) (lf 1138821)) (node (lf 127005875314855) (lf 92369916493864) (lf 7674728330355460833316) (lf 127005875314855)) (node (lf 35738356244511) (lf 6715389545532692463640) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 8265006130714777223212) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111941) (lf 3359035) (lf 1153055654153191432) (lf 110512261111941)) (node (lf 90068884532267569981440010) (lf 900825489529700416) (lf 855777391849996330) (lf 90068884532267569981440010)) (node (lf 46734143692805) (lf 954846691940007960) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241445) (lf 116556286296110) (lf 15638241445) (lf 15638241445))) (node (node (lf 82814444134824463330082835) (lf 3260777) (lf 1062953972912341004) (lf 82814444134824463330082835)) (node (lf 3288719401) (lf 83572548403224) (lf 1153035865762168882) (lf 3288719401)) (node (lf 59928820162629) (lf 7822284265248361283614) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906668716) (lf 1008908579434659898) (lf 15906668716) (lf 15906668716))) (node (node (lf 1269899) (lf 13087408204) (lf 1153052356020912142) (lf 1269899)) (node (lf 105015642742935) (lf 102264246042682) (lf 9003074061943710777406) (lf 105015642742935)) (node (lf 729171) (lf 7379562412976084877352) (lf 729171) (lf 729171)) (node (lf 13872496543863466033208) (lf 9371954909019137376334) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 8560054936911655288840) (lf 2483101701)) (node (lf 57728185999399) (lf 954870334929666092) (lf 1153052357497307172) (lf 57728185999399)) (node (lf 69823216672799) (lf 1008889885857529880) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 7822347323339725979692) (lf 2089183) (lf 2089183))) (node (node (lf 2885804043) (lf 3195205) (lf 792723697592205324) (lf 2885804043)) (node (lf 59926403964965) (lf 927851487487967304) (lf 7010591507102250238000) (lf 59926403964965)) (node (lf 6912794631) (lf 7600815249972386922526) (lf 6912794631) (lf 6912794631)) (node (lf 16040911047) (lf 7600923349557583544374) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 3252619) (lf 140753863868428) (lf 14295408787)) (node (lf 1466419) (lf 92368640786472) (lf 8781505964177399201848) (lf 1466419)) (node (lf 131405666967755) (lf 1144001175227039774) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 8265069192104676802624) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 6494001601647080685604) (lf 86441664369572064459407374)) (node (lf 66524279021593) (lf 109960827469896) (lf 1153049061915164752) (lf 66524279021593)) (node (lf 2023635) (lf 92367298854952) (lf 2023635) (lf 2023635)) (node (lf 68727329235005) (lf 1004417075240370184) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 7674674271766769500168) (lf 2617319431)) (node (lf 128104447402149) (lf 13086851118) (lf 8707691956389057855526) (lf 128104447402149)) (node (lf 1144019321196298398) (lf 837753098675372056) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942187) (lf 100060658843694) (lf 942187) (lf 942187))) (node (node (lf 43432789794827) (lf 3408207) (lf 140748628738060) (lf 43432789794827)) (node (lf 130304007577771) (lf 139648916504652) (lf 8560145030894435418160) (lf 130304007577771)) (node (lf 57729796874249) (lf 774706005648179230) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542568) (lf 8265096208204882935862) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10671562903) (lf 3359103) (lf 792711603769704462) (lf 10671562903)) (node (lf 12416606373) (lf 900814493138354220) (lf 9003083065844430651448) (lf 12416606373)) (node (lf 5436448841) (lf 6862963506918730334248) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 1144024264971223112) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 107212585238552) (lf 1153014974101405732) (lf 319523)) (node (lf 34638710399027) (lf 123154966970464) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288921) (lf 837764092583591980) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 1062953972912513086) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 7674728314962298044424) (lf 40134926082057)) (node (lf 128105521160329) (lf 107214598144054) (lf 1153049059096592422) (lf 128105521160329)) (node (lf 106115624272048) (lf 7600959361861928157208) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990819) (lf 1008911876090232878) (lf 1990819) (lf 1990819))) (node (node (lf 927820697673220230) (lf 3440987) (lf 1098975073886666764) (lf 927820697673220230)) (node (lf 61027123601455) (lf 13087244408) (lf 8707908134668730171440) (lf 61027123601455)) (node (lf 128107132035209) (lf 8264961087021922041886) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 8265042167208377647162) (lf 16846250155) (lf 16846250155))) (node (node (lf 84628054252196339615170568) (lf 86871082819614) (lf 140747018305550) (lf 84628054252196339615170568)) (node (lf 34638441930803) (lf 9664692270) (lf 1071984262045827132) (lf 34638441930803)) (node (lf 679955) (lf 92367298609192) (lf 679955) (lf 679955)) (node (lf 2023543) (lf 113257751363660) (lf 2023543) (lf 2023543))) (node (node (lf 15369314469) (lf 954870333990141982) (lf 8560118002699601379364) (lf 15369314469)) (node (lf 855786745484361882) (lf 8264852997332330070040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 819749698234925100) (lf 1007691) (lf 1007691)) (node (lf 3227907) (lf 1152999579059339272) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 747672308961034248) (lf 1138823)) (node (lf 1035920284480454790) (lf 819749701120606252) (lf 1153029267752779812) (lf 1035920284480454790)) (node (lf 69823350956087) (lf 774702703892070424) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 900814488574951468) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261243017) (lf 3178813) (lf 78069352218636) (lf 110512261243017)) (node (lf 837764100167843978) (lf 927848738507571264) (lf 8707718980185845383210) (lf 837764100167843978)) (node (lf 97926681079912863791333380) (lf 1008889887736987672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 123153624596526) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013756563) (lf 3309933) (lf 1062957271447273484) (lf 12013756563)) (node (lf 4362477613) (lf 86871082647582) (lf 9003074055346641010738) (lf 4362477613)) (node (lf 100344827939109294114947140) (lf 9371810767442782191646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 900825483691229248) (lf 8523735119) (lf 8523735119))) (node (node (lf 12550660251) (lf 116561319952468) (lf 8560081965106489327636) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 105562780565568) (lf 8781587035567761784900) (lf 9076626847213796245654)) (node (lf 680007) (lf 864783495485456424) (lf 680007) (lf 680007)) (node (lf 8523849851) (lf 1008922872817385556) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 6789194527430081380360) (lf 4630618117)) (node (lf 57727649128485) (lf 107213927415852) (lf 792724797909237798) (lf 57727649128485)) (node (lf 140200686117051) (lf 6863008534118911098904) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345474257) (lf 8265096202707324796972) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11476787339) (lf 3293511) (lf 936838887815544844) (lf 11476787339)) (node (lf 33538393350181) (lf 109964249989192) (lf 8781478938181588418608) (lf 33538393350181)) (node (lf 13490512007) (lf 756691607138664478) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 864791192335286326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295441557) (lf 3449251) (lf 738668408241160206) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 900812294115098664) (lf 8707746009480191049784) (lf 11289920815357227327522)) (node (lf 8191291231262545068174) (lf 8265096195010743402526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944145) (lf 954868682440998976) (lf 7449944145) (lf 7449944145))) (node (node (lf 999903581552459926) (lf 819744752580083736) (lf 7231871364596804927524) (lf 999903581552459926)) (node (lf 12953526455) (lf 123154966773836) (lf 1153052360450097232) (lf 12953526455)) (node (lf 1826967) (lf 927833890268758056) (lf 1826967) (lf 1826967)) (node (lf 14020088513050138345532) (lf 116010288382000) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 855758700152324104) (lf 9597689991)) (node (lf 101716168335497) (lf 123156241842222) (lf 1044926379994873894) (lf 101716168335497)) (node (lf 4362592317) (lf 837753101628162072) (lf 4362592317) (lf 4362592317)) (node (lf 1925349) (lf 100063611633710) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067773902854) (lf 3539279) (lf 855777391849848844) (lf 9961593097067773902854)) (node (lf 1062946280693907620) (lf 113262784872526) (lf 1153025970023153712) (lf 1062946280693907620)) (node (lf 99135754527527676485861384) (lf 864777994169073694) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925227) (lf 1008906380411404342) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 3473791) (lf 9002803819577788989454) (lf 12282159251)) (node (lf 16443138213) (lf 1008900884195442732) (lf 1062953972912341052) (lf 16443138213)) (node (lf 114912858284177) (lf 7600833269868454576168) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 8265096218100487585864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 878294296917508126) (lf 7231916400593078714404) (lf 1368227)) (node (lf 33539064487963) (lf 139647641436280) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 927836086473179180) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 738665108095467528) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605869319544422404) (lf 3162419) (lf 8560226073697495678984) (lf 79791760605869319544422404)) (node (lf 8560118009301034123400) (lf 1008913531129298998) (lf 1153052357631524902) (lf 8560118009301034123400)) (node (lf 1597507) (lf 900803496679899160) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 109959216431150) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015049) (lf 3408225) (lf 1062950674377408524) (lf 97316511015049)) (node (lf 61026049810471) (lf 756688309945958424) (lf 9003074054247129382960) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 7084387480700872769566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8389501035) (lf 954865381221695546) (lf 8389501035) (lf 8389501035))) (node (node (lf 119309428007049) (lf 9664225326) (lf 8707745986390446866446) (lf 119309428007049)) (node (lf 93694038668630720082395158) (lf 900819990696493110) (lf 1099008059235991612) (lf 93694038668630720082395158)) (node (lf 1728659) (lf 819747496258879528) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 116556286296140) (lf 8121147447) (lf 8121147447))) (node (node (lf 1368103) (lf 107212987924510) (lf 882795691481989156) (lf 1368103)) (node (lf 1126002723126591642) (lf 6346436649659320827928) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 7379535393577343860780) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 7674512142180183867400) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7010501413119470108680) (lf 155653)) (node (lf 56628540203047) (lf 107213658374184) (lf 140748494700580) (lf 56628540203047)) (node (lf 1423172670715281452) (lf 7379454317788934766616) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 837764096744439852) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3424567) (lf 8707908112678497615880) (lf 110510650499207)) (node (lf 58827831877675) (lf 107214866579514) (lf 1153018273038991402) (lf 58827831877675)) (node (lf 1630403) (lf 83570937397272) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8053686318) (lf 7315693605) (lf 7315693605))) (node (node (lf 114358941237384) (lf 3162467) (lf 114354578489356) (lf 114358941237384)) (node (lf 61026049777679) (lf 864774701003046936) (lf 8707691962986127622194) (lf 61026049777679)) (node (lf 5302231115) (lf 8264979101420431556638) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 7822347331036307374138) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667656) (lf 107214867136570) (lf 1153035863346249742) (lf 972878684850667656)) (node (lf 105015777091763) (lf 100065222819894) (lf 8560172060188781084734) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 9371765736944066543656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1144037459110920268) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3424531) (lf 9002758780282980319240) (lf 1335435)) (node (lf 31338833174565) (lf 864785697394393132) (lf 8707908128071660404772) (lf 31338833174565)) (node (lf 34638576148511) (lf 774702707113295896) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 9371846803936382615596) (lf 1810645) (lf 1810645))) (node (node (lf 7379454317793767399558) (lf 3375425) (lf 1071934784021839884) (lf 7379454317793767399558)) (node (lf 1417261) (lf 105561169854499) (lf 1153035865225297962) (lf 1417261)) (node (lf 954873085387358340) (lf 6346436652957855711262) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 7084387493895012302902) (lf 7047274535) (lf 7047274535))) (node (node (lf 1243006692703223812) (lf 3457393) (lf 1062977062656868364) (lf 1243006692703223812)) (node (lf 106114751766673) (lf 86871082893342) (lf 1044936275599523896) (lf 106114751766673)) (node (lf 61028331806735) (lf 900806795214782494) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 927847081589702720) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14765211796) (lf 13087408248) (lf 1062930883168141332) (lf 14765211796)) (node (lf 66524816023607) (lf 105562780958784) (lf 1153049061109858372) (lf 66524816023607)) (node (lf 103367511432038938879508502) (lf 900812292504485928) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816747) (lf 1144030862041382996) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 8707655911099364409352) (lf 11074084997)) (node (lf 57728186064937) (lf 100066497314862) (lf 1153018272770555942) (lf 57728186064937)) (node (lf 140200551866551) (lf 7822239225953552613400) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214564942032) (lf 1008900882853265452) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1206988890263601156) (lf 3490121) (lf 792724797103849484) (lf 1206988890263601156)) (node (lf 59926672416781) (lf 116559171977292) (lf 936845484885508144) (lf 59926672416781)) (node (lf 44535120453701) (lf 7084324430306089467934) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032745) (lf 900819989354315830) (lf 8121032745) (lf 8121032745))) (node (node (lf 1237015) (lf 3375485) (lf 8707601871202370748430) (lf 1237015)) (node (lf 16308953267) (lf 92368641392680) (lf 8707908139066776682552) (lf 16308953267)) (node (lf 44535523156041) (lf 1008893186271871006) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315529777) (lf 105561438748736) (lf 7315529777) (lf 7315529777))) (node (node (lf 6509813785) (lf 900827138058944536) (lf 1153012775078117412) (lf 6509813785)) (node (lf 101717107875993) (lf 113259362320462) (lf 9003083092232709718120) (lf 101717107875993)) (node (lf 1777753) (lf 1008898683561574440) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 1062950674377629752) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 140746615652360) (lf 11208351879)) (node (lf 128104984289445) (lf 13087244334) (lf 1153025969352065062) (lf 128104984289445)) (node (lf 4362575921) (lf 7600923333064909127704) (lf 4362575921) (lf 4362575921)) (node (lf 1990887) (lf 954865381221548078) (lf 1990887) (lf 1990887))) (node (node (lf 113809185431691) (lf 3490133) (lf 828759092217905164) (lf 113809185431691)) (node (lf 34637904994347) (lf 116561319788628) (lf 9002893910262034235440) (lf 34637904994347)) (node (lf 119311039013061) (lf 86869472034846) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040960235) (lf 864793388137316410) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 10939293742) (lf 828740400788733966) (lf 1253401)) (node (lf 16443023509) (lf 102264245534766) (lf 140750642249788) (lf 16443023509)) (node (lf 123159329751184) (lf 9371720700947792756776) (lf 123159329751184) (lf 123159329751184)) (node (lf 68727329300565) (lf 1008916276016054344) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10773348923201055662114) (lf 878301993499017246) (lf 801730897652367396) (lf 10773348923201055662114)) (node (lf 32439015923739) (lf 6715326495137909162008) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564270233) (lf 1144008871808188460) (lf 14564270233) (lf 14564270233)) (node (lf 141304291655872) (lf 882780298318807048) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 8707601867903835865096) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 8707718976887310499876) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 756688308335345688) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 864785691555921964) (lf 1663131) (lf 1663131))) (node (node (lf 92918464454789) (lf 3211577) (lf 9003074032256896827400) (lf 92918464454789)) (node (lf 90068884532267570048622626) (lf 107214866939962) (lf 8560118005998136262698) (lf 90068884532267570048622626)) (node (lf 55530505183301) (lf 927825094175735832) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906709733) (lf 113257751363630) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021636744) (lf 3342691) (lf 134148203708428) (lf 114361021636744)) (node (lf 35737416622125) (lf 954846693550620696) (lf 8707718984583891894322) (lf 35737416622125)) (node (lf 44535388921925) (lf 7379562407478526738462) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833233580) (lf 954865383906115642) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959644179) (lf 109964250185800) (lf 8781713106670514438158) (lf 3959644179)) (node (lf 135802102669479) (lf 102264245682234) (lf 8707908142365311565886) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 837761897721184296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306077753) (lf 954876378753957966) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 765686707470549000) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 94568939356204) (lf 8781713118765142343716) (lf 26940786663433)) (node (lf 69823216705567) (lf 864774695634190360) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 94566053675052) (lf 778271) (lf 778271))) (node (node (lf 1812045835) (lf 3522881) (lf 1062930883167813644) (lf 1812045835)) (node (lf 59926672416811) (lf 107215269625920) (lf 801737494722134064) (lf 59926672416811)) (node (lf 1630279) (lf 7084306415907579953182) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 9371783759039157452854) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876947) (lf 3195253) (lf 1099008059235991564) (lf 10268876947)) (node (lf 105564995944592) (lf 86871083286558) (lf 7674701319752812838968) (lf 105564995944592)) (node (lf 100949364644900102929465358) (lf 1008893184392658974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877774) (lf 105561438388288) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1302559) (lf 139647641436227) (lf 8707908119275567382548) (lf 1302559)) (node (lf 35737953443865) (lf 954873081829687368) (lf 1153055658179723332) (lf 35737953443865)) (node (lf 2023641) (lf 954855485617045544) (lf 2023641) (lf 2023641)) (node (lf 1144052310303654074) (lf 936823494854443016) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 8560090965708674318344) (lf 13221798021)) (node (lf 97318121824421) (lf 107215269134382) (lf 7010591501604692099110) (lf 97318121824421)) (node (lf 1144019871287689398) (lf 9371765728147973521432) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 942181) (lf 837769590141796398) (lf 942181) (lf 942181))) (node (node (lf 9887797121270128132100) (lf 3457357) (lf 936839987327189004) (lf 9887797121270128132100)) (node (lf 59927477723149) (lf 13087211596) (lf 1098975073886765104) (lf 59927477723149)) (node (lf 57729796874309) (lf 7822194193255813709854) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 100063880249398) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3691241495) (lf 3473789) (lf 1153012773601722382) (lf 3691241495)) (node (lf 102816619585683) (lf 819749699845537836) (lf 8781713129760258621496) (lf 102816619585683)) (node (lf 5436465225) (lf 1144001175227432990) (lf 5436465225) (lf 5436465225)) (node (lf 1657385143260282928) (lf 1008916274136842312) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 158336117375000) (lf 927848735823216664) (lf 7010528450110397169700) (lf 158336117375000)) (node (lf 106115288604825) (lf 116557897203796) (lf 1153055660864077932) (lf 106115288604825)) (node (lf 5973385241) (lf 1144006672785539112) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953151) (lf 129757338239036) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 8707718961494147710984) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 878307492667850806) (lf 1153035864956862502) (lf 101716705222793)) (node (lf 141300197744825) (lf 864774699660869656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 1144016568389681198) (lf 1925315) (lf 1925315))) (node (node (lf 113810124955787) (lf 3490135) (lf 936845484885409804) (lf 113810124955787)) (node (lf 26941189316623) (lf 1144037461594194016) (lf 8781587024572645507120) (lf 26941189316623)) (node (lf 128106595131529) (lf 7084369466302363254814) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 864793391358541882) (lf 16846282987) (lf 16846282987))) (node (node (lf 3825410069) (lf 83572547936280) (lf 1062927584633257998) (lf 3825410069)) (node (lf 134152365310100) (lf 116557896908846) (lf 1098992666072973372) (lf 134152365310100)) (node (lf 696403) (lf 954855485616799784) (lf 696403) (lf 696403)) (node (lf 13724936103172250566740) (lf 1144024264971616328) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11611218085) (lf 900827138461597726) (lf 828752495416639524) (lf 11611218085)) (node (lf 105015911276715) (lf 711652309108768792) (lf 105015911276715) (lf 105015911276715)) (node (lf 778315) (lf 7600878308063751618604) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 6051171642093026263048) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 6494001586253917896712) (lf 1204357)) (node (lf 127005875298439) (lf 107213659013160) (lf 8560172045895129923620) (lf 127005875298439)) (node (lf 69823350956091) (lf 6862963498122637312024) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 864785694508711980) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001391241) (lf 3391803) (lf 738668406630367244) (lf 92919001391241)) (node (lf 102815948431499) (lf 900827140743299136) (lf 936842186350624810) (lf 102815948431499)) (node (lf 55531042086981) (lf 954846692208443416) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 116556554731566) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3309929) (lf 1071961172301299724) (lf 10134659219)) (node (lf 4362477615) (lf 1143997877900525592) (lf 8707908135768241799218) (lf 4362477615)) (node (lf 44535388872717) (lf 8265006123018195828766) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 9371954898024021098554) (lf 1957999) (lf 1957999))) (node (node (lf 1532059) (lf 113259361976387) (lf 6789167512429386874900) (lf 1532059)) (node (lf 7010591510958326464662) (lf 102264246075450) (lf 1153051259730493502) (lf 7010591510958326464662)) (node (lf 729159) (lf 864783492532666408) (lf 729159) (lf 729159)) (node (lf 13872496543862660726840) (lf 113258020143182) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 8707628889501600137224) (lf 4630585349)) (node (lf 57727112241161) (lf 1008900885470511148) (lf 7010528451209908797478) (lf 57727112241161)) (node (lf 69823216607263) (lf 83570937151512) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 927836089292013612) (lf 1826975) (lf 1826975))) (node (node (lf 5033287691) (lf 3227973) (lf 828752495148040204) (lf 5033287691)) (node (lf 33538124898317) (lf 954873085252239432) (lf 7231952435987167510576) (lf 33538124898317)) (node (lf 98531217785703672605851654) (lf 7822176178857304195102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7822284278442500816950) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876933) (lf 3375481) (lf 666610814203101198) (lf 10268876933)) (node (lf 32439284424723) (lf 819747500822282280) (lf 1153025970560024632) (lf 32439284424723)) (node (lf 114912858300559) (lf 7822347315643144585246) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976937) (lf 927847084408291392) (lf 7449976937) (lf 7449976937))) (node (node (lf 105014032031887) (lf 878296495538143256) (lf 6789149506826970382372) (lf 105014032031887)) (node (lf 11511056563710617518104) (lf 1144024266179592264) (lf 8781713142954398154832) (lf 11511056563710617518104)) (node (lf 1728663) (lf 1144006672785178664) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675347548) (lf 122605076070412) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 8560117987306438590472) (lf 4764803079)) (node (lf 101716705222823) (lf 113262784528430) (lf 1153022670817132582) (lf 101716705222823)) (node (lf 1581121) (lf 7600896311467144855576) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 927841584031383598) (lf 942147) (lf 942147))) (node (node (lf 43432789794823) (lf 3440975) (lf 792726996127137804) (lf 43432789794823)) (node (lf 130303739125925) (lf 139651063988300) (lf 8707718983484380266544) (lf 130303739125925)) (node (lf 99135754527527676485877828) (lf 9371720695450234617886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 954863184882860086) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10268893319) (lf 3383707) (lf 7010555459613533536270) (lf 10268893319)) (node (lf 12416606357) (lf 94567664287788) (lf 1153052358839484472) (lf 12416606357)) (node (lf 6510223437) (lf 7084324435803647606824) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 8265069196502723313736) (lf 7986913395) (lf 7986913395))) (node (node (lf 352291) (lf 107212585271320) (lf 6789194542823244169252) (lf 352291)) (node (lf 34638710399019) (lf 123154967003232) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120901705) (lf 864785690750468140) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 140752455336016) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098481635332) (lf 3244337) (lf 8560172030501967134728) (lf 9740061028098481635332)) (node (lf 6789194545579406164104) (lf 927848737836482614) (lf 8781713119864653971494) (lf 6789194545579406164104)) (node (lf 140750441922744) (lf 7822320290746845429784) (lf 140750441922744) (lf 140750441922744)) (node (lf 1597603) (lf 105561169854510) (lf 1597603) (lf 1597603))) (node (node (lf 927828394321764490) (lf 3490139) (lf 140749299908620) (lf 927828394321764490)) (node (lf 61026184060943) (lf 139651063988344) (lf 8781695110963702595632) (lf 61026184060943)) (node (lf 128107668906121) (lf 819742001653530654) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 900822188109135930) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122774184073) (lf 107212988088350) (lf 8707718964792682594318) (lf 84122774184073)) (node (lf 31339772796967) (lf 139647641436206) (lf 1099005860212703292) (lf 31339772796967)) (node (lf 1745107) (lf 1144006672784932904) (lf 1745107) (lf 1745107)) (node (lf 8121147507) (lf 113258019799116) (lf 8121147507) (lf 8121147507))) (node (node (lf 11611185285) (lf 1008913529518686238) (lf 8707691955289546227748) (lf 11611185285)) (node (lf 1126004372998078634) (lf 711652312061558808) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 819749698503360556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3252619) (lf 6272559592575707807752) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 7674593206973476683784) (lf 1204359)) (node (lf 8486322021408760414342) (lf 878301994438541356) (lf 8560226089090658467876) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 7600833261072361553944) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 7600959372857044434988) (lf 8389369941) (lf 8389369941))) (node (node (lf 6198790635083801870468) (lf 3195197) (lf 855761998686830604) (lf 6198790635083801870468)) (node (lf 1053944578930204834) (lf 954868685058244672) (lf 8560172049193664806954) (lf 1053944578930204834)) (node (lf 97926681115941660810297348) (lf 9371954879332323426328) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1144037459110920238) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 140750642249740) (lf 7748434236364146507923)) (node (lf 4362477609) (lf 819742003264143390) (lf 1153051258925187122) (lf 4362477609)) (node (lf 100344827885064449117683724) (lf 900806791993557022) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735087) (lf 7822320312737077985344) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627475) (lf 123154966773827) (lf 8707655917696434176020) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 927847086018904128) (lf 1153035866970128452) (lf 9076653869361651826838)) (node (lf 974931) (lf 864783495753891880) (lf 974931) (lf 974931)) (node (lf 8389615731) (lf 1008922873085821012) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 792708305234821128) (lf 2483200005)) (node (lf 31338833158153) (lf 94568939749420) (lf 7010555472807673069606) (lf 31338833158153)) (node (lf 106115691372703) (lf 7084369463003828371480) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345441489) (lf 954857687056285740) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476885643) (lf 3375433) (lf 1044925280483049484) (lf 11476885643)) (node (lf 26941055082509) (lf 109964250021960) (lf 9002839867066505691184) (lf 26941055082509)) (node (lf 15503843527) (lf 9371702681051725103134) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 9371810780636921724982) (lf 1908841) (lf 1908841))) (node (node (lf 1220741) (lf 3473785) (lf 7010501416418004992014) (lf 1220741)) (node (lf 11289920813158002606098) (lf 92368641032232) (lf 1153029269094957112) (lf 11289920813158002606098)) (node (lf 8781650092566125297806) (lf 954849990474891294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944113) (lf 9371900858127027437632) (lf 7449944113) (lf 7449944113))) (node (node (lf 999903581552459918) (lf 878301993096364056) (lf 7674593222366639472676) (lf 999903581552459918)) (node (lf 12416639145) (lf 9664659532) (lf 1153055658985029712) (lf 12416639145)) (node (lf 2023623) (lf 8265096200508301541416) (lf 2023623) (lf 2023623)) (node (lf 14020088509751603462204) (lf 96763399077936) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 882780298319200264) (lf 10134560903)) (node (lf 128105521160359) (lf 123158389325870) (lf 1062940778772791334) (lf 128105521160359)) (node (lf 4362592313) (lf 837753101896597528) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 100063880069166) (lf 1990885) (lf 1990885))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 936842186350477324) (lf 9961593105863866925062)) (node (lf 129754184655018) (lf 113262784905294) (lf 7674728336952530599984) (lf 129754184655018)) (node (lf 114912455614661) (lf 86866519244830) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 9371954895824997842998) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 3506559) (lf 1153018271159943182) (lf 10671546503)) (node (lf 16443138197) (lf 94567664648236) (lf 140750239547452) (lf 16443138197)) (node (lf 123709085573265) (lf 7822194198753371848744) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 954873080219074632) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 774708756708950046) (lf 7674638258362913259556) (lf 1400995)) (node (lf 67624059232307) (lf 139647641436284) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 954857684640055340) (lf 14564368585) (lf 14564368585)) (node (lf 141304358772929) (lf 765686706262343688) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9740205152083657170950) (lf 3195187) (lf 8707800026287440527368) (lf 9740205152083657170950)) (node (lf 8560118009301034107016) (lf 107214598504502) (lf 6789194546121779052586) (lf 8560118009301034107016)) (node (lf 565315) (lf 9371846792941266337816) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 109959484866606) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 3440993) (lf 1071957873766367244) (lf 114908697059465)) (node (lf 61027123585067) (lf 774702708455473176) (lf 1153051258790969392) (lf 61027123585067)) (node (lf 8560262138234951729288) (lf 7379535385880762466334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389501029) (lf 1008908577555447866) (lf 8389501029) (lf 8389501029))) (node (node (lf 828746454143238280) (lf 13087408174) (lf 8781532962685419290638) (lf 828746454143238280)) (node (lf 93696104730989123407855654) (lf 100065222426678) (lf 140753326932028) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 7822239234749645635624) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 116556554731596) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724216359) (lf 1144021518340046878) (lf 936838887815741476) (lf 30239724216359)) (node (lf 35738222026797) (lf 756688303369289752) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056413) (lf 837764093791649836) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 8707529810309797806088) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7231862342004387381256) (lf 90119)) (node (lf 88858040197222780681601030) (lf 878307491728326696) (lf 7231979450987862016036) (lf 88858040197222780681601030)) (node (lf 11658900736126696767532) (lf 756688305382555672) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056403) (lf 837764097012875308) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3506487) (lf 8781695088973470040072) (lf 110511187370119)) (node (lf 32438747488267) (lf 927848738104918074) (lf 801734196187250730) (lf 32438747488267)) (node (lf 1663171) (lf 83571205832728) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8322121774) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256136) (lf 3228003) (lf 127550328635404) (lf 936845489248256136)) (node (lf 61027123585039) (lf 900803498022076440) (lf 936846584397135922) (lf 61027123585039)) (node (lf 7181279307) (lf 837756400163045406) (lf 7181279307) (lf 7181279307)) (node (lf 110016824868412175078228012) (lf 927843785873408058) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 972878684850651272) (lf 105562780491840) (lf 8707908115977032499214) (lf 972878684850651272)) (node (lf 101717107957927) (lf 1144014370574942262) (lf 8781532989073698357310) (lf 101717107957927)) (node (lf 134704470204565) (lf 7379535391378320605224) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 8322482252) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3178773) (lf 1153012773199069192) (lf 1597579)) (node (lf 22542605918217) (lf 864785690951942188) (lf 8781695104366632828964) (lf 22542605918217)) (node (lf 69823216705591) (lf 9371720692151699734552) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 927836086473424940) (lf 794719) (lf 794719))) (node (node (lf 7379454317793767399556) (lf 3408193) (lf 140747017928716) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 105564055994432) (lf 8781695107665167712298) (lf 26941055131685)) (node (lf 1026930679425286276) (lf 756691601904173086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 7379535399074901999670) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182981044251920580612) (lf 3482023) (lf 1071984262045827084) (lf 10182981044251920580612)) (node (lf 106114751733905) (lf 954849992085504030) (lf 1062950674377441336) (lf 106114751733905)) (node (lf 61028197556239) (lf 9371846796239801221150) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 954868679756578880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1802394) (lf 9664692291) (lf 140747420958740) (lf 1802394)) (node (lf 31339772715033) (lf 1144019868133081152) (lf 8781713136357328388164) (lf 31339772715033)) (node (lf 1777875) (lf 900812292772921384) (lf 1777875) (lf 1777875)) (node (lf 17114816699) (lf 123153624793184) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 9002803816279254106120) (lf 13221568645)) (node (lf 57727649128457) (lf 107214597963822) (lf 7010564480006927826982) (lf 57727649128457)) (node (lf 140200551866527) (lf 8264961083723387158552) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564909264) (lf 94566322470956) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1207006482449645572) (lf 3375437) (lf 828753594659684364) (lf 1207006482449645572)) (node (lf 33538124849165) (lf 116561319460940) (lf 1044931877553012784) (lf 33538124849165)) (node (lf 57729259987013) (lf 7379472335485979164702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 954863182198439990) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080579607) (lf 3391869) (lf 8781388847497343172622) (lf 2080579607)) (node (lf 12550824083) (lf 92368641425448) (lf 8781695115361749106744) (lf 12550824083)) (node (lf 53331750412365) (lf 9371954882630858309662) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047094321) (lf 1144019866925072448) (lf 7047094321) (lf 7047094321))) (node (node (lf 6510092319) (lf 83567984271384) (lf 6494019616045590200356) (lf 6510092319)) (node (lf 12953526441) (lf 113259362353230) (lf 1153055660595642472) (lf 12953526441)) (node (lf 6510288981) (lf 1008898683830009896) (lf 6510288981) (lf 6510288981)) (node (lf 14093884494345342271550) (lf 140749837066296) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355835527) (lf 3326251) (lf 7231979435594699227144) (lf 13355835527)) (node (lf 101716168319113) (lf 139648916504622) (lf 8707745999584586399782) (lf 101716168319113)) (node (lf 4362543153) (lf 7822284261949826400280) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1008908577555300398) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3539285) (lf 96761050169356) (lf 87420906365063)) (node (lf 26941189349391) (lf 1144030866671910996) (lf 1153029268558086192) (lf 26941189349391)) (node (lf 128107132035269) (lf 86869740470302) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 7822284280641524072506) (lf 16846266603) (lf 16846266603))) (node (node (lf 1677910025) (lf 13087211555) (lf 8560117990604973473806) (lf 1677910025)) (node (lf 101167016476820) (lf 105562780467246) (lf 1044949469739221052) (lf 101167016476820)) (node (lf 1008921229322158224) (lf 819747494782418984) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936103172250681444) (lf 9371954905720602493000) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88255274378863047984037892) (lf 878304192522305566) (lf 8560090981101837107236) (lf 88255274378863047984037892)) (node (lf 94905178124558541550665754) (lf 6862900447727854010392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627771322520) (lf 6863008545114027376684) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291655872) (lf 936823494652559368) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8781388844198808289288) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 92369916461096) (lf 8781505953182282924068) (lf 88859811120685952352403462)) (node (lf 35738356244535) (lf 756688308603781144) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 7600923344060025405484) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499205) (lf 3277113) (lf 1153051256106614792) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 107214866972730) (lf 8707691958588081111082) (lf 90068884478223274941366282)) (node (lf 42336097181701) (lf 927825094444171288) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443580645) (lf 113258019799086) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3178857) (lf 17180360716) (lf 1204243)) (node (lf 3288719405) (lf 1008889889079164952) (lf 8560226096787239862322) (lf 3288719405)) (node (lf 59928551710789) (lf 864777994974527518) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906717868) (lf 9371900854828492554298) (lf 15906717868) (lf 15906717868))) (node (node (lf 1302683) (lf 9664299043) (lf 9003074035555431710734) (lf 1302683)) (node (lf 105015642841255) (lf 954865385248292922) (lf 8781695118660283990078) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 837761897989619752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872496543863466164312) (lf 954876379022393422) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1089541) (lf 3293461) (lf 7231889363602151653384) (lf 1089541)) (node (lf 57727649128487) (lf 107213927055404) (lf 9003074047650059616292) (lf 57727649128487)) (node (lf 34638307647519) (lf 83567984361496) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843423) (lf 94566322110508) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3547567) (lf 747687700647411724) (lf 2885787659)) (node (lf 33538124898341) (lf 1144021520621748288) (lf 7674647272159237783600) (lf 33538124898341)) (node (lf 5302198343) (lf 7379454321087469649950) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 7379562420672666271798) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 3277173) (lf 140753326931980) (lf 10268876947)) (node (lf 105564995911824) (lf 1144001176435408926) (lf 8560145035292481929272) (lf 105564995911824)) (node (lf 100949364644900102929432590) (lf 86869472280606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654017663182) (lf 1144019866924712000) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 2080563215) (lf 139651064135806) (lf 1153049057888632852) (lf 2080563215)) (node (lf 66524816023593) (lf 1008916277358231624) (lf 8707908152260916215888) (lf 66524816023593)) (node (lf 1777815) (lf 1008898681950797864) (lf 1777815) (lf 1777815)) (node (lf 68727732084797) (lf 950373879711924232) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1105927) (lf 3260709) (lf 828737102253850632) (lf 1105927)) (node (lf 101716168335525) (lf 109964249595950) (lf 7231952430489609371686) (lf 101716168335525)) (node (lf 1144019871287689374) (lf 7084387477402337886232) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 876647) (lf 864791188308672558) (lf 876647) (lf 876647))) (node (node (lf 1207006484530044932) (lf 3490125) (lf 1062940778772611084) (lf 1207006484530044932)) (node (lf 90673421238059478307651620) (lf 10939760716) (lf 140749300006960) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 8264916051025648255006) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1144014369366573110) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3691175943) (lf 3506557) (lf 8560054940210190172174) (lf 3691175943)) (node (lf 133603213598867) (lf 837764098355052588) (lf 9003074058645175894072) (lf 133603213598867)) (node (lf 6510223439) (lf 774711497971826728) (lf 6510223439) (lf 6510223439)) (node (lf 1657385142991847472) (lf 109959216463944) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1335331) (lf 954870333587488792) (lf 8560054952304818077732) (lf 1335331)) (node (lf 864792845495894168) (lf 116557897236564) (lf 1153055660998295662) (lf 864792845495894168)) (node (lf 6510288969) (lf 1144006672785571880) (lf 6510288969) (lf 6510288969)) (node (lf 141304358887615) (lf 17181597756) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3522863) (lf 8781505937789120135176) (lf 1122313)) (node (lf 128105521225897) (lf 900819991971561526) (lf 8707908129171172032550) (lf 128105521225897)) (node (lf 141300197744817) (lf 9371810764144247308312) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 105558217064494) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 3359067) (lf 1062946276330831884) (lf 113810124955783)) (node (lf 61026184060967) (lf 1144037463741677664) (lf 9002947953457562779696) (lf 61026184060967)) (node (lf 128107668971721) (lf 7379517371482252951582) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943819) (lf 9371810782835944980538) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759285257) (lf 107212585435160) (lf 1071934784022216718) (lf 31337759285257)) (node (lf 134152767963284) (lf 123154966773806) (lf 140751447654460) (lf 134152767963284)) (node (lf 680003) (lf 1008898681950552104) (lf 680003) (lf 680003)) (node (lf 16443547861) (lf 954876376337989708) (lf 16443547861) (lf 16443547861))) (node (node (lf 95119098552453) (lf 107212987531294) (lf 7231952429390097743908) (lf 95119098552453)) (node (lf 105015911211163) (lf 7600770210677578252312) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 7822239236948668891180) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 6493893499862860808200) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 6567788562548890320904) (lf 1335429)) (node (lf 819747502366670982) (lf 94568939110444) (lf 8707745998485074772004) (lf 819747502366670982)) (node (lf 35738356211759) (lf 7084324427007554584600) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 864785694777147436) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3473723) (lf 747675606019325964) (lf 110511187435657)) (node (lf 129205167038635) (lf 105558217064483) (lf 1062942977796046890) (lf 129205167038635)) (node (lf 46734412128261) (lf 9371900836136794882072) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 1144030862041055278) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403094675) (lf 3342697) (lf 140750239547404) (lf 10403094675)) (node (lf 35737416605737) (lf 756691608480841758) (lf 8781695112063214223410) (lf 35737416605737)) (node (lf 59928820162573) (lf 864777997927317534) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 102262903865402) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671579283) (lf 113262785069134) (lf 792714902304587796) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 1144016569598197818) (lf 8560226106682844512324) (lf 9076653869361651925158)) (node (lf 974937) (lf 7822284270745919422504) (lf 974937) (lf 974937)) (node (lf 13872496542763149099064) (lf 1144027563506466894) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 1153014972222357512) (lf 1409392645)) (node (lf 31339370061861) (lf 1008913530458210348) (lf 8560054953404329705510) (lf 31339370061861)) (node (lf 106115691405495) (lf 83571205586968) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 927836089560449068) (lf 1843297) (lf 1843297))) (node (node (lf 5033517067) (lf 3260741) (lf 90163980304396) (lf 5033517067)) (node (lf 59927477723179) (lf 1008916278633300040) (lf 8560118009296671146032) (lf 59927477723179)) (node (lf 13893181639) (lf 8264898036627138740254) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 8265006136212335362102) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253525) (lf 3408249) (lf 7674512145478718750734) (lf 1253525)) (node (lf 63225878470707) (lf 837761899331797032) (lf 7674728341350577111096) (lf 63225878470707)) (node (lf 131405666967695) (lf 927828392710619166) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 8265096213702441074752) (lf 7449976913) (lf 7449976913))) (node (node (lf 105014031999119) (lf 89620398587928) (lf 747687702123823140) (lf 105014031999119)) (node (lf 11511308769138242404392) (lf 113259361976396) (lf 9003074071839315427408) (lf 11511308769138242404392)) (node (lf 1827015) (lf 7822347321140702724136) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347516) (lf 1004399484933111844) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 8707691939896383438856) (lf 2617368583)) (node (lf 97318121824393) (lf 116559171977262) (lf 855775192826740774) (lf 97318121824393)) (node (lf 35738356260921) (lf 7822257240352062128152) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 954863182198259758) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3457359) (lf 828755793682972684) (lf 43433863667727)) (node (lf 130304007577765) (lf 954876383787122766) (lf 8781505959779352690736) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 819741997224280094) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541313192) (lf 9371900852629469298742) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 12282175639) (lf 3408255) (lf 7231916388498450808846) (lf 12282175639)) (node (lf 16443187379) (lf 927836090902626348) (lf 1153055657374416952) (lf 16443187379)) (node (lf 6510223433) (lf 7379472340983537303592) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 927851482454802504) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 1144021517937393688) (lf 792723698397610020) (lf 417827)) (node (lf 34638710399003) (lf 1144037460319125600) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973286937) (lf 900814488306303020) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 1071984262045827155) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143286557491204) (lf 3309873) (lf 8707745983091911983112) (lf 9740205143286557491204)) (node (lf 8560118009301034123428) (lf 954870335600754742) (lf 9003074048749571244070) (lf 8560118009301034123428)) (node (lf 140750441922736) (lf 8265042148516679974936) (lf 140750441922736) (lf 140750441922736)) (node (lf 8929278100447367282850) (lf 1144019866924613678) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 927828394321764486) (lf 3318163) (lf 101159096745996) (lf 927828394321764486)) (node (lf 34637770743847) (lf 139651063988348) (lf 1153049059767681072) (lf 34637770743847)) (node (lf 8560262142083443769540) (lf 819742001921966110) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 900822188377571386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462601) (lf 92369916657704) (lf 8781505941087655018510) (lf 101715094462601)) (node (lf 34638441930791) (lf 837769595913191478) (lf 140753058463804) (lf 34638441930791)) (node (lf 1728707) (lf 7084369471799921393704) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 1144027563506122828) (lf 8523817079) (lf 8523817079))) (node (node (lf 15369347237) (lf 107212987891742) (lf 1153022670682914852) (lf 15369347237)) (node (lf 1126004372998078618) (lf 711652312329994264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 9371765739143089799212) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 6493920521460625080328) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 8560036922513145774088) (lf 1335431)) (node (lf 1035927981061849222) (lf 837764099630121004) (lf 8707800041680603316260) (lf 1035927981061849222)) (node (lf 69823350956079) (lf 7822194189957278826520) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 7822320301741961707564) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3244349) (lf 882783596853706764) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 954870336271843392) (lf 1153029268155433002) (lf 1053936882281627786)) (node (lf 97926681115943859833552900) (lf 83571206193176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 8322482222) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3375473) (lf 1044949469739221004) (lf 1220629)) (node (lf 11215908654132681343016) (lf 837756401773658142) (lf 855785088431390776) (lf 11215908654132681343016)) (node (lf 100344827939109294114947084) (lf 7822320294045380313118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 8265042170506912530496) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550627467) (lf 123158389719136) (lf 828743699323617300) (lf 12550627467)) (node (lf 1515577) (lf 954868683783176256) (lf 8707908145663846449220) (lf 1515577)) (node (lf 974919) (lf 900812289551695912) (lf 974919) (lf 974919)) (node (lf 8389615675) (lf 9371954912317672259668) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 7231916385199915925512) (lf 4630683653)) (node (lf 57728185999397) (lf 107213927448620) (lf 7674638259462424887334) (lf 57728185999397)) (node (lf 140200686117047) (lf 7379517368183718068248) (lf 140200686117047) (lf 140200686117047)) (node (lf 9445746397716005191888) (lf 954857687324721196) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13624500363) (lf 3408201) (lf 1062939679260966924) (lf 13624500363)) (node (lf 59926672416805) (lf 1144024267454660680) (lf 1153022671488221232) (lf 59926672416805)) (node (lf 13893165191) (lf 774706000413687838) (lf 13893165191) (lf 13893165191)) (node (lf 7047274569) (lf 900819986133090358) (lf 7047274569) (lf 7047274569))) (node (node (lf 14295408773) (lf 3506553) (lf 7231862345302922264590) (lf 14295408773)) (node (lf 11289920815357025861650) (lf 927833891879370792) (lf 8560226100085774745656) (lf 11289920815357025861650)) (node (lf 8781650092566125265038) (lf 954849990743326750) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449747505) (lf 1008911877701107776) (lf 7449747505) (lf 7449747505))) (node (node (lf 999903581552427150) (lf 878304192119652376) (lf 8560036937906308562980) (lf 999903581552427150)) (node (lf 12416639129) (lf 9664692300) (lf 8781713156148537688168) (lf 12416639129)) (node (lf 1630359) (lf 954855488033030184) (lf 1630359) (lf 1630359)) (node (lf 2089087) (lf 882802289558454320) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 936823494652952584) (lf 11208302727)) (node (lf 128104447402121) (lf 10939727918) (lf 140748628918310) (lf 128104447402121)) (node (lf 4362592305) (lf 9371783742546483036184) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 1144014369366392878) (lf 1876163) (lf 1876163))) (node (node (lf 9961593105864873598986) (lf 3391829) (lf 1044928579017981964) (lf 9961593105864873598986)) (node (lf 129753983303844) (lf 1144027568137027662) (lf 8560172052492199690288) (lf 129753983303844)) (node (lf 128106595147973) (lf 927828389891784734) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 100063880609846) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 3539327) (lf 801718803024461838) (lf 12282224791)) (node (lf 12416491669) (lf 94567664681004) (lf 936856480001851452) (lf 12416491669)) (node (lf 123709085524113) (lf 8264916056523206393896) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415253) (lf 954873080487510088) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1466531) (lf 878296495940796446) (lf 8560081973902582349860) (lf 1466531)) (node (lf 33539064422427) (lf 6198817661073102192664) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564368537) (lf 1008900880973807660) (lf 14564368537) (lf 14564368537)) (node (lf 17249059040) (lf 792708304429219848) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 9740205152083657170948) (lf 3227955) (lf 8781587002582412951560) (lf 9740205152083657170948)) (node (lf 1400875) (lf 1144021519950659638) (lf 792726996932493354) (lf 1400875)) (node (lf 581699) (lf 927825091357147160) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 113254932774958) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3473761) (lf 140749836845068) (lf 114910844559503)) (node (lf 61026049810447) (lf 83572547764248) (lf 1153052358302613552) (lf 61026049810447)) (node (lf 8560262142083443769480) (lf 837756397210255390) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389501005) (lf 102262635069498) (lf 8389501005) (lf 8389501005))) (node (node (lf 972861642219094152) (lf 100065222352950) (lf 1153029266276384782) (lf 972861642219094152)) (node (lf 93696104730989123407855638) (lf 954863186225037366) (lf 140753461166140) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 8264961092519480180776) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 1144030862041055308) (lf 7986798647) (lf 7986798647))) (node (node (lf 30239321546759) (lf 774711505823563816) (lf 1044925280483246116) (lf 30239321546759)) (node (lf 68723839311931) (lf 6715371531134182948888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 7600896322462261133356) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f540be82b508c6305a1dcc91b0ed6414c3c6867b080e3fec11986a507721b2c26188910eda24c43fe882f121d2446241804d0d3e129a487c91b0ed6101c7fd8fe7006e4f5409548b18f9e1f9a448c57d0afe41cc414c483009a1a7c25443b992361dac829878d0cf6101c7fd89110fe224b43b6857d0afe41cc093c483009a1a7c2554009a03a101c7fd891b0ed6414c093822104ca41ec33d878d0d4a00242be857f20e6120c026869f0952130c36589130ff2223c1dc4009a03a049c132907b0d4a246c3b590530f1a19ec11084071ff622448398483009a1a7c00486cb0986129a004c1d3121e24443f687f110aa20a42808001001204a2448c4071ff600fc244847d024e099483d86a512361dac829878d0cf608840e988910fda215410483b9111a1fc4459892d093a22c43b643b98772414a458c91b116241f43d8905e91631a6438586e50dd640ba448c47d0cf622c4495849f11221db2093c4071ff6246c3b59053287241cc23e8687007e15fca26907b0f1a513c3b6812710aa1fb4458849f11231bfc387907c824f414c11981d30a0200247fd9053065211541db93d51122049c3fe882ea89f08cc49687f1111a0edc22a83288e271a6448d8712a89b101c7fd891b287241cc2bf875d0d26417c3898e299fce41cc7d7907d0a320b3471486250b21512e4a0885ea89340c4a21c6eb0e190ee69ea83b8880f246c3b5905303b20124203907d0d3207e4110824d04ca0d641b2901d20f6417c825908103a61a941ba87570e161b94375907f20620bec1ec820906761d9e42b8681928621f2203cfe7080e40c4024891b0ed6414c1ac836520be412c84082cd0f62075c3ab8681288650e4110824d04ca407483d83750f1a1d9c49587ed10aa21ec280944780120cf2a21d08112361dac82981d920e61464a2181f904ca41ec3c68e2ca887246c3b5905303b2196432d869303e641ec6ac8233203a50f610d801b053d101e05782b9080e417aa18c5af073906a69fd81a8923750c4839869f05ae41f482f8fe705a240c40fa80af0dba0a942038ffb287a412c1ad8faf28851c1e38380cd1236511647b8818a887120c25384ab28831774a1fc6250b1950f601b8483015e07541ec81110522217c3f68827025215f425544078dba07541af835906ca414c825908107b21a043d887570522217c43187ed0fea226c495887f080e1d9c1d2833aa8633f9c1689031015e0b5c83e86dd03aa417c15286830a3200eca1e904b07b20a44a18885ea87b00ec23e835906b63fec840857f019a127ca1dc817116b24cc45a54318fda50c23b5c26103b250e4839876b002600bc0248ffb06a60d84825908120be075c08887570afe04a441387ed10f60cfc1e883d9053640c23b5c261287241cc0ec81f906be0d4c1b0865b0cf21a647fd904b2102417c83e81110afe075c3ab87b10ed624ac3f6887b067e0f441ec829d206150e60ec804d0d3e07e2a1ac0af1fcd50be1b09080945b21543f6888b076d0bce6ec8a2d05f60c148188ff105e602ec14d42f38de241fc375907d0dea1bcc7d78fb31bb20bcc80e942f0606410483483ed07de412c3089439286a37aaa1cc37503fa414c6ac826f287150de499884ca86b10dc2218e0d1992071c3118e2a85e71bc437a8dd9286a41fc375907d0cc628b4032821f043650dc83482f320820964a1cc73520f550de1c4843720be414c2318e0ca86b41fc7d98ff10a7a0c1c71390690e46035c7188447199150ce37a80bf054150c640980cc920f1fd44838656a85f4074516830b1bb2502417682ef285b3fc483f80bb0de20a7aa15c6210bb61902387c70f0cb61c4aa14c1d500ae0be4105483d92aa20f2a10c6ab0da103de34d84a281eb03d400d80f697572eac2a99420975750842a48baaa84f0ebc1d283b117fd50961d483b31879506ea0d93c6a847154c36193aea8432edc2a68ba8a83f014c352820aa83b35843638e20a8374f3439a93cea83302fc30854178eb21a3c3b85415878e11e2a09c0bb0dd60a8aa08c939127622a2402c2a907b2374a36cc6d9195e1b146914803927a24fc4018805118620e426c85a102e5503e2ba858d0b161d74244879709b6503649e940b924e230aa04d01d20820b8c81854078c5e17842af8640a0f3039c9f5502fa05e0bec83f84cd20f140be81884cd205d1b6636386c319711b5e36c86590dad5016117822320154fae0c781b889d718c49f544df89d6137c2e154038de21cb2a00c3ed06a219ac15153ff8de60a7a3d5c7ab0e8e1d149a247aba56e1d0495c47a98f561ea433b53e5a7ca07049fec19900591406352820c89f714042d584fa8ddf120c2c3869b09551bb637786ed0c214fee0c8819300594fe62f28184a7ef23ec9fac94911bd4fce0cc80c0a7e3252447d53ef8a1615029f6c52911b3201446c53eb896e14fa9f4c7a70fad4f9e80a903b0466410a398c6f105451cbe39886630e5d0fd63c3844e830f0a6c14f81950de61bd4308417d830e16bc0be43f387ea183c1f953e582b2065c0e053e38d1e1b429f0c19b03754f7e23e85570aaa126a9eec5d907561e4a9edc73b0e6e4dc29ebd3d71a2e3cfc0e28c6aa7af4f5c6a181c319314f660c781baa7af07240e38bf4a7ab3fec0b69052a7a741fc83e873920814f460e881e6a17342e401c80331fc942e685c8031200d) (ReplayFast.packedGroup 6 0xa72495c88103ea0024820892b0176041c7f882ed169524ae4389069110207d4004904103b20a6c14f86f120fe0bbc6ea84371ba121c6440800b20a600bc11080092082076443887ed10aa24ac80e81d305d60ddc10482070d4e015ca16492ba0e602ec4955073805e094c83d8881001241040ec8743077241f2495c88103ea00248208ff1020e0bc45a548918fe22054062487190e222440fa802f0442002482080bb1fe22426178831e9123002444889090de24f4a484c89b110207d40ec82a107a2101482f4891805e07cca21888183da00ba43dc6ab11211fe60e983750675140642a894110e20c7a005c5010de2002a280c02f04d241ec00490410e7a41fa005c00b005e07b41e881d90539002e495800b05e51026499889e85e700bc127901d03a60d841af90811ff61d5c088833e801700bc127901d001241040ec800b05da0bbc7f8907f01761bc40f6829e801750bc017824f203a21f43f8885703a60884134907b0d4a082c02b8ff10176002c44087f9121221ec3f6889b03ea076433d87570cae1b6c14f82d520be41f43d8840883eb002482082f30012410428081f48cab1bcc30845019fce0a94004904105565122017c009208200bc7f382c120bd0bce34c81f5a0fa0b147f3402f85e6420432a905328a214040248ffb05e6420402690730afe417c01780130caa414c0fa83532096075c0888129104e1fb443d833f07b250d4818483b928221ea403c807107551463ab892b86a6412a280d45328a23fec32a905320be0bcc84081d90d3207e416a8353206224ac82581d507b21d5c088833f0a0221fc4998862a8a70024820907d28a61d0c83d545380121a4c36986ab27a5514632a835f20a5243e7f380af10b300dc06246558caa21640fa870e8cab417c42c80092082118432a82d5206224ac0ea890f06b2412c1ec850110be1fb444d8404a89b1ac4369490f9fce216432a82d5206202bc0ea892b1ff600dca26890ea89f217c3f6891aa89b216434c86db0e1112ae24184aa91231f3c3954859912207dc42c4e298d561b5242cd07d00122162497c91d125d224682f82f3210250e432a907300923fec2bf8e288cab002482081d903f21a4c34c907b0e8641f2179d05f0caa1a7400482f305aa2242a1ec0650435244e10b82190036198c15142f38caa1a74004904103b207e41b2836106b6004c7fd9053209611840eb9435080a226c3f6891310f640741ba82f2a86b07641e8829a8cab0024820903103aa24ac1b0835b20a6412c82f8fe708c20f6432a492ba0620024820940905ce24ac0328ff0925740c4004904103b25024174821b0d6a41fa48dc813018924364a08854912341f442cd0410e864f4c83d87ff8d561b4a3f7c7f510b11dae32b87ff1219140600490411fce02bc155828a880f215c1b9c94310c1002648d81d900120934817903106e641a428081f90022085c1c7904b080e1c4e1ec905e880f246c004902f206209341b9906903b214040fc801104361ad483f86df042e0e3c8258fe7015e0dc449584071ff60bcc43f905f0fea0ad4431829086e7002449583728a03101c7fd869d2102246c004824d28721a4c27d88910ed6414c83d878d0cf219648179031125641cc01f847d03b2086410d804f00ca3fc405987130fde41a41c7904b02221d5c00787690a021faa389c371080e3fec34e90811236002412694390d2613ec448876b20a641ec3c6867912560dcc834838f0e2540be12681d9122607e432c865b287924ae126891b03b207540eb90312096244c0fc86590cb608641a0829c92270044009821b0cc60a7a3f7c3d520bd1c4e825875705e61da443d8501928224aa1b9c4071ff6246c004824d287241cc1b990810afe417c3898e2886e7002412684071ff6246c3b5905303b21a740fc801306b63f9c825905f02220f4c1b98457067221ec3f6889b080a0b3415a907d20620ee6375829e8013002482f42f382220ce2004c2f320d20024840850107a60ee2280c91b05e6244c8188009210240bc80e891b0ed6414c179906906ee0024840869d03a6101c7fd81d9002602ec0fc8ff1044209941ad805720f6412c28081110fdd40be0ec829b27fe0d6c498c19507ed244e48d876b20a60bcc8348457203a074c17b83d50ffb19547f347ef8ece0ce232ac0af056a1014145944b11350bce00490810ffa417c83e82f320620adc36e901d03a6101c7fd891b0ed6414c1ad904b02220dd41ec833910fe1fd4431943505210bce00490810ffa417c34e901d03a6101c7fd891b0ed6414c0ec82f303f20884132835b20f6412c0888375122602a405d8ff11fce015c01b850110ae1fc43f7887d001e195419e49139ff6412c08886a503a63ebc7d9829f053619b437a86f107a20fbc83f833910fa1fc442b82090a020c140278ff1005a04742df81b70a7203e2179d07d03b2004c026829f1fce41cc3788519059a0bcc83f47fda0be0024840869d12361ff4a219031056a3f9a3fec91b0012420434e94490012420480e840712361dac82987fd27aa05f41ad904b06ea0f64609843718291ff6203891b0ed61ff21dcc35b2095002680e891b0ed6414c004837720d20ee483d8265210611bc194490f818a0a3c417d44b10250ee648d876b20a60ddc834905f080e0ee43d8907d21061a64237870b0dd640c43fed0531fce)) (q (ReplayFast.packedGroup 6 0x18b40a681c3038e2fec5988d5f0bc618bc3118641280e150c2ae8d571ab6175436184af0f2a24d449e8955124e23a446185a509aa15b42b584891aba04e42c54d4f9aa235846aa83a52916357c6a78b30a973256c46bc92711ad353e31186351ac235443bd94071aae17546a78fb30c8235742d785e30ada4fac5fd80eb0292356c31484af296f16944748955126a52a26a7cd610baa150c2ae8d5b1ab21b0c31484af0a0a1e5449a895511a214a438f8d4ea96b0f240be54b39ac2150c2af855d1ab2355c6ad86ff0d861c6c3a454b18d864f0aa57c6c30dfe4dc2a56c635088e4f82a55c5d529531b0c3ca546d8c5610d4a3654a7886e11caa35c18f28d5529609b817ca947173c2ab8638a9431ac436a549f80860204a4ed3fb034d526e09b8180a933167c26c54978c6a525a2dcc5b90b82525e21c93e08ffb15d43fe549588864f82a49c4311a9d221649d8884a92323f441ac93b1069523e37f93cca91b04cc016504ba096254aa45cd5528de07245fd546f93fe2804598818f0c6a054c0dc907928dd52261778382a90f18cc22087d50c1e06eaa42c63308824f62a41c5790f461d6aa40c6330f4e111c3ed547f81d614eaa3ec5750b1951ee346870a8b1315d42c440a792062402052c0a50022029aa3cc6ab28ef1a3436a5475823e04e46ae856d0b8e1612a39c34107e551c63cf83ff0f7151be071812d034151b638e87c4a8cf171c2b685850b02047ca33546b8c6a10f4a34c15f0375519e2a18635031e06942fd8d590916151c5988d571ab603ac25b853aa8cb18940e28ca528c7063c0d3507982ba41e2a30c19901c606e2a2fc623034922264578888a8bb04dc0d053d3a7a6237aa2dc8f928b325544a9545786820e62a2ac62b0efa106c3e15453826e0692a28c11f0341512609c81a4a88f18ac3be84330f8504b609a812d0059510e25b84fea86b25244a348e191c21ee449d894aa85f136ca16c8df2857252445f5409927623829f8c44302be4f829eac62b0f3640c43e1894727a725244ab483391be2524419507d82a60602839d3f1128d210e4818842a0a72404481893ea097255445250318f361ee280ec15327c13ece317942a83cf01040f34fb18bba18942c54faf80f2215642a894110111ade35c86b70b853eb6378872a92571e9c487c7870fa900be0ed86b9005d20e64818838914320ec42441eb8d1a1b4a002c1d1067200140f541e983a207a23fcc3770d4e1fe2445c6b11115213605e861088131024426489b8dd60a72445c065043d2206346887d8d620964369487183be0e3c35882590431218637282de90bf1b7c17f80b3051d1fc635882592879192602b82f903a2217c10586490c9e07943f8881490bf074442a88571282250c424886103ca192c40a4819923a228240ac0b305f20a3a400c1df071e08623fec6210b191fe60e88225060608223fac0bb053d1fc6a2588488fdb1a34384476791ee20640624713921a2122377c1d103d51bb606086a98bf6069a329c22920390f86235832e87bf02bc06643b588fa15fc24e434b83be198c335821f003a0d42179c1df0036008c10f866506a10a2e0e8868903c909ee05580c4840f116420241f58bba170a017c06b0439002e02586ee801300bc0f6802f03e60024820800b04a641ec39e874320fe41f40cec6e50e1502de0cf819d0059002e05b8353209622040fa88630fea21fc05b800b00125024179887083eb407401780b704d241ec352800b0012502481881f504421c4c0ea828d0516194c003800d04161d9c19f40b780160024a04901d206207540fa802f0442414c05b820720960dd410488570fe2218443e905f07b21fe4329828c840f00248299041125602dc00580092812407481881f5005e088482f835b210209ec83e86dd0f622004103427b805e002413d869306961b94440870a869741fc004800b281200bc0fa82212062407405b86df121e081e0ea885510be082c003828e8237250c40a40b7805e07b482f80b7005e002480e864f20a6002ca04903103aa07d4110904108c2046c14780070a02081a08dc0092082414c23080b7005e4074005940920620754110885f10c21fb43f8888b10ae0ed4103800720e6412c1ac93d4816f0764017800904f61a4c80e86a720fe1aa4350864f20a6002ca04903103aa07d48208faf1f660dd41bb904b06b6417c84084610ffa0f841ef93d300560d2c08d86770dca1bb483e86130f6202dc147885f10031fb444d840a816f41a483f90830f9e002c81881f51f623eb405b85f511e220046f289570f8d4f4e00580092812414c017827b203a1a9c83f81d906ea412c82f87fd07a24104230837720d20dc40fa83510cd621ec23c8dd48ffb00248208461001640c40ea87fc921f1fb44098359121e3fea179c3d105e541ce00580092812407481881d503ea00bc110864f0ca21a94147907b10c2218c13487f10fea414c42b887f06ea511c1034ff192aa24d23f5c7eb001d21c60059031001241041a9905f100a412a005c0092082002c82988711257118482f4871910207d4004904103b221c4834892b203a41cc00d80bb020e3fc45a58b5105ea41fc37886b5053a10dc10f5073925641cc80e492b90e241a4440800b20a60764495837520960fb414d887120d2002c829892b06ea412c1f683711102076401183510cd6) (q (ReplayFast.packedGroup 6 0x240631986190766174c313856d0ec2071446f8cc516a253fc31c8901120624fc3c9877b1bd211244ff4fc9810238541d985d30c4e385c30c8fc90d8a4d2ca84858d26ae1e5c34789390da624ec33186ab11fa1c2c9aa86390e6e4d42a84ce1501021b149a58e171c221d849ab95078d1e1dc4a82c6650da5540e30c879b0eee251aa7fc5fb28fe38342a38e0e91bf1d840e28cc5031e18642e994ff1c32237c4a489370f261dec6f4950182be11249ec48df91be230c2c254ff8ec218643bb8793126e06944a4811f11be16122c6c6250eba05042c654fd82920e0aa7bce1329ee384460b80811c1601cc70a86c9076607146628b510c6a063c83c94fb01461b5c82a54fb8c4a04fc0d154f98c4a069aa7bcc170102382c70a86c90766385ca7ac6150ada174c3b08797126e252446f858129e7122c70654f18b820602a30c63528c153263a788c1a9922302467c903119d53be2a98e0ca9db23944a7542ba8562322a75c6930da953a6a1684d4a9cf1bfc9be40e781c6039c01640f79c1a384470a80810d8a28a470586d709164f0407b939e928f17444a387b89ab30efc6ac5411a82211a2a72c5570e9d412e8258468a9c707f491c54e192762302a6fc153012e05faa6ec795126a254e4aa862b12a61f0a43fc93310fd536e3d0862b084e1df43e1547f8c6a12dc2ad947ea9b30c4c6ea54d7875253563bd8794921f18d4224890e8b0715b42c154d38c5e190aa68c6050b85533e24593a4a99b12bc26c54cb8ea224e4a64c93b1245531e0ec8368a967122c26a549b8aaa3832a49c36929260daa3fdc00f11ee1fea495c633125552661249010a92b15b408f8584a92701240fc548d8ee61dec2e181571bd120dea058836a8cb1e5438d94651279239648188e4a91718bc2f18642a047421c8078229204523464aa88d0a8df18ac3bb946e877307741dc547588624fc2a37c71d0e9e1f1ca34d459123d16662cc8597070551963a78925924e249280ec4470c664072a20c63520394f8631a93e0a7cf490412493e690df22bc43753f183fa0e0a436c92710d9251e3c98397872e251a9f6d435114d359604587929ac704c409e802c8287050ca464d618d8613526afc5750c4a0504a454d5d8c3a15aa1cbc949126d0e561ca85c1072d15ae3cd87770ada172c3b0856a9ab752643c74d598272055c2ef81809aaf17f42ff83f69aab15b43b085849aa718d49f8492b888a24aa652c5e317f7055c1df949a966314dc07a4a0186820efc1b549ff8bfe17dca344613812e4fe2040cd611aa63294309808117f607142ec8d5f13fe176c6ae856d1ac618743b08a011292237c2c2811f035528066b08d53194a02045fd81c51abe184c59894071aae070c6aa86c313fe176c6ae8d630ec218bc2ec8937117e1e3c3cb859f0eee05c46b284d90fba150c32249ff9aa632940408bfb038a357c3098b31280e355c31781c31aaa18b432186410fba150c2ae8d631aca35646ad94b30a0a12bc38d93ed125115ae2c288df11ca2524481893712ae253c3c787c10e6a1ed2040c08128c9022e9fa8936810315ac3098d53194a27fc50081c71aaa2cc41e1944102fa022c04081a8a8833584a2085df1aba358c3b086150bca355c6a98ca50c5a51d446f894911f6528aa33c08b010200b2a20cd53194a071c6aa856b0786055ca4d46139aa632943168d610c26188c3128d5f1aba358c6ac85d1038a15b43b08bfb288217946ab848b0aa216049fb8638a883354c65286231abe071c6aa856b038a2fec1e18157166235843128d5d1ac61d842e88d590c2618b40c0818528ea025c46f8d571292154447d86389aa715ac6b08635031e51ac0af81bb1aaa525420684491aa6359431587770f421f0c4a98955126a51046af862328de2fec2ec83b116621e54a0386c31aad517631a818f037241e407180fd025a05faa20c6350ad6057c0c781bb081a11246b2862b1ac21ddca358d55292a354c3d087c312a6255447c81b913fe28040e48bfb166241e407180eb025a356c0d18d610ba2184c31c85471ab135463bb93d49a9f15d4a204895929222522b5d45d1abe188c3178d4f194a358c2b58d611aa21deca498bfb0bb22cc4a038d57298e1824a3393dd126a24dc4aa894912a6237ca238d650fba190c2ed8d591aba187c2b6848b0b01519e3118d631ac21d743b094671aba176c2c654c7a8ba357ca62c623034d511e3cd9446a9275174a32cd5f0c465312441c955110551766a78ca5038a2fec09b81ab1a9e32940e28bfb0bfe51726a7c56b0c6a51946b294850b5e353c6af86230fba190a6a7c56b28ca3594a42815317f618d40c78441037a03442e08b3101d6356c3138d4f034e25542fe88d10fb6356438a85470a0a14b2a32d465297a357aa33cd631ac21d840a08d5ca8cb358c3cd862b1ac235443bd946717f6524c3e1895312aa353e6b18d611aa21dec49a93dd28ca353aa33cd630c3235842e8879b0c5618d46a8877b02a64f6420687c312a6255446e88f90c72063ca338d5d28931894a2454679ac618646b0876128cd3fc67f88882a98b04dc0d554c38f261f0ca60d459126923a64aa88e90b4952fe3c087850ced52f63119462a97718cca4284410b821f52a1fc575287d522e2ef858c9a9f1d846ae48ad915e22b2461c11f034915ae6a88d611aaa0e943bd8d4f194a) (ReplayFast.packedGroup 6 0x146c46688e2998b305c70981c5198a5144a7b8e14a9e714bca5c87c4a9d353a42c15451982e384c0e28cc5031e5142a74d3f511f618e2a15c61b091653a42c149298a521d2446cc8d9125146a60a08770a1031354a15851a8353188c0d44ffb82b200b26f4c77712931e6c3e149018372066c226434381ee305c480839f068625240b88e15075637a47d98e11144a28a431194070c8216b42d78ffb027a53cc84080832939420684087611c2d3fee7fd808d235153ce09e835d07360844a4e4343982e384ca79950a823b0d0c08e55018d36129aa79cc171c26174c4a495011c2946a6705857d1c1a129424591a8929324040b68c169203240460b8fb31c22173470a8623280e382ca798e171f6638443b0861d1292544604585809293501c4a48e0aa9f7188c3204901982e384c70a890129f63314a7bd4f713fe3842a7bc5d32a01240670a8c171c26174c08f81c5198a53dc70886151c2e1d8431c890111fa37a447793e4aa1f1414295550d8cfe4f42a80ce1729ff18543b0863927ee1612a7dc1c5182d53de0c78625034553be0ac811ca8eb1ad410f54258b2224441b743dd87ba22eaa0fc7fb11d950163c387d4a8031a44253495592aa1e3a4a3c8ef128e2524244875d0b214f963b093dc90f31dac43c49558b3e13524a4c6c30f2d251ea7088ef0d8613542cf879492871414294494186b2094c1cd493b86820e5249cc71d08621f1a499c71b0a5124b63cd946c924f058448ec0610b8524660ad802c922f152437f851b0a52234446349138c32251a401c5d71005242e31a93e4830f07740c349058efa51d2481c1df2801079e34581e691ef0774489489b83ba226a40ac1d3102923d61d7942491e708b4a0248af846a507a19ec1d706790cee0eb833a867f075c19f433983ae0ce2105c1d30415083e0e9820e8413074c104428f83aa0a3a148c1d505210a360ea828c85270754149449b88fa126a24ec47d0939126623e8498893f11f424f41e583a20792295c6290a5516162b685848b0315b42c046398c4e18e23e1c62b0f8506ce31681b28f8b18ac3e247c18c561f02298c6290a6114be314852e8a5318a4294452d8c5214b20f1c1d103c52266457889891d7240c47547f792061fda462c90311891fce49987f2905724cc415480d92662032478c943125922ce4a188b2913b250c44e484b9286212a466c927119921a649388688b4b24ec2d241139276044a42ec93b10b923be49d8938904b252441248c992922322371c9550dc522ee4aa88ba91272554449486b92aa21aa451c8a3122d22e645188b8896b23dc25a482391ee208a407c8f7101d223e48e888e905b247441646579282195a3f5c9410fd520764a0881c8dc724643714657920a195a476c90b0cad17d647985f491d723d42fa48bb91de17d2412c8f10be9169647585a48fef23b42d244b5917612d2089c8250225003e3fb800e8fe71fcc00754df8d4a08360e9820ca947189ca515483831e50f60a981ba8f8f18ac3e353dd8ef64f72a09c5e529bd3ec62ba8fb09117076c445485f83aa217a3fac1dd0fe94ffe0ed943ca0f318d483c53eb8c6a4faa9f7c1dd28254fa635a9402a01307749ff475b8c664fa2398c63127dd15ee0ee87308947120c25144a9890612a22bcc5790eb504762bd811c83f307640fc421d83b6087210fc1db043d0a6e0ee829a8c8b18bc32246418c5e190231fc62f0c7d086e0ed821a8433076c10c421783b6085a2c8c5750b21162e2ba858a8b1f15d42c744a589061292253c483094d14ee318853a8c8f18bc32342a383ba0a8a14ec1dd05390a860ee82a0853f077414f453d8c6214f229cc6310a7114fe318853e8a8318c42a047db8c661f6a3e9c6330fa51f5e31987d680130024804435183be0d420dfc635037d06e631a81b8837718d40dd47d58c661f523ecc6330fb11e063c094828fe3076c3f8543383ba50ca817c2d1205d0e16016812d02a205fa07bc0f70709536631186438c5e178432140f7982e03dc5a88e1501021b14311862f1452190ca0385db1c161b5c70880732112383424594ef274903de07b8b50a81f1e5c2c68e1681ef385404086c50c46501c36b80f70c7a503ca6c8080a9df011c252540f8c46501c70594ef06524ba207bcc170102188ca038e0b00e61b5c70a86c50bb20ecca778e0d1c2e1c3c37f858d01ee4d149e08363281d538e18994e2a9eb0c4c38f92ba838318d40e054c3881a4f6631a93d89c3317f40d244b98972170a6fcc5550dfe4ee26eac18f034516a6a30802c837b18d40de43859c26305c0408a25145238541d98dd5079e385c2d48e0b0d9253d40e28e11198a2d442ba81410c6a063c0af93d920f25184a7d8385023a00b22d4c3b30b521634480c5d30c4e0714662863502be4f646a98fc9081a37e470c879f0eee530a46fd4c10f2516363b08e110aea16322d4c5dd1c221d842b685a90c320ecc2e98627120238640e288df0eee33145a894ff0f26414c31c4fc98c6654026eac081182e38541d98e131f9216a42d794f71c16179c03981c5198a2d440c793d920f253ec0518dd50fc641626eac081144a11246f482171baa54260fe9018a9ef020460b8e1507661774a8485dd1c2238547098c170102385c48087e29f93020460b8e151c2653dc7e48e170fc62404a85ce11038a33144ffc18f29f1)))) (q (q (ReplayFast.packedGroup 6 0x563cadc56238aaa2c22b10c6170c71587e22080e6ac3b185c2aa8638ac3703bc076802cac33076c0ec8278ac2f0124026858aac2b199c336872cac27196c39656118c4a1622b07c195034d582e30f960aac1b17cc294560b8f361bfc2ed86211f66150c28294d512ae2324a1a851b2a4e1ed2aa4c5050e36147caa487c0ac1317f42ff83f8ac0f1e4ca6087c0ac0b16fc0ae853b2c07142c01641ab8c4a04fc0d540e7abd6039ab00d3fb29f1039e07393fdabd606fc0de815d27f957fe0c981912bfb0234041802c834306842ff81aaabf71e7c3dc40558bde141428388e911da015425a55f981d60422afbc7a112a557d60cd81bcabe716bc2df84fcabe312fc074853aabdf19fc9e88713041557b62aa8c52ab331ddcacc55eb832e05640dd5555aaaa126aa77c19729dd57a63c983970f79579e3d385b90fa9579629b8564abc714142964ffb82ba3fea499c5530a0a12bc49955e1887211daaefc55d0c8957762e585d518e9521e3ee9486abb70c843875487aa2a534c2d685af290d550eaa18794abb30b849f782d8aa2b17fc2fe84412a2a11043ea55d78bc2157c32355d58f3e1bfc3dd556baad606caae9c195034957460e28c4a91d723ac4a755cf8ef656123d2c7a50fb55736a1b8816ab971c143dd4ee18ef61ddc77055c5ab8a5734ae5927f058e4352ae6c2a7057a0aec86c55cb855e0ac487355c5ab8a475c85982b5238d5716ae290b10582472aae4c2a7057e0aec94b55c7855e0acc96455c585560aa485b55c3822a058aae0d5c1086a10ac67555c199ae10b472655bfab7e109c2198cd8ab7f10bc21184311a1556f662d81c51a0d56be2e895aeab77012c25555b98efa3122adbc7c72b6b53043ca55b3910a2564a6d545b8f8e516c31c55b1829a05245fa55af8b96176464855ad8c361612357c6af0d5a170aad5c6150b0956a62a9942eab4f324c2e98f9aab4b33d4ad1c1c518915686668959f838a308a204c40903c956762aa895392a618e2acdc7770ef62e1aaccc6152a41565e2458582a06353b481855958f36237c3e155938eee1dec76b55918f26414e8298638ab1f1ddc3bd8c4cab1b1ddc3bd8edcab171d84a90558996222cac0e28bd2ab0f3a642188ed8a0130fdc80483f292bf0c841704297852e19da444c88912bd56162e595838ec21874a9055818ed6214a70cc60f1c3155fea6094daaafb0dcc43943c581360f140ab93f89f630654aae44a1894204fc7d85569aad213da4a9c95311f155ee3b08792aaf31ac410f55778b922332abac511117555ce38e87c6aae302ec016556f811200b2ab6c6fb283d55ae420852eaad3011c2555567890e1842ab2c69d0ee1515e21593e28d9f16bc2d6843728ad1b3636686cf0ced558e1ca8369205e0fcaab0c1952abf0d04aaec7a707ed556e3cd87770f6a1e3c39a87c0aab350ec24d555787661b143cb55559172214aaa9c5e32a991c9639387250ced554634b84a6aa9f1b0c2ea87770c561414257871b0a52235446b953912b617c43e0554d8c46534aa95c71f0e9901c6a958070aa9725143da5549919e2572aa3c08b0f1d55163cf88ba80e301c431181aaaa7323bca7085a50f2a13640a2839f2a71550e3fb893eaa830534a23877d2a7f16944ac48999132254207bc3cb02f901c607b80712a7b04e431281aaaa771e9c3ed553980de0612a9bc4b70a7154d647794e112a9544e37f95130a3554ce28288ba9c2f12bc4a14e158c2a171c2a8848b29d1384e074802c9c231b24a6b4e0b812a05f25a8c15328c241e409640f79c262d4470585571c2218542e380711c2e528c47e88ef1c2a1b0c3b094ff01ee1e5c08f806f073e05f2a98c095030954be3be894881ef538447780f6aa5b054c9f5549b91ae23faa46c54712852d467098e11291a2d421c2c1550709523603885e5012e526c70a948d1c2d51760a9945ca91b1d8430a85c700e218e4a7f88fd023e23bc0bf817d0b6a16ec2df839f291a1e4aa95c13700e154a602f8276aa4f12243ae8588aa4b11240dd552391ae256c3e3542f8916186ca178582aa4335942c2551f8282068aa8ec1410b15546ea7687b4aa3318ac0a4877d0fee25743e0407180e22d42a8bc52929721f02a8ac5c10375544e2f987b4aa171e1c22487daa9ef016c04f54d58f3615e63bb8578a92b111ca28c7a70fa9503e2be848b0b1a4eaa420c8d710814fde3ae9494a7c71c743e247838f361f022bcc71b0f810d163c183450af1383e2f987c09c1b1e6c662c7770f81305e34793e3145319943b8415ba85a160208ec15b02391bf637e87b4944f1e84512c7770f85288e1d594d4923312dc29d4879895e14aa2c6c047094903de3b086c31ab501c607b80711c1a154c705848d8c46501a1a1c161123106a69fb858081ef384ca4d8071868633142af8e0b1c2a38342ae8e0f0a0a305c2eb80f70442289c5128a231452385c387861f0dfe21e44668e1100e2020c0468141035101c62eb85050c3e1bfc4668e1100e205c40a08ffc80e3175c282861f0dfe233470885db0b1a1b0c2578a271446503c49a893710062344464943500e214a4295851b0a3e1ed413d87190e2e12343ce8657102521e637f861f0d86141425785d702da05ac26c88bd117e5384a0588d11192248c49e85290a361d443ca871f0e321c5c246877510f20c7a466c48b0b06) (ReplayFast.packedGroup 6 0x5d9c5598acd15622b5456186c30eee17542a6871b095e53547eb93b112b218f4a7095390b4a53340b389ca9567199c33687290cbe1b4424186ff15665dc42c48ae3156a2b9c56b86c32ea516262ed86210b115dc632f84830ce25dbebb58770aea71c6c9df4ab38ce2197c2be877115652b06243866d090a199c2ae975295671bfc32f86670da2120c33687291566122c9cf93a70d862bd438d8ada95672aec5608ab30ec24f2638d93c8aecf5da4bb68ad12ece2b92bb6c4832ed7176c310951caed3120c24286670cbe17842af84f709f20264369576795ee2bcc241866d0cce197c3688abd0aa6122c36193970aba2b74394871b274152c624186710cce197cadc95d70ee21b44a588af315ca2b4455e97658d86533aa58c0190056009c01094b1159a59d455886c32ec31d849e354b18dfe5d84a588ab515765d8e3b093cca9631bfc24594b115c55d8624193aaae8f0c9423c5023ae8e408c11a824123855d7e241964aaebb1eb4308575b8cbe19b438447bd8ec21ef2bacc9250e915d5e04d9744aeab4ebc974873927615d4e3958538aea31cac2a0574f84c60dbaba6c26303f15d2e4cf81c512dd5d264e986c313895d1e8439271044e489ab1dc6172c755cee187946e91e75894b9d88f3237e08e480f5745890612142f284fc87cb220c45d838306fe0f6c1f2822723955d0e0f0962b059258f21f7c3ef0c215d06b2a82daae7f5cfc2a3855115655cfe561854b1561592e2ef964aae7b120c24280970bca13e2b9dd6252086477c1139240ae730994a4957378c1e069ab9ac1c513a95cce0af839cae630b4c386572f83da0c8413e572d9532122c54f572b95aa2b042458ae6ae530b2c87b48c18a9a53344608750ae4f0394285853a8dcf59bc38486e70fa5546e2e386388f7b1874a8d85848b1718842c545878b0e12a23dbc7b70bd61ef2b92c7010e9953fe2e894feae4702ecb90c6f1053d5c7e0e28afcaaff1764abf8a22ae3b58fc1b4571b8bb21dec0a48a23075624d44418380ae331004b175717838a3192b8ac1c516295c4e008801301f15c467a08d19038a31b2b82c29b053a004cb82570f995a36640e28c02ae1b077c0ee83fa915f074c457570b80be0272b84c663053d5c1e0e18c0a97bf07245ef57058cb607e2b81d6ef03d15c060e38c46adff07245f056fd87121142b7dc3890d620862b7cc757067d5bde01c96e0adeb1a4c13596f3808a07e2b78c0792ddf203c42856ed8cc61c32b75c6b103d55ba6ae6827aadcf20bc42f433b913e21fc19d56e58d125b8e01c80ab2dc35adc37756df8d620872b6ecd1309163432b6dcb2f08262e5ab58d6b11a355b662168ea48c9b193419e56d7838e339a450c33911421bbab6ac0390ddd5b4e38d8e8eada31ad410c56cf80ca085ab66c4351ddd5b2e02f821aad93017c10b56c780be5b16358821aad87014403a56c1ad8232f42178d84ad8310d42188ca8ad7f0c9423956bd89861582b5dc7132d4d0f761ed83dcad73108420d841519d55adeae680c4ad6b10cc2138cfaad67014cb4d56b1884a3bbab57c6b504355ab63ab833aad57014c10656a98dbe0a3ab53c057060a5a6ab52c05f00595a8e1e38472ad4335a46ba842d194d5a7e3728728ad3b05c403a569b8d4e082ab4cc6a504155a5e05d857aad2b2c5cb49cb43038a2beab48c0b32afb0b9cabe831ead1f04dc0d0568d8d6a4ffaae1c03903c5180e30185f7034d482e03280f8a00b1b1418983a9256d0df61be823f047a41aa1bed20b049240121bdc37d0b460dea0bac1752b855a2e01d849b2876031ab44c03327a15a1e37582d30fe95a1637286b50a6e1cb2b41c03927a15a062748910aafb55f4147567f815e0b8c147567d8e461f12b3dc4af0a9614aab3cc71f0a9e14b2b3bc1c5038e319ab3acac7158a00b2b39c5c10fa61f5435a8393043d3d262aa8f48ace315242a68f4c9e93153c2ab8f48acdf1b94384566d8a721504b35c0fd0ad159a602e81752c85599e24585532731599607693f2822f173c2a586388173045c05c802cacc7173cb30c6190c71515e3d09456acbf153c38d965d0f82165c2cf8639293614a2b2ec95b12ba235c05385290b2a18e2b2dc71b12661df4a9156598b9e155c4a95657a1ce475c16592c8acab0b8414e5653808e1a4427684a6aca31bac34c964f85aa1c32b26c6c50d86368ab03c7772c0d28365748a7b141a297436283a903fa4942b25c1390b155926b2491f3237e08c48055649ac92089411e901eac9341541139250ac8f249447f564589861b42b12d625047608bc1238ffeac4b5894120822920295896b129000a83b478c16390f4a4930204362941ca09b41341208229202d413692482272099590e02180a2ac830dbcb1fc11906a158aeb1f962b21b20acc85b562b857258aab1fd10924020ac494b563dac7a0ad416391d0ac7b438415790beac7717442aa9590ac731e1410c50dbac72436c94d82b52225436e15b82cd21b558e69ad929305724402b1bcae90d862ae2504c6bd004200642418a11013a13f43618a08ac6b58d4b1b920d058647e2b1bc2bb057e4d6ab1ad1d925aa0b249605633ab2227dab18c6c326ed58be5c88b03038a2c7ab16d1fd220a0af4962562b8596472a8e9c1d903ba474ab14d0530f29589e378829cac4b08d48d955b98c42176ca69558f8f7e)) (q (ReplayFast.packedGroup 6 0x5cc2a1806f021961460a08d3ab09f1b24401584d8a8e5882c21d5af1aaa3242443c18b110e20e4c21410b81d2042ac25d7df0f25384e0728e12b0930eec22958478a065ebac22cf151e1237a49e98d54b087210c0b981b300de03440815841b08210b421a8e66b0833c542148e9cb07f1894c02cd4f300960f634a8770b0770eac3bd88ef110a4f741bf875d06660daac1cc6250c2160de3128590b06b315cae58c1eb06718340d25529aa5209f2c03d807128960c637c82e0b053572c2008281305160be2158952ab971e7cae554318b5a50c2b5ad6b503da54a6a94809eb05b064408e582b8776529ac14c89907d1609e2168a26ab971004ae5582581a25ebac11cb1d038a2c02c10c43b28a1607e5a89412b03b03ac9f5581b888203ac0de58198f36254ac0bc5ad28a12fee2f28bfab02b025ca5ac1372969604e34b95bab02312dcb93580f84ae603602f80a08a1f50d49fa861f0b961d842c0850f2f8506a62a8848b035218e2c05d7b12b09602629e8541096e15a23d2d66f0f4a1c22c03d4591bd1506631987a728320fe2a3ec70527995096a12947c8a1f143c3da54258bba5092c02c9110b21600e0ec8366b0031d746af57ff8a860432bfed7b10b055fee14083e8aff30f0419394a6afef0e5c3c857f58ec25442bf9d7d709495e3e36186c516753ab620c84131d595ae6b5c978f1a155fc623493ed0f6d5fbe38f97ed11b21d32bf6c71f2bc55fae008801301e15fa63ae87612f323992a21c5e10ab2510abf3c75d0ec25e646c454cba9961e52bf2c11f028256146c457e38eba1d84bcc8ea8afc31e3cbefc3970f695f7628284af2f595f6e8f095c125055f66993928f07b24c12bdbc1372f6d24a631489290e92166c45d891eafaf04f40d057d58326069a944c3bd03da09d21eac3d525364c341ec935a87ab0f5494b83d325110f561f183d526115f4e24285770b855f46381874caf6b185ca5145df932e177ca8097b4870b16bc1c250f3a67a4d4428c90fea15343cc2bf90a8a9e316b4a785071a0e24e441209210a59b077c0ed839aa32f4b0c966857f232d5f3ebe7846308ce4b3abe7d2bf08ca4caabe6d7cd08c6117423392c0af9b5f349598465263d5f3622f845b25615d1604b96752e895e3e209978eaf9713fc27c97c98d2212aa989d2a526260f649b757c7964e5f160e38bca978715542a48bc2af8715b430d8824a8cb1ddca32415b8baa187c245876102b6135203fc13b2f7501f603e800100fd1e463c885970f2d5f062a986c3285d5efe3bb97bd8e361f1ca5c95e2aa23186c2e59510af4f1dec1d297a6aa231b0c24595110f2d55160c595448f7b172c3de57bb8796382a3acc36f06ce1d641a849e593c6279401657b993f227ec0165453832a514abdbc09b01ed5ed609c943eaf5310541ff97a8af57154cbd548df8ec2172c3bb84212f5237a423188deaf6753fcbd8c11f0341547e31281952a3d5ebe2ad8918af5b1ddc3d0871b2a2d06be3168505095e135445e88d111d206bc29557ab8c36122c26dc5d929561b0c49b893d27ea502c2c1816b09b55e7e2a485050dfe1b0cbcf579d8dfe5e743db57a98eee186c3b093d4af4f230cac257a58bc2156432057a38c3e122c6b2579d8baa154c4a5894d11de2494bce57a18eba5e62bcfc5d50c3e1d8424595351196146abcec6ff0d861e5c2338750af33188cbcc54ed8c3e1d84245947129da1602bcdd47d0b161d742448797281a1352bccc5db028251f2bcbc71b0a921d32bcac55d0c8216ac2d7853b0c1a06e2bc9c61b2b2d04560ae811500595e4636286c318095e3e207841519f15cc657c81c7161d56662e89598abab187caea55a98b9256a2aabc5d92aad52a62e794a8a85f1724a17542b8b9250aab97c6eb2e615ad61e3972eacff106cb5a5671855659fab1cc7872c71579e2a7967092731df449c55df82b206e2ae3c4472bcd570615395c6ab4f56bcad355bfab821efcadf555f888a557a511c5d91445044e2b98112896b11fc25a551b8c46577a34dc6152a35161e34d8586a8ab1e6ca2a567380d259ca0bac05d02e959962859664abbb1764aee46cf87761b3aab0c4452ac154960af952483cf07440f3578d85a6226abc5c62b1ab95e260a994968b17176c2c557878f42105451256038a7e14f425f9602af0b528c2ab978391fe5e06492875083eb15d40fa4d658ec235942c0577f8a9612bc29449178a0a187c48b577d833606e2bbdc4832a3b1894a8e57798f42597abbbc32505b95dd61ff95d4aee74c9c87b851926415dc6084810301321582bb7c1c513bd5d4e19282e0ae57557451f870315a159d6333865f0da5592e2e3861d0ec223842c2555d8dfe1c0451754b1832a10ecaae53c992ae2acea1a87b4932f1894b25456b890619c432f976f0ad62accbad866d0cce188cb3a972b29621bfc32187dd0e5226944cb89af2ea64f22b95cab3135159d655989928ad72acc333865f2ece1b44b3a8ad1159a5d4c2b5567595665d9ca5889a88ad7120c2c480190056009c010862d0c4659d4558861d0b961b0c9e393a30fba5cac3bb856b0f1e047c49a95d328b22a142168de8a9632acc4d28ab32ea652c2bb3c5e10ab253eaba9c4830b121d844cd54b18cbe199c36886ff15665d6c9e086c313192acebad94b10fba199c3368ac10e52197cbb486d10c5a) (q (ReplayFast.packedGroup 6 0x1bc4794d5d828e0c942398c5f081a3b4c4438e910ef64fc24afc1ed12bd356e4028761310e2f2c0d086ff310e20143b08c910eba051c6ad8d5d0fbe0f1c78495af023e0c9c2398c5f081a1f3cc2d8ed31d224d3444392b90ef652226aec3c708f24d4419398629ab70f1c387985d064207b41b4963f18bf11e4239843f0fbd23362739400900b0684c4388052a22356c8c786230dfe23343ee94d30c864f342d686d728fa1b9c9e397d50d321b0c36298791675233630f811f0dfe317c1cf88cd0c5a1ddc3cd8d5d279210b4c2585d918ad233662f839f0dfe047c30f8b97091a577446683bb0f7a564cc254c5f9ab6463c31186ff023e317c9e6934f0fba583c37f861f0c5a5a4a62fcd5b231e188c08f870f1b521f74b078c5e9b53188c32193572e8e1b5c05293c7212605c4bc84c5f8e1e1bfc30f8da9081a4f247e293050f7a1e7cc3483b318bd4c166e183b3192d3f1637f8b97091a577436b88cd26921ef43628dc29b5311cc1928fc5172d356e8c786230dfe60f4a83835d06c635e4b078d5a9af31f74321847526a24f0cbc8843f0d861b141d58d789ab71bfc08f861f260a10349e48d5b268a2e5c36186c5091a36a2982c6ff023e187c31693052d27356c6ae93c9085a315c1d98d88a60b4c9c9989305268a0f4c3628d910eee5f928c7c6230dfe047c1e3918f2d264f349a787dd2c1e1bfc30f8d5b1f8b4f242168fc49ab71bfc5cb848d2bba356ab49c3c7231e188c387832108e6583c311870f2faa6174ab7c131027a07b41b481df2c7e0e3c13a82770d1a1c24331866d2ade1b42b2ac5cb1aa9463e08f800b307a61ac1ae8365231e5446311960ea31f0f1c11086ff08aa463c3ee847927564df498e92310642010434581e9053a213c9558819055e0f64202518f8dfe187c8c7840d279254441938b96aa23187c37f918f081a4f241e395112ea62e5aa88c61f0dfe4f24a88848d172f2e5c3cf87bd17a1544637f95dd2a22356e6ad88cd8dfe187c2f9879f1e1e3be42a988cc9ab71bfc30f87bd0f6a3d8464b894f129605c446288ef1ab5544699392b923ea0aec72095111c49463e1e3847306420c9c14e83d5172e3f163168d5d279210d47324805b10e068437f811f0c3e20147e2918f2d261e7cbec9655279a1f7c23697e0acab187c0d0811f310e201437f96930f3e5f648c7839f2caa10ecbf0c3551f615f66ad78f0918b2362c6aa808b8116555ab49c7bd0f6a32446de894b11de555ab2ac70f0fbe5954b49840d086e4f24ac695851f3d5a4e0ca870f08ee069c1699608acab1f7cad79693064a11dc20693c9308a3e7c9a9c79f0f79463e7e28805310e56bc0d086ff023e187c8c793cd269e1f7c60595db2ac235543de93f50f3e24dc62c95571b15463e7e288050dfe187c387918f2caa10fc60593570f9e11bc9a992bd0e7a4d240f5c68d30f607aab2ac61f03421bfc387918f100a621c08f847305a60c94b2a81950f4e0fe2b2ac6ff0c3e5a4caed87bd0f3e2e42aedcc91076636f28c7c7df2e8e62027e2c805310e068437f861f307a541cc35835d06ca0d8c8c78fc5087e10ec60595db26a25f6423796549f8b187c0d086ff100a621cc1e950706c6463c1ae800b023e18b47d895db03161e7c3de87b5192236f44a283b31f89576e62c8d8b0d8a0ecc9a2518f8fbe11d49e1840d0d8a4f246e44805b10e068437f811f0c3e0f1c40295db0fbe5f84387934f231e10fc21d985aa31f4dec1e3934f035a11cc9c983270362463cc4481950f4e0fe405d972101e21f6c032878724ee0ddc5c05889b0c66162bf0c7df078e56bc1908473087e10ec3e7985b257a4d4c39e8791126e4fd4a1a8d550f6a1e7c78455db878e11e4aed93cc900b621c1e381a10dfe047c30f81ad307a61ac1ae836531122014c47843f0876616c9a8846f2fc1623e2398fb106420a74c45c3d52c5d20161e39753064e11e423987cf087e10ecb2a985b264e4c1495c934d251e0ba4402585bb0b6622cc46c79f0f7a3b4ac45d85b07561e7c3de8c90b1131f7c23c8327310362045eb588782820682374c6970dd21c22c42c6c311de1e5ac41c32108f162069e4840d08e9356e2ea86c30aa6356ac3fc6eb0e1161f634686d130f7198c3845879864a5d4cc3bc2d930eb1bac151547d8dae4f1c387947d249161ce5ac8401171d558e21b94a70682558ac38c7b1278561be24684a712221a5cba957e398120ea462256358b5a16bc1cc4fc5a6763f14aba90fa9daf1d8476b9635086610b4bf156358dae58d4924938c9daf3b5c7878e41084a58d2c36c05b013946b67fe96f502da46b29e4c79b279150163ee843f280936163bd87771b0961ae32d866b0ee161a63cf879b1b21619e9a291f50482415a7fec16d02e23ff2c32c2d70e1d618e0d6962f02da1e7c3de8bcaafc31bfcad7861f035a11cc21f87cf2fc2618c58757e1a5724d34b178b810e7a1e7c3bd97e0b0c70eac5c0583db0ba60f2c30c6c52785601631283613009617e3c387d8b0b731641d58eaaaa971e7caa2954aa6ab4afc9aa873d26954f269e48de8ad2706b4b1796930f3e1b14bfb87b49817616c62383a91815617632e866b0e11616e1d583b31afd46868d0816b20ad6166610840118b1615e21f8472aa8b18b4aa258558b9617547ad565d8a0a151c391965d0f8d56b63ae95acb0a7) (ReplayFast.packedGroup 6 0x1b5c7c78f9d1b4e1b141d992b723430c4c73e4f9d8d86122c7fe93389f1f12347c78f5e895b505424683c70c461f74239840d1f3a3d7c7b684ad231f583c77b44ad8eee15b40a385d90c5a062c3d08a2512ae25644ae97c30b4a210c2818505095a06cc7ac80d10aba14ea7cec48d078e3e743ee85531f1e186c245918f294e3b848d0518f8916186c2a98623231e1ddc8d0cffd09b5463e80281ed2faa61dc4af500589161c3c725870326763ff60b681712f813e3e3118fa51f1e583c7864f8f8aa611cc206814703161e84bee8a251f1e25742ae8843036603440844f9d894a128c48880470d2209f2787cb4717661b2403990888beb16942fa4ef18242507a3b1c1fb0ec6326a6c5c7770f4210b4a6e4a238eee56d4a2b476394463c3c3b1846b08e207ec77847638ec6288e0fd8bd48ec7051c78783c7073e07ec6e386c507763b6c511893511061d8c4828e9a8ec707ec7878763032a0f1c6e38fab1d361b1421d87a707ee0eec1998edb03fa5c6a3b1c147310e3c3c1e3839f2b5e1d8c3bb87bf30823e747338d8b0e3a1b14adb4f9d8eee18b40c587a1144a255c4ac895d11de210c3ca81b30d8a59340688d6f1b7a035cbe198471b71227e32d86630da51d8ec438f0f078e11540fd8dc71e263eac74d86c5062610a47fe82a503421d8c236843f1db60d7c0fe82d911ee49123b1cf9d25a64b04874950725b21d8c205835f113e4764a1b96d49ffb1c3c722870325fa11b496a4f6189e61b5a787c1fb19363c3c3ae8f6117a93fc60f6836e9f8759041b44f619ec20c94193870f1c8a371c74d870307664d442379331085210bc78995631db53d864438c5f1db60eac0d08e9b1ec23f0c4af97771b8e23dca714fc39db66174b1f836903da371c0fe8313200a5bac91c4f618e1e3914381830f25713c3e0fd8bd5310e07ec7ce8c9b2b5e3c3c19283270e1e39146e387030d8a0ecc9a7950726893c3e30d8c5f1db61dec1d581a1023e5482782c7771e0a2892044d529011209f2782c6c52b693bc6192870f1c8a3a6c3819395086a10bc2148fab1db624ac7894ed78c4a0504a124ea9842e086403486b69b6f06c429547fd8356162e0a085db0ffa54042c54da99946317463d97dd191d36867258e071c465f7471b4d7d886a51ba6bcc5d9028e05ca25dc0bf054507d625d81f49abb1bac1504d5b8106084413a452183b2077416c451d8a3a17a429048059ffa46821f5c5ad0b5e0e6a0fdc1a1100a621c1f581fa972f1f7421d981729a51446bf183b3075635f21f5c6232c1e188c3b086ff023e0fac6ad8511172e0e7c1dd8db70fba190c36b986116812e5e37f8623172e1f746bc86430dad2e5e37f87611de23c3c9a88b9708de3d8499845119ab60fac3b086ff023e123436b851106be0eecba98d5d0fba11b42388ed69abb4df46ae93c28a231234bf986d70c461d8437f85111af236a46d0878d260a4f0c7b0846f271936869a293271abb1b0c6ae4d5b87d6188c3b0811f1ab636841cf835f077636dc3ee94d30c8616b436b80a50dce19645a086c524564224113821924e536de3b086ff161a1d84ac98b971b6e10b42198ea89b43356cc2e83eb0eba047c6d087dd08f211d4c32843f2e3936863b08b0d1e0a1d846d087771ec236de6f4895911de36da7b0c42d086a5fa2778c76108e610347788f0f961a1d84782c3b316813bc63b08da10eee37a44ac88ef1b6e2c32700c6c50ea136de2ec87950d8a2d026d0c6ff172d356e09e870f0c465f541f5811f064a61bc288835f30ed144631181a703120c9424687610dfe5d1c23987dd081a14443c693051bd2256c4928d5b181231d42a98c3106261d426adcde912ba210c2468761028e0ecc0d997e71b4203442a997dd021215746db4511abba356c7878511192d356e3bb8de912b223bca5587950d8a3682288c1470dae187c6e18f610d8a01cc7e190f9267205cc288954510610fae3ae86ff023e0f1c6ad8ef11c020c840f6847908e60da416d87dd066609fc20687611e0a2e3c0c5879f07d53c1644a89571bd22e5a700cef1078e1d8437f8f051c022c327e2d781129938063b08e010fba61cc9be4e018f1a1d843ae8b8f1c0210a42168e969c0338045ac4f05b0e64c9a778c3c7064e257c6d4c473081a11e43ee848d0ec2187c6d48ef1192e601cc1a4ef18f1a12343b0875d0dfe3c147008f0f1de2154cb9d97e89c03062c7004f058dfe390470f8de90aa6256c6ee89250e3a1d22700c79f0c3e1004ae59371128a05c4449906307ce5bd419983689b531d8437f861f25724c9c3d78d5d0aa64d042ae8da91e1e38047828777058255226d4c55308023904bee8e329abb3bc42008e1e9ab70f1c311875d0e1e617419097d52ade11ca0fdd887100a1d843ae81a10dfe56bc648814703f6356c6de95db17961b146ae870f1b520d541dd8ed329ae24d4a2c944729623e7a6d4d563110e4d44769846f1d2210bc9984d5d864a60ac7488ed3085e07f43bd94d71fe20e0a6adc1fb100a621c3b083c7110e0c9c5e5488788f211cc21d87de83f72014c438761192256bc0d086ff023e187c7848d5b1b7a576c3628bcb03f6221c1af83bb2ea63b4c71d94d7072e572a443cd5d264e100471d41fb828e047c38783251aba0d7c1dd82d91da61bac3bd842529ae1c24443893f0d1a0e0c41c81fb02e6))))) (q (q (q (ReplayFast.packedGroup 6 0x532c26d86ff0ffa232c4a688c518ea31cc2b687610a0a552ca888c50918b5774462951118ae5e7c62a48c58d861bfc30f977529da231464548cbabba187c5868b0709161d8436185532a6a232a4a6c7fd2996136c311951b0fc22534a718c7518a20654bd39561187d538ea71951118ad538ebfa876108c65e724a6d5dd0dfe1e7c4a68c752f621ef24a6c61f2eea253449286ff0d86154ca768751062a30c2462c4af0a0a154c4a2894f129a234446289250a5653343a880d100de0c2c08154cbaa22136c63686ff189e1e7c0d0811f02821ef463354898dfe1c0c5af54658b3e250aa2fc5e1096e156427c544396821d845a354258c36230cac550f38c361b0cacb942b27ea167c49b94aa89b7544426d4f3b8282517a771c559096e1784ab494429b2f046c405470591de53843cb952709a9136e0e18705174a12347918b9d1e76186c24585531ffa1b0c26d859f2f6250aa5cec48d0ff9232e465894b2a252a762cd882492531e1c3e94705b10e24a40b6870517122e745cf470582da0eac1d98623091a1c1403881a12fae5f540988a9d1b2e2e763cf90f28e0b05b43828b9d0f7a1e7c6cbcffd1dc52e763828ee71e3a4d242a986c3129a24943a8830f1ce12a7654f8a9d1b2e3ad46ad802c9253621c30f862312522e245cf856d0ec25094bd28b9d0dfe1414aa55425973e5fd45cc4929891a51940c5879f0342047c49490f31e3924a631181a70c1a068408f97d7091a187ca128761153e2a749fd86ff0aa61b0ca3e8f310a0a24a438f8e70a8fb1574af854258c3e176437f9424a8df12243ae8588a8cb3b9cbfa8ee2a84b1ed43de894b310a3c729a7c04b2aa136863f095b891bf368464d8da1035e4d3ca8f8c9118d2237c0d08c9d023e5584623877b074a5612a00c77b074a1e4a9a7cda1269e326a9c6c68d0da1356e1de81ed0646356a9a7cda118b206bc634861f07fe1e7c0d088e1823e050464898430ec223829a6c5052f854d2630f95caa60b22bc0298faea3430c5418e8d6e9b43070c6d0476f82821dba3dcc7610f71463e210841d1d393c3e787802c9b4306bc8c783ab1d6e0ecc6cc839f1e8236841a095611e864d04982861f1bd24f244ab870527ea01c4a8f81ed1e6e0d9c08f96549b43463c0d78f41035e3ba43cf818b1b4239cc8028071076636640f6816d17420684191814105c23cdc37c87bca31f06bc7a091a11d6e463c9a48ee88edf1dbca1f53498ef6547cc058f36a34306bc7a085d923420d04ab08f430eee4c143c9893528b237a49a0c4351ce54c163ae87611e6e0504c1f836ca34306bc8d08f40a5b31fa43ec51a19dd2463e3cf81af0342047c0a08f3721e71bfc3de50058f3e187cc144fa5883a106472c4f9d8ab613aa7c7c6c30aa61d3a7acc54901ae5fb2787c3430422020c07484bf00d921062a480d703662104bf64f0d8af612ec0c986109dc3141446888bb0b36250a73ec1c318b136a60868537020536866d0841d0826399a6d0cee9085239ca0fac34303e935f610f84bd0d6a15025e3c65930f51e2e33386710f165f4a445c6710cda121cbae48458cbe199c368476384ea222c13e46438cce121433684872ea1143e2e59520835f5a3c0d744ad8c5a062c3cf850e83f70b4c38741cd80b603c20d7c1fb310e1d8c2568623192a172c0d787dd0c8a190c2a18c7b0d860734647951b1625102e1e39882839b122c25784d5117a30dc468871f01ae14ba0d7c1fb310e1d8c25681af091a2c4a0d7c1fb310e1d8c2568ca30eee32542e5856d18f61b0c2a9848b2fe6073436b9397035e323c2ae8b12839b07ecc438763095a3254bf983c7162631ec245855308aa0c9c239840d178e15749af81cd108a227420582a50e061c3cb334bc798f6154c6518da9191e529cb2d8c4a895b12b43118da1178e191432185431afa0f1c7704d7d9afa029436b8b470d8a39f26bec30b064235f423a843f0bb22ecc5af8b850d861c0c3bd83ab299535f6190830b1af92f1e6d0830b095a188c3ee84711e1a3c3c2f097a50c82150c5ee85d9168e2f1c36283b328c93c3ebf986d7179e3e745d94f0d88e21f7431183211e1e1784bd286410a862f745b984351e193c3e1858f8f1afb5fcc7878bb316e61b0c6be4f0f9f4a40147b64da1895a188c6d08643282a3b8605286d71e1d368625685d90c461f747ac8da11dc25e945ee8777073e2f1c5a383bb0e361b145c28795086624d4a2c87c69dc32f3c7708bb29f1f154c5d94da18fba12b43118da09eb31f742568623078e36866d085e12f4a19042a18473081a2f74786cbc71e1a2dca6d0cbb30aa62f3c30d848b1ffa136c3bb8bdc895b36842564f0d81ae5efa73ed34b02e242226d0c48d064e1b5c192830b0c461c3cbf98f8f0c8a534ca8d85430b5a069c307819503260a6c879846b0faa3c346d097650e06436c73e8f5903625fba879c6d721e60ecc6e08f9d1b4d3e3e2468327064a5fcc38786d70c461f742388f0d1f3a369c71186c507661c0c9a24f0d9b820ecc7864f5f86be0682256c48d095a1b5cbf98f5f1f1e5d946d386c523424bda7c7c6d71b821b1497b83131d293d7e24684ad0bb2188c3ee8f8f073e3c347708da71eda1b146c5918e9dc30e7cbd583bb1dc13c362ec8dc11ebe3e9436280730aa61ddc6c58795309e3c348ecc11f2ba53e3e24697f3095a) (ReplayFast.packedGroup 6 0x1b0c26b8eb1029a1dec3c7893511d212bc792855d29f5135e36185e302ae53ec2f185430aba364c792413b895e151426b407f91c21e5c4a694cb18c63ecc2af8f1b0aba3c9425785d50d86150c31085db00fe356409d8d951d620ea4bcd54cb91c24fc631b81ae9e6715247994d55829a10bc9f84a01895e035c38f8a00906f05cc41b94cc8f2f25343cb81c51e820594a658f2c9817153425780d718151e5e4a688e102ca1e5ca88954a8f2f25340e288e1091a06bc78d86c3310e55ac3b085d902ca1e7c6aa89370f2e555c0b6957b2b221ef26aac61d0bb24fd4bd88d54ab231be438080712b1707b419182e0aaf7532c6ca556b835e3c9aaa5d4cb1dc939de2148e76aa53071463154d792b24f4e477878ea1e7152c7b748e1ad1e2382708cde927a63b82637c60d034d30be0538116981710a438f956a92bf10043dd48e1929a31bc1cf8e1111c2257c63195db18820ea4ac58c0692bf2384a8f8c6f073e06bc87981af11c2547c708894d2b32319a470ce1118de2534a6b8c63185e31643cf81a1023e05044708c9130b21ef4aee86f912be302a617c94d18de3844a6b8c63185e621c0d0811f18a61e7c6208c810752592c3de8c0708021be44af8c1a985f25346378e1129ae318c1cf98870342047c629879f185e32042148ee12c9623742009459183637a419298571911535e7088c6f073e253430f81af0ba254a42aa86ff0c725ecc47c88fb11fe20f4a1a8925310e315cc1a818b0f3e0c943da8c5f08e61e34622840d0ea21d240a681b305ea30c2879d5db0aaa221cbd983270a21384663783ab21e638440e28ec9076636bc1938c5e9c2325347084c6f929a535caa5951f18de318c64095db2be131beaa5951f2b5e535c4a6861f035e31bcaed959098df187ca8f95af18ce1d84acb956118de55a63bb879b2ad1552ea6b894d2af6318cc43954b192231643cf81a1023e2384ac298590ef65774623554ba9ae55ecc43954b2b6d57c6ab78c40aa972534a6b957b18c6621caa555dd864a317aabdd4d7129a187c0d785d12a52155431c97b311f223ec47e883d286a23bcc438c57306a062c1928c5f188a1dec0a684250f2a52a40d986c518ea034460480990205317e1dd8c5eaa53621ca9454d7929a535ca8f90f31c220714abd95dbaac210dc1dd95cb8fbe11d2a6bd0f3028e0714c4381a1023e3de43b08ee127ea24dc3c88efd29ae1b0c7a655b7988255bc6405591ab2256662aa97b2ab2f1d8461e95938ef658eaac8c1af129a319c622877b0aaa18e447e88ef0f2a1b1460483c72b170c9c443557b8342047c76495cf1ef155be3bd980aaad3359458385133095552e1dd81a1023e314c3cf8c810ec2592cacc84011912306c21f96beaa5306bc6278c6729c712b447d85550d35535e0c58e831ef210a42b6861d1dc2237441e95450366140c06880d72f5e3dc2879c1c5035d38460e28f28939306bc5df49c78aa643ca4a6d68f01a6071c0d781c3190d224eb478c9a8ef3172cabd47758ec215c2370c5d52f45124e2ea8e1081a75a3c06943e7929a248a069d529038611540698b092a52070c0e3951107cd12463b0940087cf123462989c7139231c40c5841307fe1e7c2ea86c329ae621c640856d0c3a51c44a2894f1296224caa288e511de0fa41f386e10b0216143c78491092604443bc87750cae538aa6bc75d0ec25e64a6b48e18282238430e8c90aa930c7460355298386071ca93c1af190554860a3814d1895544e01981e8aa1f2f3c5d9848b177d541e18a8b72aa031d84a3854ed883a3932a71c8270249514e3119452a9af06bc64054b38d161bbaa37c6232ba550b603280f0a84b146ca3787b49c2f151470b53ed862a2bfa770c61d2ca9364e3b0861d095e17546c98791073e06040c2811f00de5954a1684d89b2718742ea8937127a4fd4a059655299a047c037817e9b0f1874a384c7391aa14ba250c6c50d86367a0fac4a103ea050a62ac619160f1744ac84a018e9e2364297496984de1b5a4aac61f0f7617cc28d494d8d86175447787050b3e52aa2b8c5530ae1238e2a3950e91bf10ccb6c48cf9d5e0ea46c945718c36122c2b848cb8d8a361a462c48b1da51e2609b8a0089731e2425c45718d8615c2423c787088a54ea3fec697094515c62ea85708ff7112c3ea47198d8a535a38bd3ed08d11b0625b855b2f9506beb4781ae8ae701f44068846835f06bc2b988de8c7f1fbc40b459d8aa652ca2b9c4db01a615cc58945938bc2156431f4573aa22136c06994cb091a31ec2b9875d2f3232542c983af181e122c2a986c30baa31742ce8c8f095e135445e8c3711a23d622cec48d18f6154c311862f0aba19042d385ab08ce118cb93859d06464b122cecc37184a1c3c0c3870305024a8a2c9c5530baa5ec4879457381a6136c2468c7b0baa1b0c2a99887192a186c24585718b02238c9fa940b126e255206ac6c50f21034e3fe848d0c3e532c26d862312da25a406a8b0d0b961d844a68b0b0dfe034c4628b03162a0654ab088cb160103563fe848d2996136c4a68b0b2f4212344b4896d01a6547c58140d38a921bfc282861f0c5a062c3cf94712a9625144a7894b0b26166c2ce85710ae6234477088cf11de1e3c29587190e2e146c28f86c101a60354476803b0ff52536bb387fc91971dec1d29424918b10849e447fd8c3e)) (q (ReplayFast.packedGroup 6 0x103421096ee810f055404393f8b0b751ac5bf56efa9062c9ab5dc1c9161952e62a39621297223e2b2dc7cf0e5d58f635893feac57144c267849a805f16bc1c5802e8973055c2f284b8a1631b74148402f805e087403485c292035aec0f4482d9202114227ac2d52de9127e00d8013013905ee0bc81a0825358acb1e82cd056e42c2061c17b09ea0292007c57f03a21a1c23e965b0dde030c416800e8187030c24f8128acb715fcacec84f105b20b409444ef89de1b5a6dfc0352dde01e26b8c0b310be283e06e882310c9162e33f81e8867b0dd419e451b8416001c14741c182be248c30781c083472d14ace8dc52d1e303428d8d9b038632e424687b71b4a36ec6d881a31c2e1c7c6b841a3ab3a3714b478c0d0a36366c24681c31972063c31181a3023e36c46d288d327ea17b40a08dbe8a37162c6c0946b0a35162eb2d851b9972372cbeb959d1b8a188c2468da51422283c6d885530dfe069c30693fb28fa36ec282851b0b1636fab2dd7d72b3a37142468da51422283c3db948701ce36ec6e6840d2cb636c2aced68f181a284450781c9038a174c6cd8cb9168a51ac6c08dcb0c325f5c073961f1b62103421c8dcd30d21df4ace451b891618742b695770a36047c46395d32a8a3632c2cc6ff062a5fba0cbc19703715ef60e18c0c8f6f15743db48b78a925ef224fc8b7093d615e57e81c3163104960888124b0ab089c11c9244ae635cc4582584fa0ca13449b2584b8e06126ac23c73d0e864f2ac22cdb31b6236b4bc58db491d714142b688eab08732ec37f8cb0b06b1414bbc582d8a9e155469456efadde079ab14c5d12c51042e2ad810ab05702ec15158298316210213bc27d04ee514602f821e8ca3111c0cd94510eb61704b9181c0867b243441d96ab0ca20cf2c0bc0bb053560463ed87deb00f062c0a684250365600e0289801806201e2b2bc67d115e126c4598856a167595c85957f583361e9ca40972307f15fb608f97e98c463752308c6f3054104d60be8185026a16d42dd81550c215f9e31a818f2acd5f9609a81a08a5b2344a2c852cafc71f74adc57e1a5e24d0c11b9222a8cb5164468872328ca1f02becc5390a7a12fc07857d18d6a0c9419397212f7f006c10d57ab84765a0abcec05705da082abcac05f04a2028a8ead1d523e608bc8da56b9831e06f2b2bd6b92cae0aec15e9108acaf5ae487782c72cad5ae616482cb057e439a859d6b92f2a42cc1669656af2b0b0cbce56b9a3c242fc1609200aa9f1df41c155238de60a72a5cc6290c2e54ca840c77d12a5375e20f957292471e1c3ed452d8a5e14b42cf8e0e869b0d341c3802d03de09e23e3c92b0f0e0a8c37987d28f6f03acbca85fb0bfe14ec2df81b88a631f1ca5c85308e0b1e9c3e9424f8712093a2f8c4d10935093e12782168ae3188c2b88de50eee3764a038dd70e0a30442f88ddb0aba3ecc7fe8ddc8be317542a987770c565f7425785f11ba6548c0a28147081a4f8465f4705a80e375c2f1954f0c8215746ed45719bc6376430f86ff0ae237747d995b90bb618842a1855d0abe1f746ed8dd700e25ae425785050baa1b0c60890810762122438285891246252c3ae875108ca1eda2b8cdd90ec215c42468dd68deb1bd414f57a7ad1e07146085565aaca0daabc9c7dd08e94f4e30c85d10eee37a44a993c912b21d049e956eba9825152b5cc07101a632fc6ec861f0dfe5bac6ee87612d7224dca1a94710f6a374c3cd901d1bc95bae6ec8d591ba260043bd8071074a1bfc30f80d3197e58ec6ef95b90c421f8480e8dd307fe57a42ea8dd7280e2d2ab5cc7610b9650042b896eb1ba2375c1e280808733047ca37416182c20e6200fc01f004a03c2b02c5492fd93ab675696b8ab57171cad555df8ba261522f6c5c92f2512ee0cb95de86971bd425d42f3871e0fb4179834b054501562f68054aa731754a9c4a0dacea2832aa7c5492a9d251e2ea894694131214504540f8986503ab00c1ab2c0125060ac960484d309a44a055358baa54d2aa0c62b2a815dd630f97749cb71ec482344198832107472d57a38d6a3eb2bcfc259065d5e7616290b6af371e6c3dd5785897a14eabc0c3a712095d9e30c86151f415d960108027090a03c429d54658a8e51920c1c09b03055d7699e84d126955d462ad981083071794af981829d4b10a4752573b886a37a2ab3c5772acd5c7615a9284ae3718643dd56eb875e0352ab2d56506cd18469fd8610adb3155c5cc56d58d861d22b49c1df300522de41688b692bf1e7c380895eaccf4dbc3d893b8acab1d74b2a565d826260b2b2ac3bb1dad59363b0878e9af70ecc1d58d7aac97526c08b5641a0f64874113926894031534500563f8d865e12aa3d5470b0957c636b934aaa471c6ca918942abbb185cb2e55b7827205f27fecffd2f5517c62a989330e36141425788d52a2e17c42d24a01861e2802ad6c1df03b20d9c1b4811f2b59565e34b84aaab23047c0b94d79823e35e2abdc3a50762311aab5c5430211161e0258586a9db1064a7654e58d865392a46c8d12919552e0d78daea9bb1ddca6e4ead88423ab2a65c1af18e152ae0a18d4ea81b1b1418e874e9b27077c0ee83f2929b1c54be84797838631da03fc07f129a1e5cb478c6c91c304dcbdd44d7a81a52aa03fc797129a18b4470807f2996318c79385e30ada1d842e5848d1e36) (q (ReplayFast.packedGroup 6 0x85c333801127f9491e2119246a0eb122c83a4833906605cab3dc1c300e159663118644acaf070c6684a0f81b2208c42d4293afb203d2059c0b305fe14945078292ac13134401a87032cad0ed601f83b4867b044419e550b80a61a9411a820c82ef01740bb809ca9e70964a5054ed80f6202c459984aa8df15f43b45453808a5d3283fc0472aa1368601885150be12b4e28a8ba88f230504c1f450f9f1636847bf80d31a66143c56987911f092b4e2878da11efe034c699815327d618743b0845515aa2b4c5e0981f01d63d4c7bb811711f650d46c3907f1e05143e0698d33031e32241d881c91f0a188c4618da11efe034c699861d0ec2143c770877b28123b3c4a58d531b0e3c0a6d0c45528a636847c2545383925a3c64447918bc604dca29879120f941fe797968f191217641d8951f1aa63dfc767877b2b06047ca37907e8f2311543c88f850392071c6448d3329060efc22647919f163c0c1cf84551f12172c3b08d87286a24dca0087911d9e0ef46da86c91ea617843f0954ca0ff07247c24dd5a0fe13449cd450b8a165eba512d4ed0bd9236ea92860f2a150f0e1e18787073917ae39194f28bd317442a585e92cf6234446b88f912b618e42f58a248bd317443bb85f30bd2254a437c86f11b5166644285988273189409c8dd4ab831744acac7610eee5652707c1170e4623e446894591c1e5dfaa89c1470b4953b646e88d11c2d535e1629062a87f107caee4d91828250fa1c2d7d701cd06161c28184997b3644214842b1979364665584351b21534eb04960ea877077c0ed83948be319f42f8542983361e9c22383f88a371a9c36f82fb0a352056486944b2852193c40a44e38b6e16ac2df85b10d5e09c427186d4a7f309bc36a53e3a7c646f411a9640a7c707841209640a17300d485c4d51a6fe4a6417d925e879718743b08d5081370f2c04d93f886130c4c38f8308a6af50cc375884d05414b5e0a981b8a5a72c840d78b9a81ef04dc07b4bd197a24b4c675841119ad4b4e207841719b13fc696992d70e6a4b52727d43b0199377e3638bb09ab33ce42458f2098bf12840d186c71e9d2f4620994ec979f02ac16586852dc12f3632c96ec97971a24a8943e39cc2336c2128e4e86f30f8c17b83791c9915c62b88dde8d5b09cc36b45719bc215c45a544df8d5a137c36b4b9f973e2ee69ed93670e6a4da25cfd36b26e61d049bc499b93365724ae0927e9337475c90082ad239506060c08e9892274cac902822524bd0606237846b1226060474e843b1cce2dbc1928ddf1d36100499541818eee5a3c61985d9122606043ae840d0f2624d4a2c8de91d35244e0c0875d08d62dbc1938d6f07660ea43628c331cb210f421f843702ae35646718e9d1cce184caef8870914306bc74148718eee535cc13418188de11ac0c0899b1d3221c419082d71ade1b1474d934b161a61c49e348719142377c489846b10e20602489c46f08d6266c74c81810d322e7c4898b0c973f3a6c99593570f624d42438ca5b10e12e3e00a835093370604132846b14b62dbc192899a964f10e421e835093371a4c438d49306b206820c0c18110e2244c4cd8dde90e3060423788711d322c369c0878d26ed21c60c0846b06d20dbc2378871240a497c1128d6f04e241940b881371865266611e8231236d06060c0846b06d211bc4cd8ddf23ee0abc164929113324d424cdc32516dd26661f6889a92273a6423589131cb20ea41d58d6f186604dcba794b4922710dc4898e6683030c2c237840d0301244e2008e9a91430c9c5b7429184ca1b52002c00510c60a44001800d11410016a1b887f00091f060bc87c08e2700ccb55871327a11f06021826d01f661b20ddc8d128b2250c2cf87c082ab5a3c0aa8bcb2a22244a0aac91302aa2e7c586899b133207145938439034204560cd81bb2d7204f408a81a7017658225bfd02f08e52d6621c8474968316b4a694913979a2d045938bb9122606ba5a0c913297a2f2a489cb8f179e18645e685d112262d644af894f014e2d02489cbcd0ba2244c5a0d61d1771244e0aa8b9f1fe22c9c5e685d111fa23bc489832116821c64c2d491391fa23bc4898bcd0ba218dc5e68155173e11cc62f83c716fe1c645a0491392262f440aa8b9f08824f8aa8ad51528c5244e5c7891316fe536c4ae80a7177258742e88bcca7c72c9c7f8c1c52d1e2c32489c155173e5a3c4894bada0e65882489cb0d038a51ac593490f8f3e1004bfd485d8f364f8a0c0d32b259e11ac9ae415583022f44125815486f7243c307952483030dec5938bcf04962f2c0c7952503022e3c80e96ba86f7092cbe2436d83365312186c06b0435092eb478b0d038652f4593418184962f2c5bf840f07fe1e7cbe381c9161a054c09b81810bca2f345d683a50ef6244c3ae8b6d061a11a445488ef29510c36188830d16823fc45ac424b97961e7c1ff839f16fe07245868bcd0ef6244c3ae83cb16825f1c207824b063a11a2125c153026e103c45288a9110623bc42e8493175a17945b6817f062207f4037837b04960ccc0f0836c90db178ca7d4155979e05545bf841b10d905565e58bcf0c321e6c0e48b0d02aa2f343bb965917f62eb2436cbcb0c321e6c5bf877d2cb22eb4a97895b10da5f1c0e48b0d02a64fac0688b6d0e3a0c5418481fd2f6e2d02c30c44329055bbe0af93d882ab) (ReplayFast.packedGroup 6 0x3a84285c619054e1034a97895312ba150c053961d2bf2153c73f4495854e5a3c21c8441081a11ac24a8c351cd23a8474f85d30f42536c3be861912ba254c05385432bf23a34c268e84892b0f1c1cf82a72d1e10e4206877b0ba212543888c371cd635cc0a487a129b653744ac8835110a142c1c14711873e125420695c12d1e1c443acc9ff18611c462e8839f054e1dec20684951bd225643cd94dd110a20d4ae08149070605241e3839f13fe35b4285c1a1046a564224ac5d1054e1dec220839f1d4627fc74b81a1023e560a1f2d4c729250a9e21e8e5d0c325a3c21e8c290ba65f5c72982a7148e291431c984d0a86288472a42a7887a394c4ff8e572fae41e42208e5f087239343d08a47148a103447c94590f8a068408f81311c2a00b438d8e5101c6142c72a428582da38420e9c1d30d4e1daa141c1533039073e527854b14a901562e985c729f230c2014ce871cd630dc30b87a11c2d005e21c8441081a0a0c50b8661002e25945018a67149218ac3be87a114a25a3c4ff89b714ae12ac0a483a70b9a00a42368a5f29b6537402a895904522214aa7405583b2077c8f581d9240a0f648e940298c3617342b683a7029207740ec81cf00520dc4ad6875911ba239c08f8883100e0dfc1c18173066e080403983e5044e015424a91ee85070dc483c8217004a197c00c8a0503f210e4525968f137200ac3388b2713fe2964141840114c90a0e52983a7004e0a6c5258963090611ec1538335066e1c448db91cb23f608040ff82850506125c24a941e8e230e9c013829b0cda197c50f97290e224c9a50fc46b2b890a9e94391e526060a9c23592ac942f5a3cbeb8a17087239ac50b8a1f20f2063c21c89ff1d2a3a1c30d81a1026200b40d3946101c617ec31185bf27e63a6cb138731306a3a3a50fc4411d45285ebeb818f29f210e4220840d004a285c2008c2b1ad239b473283a70b9a56547344a17a0f2285c071802d0262068250cca19233e05c47fc4a1982da05ac8274a1786e241e410b818f087200949f581591ff6069c2fd93f3053a5c1444d866b21662c9c237846b24be4c2c1ba932a804b5a3c0128a17143e103422084391bca15c450c8c111ba61df42e987a12fae28fc30c89530a8637642a38ddb144360740758940943f285c0128a190709285e012968f01020dc40fe8a172d7628e450f8a21249a11c4189923c94430204b478a17004a28e421184311442521c51e96b901d6334c7018e051bfe1864711c77b1c131b147114cd38b725fd2510ca430709287e0408a1706e20094b5d81fd24ca108c2188a1f1c1257d40758e390e3e1cbc93d4a1fab8e28841c24a1781025a3c20684410872287c50b8a39874e0ea46114a1f982a38240a49781110a2564a978a3e942f1104206808103fa5a3c50b8a3f184e05246698e490706220c49a877913fe390250bc40d010207f4b47877d29b6256444283830292308c04081fd0efa1034a6d8959110a0e0cb47814911de124c5a98c21147e57044ff8c1e804b5a3c04089b302920e9c51c877b142e07f4012840d088210e41c18a412b66287a012ca17010207740ed81df004a287c91a9246804b00940ef819b08724022711c54f2c5109d613a957904f9387619396a29c2f174c4a94e07839230523e1c4312bb914ae2a3852b11a2235c47c895b2c42165caee87c30f42374a295c5050a8e185caf1852b0e4616542cf95f71ba537d64ad88d71c2d378e1d183a51845334e3be877b1c913096257854d0e3658346624b5f844a4ada51fca3d1bea5a3c6128a3f19a62d7c72281c928d601c25afce4716a6175451e8df5147e334c6a98e072d1e3094a358fc900e2378c72583b10d86288a51fd68f147e309251ed68f184a28f46698a3f838a391c0d78e2e947b5a3c6128149147a3914723877b07562d7c7238b530baa1edc71b8629095e27fc71f856d296d28f6b478c25147e28f40e4807116be387472597d72c3d38766f1968f184a05243be84311c3a381ca6d895912ba2214053978101020c9c4ff8e3f1c5e1a6caee85432bf238da70ecde3087257d471780eb2bba38da466c04b119937eea9c895891b312bc2a283150e3e3e3c46c89429997152437f879b2f361c6c0dd894496af2d745aa81af28c62c6254eca9d12ad2d4eb478b571c362d5c66580710c6e388c37f8b532912331c3db8e1d0a9215c438f83152c161d3448f892111a25164a1a89432eea167c6fd87832bea111c712548996ae3064665967a96a72d4c5abcb572911582e2a480d12fde15c2a44c48d15f92d5e66585e10c4619042a197a5091a01c45af8b5529122d5c30f960b16c21e6c38d81bb123e2514bcb84652f35582e038985716be3f245ae8b4d07621decc0589ff049538860698be099973884a5e85e13096334c66486232a9a187cbd28cd10dfe1f746658cd52c1653543cd8ccd12ae1d84559584bb09612345aa584b8c6e12340d78b5caac70eecab14e218c6e3884a5e8cc7035e386ac1fcdf3074e02041938b5caff7546c39657d982925e02be9c431084e374ab9cd73906d15f1e0e28c1eaf8b10dc23a571fae3e2c62bdbc1c9184517c601a85f0aeff008401581632fa55d3e928823b2471495e4cc901aa46b07f4211923507b2495a923c1fd248d27764d981c513b95d360e28cccaddb012c25256e1839201c2b5dc2192d9e)))) (q (q (ReplayFast.packedGroup 6 0x1dac01f828915c62ba42a7869b11f650d41fe8af282b700fc24689a4807f056c42281c10ed611ec3f4803f0f962ba44b38abb2ece2bcc571854f2cc61e7c1ff88fb286a51c43dd895f0eca1d7c37d8a3b06ae1b1c35f87351422195c0f6884903ca585491947cb8ce2197c0ad81c10fd200fc3b888450f9658dc575976115c11f2e338865f02b607043f4803f0ee2211424187cb157a2b9436193a5278e15fc8d7813711b51f2e3b581c102b61fa401f854f2bbe21141ff86190c7223eca1a94710ec258c455a403f8ed600fc5748abb15e6153cb3188fb286a0ff6bba8acc807f189401f88452ebe5d244ea835787fe4dda01fc57d108a120c1d88625028216441ab803f26950d5e0e49636807f1f2c24193a50ce2197c8d4835706c246bc98c9377245600fc08883fd2b3a1bba3e5c483274a1a1c34593c706c248aa0adc62f07a215dc311815b0f9623ae0c7888a8f97056c0e0876b0f962aec57a89cd12b6235c4998acc8f97056c3b587cb13da27f42a697dd13dd1f2e0e0815b0f9601fc0e1876b12de1b0c2a684af0c52120c2f18997135e092cbc387770ada37ea3e5c637035e2ac20adc1c102b65a3c4e28abb0bb25db455e8ab503861d846c389ed12963f24477940114e1056e0e0876b095e1f2ca5e976d0a9a23ac03f86c313f627cc0ad89ee91d718a457989f715c62b343cf861f2eea062c47547cb8c46009c010893d2fce03cc9f596b90b5e1f2caa6493dad1e25bc0e1897491c307244e748db83922752310c1c913ad135617281548927071c4ba42e5828260da0e0c98903820b945518a3911c2281c555876b2ed2236c3628a9514da1754257854d092624f4a0594cd09aa01cc4e086212e5928e63b58aab155e1ddc3d081c114725d1454a8a99095e151428295170e46293251cc76b15560b945518aaf0382281c00c866d0cce197c01089c12ed21b4c39486c50e362a540518073210d0b963b58a390a9e0b945558aaf0eee1e842e889530856293251ccaab0ba20704503876b0a9e2384172863911fa23bc38c8a6d11b719b4333872d11b5238651c8aaa85131774bbd42878ec22a7a0e0c989038223844e041c187a219b401382a313122aac2ec81c1050e29b43bd83ab147a05245268aab14da1dec3b5866d0cce008410f872d051128f6555876b2ed22a8c2a7962905cb186455642898e3e18a44228a95254e49c47eb84af0a9a0be42d28c72850f07044c4822107a21dac33680270cce28f4261854d108a2934151872d0e3e4a9c9d8828105120a1c038832325ea55f417282e323124e3c93880fd0712421c0b89346948b062c6054a3d955617644c48a95147a3f2451c4a3d8ed65da4551854f15562abc3d0871b198a25740539621153107064c48aab0ed6120c33684850cce1af43618a952ed2026455184fd0a9e177454f8a990c2a1a6c28288f92ef223445578a3d14da293439681c52cf227a40688449038128f634d88fd11de4f945564a3980fe27a20d4c5c70351287e30c8a1e82535d0c0944a21a61a4cc41ba9262943f0064015802700425ee24f8c7a10f3e2bda4e6c41511cd2596226948292c7057c0138021122f03cc9f548e78f421c6c3e2476b95b6258c56f89172d1e27343b58a9b09060ec44b289f1143e2a1c56e8fc914ea1decbb588e6943f258c56f8917142f1e9c4dbc62f0c460654ab3496392c62b724b2d68f139a1dac0e18a9a92c75a3c4e6876b1536259456b89b7129623bc4b18ada936f1dac54d8917136e0ffca888a86936f259456b861d2f361bfc561496589065dac48bd68f139a1dac48b8a9a92c70ec43bb8778922f072456c48e795ae20ce3bc8761126e50d46c3419b8c6a066cab3476b8ed62b72403c7610c321744ab4476b8ed6547cbd88adb15ae1d844038ad90ba256ac9fa88fb2c3a2b0a403c76b15b6120c338865f0c462e5cae98adf023e46a42c4978b15ad1886310975e8ed72b7456d876b14ea1dec015867106a2201c4e683ab106627c44ff980b15ad20ce01586710ed60d4440389cd0ad6071456c4807890619c41e48997026e55923b5d68f139a1dac56c946b038a27c23b5d46b0ad627c2300c6070c02170a3acce9d08223c52388c7870fcd142e257848b122d125628c910e80530b44a294017802e2dc4a5e84952d1e00a224ac017087212545b244b58efa606224ac4950882005c3cf8b75002e10349e9876113fe2db224ac01716e50a9e2e486c32c99033601d80cc80ab172441985ec805310f4220840d1cb23a7474c8c331d3617641d5959513fe3a4200bc441002e52f474e84391cce060421e8e590052536c4ac88ef1d321f7c2ec84790e320f1c6b74029ad1e005ca5e8c32802f5a3c21c8441081a015400b8029185630e415387610eb10a9e3cf93d28053005c30c8441092a01542e882a70ef610e420683ab005239b43cf89ff1d2e3a249f287611aca24dc62a8513156500a61d581490c3217443bd86370c4e37a43cd895929ba254c41a888530760e0c08f86a502e6134c457805310b6153c3ef84b51f8e169200bc44100aa0a9c3bd968f0872103475180171d0e00a42a385432bf23a3a02ac2a72d1e10e42208055186e39ac75185d329b62574053961d1d0d0156b47818f00aa0a9c00b84410a161df47504017864e0c9400b450b887211043888e6d0f36142a388c4410f3e) (q (ReplayFast.packedGroup 6 0x73c5448761151d073e3ae848307f9045e249803f039e2a044b1803f0926073c540815b0ba21dac2418153031e265ca4193eb15121034068861508f62a0c08b85e911fa2a444779525151e1244534447b8926195c23d41cf82b61dac4238567039e2abc3bb8aad0c325dec2ee8a951c1e29320e7c5672ef617742d788470c4a120c4cb86212fce1e640ad85d10ed61ddc46d86190e66073ca6189528e67383ca1f8ab08acf211c2b3815b0ed61ddc399878b155a50fc532478b8ed6056c2e88733309a23e4a2c878b0b5e530c6f447338ce2056c32f87710c6e211c3f18ad1158e1d84529876b0cda199c3918733279d1e2e423878b0acf2abc56a876b02b61744c2688fd11de159ca008d5314fd1e2e423815b0ba21dac3c58a99155a61343cd88f928ca29323c5c15b0eee1dac3c58ac7287e29623c5c15b1aa618d43c58153039227544de89cb074a201a295c52b1569211e31b94ad0b821fa4a4a47298e5252023c4d4950e531704a564493908e26c4394876b0f1227d42a7815b0ba200fc4f380190056009c01089fb0c3218e447c945929aa27f4495849313c9211e394815b090619b4338865f132e27cc38488e113f61dc4bb147298ed61e244fa854f02b6120c394899713e65ecc4fd4729807e279c3b5878913ea153c0ad89b10e521f7c00c802b004e008442389e513f6124e3bd83ab09251ca63b5878913ea153c336815b007e279c00c802b004e199c01087150e521f3c4f789fb1286124c1d58fb1068227921e6c3cd2a611e264fd976d02b625bc4f4803f13ce1dac4f987610b9619c432f8771136e1e643d389fd0f12581c39189e08f130064015802700420e941d889e50f1226c24b7c03f13ce056cbb6862313e6574c5cb89fb023e5e2c4fe4967838626fa4b1c1c9137d250e2a386170b2e167c31c949b128524f60e289ce922f0714b4789be91c327bc37f89fa8f5b185c282879b2cbd0f6e01f898487af1b1ca66415bad1e2b3401f8a8d2a222ba44e989a5007e2a340e281c913ee2aac21c946b14fa298470e8a1103fa2bcc010866728d6087c530876b0cda5d6c39686ff0e3e49d201fc15b0f5a2ba4579879f0ed6120c566803f031607144e9899715c615b42e394b8807f056c579879f0f5a2ba43b58619159a1414b2f8af50dfe197c33687090ce200fc1e88629005627dca35968f088252141a889d30b5e174cbbd984d15c623eca1a97c32baa0f5c1ed930c8f5b00fc0ad88e102b600fc31183d10cda19c43d697e70d7d2386a4386bf8ad627da2bcc7a10af119d63bb85d10f4260ba2cdc4412879056eb47815b0ed623842cd81c50316272c4de8425029a21044dc459b8ed623842a785d10d7e19d4b47815b031600fcbad81c50fbe27544e5843f0f3e1bfc282961d297223e42cd8fd311a236da475c5612765238633a87cb02b51afe33a815b0d7e1f2e0d78ac88d7f1dac0ad968f03161744bad81c513aa1e7c4e586ff1fb252e233ac15b0ad600fa2b3cae70ec22bda295c76115790dae57b8a7f15de275c56a8ae70ef60eac2a3876118a90876a43888a82b700fc1e8857702b618bc311821d290e23aa10ec03f02b65db43b5866d0ce2199c32f89f313f61dc43b0821d13da211436193c70fba1ca44fe871b27890876bb4897482b71dac0ad89f50ba2153c10e89db2d1e26c41b58a1f0c710dae47e88ef2aae27ec3b0988713e508760ad968f13621dac0ad89f50a9e174401f836b078227ec3cf86190c7223eca1a895f13be0c840f698310f6a1d743b0821d06dd124e2e886190c7223f447784832c6652a43bc875d13da0ff44f9436b8ed6056c4fa854f007e0f4400c86710056009c010835113ca1dec1d583c713f631543ae876106d608760a089f282b700fc01380212d1e087422096b902b60f1c239832701e5056e32f86670da600fc10e8441290a056c1e8802b0ce251ac1a8848300320084249809d2be6159c5d5852b27124c3c1e993668a571b145044493807e0874bad844107a200ac338946b06a219b401382a3007e5ddc249421d807e009c01087df043a5ae423b80f30cbe19b438483d1005619c4a358351004e0c941518493ae560f5210ec65f0cda0f4431a8709007e51ac295821d0ce21f7c0ad878b00560d44013846b0546124c0d0977706be42cc0128a1c8927197c33386d309060064010809d0aca57cc249421d807e51ac33380210a56087432f815b07a200ac33883510ed61f7c4f8977b0ee256bc23c8475081a28341f283250ce914ae4ff815b0a5519d62a789af0eee254c30a81548a5700fc1e3946b0cda0f44015867106a2120c33a8485004e197c3ef877108f2102c19397390542159427b849397564c4a0adc03f07a21dac01380210b5e52149f593d901a203cc0ad832704970f1c0e0c7df08f1056e206866d004e0a8ca3580190cbe1c24bbb81f9025200946f58a370a56290a01fc1c1007e056c24986bf11c25da43e589810ef60e94bb689a93016092a470cac90cda197c57587e90e120ffca7347cbaed2258c4ba46bf835e2b24bb489928927070435f87cb08f6124a3e5c1c912dd1afe0ad81c1007e1dac32b86bf0a9e1744b1081c913951afe35f828911c11afe47d94350c2a540446d4657812e03dcba24613ac421a6c563447b804e00840a9891687fb1774b08435782a6184a0adc1c102b6) (ReplayFast.packedGroup 6 0x1a4c1484a7d8d2609943694a7b84a65a3253bd5a72b5e171c2e68c9894eb108c6714a738aaa2eb4aea4a6594ca406a538d0730f6929b63ee948a94d317442e38fa0802b00540504a6594ca496a533d23b060a4b2a532c241236d298637f8fc52ee910ce6ba8433194d28f61778a3c94bf13a42c64a5d86e20f3a52cc3b11bc6304a523c2ef148d28761178a1c94af5ba40f1463f845e18fc50e4a5585da1402529c01b0af5294629b965a949f1a243774a4d88ca1012525c2512d9529263279670948f08ac1ba8a3d8d4e082251cd44f05d30ba4b544a1f9172206c0674a1d8d4a5e72508c0472b2d283603c8a09800e03122c5c84b0b15281e42581e2940b1b9439649fd82e223aa4fdc05100f117e630485f9034d15d62ba84a493ef1f3c3f049f18236031a4f6c52513d35a9c4f3c85b104603724f2c2a9221127864f089e521aa0adc87349e5859a0ae493f49e1a1de4a0c15a92c893bf26e479749db8cb2196c39549d583ee0b7a4e8c57530712736010802701e1271e2a88bd2938b2ea42aa8bae937f26fc88e939d0a2e4eaa4e0c4cf15a518163028538937f26fc9dc8515225d26fe2898519224526e62878f88936f02ec07849b1889624a422748618e563eb44304407898655421fac3f508950fc636f82fb2d66101c14743ef87e20fba4cbc2570aed261618a8b6e92fb42a4875496f94a625bc01f8a6514c2188cbb697a514b21dd4527496f94ba25f44b789851499262608f8e14930b00fc0e481c713720a0c4f0496f92fa297401f896f13c226142ad973d038a26e24c2ca4f12de278452e803f090e12144c2966d038a52d44dc49858e2a297452997b511fe24942ab8a650dfe5b54530496f92fa00fc07580172d71259e00b948292c7262418a897c928f28fc37f8b54805f170401743e385fe35c201ecbd107c5003e01e800e927b00e45e74917af4e15c23c5c61d0f1516e602085b891d700c4b6143c382ae0f0a474c45500fd2386341962a8217021408548df857a5eaa0d4c6170351235611e8bca918701bc85c40c384e6030a1dac687076922de022979484bb0974b7d4733890e1cca321c643007d1bd6560803e817f02fc37a488b86425ad241bc5d7106d21763788f0c908f155c4a348078b96551a3f1c5cb138d022600880888f331524bee478b8b9635920cfc19f28311dae30d95768e675d9401f46578842237a310c1413009184e3a796470d3517a631284aa8b731a2caaa81e68aef017cb57456b9b5e35fc6dc8dc91ade1df421888b68acf159c2b593e7048a090c80f456b8ace406491c824724a1159e2b3856b045a08bc82a456b8ace40ec11a92b68acf08ac1198231208514b62b3852d23aa08ac11991de8acf159cba78237047e49022b3d1b5236609148df452d844608a45af4493ac462c3a248c1dd0026009c05d93fc8333605c14d8199037905fe342968881231794048817e88f72cf45a48b3f16861eb45a342f588f649d417a914a88f70bbc176918c87fb0b141fe82ef05da42921fed0d105ea425a1edd0c521e20c1484c436da4864be418291588667207440942898d5611047d6421d9a7635143b08d428337346468987611a2d056e21c80eb2be9045e20f885c807f087401f951f02b6045c0cd968f007e1dac14497350ec224f2144d7350ce2197c3b885d105122b1c4e7984d11fa23bc9ee956314ed0a26bd894ff0a8e07144e5419b8336045c3e5815a843b045c0ad821d00fe262210ec11702b601fc06989a8807f045c10e8289007e15ac3ef403f8512087408b803f0fba245c5454289822e056c03f83da843b00fc144821d022e2a2c540955312cd0a2601f821d1502071c08b421d822e15ac0ad803f043a2a0c361876b0a9a2114475421d8342047c01f815b0ed6120c338865f29b22a2c2a78a8f235253fc1fe8a88833715ac08bc15b2d1e00fc0cd89bf0bb2045c5458493031e188c10e8a8107620a24a928a8f2eda29a4544877b1186560a144c493031e00fc08b819b1516188c2bb863511150876249803f022e066c5458623031e18d42bb821c83375a3c08b849302b60a244e88aeb033651aca4b8a7b0b5e1dec1d5977b30162b820cdc289022e124c575815b2d1e27442ec8aa307620db453d877b029211ec0cd8ae10ef224d4441945928aa2bbc2238fb106660dfc20b8a5c83372bac24186250b22066c3ae87a728025bac577447b93a229ec3bd8aa307622bac08f958502822b821b6cd5309250a261b68492839f23544ac8c24822f124c08b968f02b600fc3b581cf051226fc541946b14d21dec1d5854b151e1864361962886d71dec0a488e8851310e4afa8289004e00840794289839e10e4afa80d1051216e46a98e1d08f6525423a839f06d511ee21c85b90c6e11ea1b5c15b0ba218dc3b5973f06d6184c3bb88f911fa14b447787230f2a28143648a4e88f719b433387df0e5a54ea144d4970b5e5dea0e7c1cf051210e4afa94970b5e11ec333865f1c3a1b4a23dc483090a13dc07e84fc85130a243ae848307fa0a240ad81550ec226a2144c28902b61dac23d89d5139e272c2a397b288f751ac0ad876b08f629dc572877b075618645838547158d11ee0ad946b0ed618542e897b10b0a4fd449b88fb27ba613453941cf82b600fc3b589bf039e2a3c30c946b14d21dec1d58b070a8e2a120e7c03f02b6))) (q (ReplayFast.packedGroup 6 0x1616818858499a71b1cad44cc590822f1265ec4af0a8a50aa655c5c125b1320614f801303f131ce3c384492e6530e635596130ffd30be5af92ce8eb7111c3ad4a6794ce454a563c665158d30ae18a831d194d301639280f496830c745a14ac78cd61cb21ebc54d07ad2b162aa874c8e971bfc3a54a278bfa2d022bcc7a10c5615e2455c5e5012e1b02454c703147d226618992f6906f60242b247c58e764b1a2f7c5d10c321e7c1ff8469114e22a4455943511de029c3dd87950e8218e22e7c95f1132243a2a5c42b144d14be2a0803e8a53029482c43858a5214bc695854b1efe20dc7bc85ef190251ac763877d1efa18640aa9483081a054c2a58f7f070a3bec3d088371ef22b1c56285cf303e60743e289528bdf152c7bf83851df614bc695946b1d8e109c3be88371ef2174c3d08f7d0c3254bc4a9895902aa150c4428e812fb236b42a783272bf23dba1c2c529158e2b142978d2b02aa10e41c245299e4e05542f78d2b0a963dfc74085291ef9152e2a58d2b0a5f20dc7bc81c50a5d152e6028c8102a630ac7938f7b106e3de4a4184491d8e1dec1d28f7d0c3204dc0aa97bb282660746d68f4b1ede1b242a59628980b3014615d7d7158e2b14b0f8154980b20dc7bc81c91e4d20de41b94bd1a5520de2978f7b02aa30acaeb8f4b180a36b436483b300e6051c0d086232a36047c3228f6f0a8620da615cc051b5a17bc7938f7d0fba3dfc7bd879b0bb20ecc36294dd086a3a02602c5ef1e4e05540a38f7d078e0c9c2468f7b1e961b0c2ec84790fba3dfc3cd8473081a37a4a6e895d0756210c76384371d023bec0c58a4503663dbc068855d0211173e5638ac50b9e174c7a5981f19011f168798f4a8bdf070c297d68f190114a638e85290a5e3de2294cac7158a14a464085e328ba21b2294c7b71ede12347a584af0bde256c46b879b0bae14a42a18c2a8bdf1e6ca2a87c51d8e1034b77452f8f362b1c5628619039232040a98c05303e60743e28f4b1ede30bc4ae45298a5214bc2f780d12a324fac0af8ec698571efc311845515ad3016206841528823bea26bc54d0766135c1eb4adb95b63012219c4331b95231e4638c2b23fe0b3485e4c2b85920b2c88348c7a24a48941639370887b10f407345eb886a035c2f541bb8e361e6c30f86ff0a0a06ec46389452849239e21688e687af175c03983d6953b2a747cc871f1d452a7638e96d28f331e6469c45798af2141454e97ac984b4194902824126ed3046887937d05724a62605c0430209286e0128a1a8bff133c6df43fb8bfe0fea5e8c77b2c512f3eb6796c902052eb62fd85ff01812db6beb81f896bf2d7c94c82c121c52d7e15582a9221d2d2624284870a7200fa4cdc99b16922d7c15482c323a12d7e8f082b7238d2d264cd95c905925f6a59dcb3b1692439416190fa96930b3416092b896774ac487b82c5264d02ce36f80b2857b0af4a0e82bb0582430a15ed10f240a0af496749e596766104671842b1a8d2786314934c855b27841568b49055627925a4c2ad252e0b0487042ad85860b1415690d896776104682451d8aa6122c28e4b27964e05ac0b6902a964f3fd40b8919495f70a6cc0b80bd03712bde2e8863895df14143b54a298cb228a2573c28908e5282e14480808da710ec36987ff0f0a54ea4bbc6930da50f0e21f83c28e630e5435a81608ad7181c491447b8d6e5b2a219c6c31b4d0a265738a0b08660c9423d8569051204dc57b428994162b9c192847b0aca15a4a3597d713fe0c844bc8977051203bc076802d1ff657aca42840d0ad62bea144c4b7031e0c9419096b9037211040ae8ffb013a1cc4b3281a113b60a24add95f288f7282c0c797d715ce0c941908aef2d7206e4220897912ee250423d4aefad1e2bba57bc5e520f92bbe2198aef2fae2b9c192832130da2d0c57d8a03268605c48414aef9416063cbeb89ff15ce0c94190846f287a4f64c3685af0b7e5f2c0d0811f1686055459e8e1516752b9ea5e8a0a95bf10fcbc94a0b86420c945058b17167a18dc56ec1af0345282e19283212d1e5a52501c5551679058610c821b0f0e05823e1ccbd2d4115ae59a8b43168e2cf45a485d3096b18642aa84b4886711c41cf832506420f241dd8a030ad610cc0d196952b722d2457d81550bb256545a34433ad8210cc6b3456b87760c8450181a31b0a11ac238832527b25f5cb5c85af2a9a25e4599856b12ee2d2459a8b3d1ff61f0c0768b3e8ad703442b58a0b01da3fea501c4712a2a0f2419083252d2a11c423583bb2a9a536431197d72faa16ac2d685af15b22e5c32287d90faa5b44598860f00da06940988add12de280c0164add83462b7456f8ca9084632aa56fc42f16692b7636b978f27212b6e603848b18112b661e483c70149182e30587d10a812b5e3f0864484eb00441e3832703e209d2569c41b21012b0e3c194690e9100f65e8803d1586108c2178cfa95873a946764ac1955e509c5604a5994b2378c6f9419f853a067c14f4ac1875a0e846244ab5ae622ad40e481c316512ad65d081c516412ace341803b093503ce05d80f2955f2abc601942718192abe5578d770756366a557c3a3284e360242ac07510aa5aca4f8c9f110152a6e33f824127a12a46029822700f12a3e36f82fb051d2a2e057822705620fc2543c03126092a060e381c917c529fe1b281a08523) (q (ReplayFast.packedGroup 6 0x51ac0c78fcf2906259c0a9952d0b361254c0e872f26fe0d5c9b783cd1f0a1c8c7b843cd8a921c747c9435782a6158407f85e506ae0f3431a4f998aca4dbc5e18bba892b2eec5e9813902aa12545ea4f8fabca4dfc38e8bd69eff532c63c4f7d95820f3c9954f7b9f0a06bc7d44f6f8bfa5cda797d54b0345035e5b580d7176d3c9e2458ce09d4b2f4c746c1af1775393663181af18d5378e58881af1611369603f93d69ab35e3c5d84add835e2f024efc6eb0696213415146e78616277a24ac6ff0ec24df4c1e938083035a3c0c043c1824e4d9401d851914724df20c0c181092a1b9c1e08d451a0a3c9c3cf81a1023e378c6a149df8ea21b1414446e7892a06041e086e714460c94967974713be06bc74c8313078e068a511c70f11524df24efcf8313be0c94ba392cf1d060c4c1e38dae93bf1c3c752937c8dcf2eec0d7958887835364aa685ad0782288c9be870f30fa1b9c4ef840b0d322b724efc70f30fa102c6d244ef8ad24dba24ac18109de277c6ac84951a8a3414793879f0342047c9eb8de38f7a614224ad5b92bae5fcc24a936517da2fc42458bea892b575cadc97f326ca378c726849526f93936a8d954d0b5a188caeb870f178e61f437393770d32069c36c860f06461f4ca0182d89bc733fc69883851a3a34bc6fd86c30762372e3b097f69ab3277c277807f03863dbc9eb49df89de277c7468d1493bf13bc74689479e5206bc79f44ef956a56e4277894729b22c945958b2d02aa1dd45914947838621866f18b1089df2ad4adc84ef29b25fcc79744ef973656e4a6c97f326ca06bc6ac4181830213bc43095b92bae3a347bd951b128e277c665ce4d1a81277e3cc89df19951e666928d090f323522665c61f1996372c1e58d34928f34cc4a38d2f1a620f2c1c24f7b80fe070c7b7d5d72b725fcc9b28c79190a122c6494e8dabae56e4bf98f6f26ca01fc7464f79a6fa1ff49b24f6fabae56e4bf993651e423cac2458f389e97105458f4f2f9d1a4d9277dc61f2f353a8e68786ff1a31277e66584151a01251e75189de90c3060443095b929b25fcc9b28947307a4e040aa950f0ec22ef42458bb0928f56e4a6c97f326ca4df44a3937d259e1d0c39c937726fe1aac368869305c121860c084ef2b725364bf993651e5e4df43878bc730ca07ecc3e82a51df6443c9029299015e2b7411081e7089e2184424935d26fe512c17e96a895bb4ddc05286d9184a2b72797d5b929b25fcc9b284951df7277c227935d1d473a8c687841f19b93a8e210842d1dc9369662f937689df06046d283c187824b3c23c83c72bae188caa6864509de4ddc36c8c5f035e068c123823b045e419490288b724bd0f06aeb8b9d064a0c9c38783c126f936960c08a2326fa3a8c967870f2b72102ca6c97f330fa02949bb90650db2317cc278247035e3692751c70f0816619414494d930fa02946124a23ab725364bf993651446251ea878701128d288eadc840b29b20f06bf986d726ca4ddc24a8c5e83033a8c77d81810e1e0c9423c984908ed06065eb818108ee11e41cf8b0f08a60f045114181978e1c3cc3289e510c24d749bf871d03013bee751937d11523bec786465586961952489d32b240a244c11e899720c93c9e37f8d2c9e1b2f5437f8bba91533a944548f829df75d1c7af975294731c3c15296510d324a64b3780af14724dfa763c6ff1e513a9638086ff1c553a8e22789e526b93a5e954931b27260de493b4e4d9c9a352a74aceeb00fe33ea747cf4500fe3462746d6dd1a1d239e3d089e112ae239a745d0f723da0ac49454e81a1ee47b416593269cd708b48e24e658e363a2a72fc4312a5d39763808703190d395e38087031e593956709810894472f5c5c88bd316862dbc2ec86c5144515e62a48578852f1ea414b490592b2221448246358c6a005c2368ea9259e497c17682e305de45cc94c969726fd394e21584311d55394619295e09ae31e6c3cf8f18837715240dd45318e4614c22cbc5971ae22512726cd4d1a661dd46934e4b8dfe3caa723c315163535a68c78d691a8d391618a8e829c7f1ddcab994c10e3138e601f80eb0c85238e06888e29c5f172c7d587611c5d374e3b085cb0ef60e946e98e2f10660c545b24e378ef620ca717c3a528225002712c77b1baf0e9441943f9862a375c20f904a852f0a5c1fc4e178a926162665c61f19951c4e11387129c1f2d24b014ac188aa2b02701c4710fd137fe07f95e49bf71874a804b318b965652017c5b5005d2a6e0198a9a9567146455948e1806a2382127c065049d237e33f88de911703fc598434dac320d3208acd9302291d661e3888a86d717641b545a58b4a1d6219ec231067937d603793e29bcb00c406248a7914e11a26f1cb1301a62be26ecc3a507622f926e9c40f082e2d921a3c34729dd372e6a58d2f199634da43cd64b0a0a21e26e4cc9f07463b7a297c485090e14ba6dccff1308e4e426dbce131f391d8e0f6876290f3151443c4dad8e061bfc51f4da78e4637d4b3e49438e46250ca1f4d879d063b240fe8dae9aeb14ec01f4ac58dfe2b126b8d459129135b624593648c5318a4a99436786ce0da26b4c41f0842338a6b3c1fd2499359676e8dc903fa3a722d2c41f082a399a259c7f3120e053c25985a49a570c341cd419782064fcc04695fd1ff6065a1b3d3f706cd0c362e186b70619) (ReplayFast.packedGroup 6 0xccc07d91730156594c9b286830aae5a2a095c5150cfa5a2a066d065221e026c31b80cd03aa4ddc0d5936f0ad203fc0d0917300a204ac9a793648257619483284d120ca48140958dbf07830a9438741aba21e033414881d526ee41941e085150c6a06ac9b243c18062031c39d881726fe50dc45a8da126ca244434b9205033a0a9454d4291815e02ac27f929883ab4194018809b0c6e1a34b9794f32532497c057805303aa4dbc2b4856101fe148c8b982f901ba207c08d827b054a0ac45e682912409075604d855520ca1a34a79925f00a65cbc94c80af03aa00c40638817102622d440683c126ca0f363fe81ab835655421e0d06508fa133c24c87eb093601e403b81210d0e04ac8d3836527010336832910f013618dc9be83c1019a4dbc2b080ff0a4606848b983cd07f214649b281412fe50fe69bb80ab20ca0144018809b018e205c40988b5101a20742f880db26ca07144888c2511d50f3604d83c101fe45cc31b85610a460f3428c88cd26c90f36055906500a200c404d80c7102e204c406881d01b6071447582210dad03369be80cd078b1d049bb40cd81363d242a1937d019a0f1415282cb0572481494c8291302e50ccbc243c58a2e00c40678817286e22d4470936512221a4490294f30d0a0f34b4140cda6fa145c04d83d1019a155c70d87011ea103369be851700620a9406680cf05a2205c9029437116a1a14b4188e1044e4d9492f869129e50f0631b856926de145c199c55717510cc628b851526fa41fc9b242038a2e14649b784e926c904ae8329205184a089c34694f324bd033694c937d054a02bc16f90b1122221949b294450a320332077c16f0255026e0779511013505767bf8bea81db038c5d6409b878203bc6a980ef14460a941e081ad013641e43c4960f221e15242fd86250a4603aca3f97f322e635f49b280ab24be0cc41fc803b04060cca04dc7890a662614076815d01360f14995957b17a50f1651181ed240a4b3c152839f04da09bc12a906526ee497c54d86a50cfe2124389890d115e105c23488a528b2105ca8f8bd3127238bc7cf409b82a6026c1e2453381da2e820aec32f0a664b3a076ca2328d610e4af083211ca24d746c993d92bd657d43c482891f32057407696cf24be3594ac397d70d8a00b4b3a93768c6b145c28a8f7889ff5a1c8b943f99d92231476143c189fe4b3c1fc83c10c6a4b3c1e08723035e19a474c47239c8a3ca2354c537280519a618a89468c6b338c18a8d148b4b46846cc83131ce50f0696780ef1446443c0ca81a108ee069c21d84370c4a15242058bcf24be361c2d283c126de4814170855b04461ff46de8d6d1b45169628a851726ca604c9be44ff81de0fe4511832509fe1694b4783251b49182e0e18c328b4b103419183250616338c68a8cb70b4a24ac6a3968f17e60eb423488a528b2045c6a245a5996e338c7e78fd108a233cc0fe925f2da23aa42d687048a672d045d044ffa6ba13fc299892b1ad24d047a145339f4a251a27fcce31a2a35a420b892b19e50fe67528b28878b15a42cd936e86f70d540d0435794a651d2198ce831cf2122c7484181854a0cc2077c181031e531407741cb8de660aa077c18106ae03bc1bd8f990a664dbc0c783c520f200fc1fc84ff0396038c2b9cd63034114ce33481db03ba19bc52d872d1aa1072e0d6952d039513feaf38f550aa63dc20e5c1cb22e50fe67998f2886f706040c780ef06f60f16a92854886f703bc0c08f99007e063c1e280ff221e069c967862514460dec72283c12bb10f160778f990302158401f8357035a45cca96837b0397130c7be82210132419402881cb02e205ac99591a706c60d7c9c0920500665bc45e541cb8ae6072a1bdd07906ae2a84774960103423cdc08f8f411d8e1e7c3de8f3e81df06040c780ef303a03ac2df86a90a76060407780eb031e06f4c0e815f06ae06b41bd855b22e617042df85231fa2182cb3987d324be14cc02b89d12fe6288c9b282a5221e00ec0558333818a0ccc06d40ef89fe4dbc2cd85a506ae2e840778985259e0cbc1e2849316de2f4c1d88bd70eee0fe22cdc59b17751696077835706f5166e2a989c489ff03bc1ab818f06f6057c0dc8f8f16dd0dee226935d0b4a12547298e7281df166c1ab80ef06f62eec9b784930aa62e845e989c51efa26141d884b7259e4cac137826d2fae4ddc27f84fb0e821774acb937c81df166c1ab837b16de1c8c31a80ef2bca244c7944723ad724f64af28caa81df0d5c2cd8b6f06f615a431a80ed2bca244c077872292274dfc5b78f7d130a4b3c5e9957b265609bc12a93771aa21cd49f7937c8e472a845518eb71e7e3d04634877b07561764763861f2bd2602c3ae94ab1e6d18d62b484b7031e45cc0dc860b2ce6497c17682f9259e4a64bc68f0d26f9166e1ab818f29061124a248ba1170205545e98dd317a90d5e1ab95150a931cbc9bf85490e3a39922a4cf930e3e3a721abc59b0e46063cc0d80eb0c860d5c07596b9031e606ca3585490c6a3e12391c0eb303a16fc29d85fb28c518d607596b9031e606c83c946b0ab615247b38aed1f523274b00958d1ffa3e7a2cdd51517762f5c5c88b6f28ae255ca1a95d517a9152600b871d26fe14dc8b981b902ba51d492f82f905da4a64967962705a211ac4898288892b3c5476e84231d390f36113925e86af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d940bf8697040603bc96781fb16be443c066817f030e4d9434b820303f64a64057906501de4b3c01884c301364dbc2739377018a177c40b41fb8dd6593a04dd065221e061c9b28203024e00c404d81fb0aaa033a077c18726ca080c093804d221e4194018817f0d2e0b5c0fc8791049a09840774203a21e4194018818726ca05fc06684c3240a080c96782bd0472127490295c3221d0b9e01882e689c700c41e2c27b1b2e27ea101d10f20ca1a5c2618203240a0ac4b9792988407443c14892050062031440b8813286e2034a258a9b26ee080c8b987f11522497a101d72f2532443cc01885f04421ffc9bf417f830e4d94066937d02fe13a4b2983c526dd05fe9be818726ca033410192cf02fe4dbc27384e282ff419488780cd030e4d949be817f04064b3c16284f5024d080e066818726ca443c0bf81270bba1a7c02690650062080c15281f9049a09846c880ef828203bc92f932b06b6469c413833d2615080e0c39365221e03340bf9065013618dc28b936f09ce4ddc101818726ca049c887803103f609ea28bc18726ca443c066817f024e419427ac0310a2e033c0fdc817105603be2be862102824cac07791a682ff419401884c3240a0b2c0fd92cf047205fc24ec85105cf51144078a0c83f7481416590650062026c31b81fb26de139c9bb8a9b10a2511413d8203a2e637fc24e41fba40a0b2c34290650062145c39b80cf26fe205ca1b93d10442309434887fe830f033488781fb04064b3c31a937d0b7203340c384c303f6080c88792cf0c6a4df417384f326ee026c31b9651253214cc057803b04f6205c40987ef28962874174925f26fe09442bb42e7a59e443c9b785b90a2a00ec1c980cf0c9619f44099377289613d417392988c6b130c2a4420383f6061c101937d0d32126e16b9452840707ec0c38263019a130c88782030c6a4dbc27984f126ee126c15282b928a64a6434e876f205e4e041c2925f0afe469c1af932b04662c346d8449b8d06026c31b849b0e6a02ac9bf8dff22e518d631a82a50572514cb7a92990cb64ddc3fa9173025702ac09546358d06126c39b80af01564dfc94c91730be30b44b9141fb830e443c01d80cd0986026c31b92050d1607ec96782bd07264dbc279937711be2144a22827b0a671cf48b9937f01fa57921c9c03b0a2a556406741fba21e03340c3853326fa48141c982b103f64a621c9d10f019a061c299937d05224814345803b0986026c31b849b0a2a4dbc27984f126ee07ec94c85f126fe0e4c8b9944f10bd0e4e7e78fd100b60e4c110823f04524cac92f93ff042e0e2c35b43938dbe3f3c7e881e710922434a25851b051e497c17e825727fe5b3c9ae83930d6d17c66ff899722e6497c11488151092079a24dc03b1c9e126a299d2050076130c1018ab30596287a24ec73526fd061e06684c3221e41940c392cf0a6615249be849d0b735944617449da21e03342618187259e41942a4937d0a6600ec2dc849d26ee177c40b827b018a45cc057929905aa5c8c39e937e8bbf091c406873d00f227ec9bf805322e65a1492f449da21e03340c392cf0986419429985b90a8615249be803b01361af4b289299015e031440b8813116a512c17382e90c96127434d975911fd16e6261854926fa00ec244936f09f614540678817102622d4a25849b0c960b9cb28929885cf02bcb38828f24be0b9c358825327fe45ca2a4c03b058a146450f8ab28a67443c967803b240a0af411c81e71b7e21440038766830f061cc32818720ca443c01d80cd09864df428c8ab31172206c40880cf054a0ae494c902f24be14cc9bb8235300645cc39a972326fd14ce349826516d90cc602481a0830f4194887803b019a130c902868b030e4df41e0829106624ddc24cd6b715350cc614880c5102e50dcb4482271102497a0c3d20520ca00ec28c8ab3059616e445c8c25044e206c92f827b0fe245ca066d10f019a4b3c0c3849926ca24442c680472ca6481415e85df26ee00e446f8851288a09ec198917326de03f4a7b44ff8156287402b89e689df03f405044998932443c01d8187019a4b3c51c910f00764b3c04d8637240a0af42778851288a09ec8b983312cd64dba198c331019d13be0f388df0442088c9bb925f0d1a528224cd10f26fa146434180cd259e0b1401d8187019e205ca1b873926fe12641e684e38e864dda1e6c6ab0799126688792cf26fa0b143779204879b09aca75418789324d941e69065019a4b3c24c93651222481411c82bd221e00c47e78fd126fa0b840bf8851288a031405480af25325fcc31281868933443c06692cf20ca1264271937d26de00c404d86370ac2148c277965125322d7c05780c51026512c40e82e926fe14dc8b9805105ce0372277c489221e419401892cf240a0af411c868b27a22144a22880f018a001c05780792532613c37587ed26ed138e9b78031013618dc1628519019e205c40988b5101a20742f8873926ee4dfc2b085230a6e45cc02880ab01b6037417682f124be4d7412e932b04860714475449989320334bff4499813618dc27783338aaa0cca1fcc5fb18dd06ae0bd80a48257133409540cd819a443c04d863703aa4dbc7a4833103564df4199829101f60684c328043240a55449b2868b2d1613349bb82710d1a51e4271853e83ab04042b441ab819a443c1e2809b0a2e) (ReplayFast.packedGroup 6 0x5f64218888512b237a21c0c1fd07012b7656e8b2e8c872734321415782ae18cc3c3830d0785232ea6b903c8d931b244654f798d8654d447e4f71858a4b1200ac01d00293d5667b8d490e3232ea7a5c77b054d2dfe3b0955a86cf0d0421b83bb127651cc5bf836683071af40c148998d8a226237ec7650df9077e0ef94c69acf108c6b34ddfaf1e377a7a4c73525d93d0e32d97409e773fac87f824922513cce0ef866103b219cc3b883689e2b19945148fc28a97152c5ee4c7f8aaa153c63f4f0d91fe0c4c4928ac496e7111c394454b96e62f642a58b949c9f0ecc1d58d8299032dcc5a397d917092c3687f878d226525064a08bda94cb31242118c348e531ca4640942892832e4ca6d8b828ca31944727459d961a2992129c253128d07fe2e4859c831b12144a04113831a044a0a7c14f03fd30ce1d58c3291eb0eb447a48a5864e22922ddc03104f503e603180f8805f16ec0174a87846a2a1a6aed5c51aba42ca77dc4311c7d35a61928327004925960a9813712ca0efcb2e817d29e24b346b44edd838a33da75ec21b072934b60e18d2c8eff071c3bf4dd798ae1d8462d4275811a09d26b4c1571bad0cd620a8d6882270cd40894ab3a7d62accb5c4ead962607245d24dd7a8c238e4a3349079bae05523bfc1c917cd12ce483877f09653a968ce92e10afe4bea309c54f0e3e184a487c18b121d17be1d2877b08220c542f74e9d82e6524431c41ff8ef60ea40ff83829ce707245fb48258ada18744124e658ec20552729c77b0bdd2db658083a516d939463bd83ab2b09393eb138afb0b821ada487c429121d393636b8b532492533a722d0f525fa14649734e2f8452409a09dc16b02750e5e3b0861d0ef20e5cafd46579d5a195a710cde92a5e3ae252dc61d14b537fe2ae93989bc71b1ca174dd3a59a5a940654dcb828205526d1cda3193d36c695993310e864cba4a5c05f0145239e0c588e68be7187c2f6876b281217cc4a587ba9b4b343468b87751a25368e5fb81af190d366e08f978a91eb059447a83a71d71365e6cd807f1959361e36394c907ad35f60c78f3a951741549a390f9251a47cc54592509aeb06bc1c24d6d8d861ee66e587b89ad310b42158cda9acb5b3c4794d518176482a02ac07300a932ae795807f1a1d32769698ba28caf195cb588ebc98df2e9c532ca651641195e32b8c6e99035c8cafa4c6facfe33b2619c77b29f930963b08384979b070c6834bad98b6034c5f34b6d8ef620cc5a0d4f902a92c362108f4a87cf1d442ed83e692ab2324a1a895495db38846114ab382be1132551c6ff1df52a86a1a97749523070c67f4a65885a2e2252dc61f070916162e587610c3a1612529c8f5155d28e67268be89447188c9ec85af0c811ee630e87b88a7f14fc29e85ab0bf6190250fcbb100e62c42508cde315f12836019824109a65bc454d4a0b8aaa2e6a4fec80f2d392666280820a8f131e244cc40cd871603324e3cbb1138e2ef24f3c6eb05aa1a6464048818d6a2202448c0ab030d1f46448880a8c0f18cc3e88606905b1a64384463583ba4ff44168635089926669b3905f09a24d7a2bac2ab2209121624284871ae9137e27680470daa15d4b3484de853b10dc14e4967a156440c2bf910c928f1a4ca26491d8a4a0f8a299c53323ae40f412092c69227094c2798045301922064408fac8b73354c15144b98cb2196c2dc821a819f011402f80cf09720282470d6a710b6233640789fc82ef1aac354405d80ba2472061c0c302ee1aba462c053300122e611893268f2302fc3978fad2e461e42452c693064a2db23fed60f0ff9217621f878710b9220635a96d10436006c495857a90bb3dbc3ea48278d2638a240dc2b91fc520466ab960e8ffb5f542bd47eb844a4c9a3c8c6b30a751dbe3b7925724951dbe3b78227133247b23b7d003044a413a334c6690ede4c9411291fe8f131e249b084d320b91e2626684cf20c11dbe3b7866885674a4c8fc82b326b51dbe119822923d91d9e10c82170cb200440fc47238282049a342c68514c90b2e8b6909b059644ea382c2170432006cb8446b78fa61c14a9146858d0a08a411a90028d0b47fc830822724b516ce2d9863330be1f642d68ea88cd3496c8db823f249503c605f9817017603c403180670a72525c07a40f3a6d247f4165910481e303cc07885390b7e525a325c6f128065d4415140138036004c0514635852a3fea310c2a5053918463558fac8c0f0fbc42e45df9ff64faa07cc0bb036e03e22dcc01b053d0ed645a83b4819f0114b8540cb86860e6a001c0cb0006033a2d9c5b30c0e1f4a29ac6310a6a0fbcc154577a896146a15fc2bf26e114ce2999003048e47fa299c23b0472418228bc6a30d4e496a27ac4c3094d13be0ee87a90c2112760f3936289371b0c0d1449984de282c19743cd879a5734b4143df8596443a1e6c03907bd0a4613896c684bf097cb1e420380b613ba0fdc4f3079906760bc9642830f00cc24c417fae0601e2077d6472c3903361c685c2813703340c3936502fe1a5c04d84e92ca64dbc9bb80ef093607ea077c18726ca026cb299377019a13a49b7817f0d2e481407782a5033a1cec9bf40ef830e4d9404d965326ee0334274936f02fe28443128047090603bc0fdc747259d03be33f910f00720a440628817286e4f44114925f03b6017ca4e409b830e)) (q (ReplayFast.packedGroup 6 0xc940d0907908ee085c1af80172ea625e4aec82d906262f1c0ce915d0c96491418292fe839751ac45081cb08d6005c18982ff248a07f45c141cb94b629dca3588a12d7261b45c9879f039610945ed8b8309b33dfc5b84425993232842498a652b1e254a0e5d3d90b8216fc2d796b92bd651aca5d87d90f46072caf283512f96271c989438380aa228423684712d7206841af95d881ab0154a5e80d500aa22841c189ff078e5f5c6e08dc71b1e284c50a8db30c2a15546b986751b9e587c5a3438380aa035411088a107061b144ff946b073e0f5e5c2815517aa2efc3bd86150aaa58a206ac055297a015406a828928d622841cf89ff078e296c1eb81a1023e0d7caec96b90212110400b85431b0a56146c48dbd0cea370a1ebc055078e27fc06a946b073e2cd45a18b3d2886564a06ac22100aa228406a8383864a06841af97532bb207acb5c846d1132005a19bd5cf0709035602a89ff073e05543b080d5126e4fd4bd88ee08473124c5808f99161d01561dd8054824735140d78f8282432c4c67c8bd4816b58745924055b10e0f24450839f078e136405a8121064a06841af975305b201540918ed880ab047c16c95b1024601546a141238dd6048a0a7cf7307ae3d3a02ac14f14ee3e6c6e28f111f4e15b430e82391ec601547c042399f4e1e7c6e28f8103d608e4418817300de35940814239831618b441e86291176601c7c885033049053e6068c931932123436b8c79190a5fcc3638553091650bc96f82392429048605a8b2b078e02d40d188a1079202d426c8bd302aa0f1c0908ad9143e1b5cbf98bbd1762377c83a41218c465364bd287dd17262ef45e288e717b502d626c83c9078e02d40d0811f0242053c6c18edb18963b542468ec51d9a01ccbe0414f824202d40d0811f09b20e7c0a781af1a8a34fc24687e31a49053e3bd8121016a0f240d0835f2ea60c9429084d9078e053c311848d2eb65f540d38f511b4636cc6b1860d09ae51f47ba414f824213647c14121816a06841af9753064a0b6437586f9023e1364450839f0242053c091c6230245053ec468e3e824302d41e481a1023e13641e3839f0242053cae78cb504031764ae78d3b091a1b1438c8d1f070a01cc2a98802829f0e7c26c81a1023e573c6ba4123afaa0a8a090d5cf1aea2fc205ac0b50342047c5c283c7073e05543b08ee1166a4fd449b80d4816b13641e480b50342047c596877b073e56140aa40b58a4e0f1c1cf859f035e0e145df856d084a05340c5862d0ef61e7cac287610c3a1e2c3bc8121024611f449a8937107a220c45d9435167a263cc03814f07060dfc3da86fd016a080419b956c8b3f0e7c0d0811f02aa573c58945278ef622841cf815530162e5226cc3c9078e22841cf8c091c120c940d097d706be5d4c16c86f90dd6569408f95bd1c1218dc53b95b109b22fd429388fd106a05cc037982b0205149eb0e8d2e89b304c429097670c6e29dc0c581c5181a327c649879f0ada20fca7088850b3e355434d88f911fe20f4aa28925300e140c068810300de13643638c792f5e3214a5c8c8c89b303443a484d90e2a149c63c8f9d191935564e9854f2ad6384c6464885838a20fc4428d55186920fe41f88fd300e18e4068956a9c1318dcac44c0987920f1c450839f1cd60c940d097d70a42047c1af81312ea60b6437c8c091c12395467b935319e13956ae8879f038a1ef46224e09987607146754c098c6e29dc6048149038a322c69f8f551976185449f86c51072614c5e84c8b8ef61864ae78cb513e61b147048bd11caa34d2604c9cf181e3254362861517a2150c9f78108939f1dec30c95cf1812273c3628e0917a2322c72ac5431ca939aec118e6b1da733e45894e6baade055271fcf131e223aacab78f0894eb29d467984291cb129d62128a748d9308843644c97884e108c5ba48f78862125217fc8f72da25b3c94292ff05fe4572047c08f020604342ad971292f3325c4bc98551cd5328e3bb9584914354444504c9792f24044111902692f34124c2a91e2920b2c4c6518b10914322844bc8d4b007e056c4cf48a187760f1cb078625034225e41cf8f93135e0d546ab840d192e22844828f83035e3e9a64bcd431a8e35145988d3a920b3dec4828c969a9b3264a938bf2992f3b645988ed29143228474c49d79db206bc76449af9e5e32da4bccc9712f23e4c6a58e39135125e64eb8c97078e51ac7c98d4b1c7225bc4bc8981135e3df44d249d7992e3e4ca359789073e27fc6a5896f13ae273c4de84311662274a6a5c439022a0682651cb01162a2bfc0aa84311661325e1dd8c9719463b746518c97078e3e4c0e28ce719763534bec888512b224e267cc1c51659328e64b8ca30792312a651cc971f2633e41e38ca30792303a651d60f0c4a29a41e48c371946327c2178e3e99f30f245fb4c97992e0e7c6a5960f2a3e0deca588d57081a071467c8cf1166233d27cfc1c51639352e1e38c97073e0684a8f837b023e52c46a581c51972573c65a4d4b9f3e07146728f7f1a953e7e0e295cf1a823df46704f998c32414c38c4c97878e0e7c0d0960f023e18941e4837b2962355c2068c97189231347088c44992f325cae78c0d17ea30d44828ca0992f2fc464b8c09120a30c27c9c37b29613e3e3bb879b0ec25f7c3bc4f7fafb210c4444952e920b053448294469efb) (q (ReplayFast.packedGroup 6 0x70409181ed0132576408141238366072c5fb8d3f024633dc69c8cbb1c9e185471141cb83d660b40e541eb97e626bc67983ab0401072ea7f8511191633c20e0c19d1b6d06ce0d995210246071461b8c5d190e60a464741b3836606bc1eb8d4d1af60cda0d9c1b30a2207144e78c44836753fc0e28c7e833b00fc2ad8b4882af016419280552a22221a06bcef519a63bfa05ac3330b3502964e6852e803f007c4e68c0481131b1c7b4405981120164a358b2d0112029431b89c917b1022602c946b014a015456f8ca501ae2be4beb965d0c86188cbea8637165625c42cb8b25016a00b430f86ff162e10ac14481ed0422103404492892792594c3b0976b02a9035e052805900aa2b7ca35815701ae0c2c19082890c4618dc2cb879b033a2dc45de892d0e3a256c46b89251eb21d2c5e297a51bbd067631b81af0bb20ecc362843516d5035e052805508e6103402c94a702ae051cbeb8ca515be188c31b946b0b2e0f240c580d716e22ef426c892d0e3a1bfcbd2895b176224942a9874d0e920c4c35e87591689035e0c581470c4618dc0d785d90eee37a44ac895d11de210c0d980d72f4a2ea436182a710e259540aa4157814a0164652863728d6284205ac59f165d0296052805928d608e2052c05928d601540528123016a1f7c23c838106421b1467c8b1302ae15a419986d72765055e5fd8058816b0164a3580a50246015421f847308560c8436280b50ad20ccc36b933f076614a205ac059087e0154239832128d6029409181571da5029602c946b00aa02d42b480a50fbe11e41c083210d8a1b5c9d983330705029605a856900b2015421f847308560c8436286d72d1e02940ce83b3267e415403989c4816b016402a946b016a1f7c0e584790702185c20683210d8a2fec0e085d907664d2c0f5962f26a21e7c37f94dd1a665c547c241c19a9a124c2e8966111f251646f48b14816b016402a946b0c661e1c21f943b08e610ac1908157033a068405a86250bba5f54bbd81f4816b17640aa87612aae24fc0538383038a02d20cec059087e0154239946b1a9a124c2e8966111fe249437386ff1611016602c8b8300b22e140ce80590382102c0d0811f170e5e2c6e5440b80aa1f74a6c838108160ecc36295f08383070402cc19d0c46518c02c8bd900b2067431b89c916591426bd885ec89633e247d18f6b1bc637321d4c761100d01660ce86370b6a5a3c50883a90c6e165c3cd877d0c56052431185271342268c5958bbd1726250430f86ff0316255c4ae88c927ea50d442187b5300e1d74bcc81550ada173447388250dfa1d7c3fb8bc50a12141c02c97a5176214742f684b1006e3bc2293c79b0756176402a85272b7e3c1414443a98fba53641c083a708161b5c02a83a91ab24d2a2dad5110339165e56e8bda8ad72a8c2cb8a728a535a3c589442b80aa2b9a1d4c0550702102c1d380730a510e0602a828908f10bfe92a9027047a47120e5c0552b950706b478b00833b621cb47819d05fe072c7d48ed91f4e326474c8f7f03823712142c28516610bfe0ce86032d1e01540e58ae91db2326411c8441290a352c23985af0b6a3c4474c832105123aa43d141cb833a2e040ce8bd510620674b478b0e833b06745c1819d17b25a3c1d4819d1622072c0e081a284735a3cac4419d833a2e140ce83a9047215ac0aa8b871302352c5b18b7705fe10ac142419d875208e42b5968f075606744d48d4b070207063ef840a833b0ea411c856b075601540e0832105121f7c0ce8b590f5107061d48055038115aeb478b012d1e2c4cb478a7700aa1f7c249856b08f10ea602a8f330c065a3c53b883d031e1104a4295eb037a5f5c23985af0b6a018c185832105123aa404e83a9107e01542398289170626945b88d4b0f462e4a41fc05508e60a240c781bd2fae57ac62489d3092630d40fe8d4b2c362e4c211856524c10ea641f83a9170920fe41f83b302aa1d84aab8937127e4fd40538ee12c3a05ac5b5950916f920fe2498f990d8a26f46148c450c26586c621483dad1e562411cd68f1da608e47cf883182aa200e1d5956e84735a3c53b823915f115ae7cc82888473055411c962f29c62c2211cc56b04720a221fbcf1507ed0f5e4eb8cf287532d1c36283a907ad1f8e37f8a712c391ea60aa8b3716ee2e343b0877b075258ea32ac65505450fde13b86d1271a3d0a1a7c76127910a5e3d480b7005a0fdc1a7829686df0dbc08c83688f470e9c6b34495892a109c2158e588ef329d46828a751cce10bc7554675844a4042314d22b269608f4844461780aa5f122cfcb2b16361ddc1d985d90d8a1c742cf4435886a53722ccc1fd127210c477d859912b1167eada8e0c8ad70154443454b892a23dc2138e6687875814437830882af0f0c04385e52d5e15ac0ab452788e611e43ee84528a1b159c0d144d9977a33145b8446d9ef6351a212c617160d0f7630b861507090f265c981af17190e0e7468b2887032f74482854b1112320217fc155170e2d8c2158b30833b06740e5c4d917b506760a4862714b61dec0aa8c970ada1d849f283970f162cc462a893516ea2f04286888307ba0e0206ac6190ba63a7202ac055297a03541e381a300aa5f5c1e380d528d606745798af11dbe3a7c5ec831303fa0c940738bcf08da49120cec0552fae0f241e389ff01aa51ac45083830396) (ReplayFast.packedGroup 6 0x6ea0adc3a70752056c0dd81c507ed056e0fe8bfb02b50cde2e386150fc507f61d4833703fa0d9c60a982712ae28fc2568c1a86cf0cdc1d4815b0376171c30a8367122e28fc46e94592e7507f60fe83a8866f0cdc1d4c15b28d62c640ad946b0752257405381bb0b8e587466443a9947e056c0dd85c7075251ac0dd871d28ae330cbfc8cc901023c34b0e43a982b651ac65f415b87ae0ea43be842711f251642158a3f288e397c3c1815b0e36376a0adc15b197d10ae51f83a9084e23e4a2c8e5f1695109e0dd869b084e15545aa44278376109c0e2869b07ae171cb0e854f1992056c7134427874e109c0dd869b0b8e58742a78e1b0afa2d5471397e51155109e0dd869b0aaa306a1d4c3a91699102e47e88ef11f650d447c945916fd0ea61eb8deb0376171c51f961d0f5a23e46f6945902b60ea21fbd68f18310f5e1eb8de70376171c6e8945712ba029cb0e8dea87af28fc3cd83d70efa06ec2e386152fa6254c2aa8dfc87af1df41d381bb0b8e185421395f70a8615542a783c996aa5f5c71381bb0afa386c4558c1b038a33246b495f887533744496893919810e9e1d381bb0c2a528c47c9459075237cc49c8de0875306ec51f83a70c2a528c47c945928d633444968de0874f06ec30a94a311fa23bc3bb82a7147d0e0eb8f81ba866f567c0dd41fd838a06ee0dd833716a617242ea85d7021654f461141bb866e2d4c0fe8623147e0e9c5ce810b297a06ec1c18761035e1b0c71888712f1647646fe43a7866e188c5ab4383866e2d4c51f8cd119921dd413a41bb866e2d4c26181fd147e39245ae8b9d1c5a1c3cbf9810b0aa61bfc0dd848b1bfe38d21bfd68f15f907f619b81fd00e252f4b478a3f15da595c5a98a3f04ea034c3ba8cc883fb0cdca43968f03fa2f8461181af183507f619b87dd10ba07f41cf8479307e0eac1d98081064e2d320fec3370fba5364bf1810b16a607f471697f309164cf41e38e4c83fb0cdc3ee885d290e07f466081af1bd507f619b8a3f2fc6042c3b083830fba55342d685a70c4605243bd93dd2b9e0e5c49a811f11060694306860f0fa61f54303840d18660dfc2b881fd07b202041e3929087070cdc3118b97290e381466181af1bf90e06beb907902be59742d443379c860cdc66781af1c550cde0d0811f16b641e4b478c21146a28dc0a08d63147e042ca30815f1ca237c20ddca3f03761c6c285810a864b1864c0c4321a0f2580213ad8870217042c71d8275297a333213ac32102170c946668a33146205540858fc91bde0cdc038961f04ea009219bc3370392307a085c337183e5b840aa810b066f05541928ccd2a5a03445198a31303e03ac70f838507ba21e47194325ad1e5f1a190cd751c79042e0858c1e85131deca54410b9c82042c70f85d72fae28cc51883dd070a154431c88f928b2071466680e7147e10f4206952f1bdd042ebeb8a331462123471d8385302a307c2e9810b1c66613447c88d1147e1eb4720961f199a3d646ee410b8216605460f848d1c765f5c36085af303a5d32085c48d1c76605460f85d3070a0a24190810b1c650c862468e3b070a605460f8a31146628fcbeb87ad1c82587cba64289891a38ec07d83f92c3a5ebc7198ddd0e3e155418588ff124a36b43a6410baea228cc518810b0ae507ae18581eb03e908e6844822724e5084610092e925e61cdc97a420184021d0439d92f884033d2497541f5aeaa1cfc3a293be83d71cf43a393b4839737d4b208653001106ce7f590c3048244a20abc157212a0b348a2415785920b1c851414f859a4bf20a6cb27100a0adc50c4135a7720b349b74123ac4e548c491408f8d26508202cc6b52d1a5b2c081405580b20c9402a808f08f25afc220818f034e188c3ef408f80b20c9402a8479034211cc290811f081a055c091808f173a12343ee86f50c465f540d3968f1ac60624304860d28fa114c6ad814d0dae053c037805b0212150c25887a1026a3a7c7b48f871b4e3e520a7c10300ca143209ac62f00de016c08485430c7a12c449387731292255c4ac813529c2068c0a781751d263d746d38f8c82eb4fd44f085ed1ead053678b8f191dfe39a477a8f071ae2369a09acc93190a278464640d79b1a035c785408f83420504b47808f00b20c9402a847308f21f7c3e687cf087e18cc0918157081a068429085e72fae04c409a81cb029904d609a8d3719ca348c69e8d2f0e3e142c6a4414daefe05d2047c059064a015423984790fbe1f3c21f812302ae0684b47808f01321d8c081408f8a42023c2068131038204d45fa8cf519ca32e469b83a729e904d609a8e9919323c447c08f91028e60a209ac1352b4605340e28c3518b660a46464135838a3212091c15700b20c9429081a100aa11e40918b9d091a1f7437a86232faa358c09a81ed1ab60fda09ac059024612345ce8623034e183402a832508f21f7437a81a10a425f546b1947d0c1e04d40c4863702ae11cc206811f03d6332c3bb81b30f32384452d8d350af2340a0f5c1af0366168c3bb8f531e063ddc5228e88836712841c2984503663d447ba84d7190d06ce52d83a8826b188c2f1949f0269048e0ab8059064a0154239840d0342047c29084790fbe18cc21f87cf0f9a5a3cbeb8131028206cc09181cb83da0fda091c5e72efe047c09181759c26040cb21817500c253442a041b38a42)))) (q (q (ReplayFast.packedGroup 6 0x1b1404443df80aa00948cd835f057d0d3e30e834e87af0d641f94367a5e60d9c95c40b3a39e450c91380b32439092e36486c71de903ce079824b05920b3485d43cb8c520f2c11f824120b10f2ea4c91f6857f0f2c8ff82bf258d0f2e1e582bb05924bca1e5d2250586477a1e4c7cf13b50e9e69d81af1f350e0e02a90b300490dfe16482cd21690de6b90808086a3130c36a4333866a39dc68d42ff838e30aa16fd6d917410b7635a8a0485b70bfc16d82310ce90b6e82c822723ed0a1e2008ed285070a0c90290c3059a48c2141c28307be4df2141c2c9058e44ba125d21f058e44820cec701033907f62688a8683771c0c3808f00833b1c0c6984185978606142a78bba830b2f0c5db40a583ba076429095c50049027e16d899b004900fe2008a7280571964b09402780320774ab840218032179404b8184803f3f0c1f28b8f03f10066c438019007e007c013951b005626a200cc03f003e009ca8d9553003200843118593013e197c33386d10ce21dc424193c721264eb4268898c804f5d6c00f803f0cda009c42297690ab21ccc5a4887b1445009e05284550fc2007c338865f0ee200fc771819d004e2aec55e86ff0a56285c9bd83ff1505009e00f80a508aa1f840ce8a17004e029424181bb07fe1bfca57936309162b8a0ddca8d0eea2a220cec65f003e00fc77180a50ce21dc456881bb159a2ac4361937507fe285c542402b9cca2692013c01f0c6e0064015802700422bcc56881af297a5ee2052c01f014a2ab40ce87dd0dea26a20cec0a51352007ca8d803e814b02940ce81bb03fa007c01f89a50f6e1afa0fec01f0c6e1d840d794bd13e50676052828715550296052801f033a1bd44c9419d814a007c338865f0ee219b454c870900aa1f74aae93cc814b197c3368709003e19c43b8803f0906067405286ff2ed2517c77189632cea09c497d419d8cbe19b438486710ee2009c02a80252aba0a7c9bd92a9056a44b2052caab153e1dd454a401f803e02945568aab153e1d840ce8a988377309456640a5814a25ba094c41f1bd102960fe81bb0e2a04a405280d30ba200fc18a81c901de27bc4c98283139503be0778ac483fb06ec38a8129014a1744568961d0aaa0c5447f8925281a1d3ca728a150d7a2af4bab88da8377029400f852f037626a401f80190056009c01080eb00fe5ee20ddc52f1692007c3f4865f0cda1c2405286710ee200fc33381bb01d6156c368807f28361d844f941bb803e04a40dd80a50fd2197c33687090ce21dc40aa852f139a17445a485430c7223eca1a88f928b21d846fd93cd0dfe2a1408b875b15a90296094801f007e120c336865f15c62bcc56685c70e121fa46fc961d0dfe0c5447c88fb11fe4eaca2c9435124a122c08b9775158a2aec57a8a8d0e2a156c3ad80a48377185430c8ae482532b845758129133d0676338865f0ee219b438487e9291d04a6574803f090e0b74564947f0eea2ae200fc03f003e04a416e818f303638e2094c99f003f06ec02a866d0cbe1c2c0ce801f0fbe557416f401f80aa19b432f870b033a009424186710056557416f81fd090a2d2400f97230f9e042c238832b0e5204a486d824d04c6099463984fb06a20ccc98892a306f249aa0fec055004e19b432f870b049607f21b3c78d25f5092e2b480550cda197c3858019033a557416f84830cce11bc09481f914fa514caf9975727b2092a16fc055004a19b4013912f26fa0ad414f92aa833b2b9430a8a6900aa00944d48af312de5cac568830f2c7e58742aa8abd11fe0674492894c82b7056c61742dd95d21f2c4fa42ad855a11942339326855b4b2423192b8837719b432f80550e1a00640dd832703f204a213ac4cd20d5092eba58974837701543368027037607f614f810a83770154336865f0e15056e5af971d21e904a63368027053e0202085c2ad05ba0092040c2df02520092038c07119b239b42108e6080e301c420e96cc80e3342c20f8cfa804b06ecb4780250706063ca7c810b0c2a0e9ca35837f16ba2d343bd83ab147e1d8458385570a9e58ec2a183c8804b5a3c0dd8025010201c40e481c718462f845b98fc913fe305452c8c13021638dc51f4081b10e28fc01280812d1e3ccc13a83c70776286a040c10b2fae5a3c0dd808102b607f40d487611476587c12541fd945e587c0fe415b8376306451581c52c3e331a040d68f037618dc53b810b2fae056cb0f81fd04961d84040424bab4206ea0fec1bb18360714664415b8376121c01f89b528fe5dba040c15b037607140fe8c1329c6155460a8f990876387404041fd83760714ab094e31829056ebeb961f03762f840ad8cc12ac2330c3cf833682b706ec3bd83ab2c750096b47815b037618dc61381c5039233540fe80711bee00946b4824a864b0ffc539427593ba06ea0fec15b148629045b0838119a9056e13a81a1027a0d9c0fe8d532d1e056c03881bb0b8e07244da89b318262bf420d877d20f228fc6b1832528c2038c60d85430a8e063460e41fdad1e07f40ad80712dfe06ea1d4c3cb08c62cc21b3c15b0f7e0ea41fb836712ca2d721b3c36702b60f5c03843f782b601c41b381fd19a20f5ebc38957286a37ec51f43a9947e056c0388367082a06ec1ff83cb2f6d0e9e03881bb03922bf21b3c15b00e206ec7038b4f03fa330c0ad87bf12c907f60ad8071038e) (ReplayFast.packedGroup 6 0x403a2d4c1c92a91169eb5b93d08b47154c78f459faa523ca22cdcbf1039234ea2ccccf303922f922cbc77f1a090e9e1d383848b2b18643bb93d508ba540a1a3c595291a247a108d7a30f9e22020fac32709ad04761a3811d089907ae10881eb0e8607d2298c77d0a61164e118923a86f3588c0758c7e854b0a941bc401f854a007a2bec2a516e5048e1528122852f0a946ae4025852e00922bcd5d90049015602a80248aef0a943284573854a1e4225cc2a5097115c615286b6853b0a9414e4557854a5bca2a8c2a50ecd14fe152870481e30a94078442d885a0092297c2a5115110ae152842a87730a941dc452b854a2bea0cfc2a5033d14a615293568a4f0a94a3d452193aa00920ccc2a50331147615294528a230a94b9c450dab160092285c2a52a450d361a680248a130a94c0b40bf854a02fa277c2a51135136615296f489af0a94b8244c9854a589a263c2a52e411316152972289630a943fa44af854a50e2250c2a528650b5e16b802483df07bc01242d585aa0092168c2d100490b4e169802485330a6401241ed83da00920fcc2a503f10ca6152832886570a94195429b854a0a6a196c2a506590a8615282a0853f0a9414f42e185c200920fbc1f700490b6616c802486470c8c0124295852a0092249c34106d1121e8329037056a3faa242d3270f1a4dc221ec43d090a0b04161911b225a15fc85644859d4a0b344be4483b01220dc0c2911126b20b349c544538b5616fc2de8d2a887f24342bb443da32e259c16291a526c615fc9bd43818de206ea00cc01907010c8600c8320852f006414b44358032586a219c0191ba510b600c86348857006427740cb8032032a213c0190bbd065e00c8196883f0064afe441d8032384a1f2c0191ff5045600c8114869b00641a643df803257fa0a1c01902850d0e00c83428173006405c40b7803202da1d5c0192c01039e00c80e6869f00649fe431980321b3215fc01916a10a9e00c8724825b00640964269803252fa0ffc01927f5073e00c890a8377006433b402d803200b20c5c13b2d1e015401287df0e1e062c0dd8c83190e397430c937d0802314ca8f8385069e3e3c206839f2b9506ee0c5813b0fbe006402a8025037622a43808acf039e0714190819c839f015401287011152073c0e28d30839f006402a80250e021ddcbeb83dd159e1764a3580e71d9a3a1c20684390e3a3c04a2d87412afd06ee02a870f03763e0c0e28d3128d63b3474383ab0b324d441e38db283770154387937d004a10040dd951f13fe3bf40e28cfe83770e1452d978b02da3e3a0c5c0550e1e04ec3ef968f004a32247c5870126fa1004781951f2bb60e144018ece82775a3c02a8025173a1234bf983e502760e140c58c891f121b0c3878f8b0e021d840dd8f770aba546c0e78327078e07fc60b93b726f64ea497d84cf05764234b7a922e83ff015401293af27820afc3d583652359073e7c48055004a1b5c6da83b306324d1423892f2837704ec0c58f8900aa0094a5e8d3307ca1b0c5008e88831718ac1f28b9d02760e142e4856d297a5a3c02a8025031606ec25781ff1a623e1c64387772a26073a0ffc4af0a9a0e1402a80250e02296c3cd81ff1a5e17ac74241bb870a3dd47b9870114b607fa0c5cb9d02760e141f294bd00aa00942ae94fb03761c0452d81ff1a5e09a43be8ecb0d9e3bfc216818b0b9e3a12134cb9d070a0154012870114b607fca5e8d2f04d2255c4968e8484d300645ce838500aa00943808a5b03fe5f5ca5e8d2f15961574a7d85c90ada188c9fa943512be3bfcae986cf023e04c476585831c26550426284c70a7e1c5456141ff8f361ddc3b097df054d06ee2ae94fb0b565c9c31583e5173a04ec1c285c90ada52f431186372d1e34c46d18f87028e1b0c3bb82691b161e54aa1893f107206ec78084c91af2574a0ddc13b0aba53ec2d597272a3652f431b968f1b463e1c13483e50d862e7424697f30c46015401281ff0376574c20e811f078e11c41ef9844883b4cdc99c87450dae0c9c95a426980322b3c1d983ab1b663b34beb965d1e1d07fe7c385af0b5a0154387802526c64e7c36b8327078e4b8499d82bb075605b490b8ecd04d246aa09dc3e5297a2e7424697f30c6e015401287030aa610742458421117e04ec3ba86c303fe12bc0d7870f1bfe34e209dc3e500aa0094381841d084222fc2458553173a1234bf9968f083e328409d8f970aba1c3c9cc413b891617242a98055004a1c0c09d8aee883f108446989330916154c02a80250e062e7424697f3083e1c3c6ff8f9488434fd4284441f973a1234bf98055004a1c3c9b1939908021574a888f06883b0f942a98055004a1c0ca5e8623173a10747d18d3d0e1e3e843cd841f1f1a15749b484012c1e3c2a20fc553095e17ac749441d87ca52f45ce8637083a06bc6a0441d8d86154c02a80250e0652f45ce86370eee06bc69f8ac30e3a33821f2d4bd091a2e7431b83e51eba0e140d78d1e87cb12345ce968f00aa009420e8c711e9e3d447a9870114b60d3c1f2840d1c3a367a20ed4bd091a5a3c02a80250c361c0c20e8beb1a463494693834f07ca103470e8cae883b18dc0d78623091a3da47b5841d2c1e3bd220ec055004a10b40c590051cf50226044843287ef5e4463c86c718190f961d98f8e87bf015438780250dae022418c83de8113)) (q (ReplayFast.packedGroup 6 0x25cc4b089a3069226b44bd82f7130e0154a35844112fe15f405a82871306190c198842305650bde0c782e512da40747e4898312fe0e943bd89a707fe0e5c17b434992f6268c3bb82090ba225cc0c7847d0292261c172896d29060c644c1844312fe269c1d2878b05ed0c660c7978712ae50d44d38dfb05ef51240aa4149841215bc23f946b12fe5a3c4b68149134e189c3be84312a7e54ba172c1c904110b2e0e4896c855f150c56b4209ad1e25b41048987133a52f40e189728413268c104897f28d625cc0d789908413267423e856f08fe188c4d1820902aa172c15789ad290e29b43ee897312da5364b2c862d06d6262c2a188bd1ac10abe4ce89a3041205542e5856f08fe52f44b99541134d08264d1856f08fe5f8ca9e89a7135a25b42ec9541297a25ca0e6c6930a21024e04982b50cd9070696282c723b9055e94a85752589048e043809a81ef11cc23a808781ee021c238846f0bf903de043813b064e5a3c07b846f08e20c2c02a81cd017e0a1c091889f0dae188425885272f5e1b4c0ab837f18721a3c16481c10cce197c0d88307030a338c6728cdf0a9e1752091c12300aa0f04463412380aa0a1c05f8633064e5a3c10484ef0c42142c14d812306fe02f429f89d1059261ac157420980aa0a1c193968f1f620f04164820903420dfc1ae82ae84130c9c02a97d10a7e0e4410442c9833a39740e2852e855f197c3c682c903450a1e2be8198839b03dc02a83c1010106166588bed076634ba090d719024102d6af58435069d024e15790f6810f190c02a832b01ee11bc238830b06fe020405f80b50a86061416581a10aca15a441b84b70a1212c4b0788110cb61bcc31286fd2b76024c27e94170fbe15f404395890242194432f8761070a17541d34093817607740498705039908263ed953b0a1507069069113058e4d6a043c569106e021c4db418580aa03dc04086f1016a0b2c2b4846f099220440d084c709220774238837f06565a3cac4865106920d7432f83190f1a231a05ac05501ee020405f80f3038213142b987dd016a24640c241c181ee01540798081059603c437a414da64e0ae487b40f7b0ca0704126826304ca0884143846f08e2015407b814d06ca082417282b7059a435c0b88fdc85cb0b9498f817120b50b96172924b264a413c94582f72c121c8c99042e582e2206c816420986ee0824329932684130154172820902e242321bbd33102e241b2104c05508aa0b940b88209206a0bdc81042e5a51e0ad487d420982e24214810878d06ee1a9410440f783420704126846f08e21c3c143846f07ae01541b2837903820934131828708de11c41ac80f70fba14bc1ea8e9718b23c4c78887612b6e3c2207bc46f050e01541bc80f721b652f424a854b1d5503de237828700aa0704126835906ca0de413182e501ee5e6472e8da307aa375c74b42e583820c9c02a828708de098c17243798c6e0704193828703b211bc02a8331090657acb5c9483086a0de472e856522421afc9b4448380aa0684237828729a60704131832706b218dc172c0f71cba622a0e0c28703b211bc238830b00aa0cac257968f027619dc19886cf01ce196434e82e521b6534c0d08359023e04c424181c11cba0f54af68c5d18ae53fc62d44838ef227940b083948383174c0e2819d07aa33fc6818d0919b203bc70a87150e3e33f40e08d0082771f7409d428788de015414383270d9a135a143d651205e11bc23880550656099413181a10e1e1c2c07b81a106b2204438180bf09921424b178483106e29d41438b9e8e07188c38194c48e1f0d641ca470da24a1e34896470b83b206640f88705a7c212441f24703ac1e064c14d46fd8b5a604237ac543030a13ac05a46e794062d0a367c33103f11b360ca81a703420d646ab4233a64e08cc92e401f8542196c335801e8d9316ac2d7806c859308cc11f91c085670b2415946c1a6e2418c12493268d7f0ad495146b7808607fa33bc1a10ceb1a6402481f88ce31f6451387d686ff0dfc740466da392435c163928a8597188c317960f05960202333d12b26f20b1c916465fa45e44b4163937a8ca705c483142cb834e182416546518e061c045df45638ac62eac0794643878201521f7c0bf07de0b2a2dbcb0d22510f361668fde86ff0dfc87d82c723e90abe86b82af21690b2e05f850b109a0a6a0abc15705950b2616482b7055e4832164d1cd05924a6a1c1c05509de0e0a0a7d2cf029e43d21dcc0bb07710ac615883cc88a716dc229449587a212522a5c3710a9518d623789f68a8b1514577461d8c3a3e3a27fc2ed09fd0e0602094b2853b07741c0414b853a0152089c14b022518ae14f80548c53571416c40f181e20152216c055085917f609d95ca842715346c340c384e6030a067c213019d14460ef85108b0b32cc6dd81af1b550b8685982e087f717f41fd44579c22161422b8ca2850b2e9c63782848c2f294c5608617155d186e61683b31ce9185e47a8c6a841328b4104460da0ca424c3d8908e8c0f016c013401589d6005470746038c063a820f7c1ef05c1180e67481af137117ae09e81310059179e098813d004d178e89082c321d9177e13880fb065d0e0635583808bab17443c697832c39173e08d85ba89bf1a4426f45cd8af61f1a2e4c5c90e7e1d149e545c9a7721ce49dd45bd8986028a2dad21909a2) (q (ReplayFast.packedGroup 6 0xecc158437d87ae365a158d271268e449c91393a127624a9c112851505610b76a5e8623280e5a3c211839682d3188ca0397f32d1e18dc32289b1125204041be406d8c46501cc4397f307f2069c0ff947d0646183ca5e960f2d1e18dc0b4954d0c8a16ac2d7810101fe01b416e89b10b660df636b83cb066a102c1be42dd91020b7404041698c46501cc4397f307f2069c0ff947d06460c2c0d094bd2c1e5a3c31b86d7072201bc07d894b2cd20404a7d85ad073a1104a5e8623280e5a3c0b483b38db20fdc0e18d97085e19a20b4d4fb0b8a52f431194072d1e18dc0b485851b2e0ecc0ae81c3195d0ece2a688c12302447c49e921c82d3188c0d38189297a19a40b491f322ce43e49a3893d2cde4d120b4c623280e5a3c31b861708c650c451c8e8f1956186c20683b302d2110c6d24441a9f616b431181a70c1e0624a5e94072d1e18dc38a840b0fb619a4206842f0882118c51c8cab0c360ecc0b48d170887210479a4441a4a24cfc8b390f9267210c628a8525060a39fa217c08904961b1c36283ff1e410e76227872f066a0e7430b9333265e1cec99643918c46501c19186d707210df6999938720de0df40b88ada866b01c41998411066a180a1c8c623034e07fc191960f0722108e1fc947d0c46069c30494bd280e5a3c31786370fc2102c211806500d601a4082863d0b861e1c75444238c6e1dbcb248c5f01121b6412581af07fe39d438f8f34881716146cb840b181a070c65c440b80fe1c7c65343918c46069c191860f297a5f54b0781a1280e5a3c20580810ffa0a8c33591a90fc20da47e18923071e408c6cb83d707224d1a205c623034e0c8c3078609297a583c0d094072d1e18bc4ef8bc730ba59bc8d487e106d23f0c3c387a510020e5e8118d97072e0f5e04486d901a65ef21cbca8b0723118c9b94383a41e4e3c88a906f112245da172c1d903ba027a0e0c1c121d90b7e3638f2083c3078417294bd03c10a1616f818f050a2d0216fcba316420e0c0c14285807e2e8c5d2839105be0a121c8cba517462e9c0f08d9b2fd10e0e0d682e58c6e327216fcba7156a065431181a5023e5e2c5d241e19746060e0c181e11735060e3f48ba517420b7c3ae951f0306055216fc2e502aa357c16f42e58fd20b945d08ba5030718642e88383023e060c1c88638830723ec47e840b27ea23bc5d38581125612245bc877b27ba1c647a587930f1e00fc59c8b99073e060a1c8ca0b17410e0e5d08a0b29fd0b7e172803f0bb205043128ba51742353c2c882df173212247bc966085cb2e943b082e483c35a3c5d2861f0dfe2e243cf803f0bb20e0c5d0961d11f650d43da876103c10e0e5d286ff171218dc64e83831b965fa21c1c79f2fda1ef2150c65b05410de62ce96db18dd0dde63e81c31a4d0dae70c893086934d4416690fe814f072405342f785ee48dc113903285ef09041149012859f408411490848127024c74542b9a456471411a901085674704912823520190536159814d05720b34945414da1ae0adc0a642b3a51e43ec15a93268503134448a880f1189077e0ef8f5f0c860b8432181df00aa11ac33883c701020bdc2d687850c8e500c2ae832a83bf0a040ef86590566196c16797fb0fa50ace0ef865b0566190c040847903be01540f9832a85676084310805483bf0acc0ef96930ce646a2159c2b308f10c669e6878d27850ace159864301020bdec108055099215c2159c2b30fa60b3e30794c48567015428e954d290e188c32294c50d9e0cc444581ff049a1b22157d03d0b264ac20f0d88702a9048e0e1803f96262bfc01f8b1502462c140538b0f0c464fb438e811712b6249458486ff055e1d32091c123161e52f45084123807e2c54589879b15fe078457c80550e3a0c3ca36895b124a048a0f0c055007e2c5457f8b1328d62c0472f895b124a1c741878123ac465c9201fc123162207845829487161e1744a438b0f00aa2c4c08a8b03007e2c220f0cb110246078408ac447022a06820f0c1231606063c159863708aa2c4c1658b6c8247048c02a88611609048e57f830f02460782140c5ad2a99048e1408b051626048c2008b03296210ec1bd80f682470a040918b048503115419641e195f218cc57f8b1305ee2c0c21482810802243c44b886903c22c140e392c124fe3eec587862307dd07865898b0308022bfc1408701059e07841c1862885ef2be457f8b130f4e2184582843b16220bdc2178b01280a248c58787150ba203bc58442f788762c4c38083c125a90b96a8f815485973f2455a42b3a97a2c3a143c3a90ec2116c2ca40a7838e5a3c57c86190f36029c1ff8b031aa6547c58081550b8e588c56940a7ad1e0a1c580945512ba029c0e38af9031e53e40aa869b0b8e1e6c4ab94352e364fd430c8b090a265ff2143d65d2d1e071c57c815f27d625ac1438b0b2fae10d2143d68f15fe250c5844209874a2cc20a4d68f029208240e2896c829308240a4898705960a1c4c182e5135a0acc4ca897308fe1204a41952d30c21034068897f0a6225ea143c28712da0b944d68149130e25cc18c89a285cb08244b9828712da3f244bf897b203a260c0a48987134e17bc4d1428782920b944c3414992e6268c10480550ba225ec14389830afa0522143c2090ba20a1c0a4c14913590a1e02a828128d625fc2118441134e0a1c20092928567) (ReplayFast.packedGroup 6 0x155c32d80e1024218ac0a5801b004602ec05e801302c604240d385f909e213842fb85c30f9a1f7a090c2e11ebe11ca070c05501ce10e426b40df81be001c0704017878e0ecc53f82c30766094404384730736190c02a83cd09921424090801705360ff453382cd07b50a6e17a836c824301541cd83cd053602f40d383b329f2190c381850909925a3c161825109b20d9c04c812105921bd416c936886cf01541cd81a1023e1c0c28484c9010e190c1b38b3b05920bd41e5838305821c321b3c08700aa0b241b3836d07950f361cd808700aa1c0c44343cb9d3239ec7498e151d090ece043864305c10b0e321808705c23d7c1cd808700aa0b0c09d8103110e14221c8c6f110f50b0e04380550c860e4459d817105860eca1c8d4b5007d0b0e0b882c307220b047f442c385860f321d9c8cb1fc50e76b47837a8737021c321810a872f5a3c0c58c84872341140b892b887074b249b8873d26f10e0694082b521d90df63a0874725910dee0b8803e868710742b04335ae2e3442186ce731a890bde52593ff02050b7eb7385ba811319f404442dd950e403216cc5fb106d0b162aa85a28563014c7d7950a8503165c67d42698b36344a125c24b0e821cec916424ba43e1cd491041cfa8ea11240af81ce842b063c376842683bf1f740ef42138afe05520e8c03100e906ee388839a835300ec34185190e0d064622a9507062a298c18d805d1d36064461b81a1057e5b5a0c8c31508aa541c18d805d03923a6a0bac175058a0b049be4175a25e0b0c88741698336343c6868d130352345206bd3d700fe32dc5ef8d968113134435282810d95019e2e492fd25fe1cdc97840638b3e343a02ec6230c5e583c0d386090c1e001403683310c5e188cb0781a70c12183c002806d03da188cb0794bd034e182400280a503fe0174081806700ca018c086862f0c1e01b40d0940706b20d7c36b85670112085431e8d970b861f34be640898c46501c36b968f089e1f843e1837d2721017600280a50c46069c0ff805b021218bcb0786090c1e01b4044810b0d320684bea8191083e0d7c1ac94072d1e22dca5e87090dca0174aa6821513620fac32b86172669017636b862f0fc218f4059805d0f0e1f3430b97cd263e4cbc2178d968113188cbea960f0546198c32d862f034e1824307800500da0b54a0380890a1a1b52044c6232c1e52f40d3860f000a02940ff862f0c1201b416a97d50ffa06841ac819103da0d7c04480b301ae112c1fa8343019610cc032810281af5a3c49186171b6102ce20689230079022631b844f0fc20cd46dc406d85b2277c1704005afae001433081d903ba19bc384808080d3001c6df400586460c2c31181a70c1e06240d0811f07f252f4bea960f280e5a3c0ff804f28fa621cbf98069073e0dec1af836300da1b5c1e78005010209fc3fe82a312461b6c2068389011202cc91293bf27824c54937939f03a206ec3ab86a708fa56041c040b3a97a02ccc21807f034502ce31194bd280e5a3c31b80b31b463a3c0e18d3919ce035c69240b3a97a188ca03968f01661bfc66e8d291a3a2fb406bc71f042502ce31194070dae5fcca5e968f00fe392c05980d7175a01cc77a40b387fe070c88393610a323212044c623280e5a3c04486d906fa10bc1258a5b0f3e01fc1f480b3112a229c725400586465a3c1e783710c46501c36b839f2fe60c2c0d3860f0c1252f4b07862f0df2277c5e38a05124610341c4816902ea03ec00280890db2296c03f837d01670224217824b0f3e1eec4a888ad08d20b7a002c0b3037600148c493a124e24c5c9b9912727624a9c28a82f907b2398a002c00521be4a7491b92a10862453a002c6df04d200141ec9367123a45aa134d163123a4c3a059d1e7239e02cc1ec91fe82eb188ca0383230dae52f4b07968f0c6e05d43429023039610bc13490bd201648548e79229015e133c28a86872d1509a682682f70dbe0f6400281bb8d121a2c9d1417586461b5c205837d210e4e8491385ff276105a6311940706461b5c18581a70312068408f94bd2c1e5a3c31b8543020203fc0b4840b06fa462493892270c924a9a0b4c623280e1b5c342842f0c46501cb4786370ea224840b481bb14723a54655879f1b4a136c0ba8f3883770ffc5d681c319fa33fc2108d0282d3188ca03968f0c6e368c74781c31a4a34c42108d3e80db01a431181a703fe01b41fc947d0e5e52f4311960f089e06841af8323280e5a3c31b8ad7178e040407f94770fc20cd41c19071081501b61fc947d0c46583c0d0836306be5f54a03808105462b5c32d8663020203fc9fc86230e5e18dca5e960f089e1f8419a941b07064e540b4935c80d3188c191960f034201b416b82d106ca07dc1ac806915ae0404a5e87e1037505a63d88a9c80d3188c0d381ff0c1e0fe4a5e94072d1e1e0436b816900d2085431a8731007a185c98f932f085e0df210ad54d0b5a0fac3fd40698c46501c0d38609297a5a3c31796392d1a252c034830d020a18f40ddc623280e1b5cb47863703764d2c844937708c605c451c41bb8c46501cb47808906fa18342178249265505a637b81bb04d2130435d821508961f6a036c623280e621cbf983f9034e07fca3e83230c1e52f4bea960f2d1e01b432c865b0cba19e401582a3010251dc34a83691f8605a43f08923071e0b7407d81010882))))) (q (q (q (ReplayFast.packedGroup 6 0x148c06d830126b60f249be40db8a2a02ac06e8821103e22d408d93df01923a0c0ef832881b3022434893632212023c08093690a2a0a4492e807722da1c5418285251cfe3e744b44089800a0204047887d24ba0224110832304e209bc831932701b24de435582a528065d4436840d980ee45b44709108811301dc8b6808f10fa497402b80050102480488480ab0112418c080936901b2089499380db26f21a9c182852501ba20849be87ef010e25a4107809714b9036ea82829c81b3023c044906302024da443e925d000a020403b916d221202ac1fb93790d5638a4a0183f92f5d022603b916d011e21f492e8057000a480488480ab044e1ffc9bc83052d4e216c407882311d603640d8817103864d6c993846b1ad500c64258bca8053015c18289e8800b0014349825300524972002d109000a418c018807722da0144bd891a500920ebc0479371011200a492e824d03f2036c15d807881b702ac3e8408982c2022403b916d000a418c02883af221202ac34f89db26c61344c018809103a036c9be81b10f9e4d6a044c523011205869bc800520c6442403b916d02c2497401483050d3e1a4c9b181fd26e105869bc800520c64424047807722da0934817929726fa021c19482de81135ec48d2808f00561cbc014925d049a1ad41af835902ee0582014c00520c60ebc884808f00ee45b401482d105ca4a5a014d109000a418c018807722da0144bd891a500920ebc04781f906ca0984132937b06b24c9c242937126120224352867b06ea1d5c9b1820d0562215c26188f128de20a2002c28f0052148c03b916d221202ac1d7808f02024da41f4925d07ee4de4131802b0a9e155c6b7805500090a3e03b916d221202ac1d7808f02024da41f4925d07ee4de413182f906024a5c9ad82d1099215cc21d8328805301dc8b683e924ba015c1d791090156023c06e8821103e1fbc1b9820b0c9e1a949b8869309b200a4147929687ef015c18289ec87d3023c0808263128e0f5e4cb8b9e875f068404783e900aa0fdc94b83d720c604049b48221221201dc8b68fcd07fa251c26f835f24ba4d8c99382f90a2a39bc1d78e8487fb023c1eb906302024da49b8873b26f2265c1af823287d3023c1eb906302024da4110910900ee0fa48b643f7811e0f5c831810126d20884884807722da0b441f4c4d9095e4dc4095936287af0f5c9b88221128e0f9692e82311ebe4c9a1ebc06f0d7a3d7c360408f811e0b821bec90124b907ee2c5880a811f4b240fd93790e7e0e0c9b4837d1ec2023a1bec26b011d07ee17081fb24ba042c35a93e9149636a20fdc2e100ee040c1be807703f604221bed371259201dc8b68a1d10b6208c1768057221202ac27f80d90a4606c49ad872f02ef1f3c9be408f820601de03b92c9011e03f4831810b26fa0df4354817714a2131429b93e90d424dc49ad925d048e117c02982eb13310df604780fd20c64424018807705c24b249bc838304a649741f2822d00a60bbc42a408f811e4df4173c0130fd1023e9b4807706fa4dc4964873f26f2123404782e080ef4df41f480772402442407f936901f6418c1eb808726e20ca4269824115360b9c42843d787d201dc90083d701f6418c88480312c7a497411383f70dae130c4628a0710150fde44f84b087d301dc90083d701f6418c884803101fe088419184c50a124de45cf87f104de497499380530d4e5a74404890d0ff25aac9ad837507da4c2203bc3d7221203fc9b480fb20c640bc16885f124ba12c4029865b00ee4d8c2578265173d01de1f28031099e01dc40588b31b424dc413286ce87af442494b80af010203fc9b480fb20c60f5c26184cf09a64d8c9b8804d0d3e094c132882703f249749bc83f112d222e21ebd109252e02bc04080fb20c600c407f936907ae0fa49b184fb0a2a094c92e83e500a627c403b43e9879a02021f2c17102d64c9c1eec35f23490f5e04083d712224d8a1ebd109252e02bc04093690a2a5a2c0d0868706ca4dea1e6d887024d0aee26184d1094e4d8a13fc22d048e4974b1e9370838306c406f418dac5a070415d82c1217505a60b4807f0795044e5538f3f1e562e8cbeb81130a86151c0c6411397462a9cbeb80e7081a006475c8f4520f23cfc0c794f91e72171c2b683dd1e56189c5548aa50d360f3447c88fb11fa1d7c3b2945911924fd4a1a8e211e8e111c73a8eeb0f3e4d240d0811f0bd60fe4a3185ed0b06044c05480ed01c63c8424b827f2f5e3cd472585050a3e031440b84b30e421b8a1e6cba3031e53e479c97d7079a23ec9fa97b12b550f362e38aa70d3661342a1818d9e6a6074075818c87975a3c9eb43b39d5a2f5215bc2b725560b3487142b7856a0adc897439b9ce230c40e48e9086db415c82885191fc10d9e863924f0a32494a17ac68b02950b8e02982e31492082a172c815102616ea16cc0af1bc90b2684793ab278644bc93c831901110b0e1f2977c853709249e142758d56192c36b41758156052a0b1d0f5214e445c0a7c2f10362117c66d414b8072169a09dc32300aa35ac00296b91ade071c6534121a58a1f1496540e182ea053a011d7d701cd005e00b9069270613449c44017802e419c2699384802f133c13a40138c86021c17082c300aa005c2ab865b00260e6c315968f093d004e00b82c30736021c32182e500aa04ecb4782e1008a) (ReplayFast.packedGroup 6 0x1ac3f883e480d7009c8318031000a4dc4360823524ba40bc1278353252e4d6c1f983d505fa2d92013c221006200147e58fcd00ee4424018806b004e088400280d903020b4494b80af26d2011402d80a124ba2a3c4329445013e08cc9b884ed26c600ec28a80c8813f1f0442c91a4804f0014110804530da016c05085e51f963f34964810b004e054423d925d045e08ac9b89327018625da035d109000a0884018804530da016c05085e51f963f3427984e126e201ac9648245045e4c9c92e80cd2d9d01ae1108031000a3f2c7e680d903020b4494b80af00d601de9ff80cf2d9d01ae0188221000a03640c082d1252e016c02280a109d24d8c2799371098649741198a8f06c21f04431937b076a4692018c0310442023c170403185c200c403b806b01b20226002832c80ef1a9c351808880d744240189201000a01ac9b887f10932497403b88571096570a03bd3270062020405d807720c6480400296ab0ff20dc41ba935b2612240c08c817102fa00fa035c07720c601ac90080050cfe2a6c42988a3013e1b2c261856926fa01dc8319201153621244868031010202ec03580051f9618ec05f94bd2fd626dca1682bb009e497432d969b060614d49ad40bfa97a03d204fc05500ee418c9008a9b10a2203c04f8031010202ec00280bf24ba52f4a1640bfa2121b0c462409f8fd24df203bc0d9006201dc2ef937080ef0364002937d065a480433f8031013e4c9c06c805b00d600140f28849121a20ec197825724ba10fc3fc929726b626dc0da80772f62469203bc0bb00b63f2c7e68043004e043c08c930906ea0ce41e886550c761fa2035c06b20c601dc170809f84da023e06c8005065d01de0189201264e01dc11b823f044a4b24044d3710fe2497203bc1a1264e00c4035906300b648040028043011e4dc403b88490112027c06c827101420604276849c811301ac83180430062016c12f802724ba043c08c930906ea02fc9648a3d10ae0224340864c817f016c0218027000a09c4097809c80ef023c9b8806b20c6010c018805b121a02fc12f802724ba010c9938031000a01dc1ae9309025e291cc368271259102fea25890d0062001494b809f01b21fc4138925d0302146a03bc05b06de01da047c73b26d1022690081e90072442203bc027010101ae018920100de00cc03592c900ee2ee43f8808924ba4c9c3b781e300a6480401989fd10a1022603b806b259200c490087f124ba089c002849880ef01ac96480310e2a00145dc80810176142405f829300ee4c9c13780f1030101de002837b000a5e24196406b86160b82018d16d24024424170803100d601dc83180d9000a0cb4197979f04424974b5385cf10ad01de170806b000a09c4044406b85c200140358221011101ae035936326e2480433f9109007201dc831805109a205fa03bc2e1000a01dc12b808981b20cba03bd20126e219fc884803906f901ae9b882e1000a01ac03b906309d209b40d54077a402442401c824103f64804120910900a200e403c84c3000a02ac03b925d2d4e00a442b85231096158c54d4077a4020904170800504aa2ccc18383e126b501ae90093710cfe442401c82e1264e08fc035906300a202248d2808f00f2130c03b858726f5023e9009327047e442401c81fa811308fc01c816f01b501de9b89327047e2354466885080d74804002804709d2603c1be40318e2a00c45cf4015802a2cfa018c03120c645b488493690a4a00e4055829124ba015c1fb8305044a0374993881f023601ac9b18515018d01ae2768968806345b49b48525221202ac38a873b26e200c48849369000a4d8c4e0851509d62eda018d3690d2200c41108227289a4972018d16d07ee21f492e40058112418c03b916d00624dc48848005240202ac0c3806b011e0ca406cc08726f901ae03b808920c601ac0189371221200149008039011e45b406c925d04aa4c9c0b880db83f623aa06cc07701120414831803126e245b488480ab01b64d6c06c937d1f96023c191800501023f341f783270c761f9206ccfcb011e0c8c0449063000a02047e6807722da4424055803126e2036c9ad83ef020a03649be40db80a20c040d88a0f115d0366044906300d600c49b8807722da442405587cf0c764de41828029150e148cb5e408980d60014040807722da4424055808f02024da40448257064e0c8c136925d264e0fdc9bc84c90ae615f406c817726b5036618081b108ba336a044c08f02024da40358005010201dc8b691090156022492e83f726f2036406d8fac81b3023c03b916d221202ac035810126d2022492e83f726f2036439780dba6fa023c035807722da021c3e7832926b60c0409d40d98d660fe429d4089811e040401883d680d700c49b880052402023c120822920c6497408083d680630014900808f1f963f34044865901b2418c018925d04b2086410d806b01b608f499380cd0dae1784701937c81b70224047803124ba096403b8005010212e433c9109240205d48b6403181b2418c044868f26f6001490082270062023c03b916d22120014900803901b2418c1138051101601e447584c302e225a499340d9800a480403b916d221202ac047810105224da492e80db26f20fdc06c87ea81b701dc8b6808f0522497402b810126d20224348827126c619e48848005240200e4040802b0c22)) (q (ReplayFast.packedGroup 6 0x4c3df8ab7175e04d469083d100321134011413580263c7c097d68f0f2d04960e48123ad1e2faa088cc770762063c59894f91eb503de0e48c7c81eb08247b340f18ef60e94a41840d0ec22cc462a85470a1d03763bd890681b73bcc7618e251eb5036600987e90135033e77981c918a1030e1d886230ef6573c419811f2ba633f2050c3152a55024e72d903c80d7004cb4783cf003f004c00f806b2d1e024c67680a11d6d024eb47806b003e1664b47801f03865c0200fc1a10186006c311862f298a583c2fc860f019a001400f80930a520dfa066c01300b9007e1b28675003e0532002c0130009030eb47806b01865314beb81fe8187004c53589bb0386278a035c0132d1e01ac53589bb039252f453c406b8026030c0d0804301ce0fe483c968f2c8651fca5e811f064203340358ebb1d6e3ac475a8eb30a8e53fc75c406b842e027c035924b2656033c0e48e5906224ac407d965b22ca0c1499440cf988e31046148c430a8e0c449918101256101ae04f806b075a311c6258c41188a30a44a18547189a1a6c22388fb154230ea066c0132d1e185c00980c307f241e4b4781a12c8651fca5e806f023e063c0668ebb1d6e3ac47598c3d0ba6151cc2680d511f205142d088d111c606e2066c0c303425a3c06781c907f241e4b47964328fe52f402180cc819f518c83c8c4b07fe100c2f58c3b052a03b2066d0791db63b2472c8ed107fe100c70b8eab01a217ac14a82148187004c83c809f297a030c10b87e905b5032600983288187004c05f81030662085419482d0817f0684059d079006902860e28c3c813f004c04f8d7f1b022cd403f94bd1951027e0098d7703925a3c5ff408f81660284000407dad1e00da03bc013079501560098ab4806f004cb88403581c617aa009c0130c86023a009c6430026015401a8f5f050500d6061807700262d640618077006e03dc21b80bf064e004c321968f00aa0a0c04484af0aa200d408089bf03160e5c7c081c5030900d601b832700aa004c3218283095e229401a809a806f004c01b407b86c6068201bc643013e00dc02a801300fa19dc03d407daca2004c01b80550656038201bc0c303e207cc03e82630026026c03b960f0bd200da063c4871fd65944166908e8187004c02a86430e0601ea05fc1df087601da044c349265500de02a80370655021e1fd960e80ef190c02a808900aa021c03d828300ee01ec264850909421bd441b8135224502ce0598f71220902ce16685e281434bac1609120813f0a0c02a408f80aa022600980e080fb004ca0a407b856e304203bc1f500a901ae1d683a11885011619d8404806b3d7c02a8349006a3cec166829b211d00d601a8054806f01541108265049a09843218349006b00dc02282cd211e4eac9e19279059200d4268805306ca01ec8d88809067a0d6c98e4045a23a44bc8948feb21a61a0c268803500a653b201bc055006e0b340b88fea806f423c164816f06ca46c2018d11d056a4a7a017d68f02450016b47861680030014000937926fa00a63e780130fc1009ea5e8b2a800b4d6c002802703c20154009847701ee0f1c195402788aa001422f845d25924c9c196832f044209bc136825504c24dc4831925d24021a9402980332a1a19fc4248713121a105c105401580725432000c02726d200dc000800500d6009c9b4803104ca4f6a000c0310052418c0228015004e4da40008005005e098cc36886d0dcd00be013803726d100a601393690052497401b803105a200bc94b4029802a00a496487f1004e4f6c9b44029804e1cfc9b44015a212009c9b4800100621c54002916d01561494014925d002a418c02883e3252e0b4401bc73f259100560ec804504a20052013c02720c6001401b839d264d01d6b47803e806f009c8318031000a5a3c01f816b07b9009e01380310e2a00dc03a8054806f009c9648001006201dc884808924ba1a9c03e808f22da5e740558857023600da047c04504ce0d849bd8005040661b427884e902f24d8c8d2858f0425022601880270e2a0014489838280fb009c96482ef000a0ab45b340778062009c38a807589b20e0a035c0d90301009e06c8031004e02241684027804e4a5a01bc06b0061009e013808e805f00041f880af2211009e018802720c60004002826104ca0934993851724ba05c402982fb0416216c407803f00ea01f4adb8035098620a49b140278062098c884800501b20604022800103420d949bd802722da080c3e084f3090a068a013c0af0062217c432944500d5000601880050442009c8b6802f006e03640c0910905a202ac94b885f10ca5114000936900d7031401d968126c5000642f8865288a02ac29280c500020f8a01bc02f006200dc03582d1252d01ae018802722da00dc83182df221100de1108f5f0d9e1a4c360402fa59208840179063006e4c9c122822b26e25b1c92e4037806200bc8318045004e45b48848221000a01ac1af8353234a4c2408881d7006e0524055827b102e20ac3f98125009e059404e406b86c20884002835f095e10f426a402fa592042c11080310e2a00141218247045a4c9c9b8925d0d261ac412e97bf06be00bc0fc831708560044b6f83bb12460efc142402fa6b60884017802700621c54002805506a60dac70c81bf01660de2013c221004e418c035827f259101ae018802720c6) (q (ReplayFast.packedGroup 6 0x53e40aa841b0752009a1a3d4bd17ad0ab60c781ad29f20a9208bc353055a07841a38fc903c20a6ca5e8b9116de2f5c1ff811712ae50d45518bba855b0ab4b47835b007d0d4e14d8d53055a0d4c0e480a7007e40745c343539aa60d4a14dc075053605940e1836b02a10dbe25b805c86d752f4596435b83920d4ea5e8b80854b52f40aa968f007e009c15283b106a62cbc30e86ff16490d4eb47803f004e0a941d8815506b655841a9435b807e0a941d88b1f163610441ad435d805e0dac1ae86ff297a2c921b5c3ff1afa2c7a1aec35d297a2c7a1aec0272d1e00fc1d894bd1636391c20897a12fe10d6e58f8e4707fe1c5c6fd4353963a0e64ae743498bc20172013c349004e5a3c01f81c305610d265e982b1068f072403a433d839200fa038c3d300e1044e99f822524d1004e00981128677004c6554169802605a20a7c013029d0ce6009839a82c7004c0b1428180260a0219ac013066906ee00981ba81af004c06b433380265c3a134c01304d1018e009806283c3004c0f041838026060a197c0130c2d0476009811c865b004c1994071802601c2195c0131b2d0ca60098ab2864f004c51c432580265bf2190c0131d1d0c660098e94862f004c751431180263b1a183c0130b49066e009819a8607004c72b42fd802622c201ec01300790bee00989b085f3004c1fa407f802601fa177c01309b50b96009967685bf004c6cc42db80262a9a165c0131b290b260098f24858b004c68742bd80263caa15dc0131d610ade0098a96856b004c79442b180262e8a156c01316f10a960098b208537004c5d2429380263cd2148c0131e610a3e0098c64850b004c688427f80263cf2137c0131dcd09b60098c6684bf004c75a425d80263cda12cc0131e71095e0098f4084ab004c7a2424f80263cb2126c013195908fe0098d9c847b004c6314237802631aa11ac01318d908ce0098c68845f004c601422780263baa109c0131dc9083e0098c4e841b004c774420b80261f9a104c013089d080e00993d683f7004c22641f5802639ba0f9c0131ce107c60098c2c83d3004c73a41e38026345a0efc0131a29075e0098d12837f004c67d41b58026336a0d5c0131a31068e0098be88317004c1e74187802611420c2c013089506060098eb882f3004c79f417780263bba0b7c0131dd905b61c396d082c3599c9de415d8b6e0b3418c415b823e056c70a8155192a0afc69f415b977e321c15f8d3082a3004c1d940c186261c7c0778347158902de01680b7052a030204bc09700b904ee2e394e8826b151451287351979049627d805c8247004c3f4811182b60384b2882bc81ef004c67d83b117cd03d6a9b805c819f07b413e40c3821620b4314405d81ee0174088811502460174a88816e80bb004c06780c3026a5a3c628812500ba03d2092c0c31715033e067812501ee030c09a9483088e036c77b40cf819e049609a81111a4a036e380840307820002067c135018603dc2be94bd019d030e06d815d018605dc06181350276103c5d98bb1074a394a06dc0c302222c8a061c151024a036c088968f17d6348c09d8135310e347c0618d24824b04440a881250269054609a8151297a036c0e4968f1385054609a8151297a03d20a8c15102bb52f406d415186425a3c09a8c7118ea31ec2e383248277044407b813b026a33bc537815101b605741908ebf1d82155434d88fb286a045475397751d89057609d8b7a82a304ec08894bd19dd044609a81c72d1e04d40d681c302b903de08881352d1e31f40e1811101ee058406d40f782222ed40888abf026a054469381a1057e03da09dc135027604440b68ef92d1e354c1bb416d822204ec7b68111027604d41ff809b2d1e31f40e18161a97a349a04dc0130fca026a09dc13502da04ec069816d026a04ec7e489eb2d1e2fac1d8816101b6188c0bc956119fa1e7cc438d1f1bf61ee44a786d911ca0ef4770811f164628641ef81a482fb1bfc0004179826a0ffcab08cfc827704ec7e48d2282775a3c09d4177826a0c545b4416d826a3da40b688e9176505b67e48d24822305b40ca94c52d1e036c0b68111026a547c0e481c7014e270c63a8beb2fae039c2e38d5318e2103425a8c3e82df03d409a4111826a05bc08880da82db05dc0b6413b827631e20b6c16d0c6e05e47b48d25035e3d420bcc01302da18dcb47815d0f7e1f84adc81350276348c67e8d1d2f52347a0bbd4bd02d905beb47813518f6070ca5e8d2482db05b409a817707fe05ba0bbd68f026a036c0e48c7b019e10542b58c7082df5a3c067416d81b6044409a4161839204d20a8c1c7026904ee0e1813580263c8409a8d0d00fe2e6209ac01315262e6409a8019027504d60098f1b026a0b1209dcf2300263c6c54983211e3a3c84757877b026a036c3b094ff084a047c1cf816d119e382c630413580263c6ca5e8d0d27e23c82097c401000104460e4968f18f503d60e480db80263c7c09780db1de6045406d8ef301ea354c76140f580263d9c78f841b1eca004c7b380f51ec6044478f40f580263d8c06d8ef31e3e3d9409a8d2130c204e4a418ec3203a3d6c20680f481b7004c78f80db025f04bc69040db802604ec7b38ab701b65a3c00c82ca81b7004c7b283d11e3e054409c80db1ec505460098f1f1d86103c7b28c7707463d3473c814987fe5dd418a87168277) (ReplayFast.packedGroup 6 0x4f0a01ed7cf06320cac19d80a5007a021c02c818306ca0d640fb8345072a59bc10480cb02160a9c14c8092810f0bec494832d010d024e440802b0e124d44722822b24f1021e99a9391048a4b6a01ec185007a0cbc99a401f834204dc0a08021000a010c03780cd023e02941fc818f084e06e4b5c93f3093e05140af840d0212150c09182e7065e0a5400f92be80e303b42f5402183420d7c17086290dd6008400d829f03420d7c3148005008604c430380a50042006c2138363028205ec0668071019a0b9a038c05f008a024c038910f2186021c8694093a29a45248b9808784461194199407180be009c0428063238a01c413d803b0b1a486a038c8170fde2874356922a80c75b8c33c86890d1612a49d64045a2ba43d48f196e52601008600281a1008604c41af86290c0e0b84375835502f63dbc06680a507f2027405185eb2f5e02a401f83c1178e19e405b872d03160b9c00c892905f6058cb7b91eb242201c4902401f860e007c1898021045e303c6038149180100860e480d5047d007e18383390b8e1a6c47e883502e62ff418e81f0800b001408180a5034202cc0134005800a040c06680a5034204c409b813d083a0152002d68f000a040c0d0801f06be05a42bc401f819a0154002810303420d7c1aa806b102235440c58445041625e406b4005803e040c06680a5034200140a08137010e01ac022802105c20d94093806325624af495c87b1006f029c01b4063834204dc031846524965dcc82785a9045a36ba031c1a1026e06dc0318367045a0db2043c1a1014a04f4081801f02d2001404f862906b2042c5e393ff019602a434c966f019a021c93e903b21ca48e495d8a8f105e3792043c137060e0bfc19a81b7006e018c06081f1038a06d200fc103019a02940d0839f000a04c409b813d010e007c02a8093083a027e05280bb27de3544065835905c1007e043801f03420e7c0028103019a029403585e700ca00841708365026e119c0db8037048608ac812901b0f624082010c10307720b5401040878342040c07c80870206027c0d0401f8342040c00f809f80ca4ffc2f386630185007e04f81a10206007c07c810c803f027c0d08103003e03e603585e720f2009a04fc0cd03420e7c0988137027a05040028103014a015420e80931aa2027c81e90151fbe118c0db80630ace0894be49001207e279c28c9044813f0e7c0028093019a06840988137027a02940818055083a354408683ed02e203e40a0809f08c606dc0f8826d051e08cc12486128127040c085806b178e4ffc043c10d003d01ae0d0862906b2021a022c1a100ca085c2f3838f010d007e0d0839f026e001408181690af20d641b28331019a029400f903d202a411c81c846306ea1d5c02283d9205202ec2f382d50196411483c809302a1007e1cf81a108ce06dc1159017204a1d5c013801f06e201ac0c2401fa036405c00f804500320f6406580bb202506de09b82df045e009c0e2824d00d706dc035410d834205c409b810d0486119c11740cb830a0be406541698a12042c33a8628821b01bc081810d0a120f04085410d83420e7c037813d000a040c052857906b205a40c282f9021a032c05d810a82d306841cf806f026e05c409e8131000a103408180d1019a02940db8435013e118c11781f1047a0a3c11883c2813f0e7c967923b055e4ab40dd8375013d0436037810327de1be41cf857903ee06841ac813702e2033409e85f902620504002840d01a202940c282f900aa0fac22980cb021a107405495972cde05a42a184fd0d7a1d4448f886b03f2118c91d82af25960fc493f41f9845e07c41478231061105a60d0813d0262040c05280e7068615a2073c10d004d01ae83c94610bd5008600281030c524fbc1f6836900231a5401f4005804200140d081032dde00442f3810b0c522f1c1ac8ebc8043009c010907900210086beb80a5004e039c1d597cd020603340d085e7021618a4c09835900420bdc5e796c50d7258d427e81688043009cbe680cd00410046be6810300ca0334008802700430b9c19592bf24aa08b482c4011802206840818065000a0d6449d801d85c24fbc3144011804e040c0328811072a0294008801d007a01ac20e810d2f9a006c06685610042018c01b86ff1442040cbe68065078215e4416889f0ace0caa081c103004d0786902846523c5064e898919302ea48ca0c1c52d2f9e0caa0aac18b1f850336a628155019a009a0aac1950326068414b83310cea07e4150810a82731a9411495ee823b08f437f8234822f34b415a41158c6e072403140f189a24b0a053c30d0386029c64d40dd89f61e2402e40a7838e0c32048cbed038e08f203ac3f928fd00be268805c804f078403a81c3005e009c03a81652a220152017c07503c2009c0e4802f165100fe170987f0c5100be0f0829b005e0d741524027804e52f40c182b0804f0a6c156829b022e029c04880271722103c09b803f07460372013d7e9172203c401f813902aa389401340f1881e0e8cbf480dd87fe03744a888ad130a11a206ed5d51775024608a8090814f0cf404881170536407409c8155004e0e943bd876101ba31542aa8b8c8123045c14d83470392029c01f8bc102720554a4181532a5a26ac1b8818f004e0e94acd95cf01e21b8408f8bc900ba024408e8434868f045c0c7829b068e)))) (q (q (ReplayFast.packedGroup 6 0x42fc8a291c1060a0b7201ec03d3085057e13c800482b70f340d0804b080e02040ae97d52c1e0a8c32d815a82bb1894078415b8342012c27a4159879a0b8209dd125244a5b8c8c34121827604843a3873f26e5055e04180e682ab5a5c03f4153821602ec03f414d888a02720a2c03b04f503ce1e080f2827704849b3873d26d504de8458741210d04c604c80e6814f188c1a486408127188c049409d826e029c0e1809d027604dc09880a68277004c67540f78bf660ca04ec1370276027407b4137828a04dc11394bd029a06fa0a2c145014d03de07b816f01ee04ee05380130386342207bc0a7002603dc5e6801301a6342c0d0811f08ae050468140f7844e05dc0d0811f2f160504137409d814e04ec0e1813b1f92029c0b28d0719fe054c04e86230126154c07b831519b103de31180a702ca03dc3ba86c307ce340a0a9c6ff02763f2454880a682a30a9c29c413b844e3f240df813b029b06bc109413b814e3f2409d4149808e03c2053d68f0026029c62e4145802604ee0e281be819f045c067413780260834b47809c8263070c0e480131a0a0e8c09881a1023e33fc37f8137024602146808545310e340a09bcfb31a06573c683413180263422082c36f0a75009e0828026818f031c01340998132009a04bc097004d048e2ae802681fb03f401341018202009a046c08d004d045e19180268107020c01340e981d2009a072c0e5004d03ee07d80268027004c013411588220522089c1db039d0306060905c80ab0154085401f8c66007a018c03126c9043611682e2821324ac2e641078c2a04ea07fc2ab05b103e626184a281e3130c25240eb89861b5a02ec4f700b9038e27c805c81c3139c02e40d989d20172063c55b00b902fe26e805c8133026402e40b789ca0172059c5dd00b9029e5d6820e81473facb718ff2813f00cc0bf81b304825b8c8c54045808a420a04dc2b9047209047174095864a0e2c1c686011261024e02e9407004d024604a8026811307b4170407f820e009a03ac113243901c60ab838105820aa486e406389f60174031807101224102038c4cd09a640fa031c4fb00ba4ba482184cf25bd012613482e51922070c12e4045a76613449ce402fa2323f9c88f84fb005d00d6173892a8047156402e4019a17a425450e90ae8027068483c801301c6028c0118013831e531400c801305ce0452009c01300e2063ca6282e7008900660c794c5006a4fac2e0801300e20c8c00c8f6f05ce1f4a00cc01300e200d40c781bd088e4b5c7e481a70c4a1f3c0158ac7008a59bc040940314520552009c035031e06f49f585bf07f215043e780130032011601a81a103b2012410a857705a100660c794c5006a06f41fc93eb0b7e15043e7853b034e189403a801303aa1c9c0d096ed00ba111c96b8fc9022a0c8c00c8081065e062c13a809280330174a3b832f0316024a009c035031e06f41fc93eb0b7e15043e781a70c4a068403a96ed00ba531400280a50206065c021857703da143400c801130fa011423280130d86462c9158063225100d603f80350047038c0d090790112008c0404089834241e42f3407f806a038c0d09079014500d60c794c5041600d40d08f6f07f241e49f584bb0652057cb86807f00920d6405b821507820c0c070836506be40bc0009279263a4d440e6815d06ea060203fc18f1ede0ca4b8684bb298a082c0d083f920f2045a01ac18f298a06847b783f920f200d4c0e80eb02b2082c194970d022e00d40c794c507f260742df80eb0a76069c3128075041615044ed807f03aa026cb378f6f06525c340d0805d02a6056483c81ad009202dc063840306be03c40b8808880ff001408197cf04ce00fa038c18f298a5dc40024035806a02940d0807f0166042201ac18f298a0684105803503b2619415f807105a2029c1b280c91aa6099413080d90112100c0ae8dc880e306840c781a703b241e40384035806a077404f8080806b00d405f8328806b063ca62820b022a01fc0d08f6f07f241e4b8680350976302c05b407f831e069c31294c503423dbc1fc907901f20174105810d020203fc19493eb09765c3403f8117822a04f405b411587820a0a03fc049024e02dc03f95f2821b03e402e81a120f200140528099006a040a07cc18f298a5af2078c15b193503b62f2805c81af078c0e2823681ab0b3c15940cd84420012012cd930049032e17281d68187116c0d881b4802f005c09240c19fca0b3483b40a78a5606640af81fa814707642f54023813e17aa00cd7d7034204c483c802d28c216fc01183f901c64fcc0548019297a0b4c16a842d000a0424081822101321584b3687cf221e481417a9364813f19843378708813b0a043bf8e7c81275d7482c4091a5ba1344974408781fe009a042c05d0abe009a03fc265019101aec439813034100860108061822a024202cd03d01e24b1a02ac08104c2053200fc3ef033d004600882e0800b06840028043014a007c02d81310c0e042c37c813730da17ac071814100d6033408f8037040601fc140935304d1008608b8c82803f068409b80cd003e008402a403d838e5c1a010c109034205040028a5f003e04dc098802100863dbc06680a507f2048c7b082e72f9e0c8419d86ff00b202dc01e405985ce5f3c190833b0dfe0cac7b0805f00c202140c1805d0ac207dc36385412cde) (q (ReplayFast.packedGroup 6 0x10eb2883c1001203f400a91492276425489c8465007601041758043227a012e09182fc80830c7c43a88730fde046c5049698803f00241e082d3000a0234041809101fa1bac0dc80152ca207749f497a30246044c00f802109160eac024401fa43644fc3e7814f240d002600a873d0782594416986bd003e002400d85b502065a140af4009803e5944375800b001213440dc9212803f1bac35e801f004f06e4092401f802a0f04b2882d30d7a006c0638027003e4fa4b1280411fda401c7ed8fff007618fc13d40418d7a230c0209149212a44e402181fd227d010e175965b227901064fd88091016243408d827b0031007e39e9219201e451c860803b048e0f1200ac3c12ca20b4c00586bd002a477400d91db003e400426880c70206009e1e0965105a6012a00fc3c105a60054b28800b23ba006c8ed8fb703ba063400280910106023400981ff1ede0fe4a6289d1004200762458048802b0f0416980cd07820054169800b21da00747ef80fd2132006c87580412ca2077400281e70132023442486c3121a007c12d90c500ae04e4a6f830107b60dc48748027012a06540c387cf21e9009e00980e0803f0f040f3884f1032223c87390e508c610141db837130ba00440bf401d87820b4c00a800b21da006c87584d10482031c6df805300a243140219098802b0f0437582d30d7a007400a81b900c500561e0801f01521af41e082d32ca219fc00e801b004e00e437c800b000e02c405580ad009e0054026884f10a23f047df903f125e511440781d100f2000c2eb81670d86132c0b5876b00224b943b687690f5e1ecc3aa85f4809f594437583c105a61af411082410d8e23cc7f780c72d9e16e46a8404d8156003400386bd07820b4cb28867f003a00544278851125e5114001804d09a21b0c245800504fa0044823800f0ed23fdc3ab8355207101361e0965105a6031c6df8fef0097001413c804380263542013c533207a01649618069029500761e0965105a6004400e401f8cfe5bda00ec67f07825b8c1e082d3001600748a980fd2589007600583c105a61bac0dc801f007219fc00e915b149e5bdc424884f0152003441d8819032e101422d915501c65be48a8401d80720f04b2882d303ba03f405d92ef149e5bdc4248007001a20ec02d800f2332010c0168119255e1d5c00e833e803f4b7407e915680171af42a1873b0e8e04ac00583c105a61bacb2881b925864b9c97190eb23b619fc01c96e30dde455c427885103022064a2284050006116c2a981bb25a1002e3a3812b0e82002c0ac92e0801704ac00f82d1004e1d04005911b242e19fc02580fb132e45ec93380ab0452052a025c7410a861af40a490768017007c08b82d1004e1d0400590bf00963fa4506804f00a65abc867404b803e0b440138543008e03ec3fe83f90c4a17a407881050055002e00f804d001619fcb71400b8342007c16887412462013408b80270a860774025800b245e03044cb91c101860bf41e48fb30955030e0688001241a0d3c18080c28183007c16880270e82000435e900d09a616ec40b887f101a600c1249867056605b410896d123d248341b883d32d59013600f82d1004e1d040269231228a06040c182e6809b00e433f801f022e0b44013874100021bbcb7b884f10a202a40038819288a04ec50684050006154c2aa804d2322116c31a9174809b1d042a186bd01f65a3406a8013014e26ba013c73b0e82150c35e912b049619fcb7196f7231a001c07d8a0d026d007e3a0873b0256007c0bb84c50cce4e9c0358126803f04ac39d8741003e199c1e693a6803f01343a080010bf204ac2a186bd0de203242b9801f004e446c163921704c603040a4c4d30249009e0648543004e02643128148809b04ac3a387410a86080497084c505c21a7c02684af00fe13d404c412b8e8e1d042a181bd037e073410084c522b204ac87741cd8d7a12242a184cd024a06fc04c80c8837f06f42a184cd0cfa1d041c9912f014e0b9a0dec3c105a6150c266813083771f3c5e382fd2d3e01761b7805c83731a5c38441838c46060a0dbc6970dd259bc07a41b393fe06620cfc043034101de009807682af029400281a1298a039c0ab86b6826304c40024199811e077a0c6c0990009055611e81c50589050e0748142811f0ad40d7817880e301c40c69651011d01761a4805c813b0f440aa4035806a02720cbc3d130e900761e8801c832b0b0c04e406d87a201b20c9c81101390096012809c831f0f442bc418587a20d5a0c1d60f013906061e8969682ff0f447e1417d869a02720bbc3d10a1105ceae9809c82e30f441a5416faac202720b4d55f0139058e495809c82b70f449f7413b87a215ea097c3d1054503b60ca809c81c70fb404e40e187a2061206cc26b04e20b8205fc6af06a102de2688fea81471c04097409781da025c071409f8d5609ac1a8409ba7424b8c3a3939a812b0a5404e4087897e03a429d406baa3e0272019c3ff02f9006e0ad80850066056c0d0800b002602fc05b83cd310e56ecc0986590cb6148417081170436086400d82a32ac20d0404a849280675a3c019403db10e0122019c15b01c20f3406c82e7013601ac0d0800b02be021c08b8013018e0cccc4395bb0cf200ac0c9941b007a0a2c0518851013e00cca22800700a20314853403d82be045c009803d0276) (ReplayFast.packedGroup 6 0xa440b4825f17a20a2400480c70d7a4ee40db8124803b1bfc1738019002606642aa806b03c6096434d88f911f623447ac82930842031c1b793b9036e025c101401980f600640098199004e007412c8d5f01ad007600c8013004e066403d801d03ae0714b47826c804f06643cf80270ec20cda013c179003f5a3c06b401d8c3e0e7c6c88625028202cc2a981b315ee211c47e4019873e045400bc01700265a3c5404017ad1e004c3058ce2802b1bfc4aa401181361cf49cb400f815e5bda006c0c701e9002e3469644800b001408880888007002403f912300e24bc4001800b0c52001c37587ed2765002e84183cd2ca24a9405780ff102e204c3f7944b021a0ba493693bb14f601140924003a5e201c4891800900fe4ee408582e100ce1d0c05d83cd276618449ce89bf0d26094c14e810908fa1a0c15b824f000607d4936875305761beca22820511d90026005800d27720c0c007800905c20d841e68161137e093a007d3b9224603ec0d091850156003c168893d2445003e9dc9123254a020436e83cd06ca4e740b081a8801b002c89183c1001a0b4c16b80fb254a488c8c280af0072031440b8813286e512c527885f277a4eec34a966e801b00141e0800b022e002413382730c52001c9d9400b8026040407e80a5000a0684110809901220234041811f03fe53140d3815d0c4a002c006800f0196122c0aa400f820e0122006c06f04ba0ad4a17848b0ed6503c00392e722fe00c42839691253d002e08e8317038a0c4412b4009a5e2448c00482e100ce4ee41e68743273a4ecc2a48693013d00267ea80a5002600248c2805b02620fe40028f6f03425964048808d0172008420389d1003a4e72004d12300e2002491197e10072295a004d12301564bc403883cd2ca21a649ce92a5028a204ca2582e92cde4eea003c3c10016005439e80090cfe08ec0038175001a004400b91232262006c88e81e71092212c4868873143a003c869911727d25e8c35a814d018e514405b4017802e00461e080090cfe005411d800702ea1cf4005910b220a443c00d910303ce2124486881d143a43249f497a30a461f3c88082f1038100361e080090cfe005411d800702ea1cf40058011001a442c882910f0036440c0f388491096243440e8873143a432402593e92202148c17880df08260c7a008c3c12ca20b4c008400d8782002433f80150476001c0ba96510d7a00341cf846103ca005c42785b730ba223c1db837102fd003600c83c1001219fc00a823b000e05d4b2882d30516003400b8849109643fc4868873143a003c86991170712061200cc3c1001219fc00a823b000e05d4899801787820b4cb288007002a002411d867f00165b8c0f28849109624344398a1d001a003c00b804b21964fa409182e6802f433488887cf2f45003e22c8908801b0f0411d867f03ca21244868a1d2dc6034439e90d1078208ec33f81e5109e223c39e86bd0206001412d809908ca43f436183b706e22f1c13b4007802a002411d867f0e7a0f04375800d0036005c07e800722fa42948b7846503ce052c42780a9103204bc2024007802e0f04169800d002a002411d8005011a020c07e801b0cfe59440ee8019012a00b4087801f213645a446f814b0022212400391711076003c89a81192df2457a00fc23b0cfe0f0420483c11499006600b83c1001a0054004823b01fa19fc013801f0032429a013c00d002e03f400a8009047619fc1e080192135007e1e082d3000a023404c809101fa0f0400d81e5109621cc00f86eb03ba00647da8465063e04ec0b88709017a00ac1e489db024602d484e87c9004210a44e8848b04d1007e1e0909f0033052c054813a802f0f04169810307820b4c35e800507825944169827902b6019413e80bb178e087c1c4817d0325003637586bd001a009c00a80090e7a0f04169807f0032237c42788190dd6002c35e801f01ba01146ea81810e120f241038016803f1bac0dc40198dd6002c35e81b9005d003600a800904760f04b2886eb05a6002c0ee81b9003e020c04c808d001a181c0209105223200640f34041821e0054004823b0cfe0f04b2882d300161af446f814b1092001c41d801902424d7c008818126da003c8d181192df24c1a00cc84f10320f04232815b08090036361823b0cfe0f0437c90a122f2237c0a58011109e21440548007001a02c48c1892f288a00b40078003226e1dac08c87690eae4582004c0090032026400fc3c105a6001200cc00b2ca2006400a80090d8e1b0c911873d2442007c8de86eb0372484c1e090bb007647f4232804105d648241e48708803f1bac0dc965124260f0485d803b05a647f402f97a328ea5abc3e7837104b648248f88459076e223444e811b080a09ec0c7914080331b1c37580090372005439e83c12ca20b4c07e8005003248649019147218211940088145102e51143f78877143a0c7c8e182f104b6483c17983688033002407e86c70dd606e400a96510782007c00c91fb237644fc23282ed0a02287200cc6c7003e010c00483c105a60014046808301fa00540ee8019081a117c0d8834f058a122c1d581d68033010c00a83c12ca20b4c00c846503c247e485b91b72cb6148c27f40198086002407e80150782594435e804d215e295400c404d80860054b2883c1028a205c3f78a1d238a46e4025c04b2cb5))) (q (ReplayFast.packedGroup 6 0xc00a80130aa6005c010801f0d5603ac00e810b01b200140f7839100fe02740a980e90049008600483c106360674975401f8006005c2a98071003e002e052800b026604fc70780e50285002e312800b014a18c470c80f7034a05cc043853903fe16acb0b806c803f0024001801f062a005c0ab801d00260054b2284bd0a72338c670898901ed007e001801702ae154c00e80a525e2082cb228665097a0fe40a8401d8d1a1a4c17040178006154c00f80010006004c00a8017022e0f040ce94231a91005e0008017002600541fc80872d5e00741e082d71976000c2a986c7039601d40bd819f0b790076001801707f2021cb578553003a1b1c9d7911f0a324e5c1e681cb00ea011c0bd85bc803b000400980151975005e00b83f90a79005e001800b0aa6005431880fb01ca03a40d083f90a7212f400e8017003f03ac08b826501e5005e00481a101f62e7c2318017022e179c02a40178002068400989f9197604b400b8bf6803b000c2a9801307820b5c08b821b003a072c4ec85ea803b16fc2d5868d017d006e07280e9034204b401b401987f2041200ac0030012000400c86372d1e06bc00a40198012071c0e180011125005e00185530d8e01cc83d40158386327a003c003000200242a982e10c521bac00387ed03224ba2007c0030012154c18e86c725d1002e2d886048003000c004801900160c54000861f002e060c00783ff2eea1e7c0c480151289005e00480170032002c18a800101b6006c96283ff0305005e001801700010066004800300160c5400080db022e00742a980190306126c530401980060024000855300160c543638018803b024c000401994c2060a005c0030002002c00bc553012500360e180088017000c004800b0066003200ac00325863ee47de957521cd002e0018009178e0004009800b2cde1b94502872b0d2a1a5c3468589002e005401187752d1e33940e18c34802b00042c48017002a017200bc003000218dc0098ce1035e3a4a00ac0030012004c245877526be4e7467283ff005205bc20c93828017000400586950d2e1624001800900025a3c00986ff0306068404983ff023e17cc00a400b8012000cc2e80010dfe002c0c181a12d1e024c1ff811f0be646a400b93671f661b0c74940178012000400980db0036162400acc3103863382007d4c50001002e0058bc700025914042400b8012002c1ff800d83060002005c0090e121bac06d936b001a0c7400783cd04a6002a007c30b007d003600480030e121bac94a86bd0db6036c30f86ff258a29843a882d710fa0a3449091fd24b2219ca1a80150f7611f4345879d03a5002e9b5929526be441492c80af007610fc48d40018002000a004c00300160034004400b801206b4005801f011d002e0048637035a5a3c19382db001e024c0918fb304aa002c0d080030aa61bfc007811f0ed6140c09e8123298a021c0ff400980060024009800103550026a5e800303c65a3c0d1800f0356621c0058775001100369f8800c801f621c0068637001e5a3c193800b0032005c14240198006003431b81af0526005e00181a10126047c09a400fa97a00360018013000201f2005c00304b20bbc0eb40098046029a001c0090006093a004c013000634c40e180032d1e321a001c00902ca000c00980208007004c001800b070a00240c183ff0f3e024c00681c31a5d00361d88d6c8017000c06d85db1f66006ca8e400980125a3c64194bd00150026b4780088017000c5f680d31909002600980608007000cb47823c800700240c180030782028a001c0090006004c16281470016048c1648a4503e9002e0d0811f1f66055c15e8385022e1d84770808b0595002600981650041000e009816501260082000c0030002004c0cc40018006003437f800905ce036cbe7800105a60b5cbeb968f310e565c00583b121fe47dc948933d0d16003a005c0131a9900069a884630001002600180090026350a004c08f0386034cb478c988007000c0e380170012000c0d685550c3e2bdc47d84ad2d1e00f2004c5550032002c001800d05ce0024acc806b294a0b9200cc00b002f15541738009000606b400694a50405002e0e380038026187c2aa807715ee23eca1a800d0dfe000c3cf97750f6a1d7476b819a8007000c0da861f0aaa01dc57b88fd11de000c173806b2d1e33845f1828727ca33a40b18cd6800701dc009861f0aaa2bdc47d9435001a0b9c0019775002d000e37f85550c3e2bdc47f8925004e00341738009049a000c38a87490e9a1af418780ce80070b9c2aa80090dfe187c57b88ff124a009c126800d003a045c0018005019e00645e3800a804f0c4c700401d87820c3c9dc93cb2c7e1c7c0638284803323ec46488f911a2031c14285050e3e581428f84e32121005e30f855515ee23fc49288f928b2174437f80db062a04a4050963f01de1d4438a86bd0d8a005c1d8968f1bb200d45fc4017a6aa4d0c08b80c71965003630f86ff0026007400b831500ee006406985d12c7e03bc38a871f03925a3c1fc800d17dd006603b801d002e0c5406d801900261bfc0d780ed00f60e7c173806b2d1e0e9c10e861d260211b408b81690315007600c8013033201ac00e81e92b3207ca00ec6ff05ce006400981990aaa01ac076839f0c3e007457b88f911fa2344a2c88ef2b32075cb9d8f5904fe) (q (ReplayFast.packedGroup 3 0x12001c00f00060022007d68f0c6e005c00680148007000c00740098026024c000d68f000200da001c00311b2002200bc1af000500560008c9e8023000461b400f80023522005c0011a71001e0008ce6800b00040028093002600544fc801b0032001600b80e7002e00540098157000e0014170801d03d6003c004800119760bf413397cc800f000c00e80150026154c00b8021003e008c00580f90022001c001800f0aa60084b28802525da43b496e9281091e122c0578cb5018a0944409843f247d009600484650241004600480030aa6005403183151e4e0042011c0172cde007e34c8006803b005c00e801f2cde) (ReplayFast.packedGroup 0 0x2d1e00040098011001a001a000c0130002003c001800b0246)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37278 : (runProg 6 (evenMask 217) (s37278,get4 s37278 0) p37278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h64 h70 h78 h87 h90 h94 h102 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,Z6781,(R u1 Z3 1)⟩,⟨Z945,Z4256,(R Z7457 u94 94),Z945⟩,⟨Z1528,Z4941,Z1528,Z1528⟩,⟨(R u109 Z2320 109),Z5458,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z172,Z3559,Z6872,Z172⟩,⟨Z1044,Z4516,Z7572,Z1044⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5030 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z5560 u87 87) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z398,Z3762,(R (R Z7001 u70 70) u94 94),Z398⟩,⟨Z1165,(R Z4739 u8 8),(R Z7687 u64 64),Z1165⟩,⟨Z1889,Z5261,Z1889,Z1889⟩,⟨(R u56 Z2749 56),(R (R Z5730 u102 102) u126 126),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4004 u8 8),Z7158,(R Z614 u80 80)⟩,⟨Z1384,(R Z4844 u8 8),(R (R Z7796 u64 64) u94 94),Z1384⟩,⟨Z2176,(R Z5360 u124 124),Z2176,Z2176⟩,⟨(R u107 Z3037 107),(R (R Z5829 u102 102) u124 124),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,Z6802,(R u65 Z27 65)⟩,⟨Z989,Z4328,Z7476,Z989⟩,⟨Z1582,Z4961,Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R Z5478 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z190,Z3602,(R Z6895 u70 70),Z190⟩,⟨Z1093,Z4570,Z7618,Z1093⟩,⟨Z1772,(R Z5055 u124 124),Z1772,Z1772⟩,⟨Z2575,(R (R Z5585 u87 87) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z463,Z3827,(R Z7023 u70 70),Z463⟩,⟨Z1238,(R Z4774 u8 8),(R Z7734 u94 94),Z1238⟩,⟨Z1969,Z5280,Z1969,Z1969⟩,⟨Z2803,(R Z5758 u124 124),Z2803,Z2803⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R Z4037 u8 8) u124 124),Z7253,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1418,(R Z4863 u8 8),Z7824,Z1418⟩,⟨(R u43 Z2223 43),Z5384,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3121 45),(R (R Z5860 u124 124) u126 126),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,Z6823,(R u1 Z45 1)⟩,⟨Z1005,Z4366,Z7507,Z1005⟩,⟨Z1608,(R Z4994 u102 102),Z1608,Z1608⟩,⟨(R Z2483 u80 80),Z5498,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z244 u70 70),Z3654,(R Z6943 u70 70),(R Z244 u70 70)⟩,⟨Z1109,Z4620,(R Z7652 u94 94),Z1109⟩,⟨(R u107 Z1830 107),Z5210,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u56 Z2639 56),Z5674,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3866,Z7076,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1281 90),(R Z4793 u8 8),Z7755,(R u90 Z1281 90)⟩,⟨Z2048,Z5302,Z2048,Z2048⟩,⟨(R u56 Z2852 56),(R Z5781 u126 126),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z776,Z4084,Z7407,Z776⟩,⟨Z1444,(R (R Z4882 u8 8) u102 102),Z7844,Z1444⟩,⟨(R u107 Z2240 107),(R Z5406 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3232 u64 64),Z6467,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R Z6851 u94 94),(R u65 Z118 65)⟩,⟨Z1026,(R (R Z4412 u87 87) u124 124),Z7540,Z1026⟩,⟨Z1636,Z5012,Z1636,Z1636⟩,⟨(R u113 Z2510 113),(R Z5532 u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3710,(R Z6967 u70 70),(R Z325 u8 8)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4676,Z7669,(R (R Z1147 u70 70) u94 94)⟩,⟨Z1870,(R Z5229 u87 87),Z1870,Z1870⟩,⟨(R u49 Z2700 49),(R Z5707 u126 126),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3895 u8 8),Z7122,(R u107 Z558 107)⟩,⟨(R u90 Z1348 90),(R Z4812 u8 8),(R Z7777 u94 94),(R u90 Z1348 90)⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z5324 u124 124),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2958,Z5806,Z2958,Z2958⟩⟩,⟨⟨Z883,(R Z4200 u87 87),Z7430,Z883⟩,⟨Z1475,Z4922,Z1475,Z1475⟩,⟨(R u107 Z2273 107),(R (R Z5428 u87 87) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z6721 u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z6787,(R u1 Z9 1)⟩,⟨Z958,Z4280,Z7462,Z958⟩,⟨(R (R Z1544 u14 14) u26 26),Z4946,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),Z5463,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z177,Z3579,(R Z6877 u64 64),Z177⟩,⟨Z1057,Z4532,Z7584,Z1057⟩,⟨Z1731,(R Z5035 u102 102),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R Z5565 u87 87) u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3771,(R (R Z7005 u70 70) u94 94),(R (R Z403 u70 70) u80 80)⟩,⟨Z1173,(R (R Z4743 u8 8) u102 102),(R Z7701 u94 94),Z1173⟩,⟨(R u45 Z1899 45),(R Z5266 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z5738,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z618,(R Z4012 u8 8),Z7164,Z618⟩,⟨Z1391,(R Z4849 u8 8),Z7803,Z1391⟩,⟨Z2202,Z5367,Z2202,Z2202⟩,⟨(R u107 Z3045 107),(R (R Z5836 u102 102) u124 124),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,Z6806,(R u65 Z31 65)⟩,⟨Z993,Z4332,Z7481,Z993⟩,⟨Z1586,(R Z4967 u87 87),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5482 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3616,(R Z6905 u70 70),Z194⟩,⟨Z1097,(R Z4579 u124 124),Z7628,Z1097⟩,⟨Z1781,Z5196,Z1781,Z1781⟩,⟨(R u49 Z2590 49),Z5657,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3831,(R (R Z7030 u64 64) u70 70),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z4779 u8 8),(R Z7738 u94 94),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2017,(R Z5285 u102 102),Z2017,Z2017⟩,⟨(R Z2834 u120 120),(R Z5763 u102 102),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4044 u8 8) u126 126),Z7272,(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1422,(R (R Z4868 u8 8) u102 102),Z7828,Z1422⟩,⟨(R u107 Z2227 107),Z5389,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3150 109),(R Z5867 u124 124),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z6828 u64 64),(R u65 Z69 65)⟩,⟨Z1009,(R Z4378 u87 87),Z7517,Z1009⟩,⟨Z1617,(R Z4999 u124 124),Z1617,Z1617⟩,⟨(R u49 Z2490 49),(R Z5507 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3672,(R (R Z6950 u70 70) u94 94),(R Z270 u8 8)⟩,⟨Z1113,(R Z4632 u102 102),(R Z7656 u94 94),Z1113⟩,⟨Z1841,(R Z5214 u102 102),Z1841,Z1841⟩,⟨Z2648,(R Z5682 u102 102),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),Z3875,(R Z7081 u64 64),(R u43 Z522 43)⟩,⟨(R u90 Z1287 90),(R Z4798 u8 8),Z7761,(R u90 Z1287 90)⟩,⟨(R u56 Z2052 56),(R (R Z5310 u124 124) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z5789 u102 102),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4091 u102 102),Z7413,(R u16 Z796 16)⟩,⟨(R u90 Z1451 90),(R Z4888 u8 8),Z7849,(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),Z5411,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3239,(R Z6566 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3531,Z6857,(R u65 Z128 65)⟩,⟨Z1030,Z4472,Z7552,Z1030⟩,⟨(R Z1647 u64 64),Z5016,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z5539 u87 87) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,Z3716,(R Z6974 u70 70),Z333⟩,⟨Z1152,(R Z4700 u124 124),Z7673,Z1152⟩,⟨Z1876,(R Z5234 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z5712,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z571 16),(R Z3973 u8 8),(R Z7138 u94 94),(R u16 Z571 16)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4817 u8 8) u87 87),(R Z7783 u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z5329 u87 87),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R Z2970 u26 26),(R (R Z5814 u124 124) u126 126),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z907 u26 26),Z4216,Z7440,(R Z907 u26 26)⟩,⟨Z1490,Z4927,Z1490,Z1490⟩,⟨(R u45 Z2299 45),Z5444,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z6727 u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z6792 u64 64),(R u65 Z19 65)⟩,⟨Z970,(R Z4304 u124 124),(R Z7467 u64 64),Z970⟩,⟨Z1574,(R Z4952 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2328 109),Z5467,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3586,(R Z6882 u64 64),Z182⟩,⟨Z1067,Z4552,(R Z7596 u64 64),Z1067⟩,⟨Z1745,Z5042,Z1745,Z1745⟩,⟨(R u113 Z2551 113),(R Z5572 u87 87),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R Z7010 u70 70),(R u1 Z414 1)⟩,⟨Z1206,(R (R Z4748 u8 8) u124 124),Z7719,Z1206⟩,⟨Z1950,Z5270,Z1950,Z1950⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z5744 u124 124),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4019 u8 8) u102 102),(R Z7169 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1401,(R Z4854 u8 8),(R Z7811 u64 64),Z1401⟩,⟨Z2206,Z5372,Z2206,Z2206⟩,⟨(R Z3074 u64 64),(R Z5844 u124 124),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z6812,(R u1 Z36 1)⟩,⟨Z997,Z4346,(R Z7485 u64 64),Z997⟩,⟨Z1590,(R Z4973 u87 87),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5487 u102 102),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z6933 u70 70),(R u1 Z201 1)⟩,⟨Z1101,(R Z4592 u102 102),(R Z7643 u94 94),Z1101⟩,⟨(R u43 Z1792 43),(R Z5200 u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2605 113),(R Z5664 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3848,(R (R Z7035 u64 64) u70 70),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1253 u120 120),(R Z4784 u8 8),Z7744,(R Z1253 u120 120)⟩,⟨Z2022,(R (R Z5290 u102 102) u126 126),Z2022,Z2022⟩,⟨(R (R Z2838 u87 87) u120 120),Z5768,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4056,(R Z7289 u64 64),(R u16 Z732 16)⟩,⟨Z1432,(R (R Z4873 u8 8) u124 124),Z7834,Z1432⟩,⟨(R u107 Z2232 107),(R (R Z5394 u102 102) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3176,Z6007,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6841,(R u1 Z89 1)⟩,⟨Z1018,(R (R Z4390 u87 87) u102 102),Z7526,Z1018⟩,⟨(R Z1623 u87 87),Z5003,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2496 49),(R Z5523 u87 87),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3680,(R Z6956 u70 70),Z300⟩,⟨Z1122,(R (R Z4644 u102 102) u126 126),Z7660,Z1122⟩,⟨Z1853,(R Z5219 u124 124),Z1853,Z1853⟩,⟨(R (R Z2675 u120 120) u124 124),Z5688,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z542 107),Z3879,Z7107,(R u107 Z542 107)⟩,⟨Z1306,(R Z4803 u8 8),(R Z7765 u64 64),Z1306⟩,⟨Z2060,Z5315,Z2060,Z2060⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z5794 u102 102) u126 126),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4104,Z7419,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1466,(R Z4893 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2248 43),(R Z5419 u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3252,(R (R Z6600 u64 64) u94 94),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z156,Z3545,(R Z6862 u64 64),Z156⟩,⟨Z1034,Z4480,Z7558,Z1034⟩,⟨Z1669,(R Z5021 u102 102),Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R Z5545 u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3735,(R Z6979 u70 70),(R Z347 u87 87)⟩,⟨Z1156,(R (R Z4722 u124 124) u126 126),(R Z7677 u64 64),Z1156⟩,⟨Z1881,Z5252,Z1881,Z1881⟩,⟨(R u113 Z2720 113),Z5719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z582 16),(R Z3982 u8 8),(R Z7143 u94 94),(R u16 Z582 16)⟩,⟨Z1360,(R (R (R Z4823 u8 8) u87 87) u124 124),(R Z7787 u94 94),Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5337 u87 87) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z5818 u102 102),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u90 Z923 90),Z4228,Z7447,(R u90 Z923 90)⟩,⟨Z1507,Z4931,Z1507,Z1507⟩,⟨(R u45 Z2307 45),Z5449,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3320,Z6742,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,Z6796,(R u65 Z23 65)⟩,⟨(R Z984 u87 87),(R Z4316 u87 87),Z7471,(R Z984 u87 87)⟩,⟨Z1578,Z4957,Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z5472,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z186,Z3596,(R Z6889 u70 70),Z186⟩,⟨Z1078,(R Z4560 u102 102),(R (R Z7604 u64 64) u94 94),Z1078⟩,⟨Z1753,(R Z5048 u124 124),Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R (R Z5578 u87 87) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3801,(R Z7016 u70 70),(R u65 Z440 65)⟩,⟨(R u56 Z1214 56),(R Z4769 u8 8),(R Z7726 u64 64),(R u56 Z1214 56)⟩,⟨Z1962,(R Z5275 u126 126),Z1962,Z1962⟩,⟨(R u56 Z2793 56),(R Z5751 u124 124),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4026 u8 8),Z7232,(R u109 Z659 109)⟩,⟨Z1409,(R Z4859 u8 8),Z7819,Z1409⟩,⟨(R u43 Z2214 43),Z5377,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R Z5852 u126 126),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z6818,(R u1 Z41 1)⟩,⟨Z1001,(R Z4358 u124 124),Z7502,Z1001⟩,⟨Z1601,(R Z4978 u87 87),Z1601,Z1601⟩,⟨(R Z2456 u64 64),Z5493,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R Z6939 u70 70),(R u65 Z231 65)⟩,⟨Z1105,Z4604,Z7648,Z1105⟩,⟨(R u107 Z1818 107),(R Z5205 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z5669 u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3860,Z7068,(R u78 Z498 78)⟩,⟨(R Z1275 u26 26),(R Z4789 u8 8),Z7749,(R Z1275 u26 26)⟩,⟨Z2043,(R Z5296 u126 126),Z2043,Z2043⟩,⟨(R u56 Z2844 56),(R Z5776 u124 124),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4068 u87 87),Z7403,(R Z772 u80 80)⟩,⟨(R Z1437 u26 26),(R (R Z4877 u8 8) u102 102),(R Z7839 u64 64),(R Z1437 u26 26)⟩,⟨(R u107 Z2236 107),Z5398,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3181 u64 64),(R Z6457 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R Z6847 u64 64),(R u1 Z101 1)⟩,⟨Z1022,(R Z4400 u87 87),(R Z7533 u94 94),Z1022⟩,⟨Z1627,Z5007,Z1627,Z1627⟩,⟨(R u113 Z2506 113),(R Z5527 u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3686,(R (R Z6962 u70 70) u94 94),(R Z321 u8 8)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4656,Z7665,(R (R Z1142 u70 70) u94 94)⟩,⟨Z1862,(R Z5224 u87 87),Z1862,Z1862⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z5699 u124 124),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z3883,Z7114,(R u107 Z551 107)⟩,⟨(R u90 Z1341 90),(R Z4807 u8 8),(R Z7770 u94 94),(R u90 Z1341 90)⟩,⟨Z2080,(R Z5319 u102 102),Z2080,Z2080⟩,⟨(R u113 Z2928 113),(R Z5800 u126 126),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4190,Z7426,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1471,(R (R (R Z4901 u8 8) u124 124) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2252 43),(R (R Z5423 u87 87) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3262,(R Z6697 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3551,Z6866,(R Z164 u8 8)⟩,⟨Z1038,Z4494,(R Z7563 u64 64),Z1038⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5026 u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2522,(R Z5554 u87 87),Z2522,Z2522⟩⟩,⟨⟨(R Z352 u87 87),Z3758,(R Z6996 u70 70),(R Z352 u87 87)⟩,⟨Z1160,(R Z4734 u8 8),Z7682,Z1160⟩,⟨Z1885,Z5257,Z1885,Z1885⟩,⟨Z2734,Z5724,Z2734,Z2734⟩⟩,⟨⟨Z605,(R Z3988 u8 8),Z7152,Z605⟩,⟨Z1371,(R Z4839 u8 8),(R Z7791 u94 94),Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5354,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3007 43),(R Z5823 u102 102),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z932,(R Z4246 u126 126),(R Z7453 u94 94),Z932⟩,⟨(R Z1516 u94 94),Z4936,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),Z5454,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,(R Z6755 u94 94),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R Z6784 u94 94),(R u1 Z4 1)⟩,⟨Z953,(R Z4258 u87 87),(R Z7458 u94 94),Z953⟩,⟨Z1534,Z4942,Z1534,Z1534⟩,⟨(R u109 Z2321 109),Z5459,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z173,Z3572,(R Z6873 u64 64),Z173⟩,⟨Z1050,Z4520,Z7574,Z1050⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5031 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z5561 u87 87) u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3763,(R (R Z7002 u70 70) u94 94),(R (R Z400 u70 70) u80 80)⟩,⟨Z1166,(R Z4740 u8 8),(R Z7688 u94 94),Z1166⟩,⟨Z1890,Z5262,Z1890,Z1890⟩,⟨(R u56 Z2750 56),(R Z5731 u102 102),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z615,(R Z4007 u8 8),Z7161,Z615⟩,⟨Z1385,(R (R Z4846 u8 8) u124 124),Z7797,Z1385⟩,⟨Z2177,(R Z5361 u126 126),Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R (R Z5830 u102 102) u126 126),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,Z6803,(R u65 Z28 65)⟩,⟨Z990,Z4329,(R Z7478 u64 64),Z990⟩,⟨Z1583,(R Z4963 u124 124),Z1583,Z1583⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5479 u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z191,Z3613,(R Z6897 u70 70),Z191⟩,⟨(R Z1094 u87 87),Z4572,Z7619,(R Z1094 u87 87)⟩,⟨(R Z1778 u102 102),(R Z5056 u126 126),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),(R (R Z5586 u87 87) u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z474,Z3828,(R (R Z7026 u64 64) u70 70),Z474⟩,⟨Z1239,(R Z4775 u8 8),(R Z7735 u94 94),Z1239⟩,⟨Z1996,(R Z5282 u124 124),Z1996,Z1996⟩,⟨Z2807,(R Z5759 u126 126),Z2807,Z2807⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z4039 u8 8) u124 124),(R Z7259 u94 94),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1419,(R (R Z4865 u8 8) u124 124),Z7825,Z1419⟩,⟨(R u43 Z2224 43),Z5385,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3143 109),(R Z5861 u124 124),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z6824,(R u65 Z63 65)⟩,⟨Z1006,Z4368,Z7508,Z1006⟩,⟨Z1610,Z4995,Z1610,Z1610⟩,⟨(R Z2484 u80 80),(R Z5500 u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z257,Z3656,(R (R Z6945 u64 64) u70 70),Z257⟩,⟨Z1110,(R Z4624 u102 102),(R Z7653 u94 94),Z1110⟩,⟨Z1837,Z5211,Z1837,Z1837⟩,⟨(R u56 Z2645 56),Z5675,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u90 Z505 90),Z3868,Z7077,(R u90 Z505 90)⟩,⟨(R u90 Z1283 90),(R Z4794 u8 8),(R Z7758 u64 64),(R u90 Z1283 90)⟩,⟨Z2049,(R Z5304 u124 124),Z2049,Z2049⟩,⟨(R u56 Z2853 56),Z5782,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4086,Z7408,(R u16 Z783 16)⟩,⟨Z1445,(R Z4884 u8 8),(R Z7845 u64 64),Z1445⟩,⟨(R u107 Z2241 107),Z5407,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3234 u64 64),Z6549,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R Z6852 u94 94),(R u65 Z125 65)⟩,⟨Z1027,(R (R Z4414 u87 87) u126 126),Z7542,Z1027⟩,⟨(R u16 Z1637 16),(R Z5013 u102 102),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2511 113),(R (R Z5534 u87 87) u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3712,(R (R Z6970 u64 64) u70 70),Z328⟩,⟨Z1149,(R Z4684 u124 124),Z7670,Z1149⟩,⟨Z1873,(R Z5230 u87 87),Z1873,Z1873⟩,⟨Z2705,Z5708,Z2705,Z2705⟩⟩,⟨⟨Z559,(R Z3918 u87 87),Z7123,Z559⟩,⟨(R u90 Z1349 90),(R (R Z4814 u8 8) u87 87),(R Z7778 u94 94),(R u90 Z1349 90)⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z5325 u126 126),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z2960,(R Z5808 u124 124),Z2960,Z2960⟩⟩,⟨⟨(R Z904 u26 26),Z4206,(R Z7433 u64 64),(R Z904 u26 26)⟩,⟨Z1477,(R Z4923 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2275 107),(R (R Z5429 u87 87) u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6722 u70 70) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z6788,(R u1 Z11 1)⟩,⟨Z959,Z4294,Z7463,Z959⟩,⟨(R (R Z1545 u14 14) u26 26),Z4947,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z5464,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z3581,Z6878,Z178⟩,⟨Z1063,Z4536,(R Z7588 u94 94),Z1063⟩,⟨Z1742,Z5036,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z5567 u87 87),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3773,(R (R Z7006 u70 70) u94 94),(R Z404 u80 80)⟩,⟨Z1201,(R Z4744 u8 8),(R (R Z7704 u64 64) u94 94),Z1201⟩,⟨(R u109 Z1931 109),Z5267,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z5740 u124 124),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4015 u8 8),(R Z7166 u64 64),(R u45 Z634 45)⟩,⟨Z1394,(R Z4850 u8 8),Z7804,Z1394⟩,⟨Z2203,Z5368,Z2203,Z2203⟩,⟨(R Z3047 u124 124),(R (R Z5837 u102 102) u126 126),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z6808,(R u65 Z32 65)⟩,⟨Z994,Z4336,(R Z7482 u64 64),Z994⟩,⟨Z1587,(R Z4968 u87 87),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5483 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R (R Z6908 u70 70) u94 94),(R u1 Z195 1)⟩,⟨Z1098,(R Z4580 u124 124),(R Z7629 u64 64),Z1098⟩,⟨(R Z1782 u102 102),Z5197,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2602 113),Z5658,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3842,(R Z7031 u70 70),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4781 u8 8) u124 124),(R (R Z7740 u64 64) u94 94),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2018,(R Z5286 u102 102),Z2018,Z2018⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z5765 u102 102) u124 124),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R Z4046 u8 8),Z7274,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨Z1423,(R Z4869 u8 8),(R Z7829 u64 64),Z1423⟩,⟨(R u107 Z2228 107),(R Z5390 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3151 109),(R Z5868 u126 126),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z6833,(R u65 Z70 65)⟩,⟨Z1010,(R Z4380 u87 87),(R Z7522 u94 94),Z1010⟩,⟨(R Z1619 u87 87),(R Z5000 u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2491 49),(R Z5508 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3674,(R Z6951 u70 70),(R (R Z271 u8 8) u14 14)⟩,⟨Z1114,(R (R Z4638 u102 102) u124 124),(R Z7657 u94 94),Z1114⟩,⟨Z1847,Z5215,Z1847,Z1847⟩,⟨Z2652,(R (R Z5684 u102 102) u124 124),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z528 43),Z3876,Z7091,(R u43 Z528 43)⟩,⟨(R u90 Z1290 90),(R (R Z4799 u8 8) u87 87),(R Z7762 u64 64),(R u90 Z1290 90)⟩,⟨Z2054,(R Z5311 u124 124),Z2054,Z2054⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z5790 u102 102),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4092 u102 102),(R Z7414 u94 94),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u90 Z1453 90),(R Z4889 u8 8),(R Z7850 u64 64),(R u90 Z1453 90)⟩,⟨(R u43 Z2245 43),(R (R Z5415 u124 124) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3241,(R Z6586 u94 94),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,Z6858,(R u65 Z130 65)⟩,⟨Z1031,Z4474,Z7553,Z1031⟩,⟨Z1656,(R Z5018 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2515 113),(R (R Z5540 u87 87) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3719,(R Z6975 u70 70),Z335⟩,⟨Z1153,(R Z4704 u126 126),Z7674,Z1153⟩,⟨Z1877,Z5247,Z1877,Z1877⟩,⟨(R u113 Z2714 113),(R Z5714 u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z3974 u8 8),(R Z7140 u94 94),(R u16 Z576 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4818 u8 8) u87 87) u102 102),(R Z7784 u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2102,(R Z5330 u87 87),Z2102,Z2102⟩,⟨(R Z2971 u26 26),(R Z5815 u124 124),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z908 u26 26),Z4218,(R Z7443 u64 64),(R Z908 u26 26)⟩,⟨Z1492,Z4928,Z1492,Z1492⟩,⟨(R u45 Z2300 45),(R Z5446 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,(R (R Z6730 u64 64) u70 70),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z6793,(R u65 Z20 65)⟩,⟨Z971,(R Z4306 u126 126),Z7468,Z971⟩,⟨Z1575,Z4954,Z1575,Z1575⟩,⟨Z2329,Z5468,Z2329,Z2329⟩⟩,⟨⟨Z183,Z3589,(R Z6883 u64 64),Z183⟩,⟨Z1068,Z4554,(R Z7597 u94 94),Z1068⟩,⟨Z1746,(R Z5044 u124 124),Z1746,Z1746⟩,⟨(R u113 Z2552 113),(R (R Z5574 u87 87) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z429,Z3797,(R Z7012 u70 70),Z429⟩,⟨(R u56 Z1208 56),(R (R Z4749 u8 8) u126 126),(R Z7722 u64 64),(R u56 Z1208 56)⟩,⟨Z1955,Z5271,Z1955,Z1955⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z5745 u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4020 u8 8) u102 102),(R Z7171 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1403,(R (R Z4856 u8 8) u124 124),Z7813,Z1403⟩,⟨(R u43 Z2210 43),Z5373,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3075 u64 64),Z5846,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z6813,(R u1 Z38 1)⟩,⟨Z998,Z4348,(R Z7487 u64 64),Z998⟩,⟨Z1591,(R Z4974 u87 87),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5488,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R Z6934 u70 70),(R u1 Z206 1)⟩,⟨Z1102,Z4596,Z7644,Z1102⟩,⟨(R u43 Z1804 43),Z5201,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2613 113),Z5665,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3854,(R (R Z7036 u64 64) u70 70),(R u78 Z492 78)⟩,⟨Z1254,(R (R Z4785 u8 8) u87 87),Z7745,Z1254⟩,⟨Z2025,(R Z5291 u102 102),Z2025,Z2025⟩,⟨(R Z2839 u87 87),Z5769,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z750,Z4062,Z7399,Z750⟩,⟨Z1433,(R (R Z4874 u8 8) u126 126),(R Z7836 u64 64),Z1433⟩,⟨(R u107 Z2233 107),(R (R Z5395 u102 102) u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3177,Z6008,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z6842,(R u1 Z91 1)⟩,⟨Z1019,(R (R Z4392 u87 87) u102 102),Z7527,Z1019⟩,⟨(R Z1624 u87 87),(R Z5004 u102 102),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2499 49),(R (R Z5524 u87 87) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z315,Z3682,(R (R Z6958 u64 64) u70 70),Z315⟩,⟨Z1125,(R Z4646 u102 102),Z7662,Z1125⟩,⟨Z1856,(R Z5220 u126 126),Z1856,Z1856⟩,⟨(R (R Z2676 u120 120) u124 124),Z5693,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z3880,(R Z7109 u94 94),(R u107 Z545 107)⟩,⟨(R u90 Z1335 90),(R Z4804 u8 8),Z7766,(R u90 Z1335 90)⟩,⟨(R u56 Z2061 56),Z5316,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2893,(R Z5795 u102 102),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4112 u124 124),(R Z7422 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1467,(R (R Z4895 u8 8) u124 124),Z1467,Z1467⟩,⟨(R u43 Z2249 43),(R Z5420 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,Z6613,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3546,Z6863,Z161⟩,⟨Z1035,(R Z4484 u102 102),(R Z7560 u64 64),Z1035⟩,⟨(R (R Z1672 u80 80) u94 94),Z5022,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2519 113),(R Z5546 u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3737,(R Z6980 u70 70),(R Z349 u87 87)⟩,⟨Z1157,(R (R Z4724 u124 124) u126 126),Z7678,Z1157⟩,⟨Z1882,Z5253,Z1882,Z1882⟩,⟨(R u113 Z2725 113),Z5720,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z589,(R Z3983 u8 8),(R (R Z7144 u64 64) u94 94),Z589⟩,⟨Z1361,(R (R (R Z4824 u8 8) u87 87) u126 126),(R Z7788 u94 94),Z1361⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5338 u87 87) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2999,(R (R Z5820 u102 102) u124 124),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z924 90),Z4232,Z7448,(R u90 Z924 90)⟩,⟨(R Z1513 u94 94),Z4932,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),(R Z5451 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3321,(R Z6747 u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R Z6797 u94 94),(R u65 Z24 65)⟩,⟨(R Z985 u87 87),Z4322,(R Z7473 u64 64),(R Z985 u87 87)⟩,⟨Z1579,(R Z4958 u102 102),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z5473 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z187,Z3598,(R (R Z6892 u70 70) u94 94),Z187⟩,⟨(R Z1089 u87 87),Z4564,Z7608,(R Z1089 u87 87)⟩,⟨Z1754,(R Z5049 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2556 113),(R (R Z5579 u87 87) u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R Z7018 u70 70),(R u65 Z449 65)⟩,⟨(R u56 Z1216 56),(R (R Z4770 u8 8) u87 87),Z7728,(R u56 Z1216 56)⟩,⟨Z1964,Z5276,Z1964,Z1964⟩,⟨(R u56 Z2795 56),(R Z5753 u102 102),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4028 u8 8),Z7233,(R u109 Z660 109)⟩,⟨Z1410,(R (R Z4860 u8 8) u102 102),Z7820,Z1410⟩,⟨(R u43 Z2216 43),(R Z5379 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3108 45),(R Z5854 u124 124),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z6819,(R u1 Z42 1)⟩,⟨Z1002,(R Z4360 u124 124),(R Z7503 u94 94),Z1002⟩,⟨Z1602,Z4991,Z1602,Z1602⟩,⟨Z2475,Z5494,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z6940 u70 70),(R u65 Z232 65)⟩,⟨Z1106,(R Z4612 u124 124),Z7649,Z1106⟩,⟨(R u107 Z1819 107),(R Z5206 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R Z5670 u126 126),Z2626,Z2626⟩⟩,⟨⟨(R u90 Z501 90),Z3861,(R Z7073 u94 94),(R u90 Z501 90)⟩,⟨(R Z1276 u26 26),(R Z4790 u8 8),Z7750,(R Z1276 u26 26)⟩,⟨Z2044,Z5298,Z2044,Z2044⟩,⟨(R u56 Z2846 56),(R Z5777 u126 126),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z773 u80 80),Z4074,Z7404,(R Z773 u80 80)⟩,⟨(R u90 Z1440 90),(R (R Z4878 u8 8) u102 102),(R Z7841 u64 64),(R u90 Z1440 90)⟩,⟨(R u107 Z2237 107),(R Z5400 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3182 u64 64),(R Z6458 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R Z6848 u94 94),(R u65 Z115 65)⟩,⟨Z1023,(R Z4402 u87 87),(R Z7534 u94 94),Z1023⟩,⟨(R u16 Z1628 16),(R Z5009 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2507 113),(R (R Z5529 u87 87) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3688,(R Z6963 u70 70),(R Z322 u8 8)⟩,⟨(R Z1143 u94 94),(R Z4664 u124 124),(R Z7666 u64 64),(R Z1143 u94 94)⟩,⟨Z1863,(R Z5225 u87 87),Z1863,Z1863⟩,⟨Z2681,(R Z5700 u126 126),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),Z3884,Z7116,(R u107 Z554 107)⟩,⟨(R u90 Z1342 90),(R Z4808 u8 8),(R Z7772 u94 94),(R u90 Z1342 90)⟩,⟨Z2082,Z5320,Z2082,Z2082⟩,⟨Z2942,Z5802,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4192,Z7427,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1472,(R (R Z4902 u8 8) u124 124),Z1472,Z1472⟩,⟨(R u107 Z2269 107),(R Z5424 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z6716 u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z165,Z3553,Z6869,Z165⟩,⟨Z1040,Z4496,(R Z7565 u64 64),Z1040⟩,⟨Z1678,(R Z5027 u126 126),Z1678,Z1678⟩,⟨(R u49 Z2524 49),(R (R Z5556 u87 87) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z385,Z3759,(R Z6997 u70 70),Z385⟩,⟨Z1161,(R Z4735 u8 8),Z7683,Z1161⟩,⟨Z1886,Z5258,Z1886,Z1886⟩,⟨(R u56 Z2736 56),(R Z5726 u102 102),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z611,(R (R Z3995 u8 8) u87 87),Z7154,Z611⟩,⟨Z1381,(R Z4840 u8 8),(R Z7792 u94 94),Z1381⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5355 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),(R (R Z5825 u102 102) u124 124),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z936,(R Z4248 u126 126),(R Z7454 u94 94),Z936⟩,⟨(R Z1517 u94 94),Z4937,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),Z5455,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,Z6758,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,Z6785,(R u1 Z5 1)⟩,⟨Z954,(R Z4260 u87 87),(R (R Z7460 u64 64) u94 94),Z954⟩,⟨(R (R Z1540 u14 14) u26 26),Z4943,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),(R Z5461 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3575,Z6874,Z174⟩,⟨Z1051,(R Z4524 u102 102),(R Z7577 u64 64),Z1051⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5033 u102 102) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z5563 u87 87) u102 102) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3765,(R (R Z7003 u70 70) u94 94),(R (R Z401 u70 70) u80 80)⟩,⟨Z1167,(R Z4741 u8 8),Z7693,Z1167⟩,⟨(R u45 Z1892 45),Z5263,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2754,Z5732,Z2754,Z2754⟩⟩,⟨⟨(R Z616 u80 80),(R Z4008 u8 8),(R Z7162 u64 64),(R Z616 u80 80)⟩,⟨Z1387,(R (R Z4847 u8 8) u126 126),Z7798,Z1387⟩,⟨Z2178,Z5362,Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R Z5831 u102 102),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3405,Z6804,(R u65 Z29 65)⟩,⟨Z991,Z4330,Z7479,Z991⟩,⟨Z1584,(R Z4964 u126 126),Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5480,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z192,Z3614,(R Z6898 u70 70),Z192⟩,⟨Z1095,(R Z4577 u124 124),(R Z7622 u64 64),Z1095⟩,⟨(R Z1779 u102 102),Z5193,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),Z5653,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3829,(R Z7027 u70 70),(R (R Z480 u14 14) u26 26)⟩,⟨Z1241,(R (R Z4776 u8 8) u102 102),(R Z7736 u94 94),Z1241⟩,⟨Z2006,(R Z5283 u126 126),Z2006,Z2006⟩,⟨Z2827,(R Z5761 u102 102),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z4040 u8 8) u124 124),(R Z7261 u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1420,(R (R Z4866 u8 8) u126 126),(R Z7826 u64 64),Z1420⟩,⟨(R u43 Z2225 43),(R Z5387 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3145 109),(R Z5862 u126 126),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,Z6825,(R u65 Z64 65)⟩,⟨Z1007,(R Z4374 u87 87),(R Z7511 u64 64),Z1007⟩,⟨Z1611,Z4996,Z1611,Z1611⟩,⟨(R Z2485 u80 80),(R Z5501 u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3658,(R Z6947 u70 70),(R (R Z268 u8 8) u14 14)⟩,⟨Z1111,(R Z4626 u102 102),(R Z7654 u94 94),Z1111⟩,⟨Z1838,Z5212,Z1838,Z1838⟩,⟨(R u56 Z2646 56),(R Z5678 u126 126),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z512,Z3873,Z7078,Z512⟩,⟨(R u90 Z1284 90),(R (R Z4796 u8 8) u124 124),Z7759,(R u90 Z1284 90)⟩,⟨Z2050,(R Z5305 u126 126),Z2050,Z2050⟩,⟨(R u56 Z2856 56),(R (R Z5786 u124 124) u126 126),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4088,(R Z7410 u64 64),(R u16 Z784 16)⟩,⟨Z1447,(R (R Z4886 u8 8) u124 124),Z7846,Z1447⟩,⟨Z2242,(R Z5409 u124 124),Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z6553,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R (R Z6855 u64 64) u94 94),(R u65 Z126 65)⟩,⟨Z1028,(R (R Z4416 u87 87) u126 126),(R Z7545 u64 64),Z1028⟩,⟨(R u16 Z1639 16),Z5014,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2512 113),(R Z5536 u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z330,Z3713,(R Z6972 u70 70),Z330⟩,⟨Z1150,(R Z4688 u126 126),Z7671,Z1150⟩,⟨Z1874,(R (R Z5232 u87 87) u124 124),Z1874,Z1874⟩,⟨(R u113 Z2708 113),(R Z5709 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,(R Z3919 u87 87),(R Z7128 u94 94),Z565⟩,⟨(R u90 Z1353 90),(R (R Z4815 u8 8) u87 87),(R (R Z7781 u64 64) u94 94),(R u90 Z1353 90)⟩,⟨(R (R Z2099 u102 102) u120 120),Z5326,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨Z2963,(R Z5809 u126 126),Z2963,Z2963⟩⟩,⟨⟨(R Z905 u26 26),Z4208,(R Z7435 u94 94),(R Z905 u26 26)⟩,⟨Z1483,Z4925,Z1483,Z1483⟩,⟨(R u107 Z2277 107),(R Z5430 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6724 u70 70),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6789,(R u1 Z12 1)⟩,⟨Z960,Z4296,Z7464,Z960⟩,⟨Z1572,(R Z4949 u124 124),Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z5465 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z179,Z3582,Z6879,Z179⟩,⟨Z1064,(R Z4544 u124 124),Z7592,Z1064⟩,⟨Z1743,(R Z5039 u124 124),Z1743,Z1743⟩,⟨(R u113 Z2549 113),(R (R Z5569 u87 87) u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3774,(R (R Z7007 u70 70) u94 94),(R (R Z405 u70 70) u80 80)⟩,⟨Z1203,(R Z4745 u8 8),Z7708,Z1203⟩,⟨Z1944,Z5268,Z1944,Z1944⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z5741 u126 126),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4016 u8 8),Z7167,(R u45 Z637 45)⟩,⟨Z1395,(R (R Z4851 u8 8) u102 102),Z7808,Z1395⟩,⟨Z2204,(R Z5370 u124 124),Z2204,Z2204⟩,⟨Z3067,(R Z5840 u124 124),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z6809 u94 94),(R u65 Z34 65)⟩,⟨Z995,(R Z4338 u102 102),Z7483,Z995⟩,⟨Z1588,(R Z4969 u87 87),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5485 u102 102) u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,(R Z6913 u70 70),(R u1 Z199 1)⟩,⟨Z1099,(R Z4584 u126 126),(R Z7634 u94 94),Z1099⟩,⟨Z1784,Z5198,Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z5662,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3843,(R Z7032 u70 70),(R u78 Z486 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4782 u8 8) u126 126),Z7742,(R (R Z1251 u87 87) u120 120)⟩,⟨Z2020,(R Z5287 u102 102),Z2020,Z2020⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z5766 u102 102) u126 126),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z724,(R Z4047 u8 8),Z7283,Z724⟩,⟨Z1430,(R Z4870 u8 8),(R Z7832 u64 64),Z1430⟩,⟨(R u107 Z2229 107),(R Z5391 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3153 u126 126),Z6005,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z6834,(R u65 Z71 65)⟩,⟨Z1016,(R Z4384 u87 87),Z7523,Z1016⟩,⟨(R Z1620 u87 87),Z5001,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2492 49),(R Z5521 u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3675,(R Z6953 u70 70),(R Z272 u14 14)⟩,⟨Z1115,(R (R Z4640 u102 102) u124 124),(R Z7658 u94 94),Z1115⟩,⟨Z1849,Z5216,Z1849,Z1849⟩,⟨Z2664,(R (R Z5685 u102 102) u126 126),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z531 43),Z3877,(R Z7094 u64 64),(R u43 Z531 43)⟩,⟨Z1292,(R Z4801 u8 8),Z7763,Z1292⟩,⟨(R u56 Z2055 56),(R Z5312 u126 126),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z5791 u102 102),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4096,Z7415,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1456,(R (R Z4891 u8 8) u124 124),(R Z7851 u64 64),Z1456⟩,⟨(R u43 Z2246 43),(R Z5416 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3244,(R Z6588 u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z6859,Z139⟩,⟨Z1032,Z4476,(R Z7556 u64 64),Z1032⟩,⟨Z1658,(R Z5019 u126 126),Z1658,Z1658⟩,⟨(R u113 Z2516 113),(R Z5541 u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z341,Z3722,(R Z6976 u70 70),Z341⟩,⟨Z1154,Z4706,Z7675,Z1154⟩,⟨Z1879,Z5248,Z1879,Z1879⟩,⟨(R u113 Z2718 113),(R Z5715 u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z577 16),(R Z3975 u8 8),(R Z7141 u94 94),(R u16 Z577 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4820 u8 8) u87 87),(R Z7785 u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5334 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2972 u26 26),(R Z5816 u126 126),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u90 Z920 90),Z4220,(R Z7444 u94 94),(R u90 Z920 90)⟩,⟨Z1503,(R Z4929 u102 102),Z1503,Z1503⟩,⟨(R u45 Z2303 45),Z5447,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,Z6794,(R u65 Z21 65)⟩,⟨Z982,(R Z4308 u126 126),Z7469,Z982⟩,⟨Z1576,Z4955,Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R Z5470 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z184,Z3591,(R Z6886 u70 70),Z184⟩,⟨Z1076,Z4556,(R Z7599 u94 94),Z1076⟩,⟨Z1748,(R Z5045 u126 126),Z1748,Z1748⟩,⟨(R u113 Z2553 113),(R (R Z5575 u87 87) u126 126),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R Z7013 u70 70),(R u65 Z434 65)⟩,⟨(R u56 Z1210 56),(R Z4750 u8 8),Z7723,(R u56 Z1210 56)⟩,⟨Z1956,Z5272,Z1956,Z1956⟩,⟨Z2787,Z5746,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4023 u8 8),Z7217,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1407,(R (R Z4857 u8 8) u126 126),(R Z7814 u64 64),Z1407⟩,⟨(R u43 Z2212 43),(R Z5374 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3077 u64 64),(R (R Z5850 u124 124) u126 126),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z6814,(R u1 Z39 1)⟩,⟨Z999,Z4350,Z7493,Z999⟩,⟨Z1592,(R (R Z4976 u87 87) u124 124),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5491 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R Z6936 u70 70),(R u1 Z207 1)⟩,⟨Z1103,Z4600,Z7645,Z1103⟩,⟨Z1807,Z5202,Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z5666,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3858,(R Z7044 u94 94),(R u78 Z496 78)⟩,⟨Z1266,(R Z4787 u8 8),(R Z7747 u64 64),Z1266⟩,⟨Z2026,Z5292,Z2026,Z2026⟩,⟨(R u56 Z2841 56),(R Z5771 u124 124),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z764,Z4064,Z7401,Z764⟩,⟨(R Z1434 u26 26),(R Z4875 u8 8),Z7837,(R Z1434 u26 26)⟩,⟨(R u107 Z2234 107),(R Z5396 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3179 u64 64),(R Z6032 u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z6843,(R u1 Z92 1)⟩,⟨Z1020,(R Z4396 u87 87),(R Z7530 u64 64),Z1020⟩,⟨Z1625,Z5005,Z1625,Z1625⟩,⟨(R u49 Z2502 49),(R Z5525 u87 87),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z318,Z3683,(R Z6959 u70 70),Z318⟩,⟨Z1128,(R Z4648 u102 102),Z7663,Z1128⟩,⟨Z1858,Z5221,Z1858,Z1858⟩,⟨(R Z2677 u120 120),(R Z5696 u126 126),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3881,Z7110,(R u107 Z547 107)⟩,⟨(R u90 Z1336 90),(R (R Z4805 u8 8) u102 102),(R Z7767 u64 64),(R u90 Z1336 90)⟩,⟨(R u56 Z2063 56),Z5317,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u49 Z2895 49),Z5797,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4116 u126 126),Z7424,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1468,(R (R Z4896 u8 8) u126 126),Z1468,Z1468⟩,⟨(R u43 Z2250 43),(R Z5421 u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3260,(R Z6672 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3547,Z6864,(R Z162 u8 8)⟩,⟨Z1036,Z4488,Z7561,Z1036⟩,⟨(R (R Z1674 u80 80) u94 94),Z5023,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2520 113),(R (R Z5548 u87 87) u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3739,(R (R Z6981 u64 64) u70 70),(R Z350 u87 87)⟩,⟨Z1158,(R Z4728 u124 124),Z7679,Z1158⟩,⟨Z1883,(R Z5255 u124 124),Z1883,Z1883⟩,⟨(R u113 Z2726 113),(R Z5722 u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z593,(R Z3984 u8 8),Z7148,Z593⟩,⟨Z1362,(R (R Z4825 u8 8) u87 87),(R Z7789 u94 94),Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5339 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3002 43),(R (R Z5821 u102 102) u126 126),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u90 Z926 90),Z4236,Z7449,(R u90 Z926 90)⟩,⟨(R Z1514 u94 94),(R Z4934 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),(R Z5452 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3322,Z6751,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z6800,(R u65 Z25 65)⟩,⟨Z986,Z4324,Z7474,Z986⟩,⟨Z1580,Z4959,Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z5474,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z188,Z3599,(R Z6893 u70 70),Z188⟩,⟨(R Z1090 u87 87),Z4566,Z7613,(R Z1090 u87 87)⟩,⟨Z1755,Z5050,Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z5580 u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3823,(R (R Z7021 u64 64) u70 70),Z455⟩,⟨(R u56 Z1219 56),(R Z4772 u8 8),(R Z7729 u64 64),(R u56 Z1219 56)⟩,⟨Z1966,(R Z5277 u102 102),Z1966,Z1966⟩,⟨(R u56 Z2796 56),Z5755,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4031 u8 8),Z7234,(R u109 Z663 109)⟩,⟨Z1411,(R Z4861 u8 8),(R Z7822 u64 64),Z1411⟩,⟨(R u43 Z2217 43),(R Z5380 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3111 45),(R Z5855 u126 126),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z6820 u94 94),(R u1 Z43 1)⟩,⟨Z1003,(R Z4362 u126 126),Z7504,Z1003⟩,⟨Z1604,Z4992,Z1604,Z1604⟩,⟨Z2478,(R Z5496 u124 124),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z237 65),Z3652,(R Z6941 u70 70),(R u65 Z237 65)⟩,⟨Z1107,(R Z4616 u126 126),Z7650,Z1107⟩,⟨(R u107 Z1827 107),Z5207,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z5671,Z2628,Z2628⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3862,Z7074,(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1278 u26 26),(R (R Z4791 u8 8) u102 102),(R Z7753 u64 64),(R Z1278 u26 26)⟩,⟨Z2046,(R Z5300 u124 124),Z2046,Z2046⟩,⟨(R u56 Z2847 56),Z5778,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z774 u80 80),Z4076,Z7405,(R Z774 u80 80)⟩,⟨(R u90 Z1441 90),(R (R (R Z4880 u8 8) u102 102) u124 124),(R Z7842 u64 64),(R u90 Z1441 90)⟩,⟨(R u107 Z2238 107),Z5403,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3184 u64 64),(R Z6459 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R Z6849 u94 94),(R u65 Z116 65)⟩,⟨Z1024,(R Z4404 u87 87),(R Z7535 u94 94),Z1024⟩,⟨(R u16 Z1631 16),(R Z5010 u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),(R (R Z5530 u87 87) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R Z6965 u70 70),(R Z323 u8 8)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z4668 u126 126),Z7667,(R (R Z1145 u70 70) u94 94)⟩,⟨Z1864,(R (R Z5227 u87 87) u102 102),Z1864,Z1864⟩,⟨(R u49 Z2688 49),Z5701,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3885,(R Z7117 u64 64),(R u107 Z556 107)⟩,⟨(R u90 Z1343 90),(R (R Z4810 u8 8) u124 124),(R (R Z7775 u64 64) u94 94),(R u90 Z1343 90)⟩,⟨Z2084,Z5321,Z2084,Z2084⟩,⟨Z2946,(R Z5804 u124 124),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4194,Z7428,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1473,(R (R Z4903 u8 8) u126 126),Z1473,Z1473⟩,⟨(R u107 Z2270 107),(R Z5425 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3300,(R Z6718 u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3555,Z6870,(R Z166 u8 8)⟩,⟨Z1041,(R Z4504 u124 124),Z7568,Z1041⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5028,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z5557 u87 87) u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z3760,(R Z6998 u70 70),Z386⟩,⟨Z1163,(R Z4736 u8 8),(R Z7684 u64 64),Z1163⟩,⟨Z1887,Z5259,Z1887,Z1887⟩,⟨(R u56 Z2745 56),(R Z5727 u102 102),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3996 u8 8) u87 87),Z7155,(R Z612 u80 80)⟩,⟨Z1382,(R (R Z4841 u8 8) u102 102),(R (R Z7793 u64 64) u94 94),Z1382⟩,⟨Z2155,Z5357,Z2155,Z2155⟩,⟨(R u43 Z3018 43),(R (R Z5826 u102 102) u126 126),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z941,Z4252,(R Z7455 u94 94),Z941⟩,⟨Z1521,(R Z4938 u87 87),Z1521,Z1521⟩,⟨(R u109 Z2316 109),(R Z5456 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,Z6760,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z6786,(R u1 Z8 1)⟩,⟨Z957,Z4276,Z7461,Z957⟩,⟨(R Z1541 u26 26),(R Z4944 u102 102),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2323 109),(R Z5462 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3578,Z6875,Z176⟩,⟨Z1056,Z4528,(R Z7579 u94 94),Z1056⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5034 u102 102) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R (R Z5564 u87 87) u102 102) u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3769,(R (R Z7004 u70 70) u94 94),(R Z402 u70 70)⟩,⟨Z1168,(R Z4742 u8 8),(R Z7699 u94 94),Z1168⟩,⟨(R u45 Z1898 45),(R Z5265 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2759,(R Z5735 u124 124),Z2759,Z2759⟩⟩,⟨⟨(R Z617 u80 80),(R Z4011 u8 8),Z7163,(R Z617 u80 80)⟩,⟨Z1388,(R Z4848 u8 8),Z7800,Z1388⟩,⟨Z2201,Z5364,Z2201,Z2201⟩,⟨(R u107 Z3044 107),(R (R (R Z5835 u102 102) u124 124) u126 126),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R Z6805 u64 64),(R u65 Z30 65)⟩,⟨Z992,Z4331,Z7480,Z992⟩,⟨Z1585,Z4965,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5481 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z193,Z3615,(R (R Z6900 u64 64) u70 70),Z193⟩,⟨Z1096,(R Z4578 u124 124),Z7624,Z1096⟩,⟨(R Z1780 u102 102),(R Z5194 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2588 49),Z5654,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3830,(R Z7028 u70 70),(R Z483 u26 26)⟩,⟨Z1244,(R Z4778 u8 8),(R Z7737 u94 94),Z1244⟩,⟨Z2012,Z5284,Z2012,Z2012⟩,⟨Z2830,(R Z5762 u102 102),Z2830,Z2830⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R Z4043 u8 8) u126 126),(R (R Z7264 u64 64) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨Z1421,(R Z4867 u8 8),Z7827,Z1421⟩,⟨(R u107 Z2226 107),(R Z5388 u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3147 109),(R (R Z5866 u124 124) u126 126),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,Z6827,(R u65 Z65 65)⟩,⟨Z1008,(R Z4376 u87 87),Z7514,Z1008⟩,⟨Z1614,Z4997,Z1614,Z1614⟩,⟨(R Z2486 u80 80),(R (R Z5506 u124 124) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3671,(R Z6949 u70 70),(R (R Z269 u8 8) u14 14)⟩,⟨Z1112,(R Z4628 u102 102),(R Z7655 u94 94),Z1112⟩,⟨Z1840,Z5213,Z1840,Z1840⟩,⟨(R u56 Z2647 56),(R Z5681 u102 102),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3874,Z7079,(R u43 Z519 43)⟩,⟨(R u90 Z1286 90),(R (R Z4797 u8 8) u126 126),Z7760,(R u90 Z1286 90)⟩,⟨Z2051,Z5306,Z2051,Z2051⟩,⟨(R u56 Z2859 56),(R Z5787 u124 124),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4089 u102 102),Z7411,(R u16 Z787 16)⟩,⟨(R u90 Z1450 90),(R (R Z4887 u8 8) u126 126),(R Z7848 u64 64),(R u90 Z1450 90)⟩,⟨(R u43 Z2243 43),(R Z5410 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3236 u64 64),(R Z6565 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3525,Z6856,(R u65 Z127 65)⟩,⟨Z1029,(R Z4418 u87 87),Z7548,Z1029⟩,⟨(R u16 Z1642 16),Z5015,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2513 113),(R Z5537 u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3715,(R (R Z6973 u70 70) u94 94),Z331⟩,⟨Z1151,Z4692,(R Z7672 u64 64),Z1151⟩,⟨Z1875,(R (R Z5233 u87 87) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z5711,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z3962 u124 124),Z7132,(R u16 Z570 16)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4816 u8 8) u87 87),(R Z7782 u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2100 u120 120),(R Z5328 u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2968 u26 26),Z5810,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z906,Z4212,Z7439,Z906⟩,⟨Z1489,Z4926,Z1489,Z1489⟩,⟨(R Z2294 u124 124),Z5443,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z6725 u70 70),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z6790,(R u1 Z18 1)⟩,⟨Z962,(R Z4302 u124 124),Z7465,Z962⟩,⟨Z1573,(R Z4950 u126 126),Z1573,Z1573⟩,⟨(R u109 Z2327 109),Z5466,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z180,Z3585,(R Z6880 u64 64),Z180⟩,⟨Z1065,(R Z4548 u126 126),Z7593,Z1065⟩,⟨Z1744,(R Z5040 u126 126),Z1744,Z1744⟩,⟨(R u113 Z2550 113),(R (R Z5570 u87 87) u126 126),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3793,(R (R (R Z7008 u64 64) u70 70) u94 94),Z406⟩,⟨(R u56 Z1205 56),(R Z4746 u8 8),Z7718,(R u56 Z1205 56)⟩,⟨Z1949,(R Z5269 u102 102),Z1949,Z1949⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z5742,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4017 u8 8) u102 102),Z7168,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1397,(R Z4853 u8 8),Z7809,Z1397⟩,⟨Z2205,(R Z5371 u126 126),Z2205,Z2205⟩,⟨(R Z3073 u64 64),(R Z5841 u126 126),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z6811,Z35⟩,⟨Z996,(R Z4340 u102 102),Z7484,Z996⟩,⟨Z1589,(R (R Z4971 u87 87) u102 102),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5486 u102 102) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R Z6932 u70 70),(R u1 Z200 1)⟩,⟨Z1100,Z4588,Z7637,Z1100⟩,⟨(R u43 Z1789 43),Z5199,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),Z5663,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3847,(R (R Z7033 u64 64) u70 70),(R u90 Z488 90)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4783 u8 8),Z7743,(R (R Z1252 u87 87) u120 120)⟩,⟨Z2021,(R (R Z5289 u102 102) u124 124),Z2021,Z2021⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z5767 u102 102),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4048 u8 8),(R Z7286 u64 64),(R u16 Z729 16)⟩,⟨Z1431,(R Z4871 u8 8),Z7833,Z1431⟩,⟨(R u107 Z2230 107),(R Z5392 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3165,Z6006,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z6839 u94 94),Z88⟩,⟨Z1017,(R Z4388 u87 87),Z7524,Z1017⟩,⟨(R Z1622 u87 87),Z5002,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2495 49),(R Z5522 u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3677,(R Z6955 u70 70),(R (R Z273 u8 8) u14 14)⟩,⟨Z1117,(R (R Z4642 u102 102) u126 126),(R (R Z7659 u64 64) u94 94),Z1117⟩,⟨Z1850,Z5217,Z1850,Z1850⟩,⟨Z2670,(R Z5686 u102 102),Z2670,Z2670⟩⟩,⟨⟨(R u43 Z532 43),Z3878,Z7102,(R u43 Z532 43)⟩,⟨Z1299,(R Z4802 u8 8),Z7764,Z1299⟩,⟨(R u56 Z2057 56),(R Z5313 u87 87),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z5793 u102 102) u124 124),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z830,Z4100,Z7418,Z830⟩,⟨(R Z1464 u124 124),(R (R Z4892 u8 8) u126 126),(R Z7852 u64 64),(R Z1464 u124 124)⟩,⟨(R u43 Z2247 43),(R Z5417 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3246,(R (R Z6598 u64 64) u94 94),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3543,Z6860,Z141⟩,⟨Z1033,Z4478,Z7557,Z1033⟩,⟨Z1660,Z5020,Z1660,Z1660⟩,⟨(R u113 Z2517 113),(R (R Z5543 u87 87) u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,Z3733,(R Z6978 u70 70),Z344⟩,⟨Z1155,Z4708,Z7676,Z1155⟩,⟨Z1880,Z5249,Z1880,Z1880⟩,⟨(R u113 Z2719 113),Z5716,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z579,(R Z3976 u8 8),(R Z7142 u94 94),Z579⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4821 u8 8) u87 87),(R (R Z7786 u64 64) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5335 u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u90 Z2992 90),(R Z5817 u102 102),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z921,(R Z4224 u102 102),Z7446,Z921⟩,⟨Z1506,Z4930,Z1506,Z1506⟩,⟨(R u45 Z2306 45),Z5448,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,Z6736,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6795,(R u65 Z22 65)⟩,⟨(R Z983 u87 87),(R Z4314 u87 87),Z7470,(R Z983 u87 87)⟩,⟨Z1577,Z4956,Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z5471 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3594,(R Z6887 u70 70),Z185⟩,⟨Z1077,(R Z4557 u102 102),(R Z7601 u94 94),Z1077⟩,⟨Z1749,Z5046,Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5576 u87 87),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R (R Z7015 u64 64) u70 70),(R u65 Z437 65)⟩,⟨Z1212,(R Z4768 u8 8),Z7724,Z1212⟩,⟨Z1959,(R Z5274 u124 124),Z1959,Z1959⟩,⟨(R u56 Z2790 56),(R (R Z5750 u124 124) u126 126),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4024 u8 8),(R Z7229 u94 94),(R u109 Z657 109)⟩,⟨Z1408,(R Z4858 u8 8),Z7818,Z1408⟩,⟨(R u43 Z2213 43),Z5376,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3078 u64 64),(R Z5851 u124 124),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,(R Z6817 u64 64),(R u1 Z40 1)⟩,⟨Z1000,Z4352,Z7496,Z1000⟩,⟨Z1599,(R (R Z4977 u87 87) u126 126),Z1599,Z1599⟩,⟨Z2435,(R Z5492 u126 126),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R (R Z6937 u70 70) u94 94),(R u1 Z213 1)⟩,⟨Z1104,Z4602,Z7647,Z1104⟩,⟨(R u107 Z1815 107),Z5203,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z5667,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3859,Z7047,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1267,(R Z4788 u8 8),Z7748,Z1267⟩,⟨Z2032,(R Z5295 u124 124),Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z5774,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z767,(R Z4066 u87 87),(R Z7402 u94 94),Z767⟩,⟨(R Z1435 u26 26),(R (R Z4876 u8 8) u102 102),Z7838,(R Z1435 u26 26)⟩,⟨(R u107 Z2235 107),Z5397,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3180 u64 64),Z6304,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z6844,(R u1 Z100 1)⟩,⟨Z1021,(R Z4398 u87 87),(R Z7531 u94 94),Z1021⟩,⟨Z1626,Z5006,Z1626,Z1626⟩,⟨(R u49 Z2505 49),(R Z5526 u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3684,(R Z6961 u70 70),Z320⟩,⟨Z1134,Z4652,Z7664,Z1134⟩,⟨Z1859,(R Z5223 u87 87),Z1859,Z1859⟩,⟨(R (R Z2679 u120 120) u124 124),Z5697,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u107 Z548 107),Z3882,Z7111,(R u107 Z548 107)⟩,⟨(R u90 Z1337 90),(R Z4806 u8 8),(R Z7768 u64 64),(R u90 Z1337 90)⟩,⟨(R u56 Z2066 56),Z5318,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R Z5799 u124 124),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4120,(R Z7425 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1469,(R Z4897 u8 8),Z1469,Z1469⟩,⟨(R u43 Z2251 43),(R Z5422 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,Z6677,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3550,Z6865,(R Z163 u8 8)⟩,⟨Z1037,Z4492,Z7562,Z1037⟩,⟨(R (R Z1675 u80 80) u94 94),Z5024,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2521 113),(R Z5550 u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3756,(R (R Z6992 u70 70) u94 94),(R Z351 u87 87)⟩,⟨Z1159,(R Z4732 u126 126),(R Z7681 u64 64),Z1159⟩,⟨Z1884,(R Z5256 u126 126),Z1884,Z1884⟩,⟨Z2731,(R Z5723 u126 126),Z2731,Z2731⟩⟩,⟨⟨Z599,(R Z3986 u8 8),Z7149,Z599⟩,⟨Z1365,(R Z4838 u8 8),(R (R Z7790 u64 64) u94 94),Z1365⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5353,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),(R Z5822 u102 102),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4244 u124 124),(R Z7452 u64 64),(R u90 Z927 90)⟩,⟨(R Z1515 u94 94),(R Z4935 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),Z5453,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,Z6752,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,Z6801,(R u65 Z26 65)⟩,⟨(R Z988 u87 87),Z4326,Z7475,(R Z988 u87 87)⟩,⟨Z1581,Z4960,Z1581,Z1581⟩,⟨(R u45 Z2337 45),Z5475,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3601,(R Z6894 u70 70),Z189⟩,⟨(R Z1091 u87 87),Z4568,(R Z7617 u64 64),(R Z1091 u87 87)⟩,⟨Z1756,(R (R Z5054 u124 124) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R (R (R Z5584 u87 87) u124 124) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3826,(R Z7022 u70 70),Z459⟩,⟨(R Z1222 u8 8),(R Z4773 u8 8),(R Z7733 u94 94),(R Z1222 u8 8)⟩,⟨Z1967,Z5279,Z1967,Z1967⟩,⟨(R u56 Z2797 56),Z5756,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4032 u8 8),(R Z7248 u94 94),(R u109 Z664 109)⟩,⟨Z1413,(R Z4862 u8 8),Z7823,Z1413⟩,⟨(R u43 Z2222 43),(R Z5382 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3115 45),Z5856,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,Z6822,(R u1 Z44 1)⟩,⟨Z1004,(R Z4364 u126 126),Z7506,Z1004⟩,⟨Z1605,Z4993,Z1605,Z1605⟩,⟨Z2482,(R Z5497 u126 126),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R Z6942 u70 70),(R u65 Z239 65)⟩,⟨Z1108,Z4618,(R Z7651 u64 64),Z1108⟩,⟨(R u107 Z1828 107),(R Z5208 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2634 56),(R Z5672 u102 102),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨(R u78 Z503 78),Z3863,Z7075,(R u78 Z503 78)⟩,⟨(R Z1279 u26 26),(R Z4792 u8 8),Z7754,(R Z1279 u26 26)⟩,⟨Z2047,(R Z5301 u126 126),Z2047,Z2047⟩,⟨(R u56 Z2850 56),(R Z5780 u124 124),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z775 u80 80),Z4080,Z7406,(R Z775 u80 80)⟩,⟨(R u90 Z1442 90),(R (R (R Z4881 u8 8) u102 102) u126 126),Z7843,(R u90 Z1442 90)⟩,⟨(R u107 Z2239 107),(R Z5405 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3211,Z6465,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z6850 u94 94),(R u65 Z117 65)⟩,⟨Z1025,(R (R Z4410 u87 87) u124 124),(R (R Z7538 u64 64) u94 94),Z1025⟩,⟨(R u16 Z1633 16),Z5011,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2509 113),(R Z5531 u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3708,(R Z6966 u70 70),(R Z324 u8 8)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4672,Z7668,(R (R Z1146 u70 70) u94 94)⟩,⟨Z1866,(R Z5228 u87 87),Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R (R Z5705 u124 124) u126 126),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R Z7119 u94 94),(R u107 Z557 107)⟩,⟨(R u90 Z1347 90),(R (R Z4811 u8 8) u126 126),(R Z7776 u94 94),(R u90 Z1347 90)⟩,⟨Z2093,Z5322,Z2093,Z2093⟩,⟨Z2952,(R Z5805 u126 126),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4196,Z7429,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1474,Z4921,Z1474,Z1474⟩,⟨(R u107 Z2272 107),(R Z5426 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z6719 u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3557,Z6871,(R Z167 u8 8)⟩,⟨Z1042,Z4512,(R Z7569 u94 94),Z1042⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5029 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z5559 u87 87) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3761,(R (R Z7000 u64 64) u70 70),Z389⟩,⟨Z1164,(R (R Z4737 u8 8) u87 87),(R Z7686 u64 64),Z1164⟩,⟨Z1888,(R Z5260 u102 102),Z1888,Z1888⟩,⟨(R u56 Z2748 56),(R (R Z5729 u102 102) u124 124),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4003 u8 8),(R Z7157 u64 64),(R Z613 u80 80)⟩,⟨Z1383,(R Z4843 u8 8),(R (R Z7795 u64 64) u94 94),Z1383⟩,⟨Z2175,Z5358,Z2175,Z2175⟩,⟨(R u43 Z3019 43),(R Z5827 u102 102),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z944,Z4254,(R Z7456 u94 94),Z944⟩,⟨Z1523,Z4940,Z1523,Z1523⟩,⟨(R u109 Z2317 109),Z5457,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z6779,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37278 ok37278)
