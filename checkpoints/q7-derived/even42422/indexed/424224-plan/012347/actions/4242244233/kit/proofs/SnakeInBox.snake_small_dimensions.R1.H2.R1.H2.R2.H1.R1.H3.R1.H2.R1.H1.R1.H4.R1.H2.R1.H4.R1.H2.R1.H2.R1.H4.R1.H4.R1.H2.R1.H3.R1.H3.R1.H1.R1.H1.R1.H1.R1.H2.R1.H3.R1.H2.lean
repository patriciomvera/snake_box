import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27050 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202023) (lf 3589) (lf 3589)) (node (lf 12392635386500) (lf 25809679384) (lf 12392635386500) (lf 12392635386500)) (node (lf 20748875) (lf 28369779760) (lf 20748875) (lf 20748875)) (node (lf 8742248285587656) (lf 8600957656027216) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 4758337233298133508) (lf 212315) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16241060825228) (lf 24204309556) (lf 16241060825228) (lf 16241060825228)) (node (lf 13040392721) (lf 7329637663262728) (lf 13040392721) (lf 13040392721)) (lf 15195757105)) (node (node (lf 27821153927) (lf 26222862352) (lf 27821153927) (lf 27821153927)) (node (lf 32930876053) (lf 28504533050) (lf 32930876053) (lf 32930876053)) (node (lf 23374361) (lf 19879981076) (lf 23374361) (lf 23374361)) (lf 8883330578753716)) (node (node (lf 7471476828873860) (lf 32263430240) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 99006) (lf 16383591111688) (lf 99006) (lf 99006)) (node (lf 124611) (lf 67137584) (lf 124611) (lf 124611)) (lf 13449173378055230))) (node (node (node (lf 68101) (lf 199987) (lf 68101) (lf 68101)) (node (lf 48057991) (lf 14588955371544) (lf 48057991) (lf 48057991)) (node (lf 10891856397) (lf 16795918985266) (lf 10891856397) (lf 10891856397)) (lf 121453)) (node (node (lf 5921439234722948) (lf 207209) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31993713806) (lf 33873287292) (lf 31993713806) (lf 31993713806)) (node (lf 16520780028104) (lf 16236078462984) (lf 16520780028104) (lf 16520780028104)) (lf 34557254377)) (node (node (lf 6581132809) (lf 14182424550424) (lf 6581132809) (lf 6581132809)) (node (lf 5588619561984085014) (lf 17344202078280) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63059) (lf 22027460644) (lf 63059) (lf 63059)) (lf 8953906156129462)) (node (node (lf 7656975881) (lf 12530067991568) (lf 7656975881) (lf 7656975881)) (node (lf 28642218693) (lf 14519711049742) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 16791473516594) (lf 64346853) (lf 64346853)) (lf 34560930545))) (node (node (node (lf 51714693) (lf 208189) (lf 51714693) (lf 51714693)) (node (lf 6587435529) (lf 16515803963432) (lf 6587435529) (lf 6587435529)) (node (lf 8318658068973708) (lf 31730751548) (lf 8318658068973708) (lf 8318658068973708)) (lf 34019330733)) (node (node (lf 40705675) (lf 199029) (lf 40705675) (lf 40705675)) (node (lf 24609384083) (lf 17068247281716) (lf 24609384083) (lf 24609384083)) (node (lf 6128983214411523140) (lf 10189285632012) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 8813030826419378)) (node (node (lf 28089588361) (lf 26222881846) (lf 28089588361) (lf 28089588361)) (node (lf 7664325145) (lf 17483251645524) (lf 7664325145) (lf 7664325145)) (node (lf 32817757) (lf 16239836559396) (lf 32817757) (lf 32817757)) (lf 17144231350488)) (node (node (lf 16004629) (lf 14182019800080) (lf 16004629) (lf 16004629)) (node (lf 52792967) (lf 14526155098132) (lf 52792967) (lf 52792967)) (node (lf 62770887) (lf 16245742149688) (lf 62770887) (lf 62770887)) (lf 205711))) (node (node (node (lf 43851399) (lf 212301) (lf 43851399) (lf 43851399)) (node (lf 31182899336) (lf 13769709228072) (lf 31182899336) (lf 31182899336)) (node (lf 16383207115918) (lf 16386402865235) (lf 16383207115918) (lf 16383207115918)) (lf 63299307)) (node (node (lf 11839114384516) (lf 215421) (lf 11839114384516) (lf 11839114384516)) (node (lf 7126927893) (lf 17068247806006) (lf 7126927893) (lf 7126927893)) (node (lf 6165082517612825622) (lf 19074670606) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34021435093)) (node (node (lf 22293011) (lf 33337213048) (lf 22293011) (lf 22293011)) (node (lf 16793237045) (lf 8951426453121100) (lf 16793237045) (lf 16793237045)) (node (lf 52837) (lf 14315952306214) (lf 52837) (lf 52837)) (lf 16807942717)) (node (node (lf 18979) (lf 7189177199251480) (lf 18979) (lf 18979)) (node (lf 28104298121) (lf 16246160021542) (lf 28104298121) (lf 28104298121)) (node (lf 6489413298764681256) (lf 16245742149692) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 205077)))) (node (node (node (node (lf 9739) (lf 197931) (lf 9739) (lf 9739)) (node (lf 15692245060228) (lf 13769705033752) (lf 15692245060228) (lf 15692245060228)) (node (lf 54368971) (lf 31730751536) (lf 54368971) (lf 54368971)) (node (lf 8742248285573288) (lf 8390129521055848) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 22722974343) (lf 211297) (lf 22722974343) (lf 22722974343)) (node (lf 50157223) (lf 17066634571828) (lf 50157223) (lf 50157223)) (node (lf 15187874321) (lf 7330049980126216) (lf 15187874321) (lf 15187874321)) (lf 15195230801)) (node (node (lf 73355) (lf 26210254864) (lf 73355) (lf 73355)) (node (lf 32796657812) (lf 33873262650) (lf 32796657812) (lf 32796657812)) (node (lf 31765065) (lf 16237689075732) (lf 31765065) (lf 31765065)) (lf 33354359)) (node (node (lf 14430743) (lf 17488621141116) (lf 14430743) (lf 14430743)) (node (lf 131265) (lf 14522126453772) (lf 131265) (lf 131265)) (node (lf 27576901) (lf 31703726128) (lf 27576901) (lf 27576901)) (lf 34560929519))) (node (node (node (lf 18092549) (lf 219445) (lf 18092549) (lf 18092549)) (node (lf 86569) (lf 17062862831640) (lf 86569) (lf 86569)) (node (lf 5984585725245949964) (lf 28374507576) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 12815647313021004)) (node (node (lf 7048439728771718) (lf 203117) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 40831574568) (lf 17349565544560) (lf 40831574568) (lf 40831574568)) (node (lf 16520779501712) (lf 7331836686534664) (lf 16520779501712) (lf 16520779501712)) (lf 17624595028200)) (node (node (lf 4463113) (lf 17068642594840) (lf 4463113) (lf 4463113)) (node (lf 33201942183) (lf 27430797388) (lf 33201942183) (lf 33201942183)) (node (lf 113355) (lf 12254093272100) (lf 113355) (lf 113355)) (lf 13237654830239800)) (node (node (lf 14955017) (lf 17477870353424) (lf 14955017) (lf 14955017)) (node (lf 28641168005) (lf 28357193742) (lf 28641168005) (lf 28641168005)) (node (lf 64342693) (lf 16791473518642) (lf 64342693) (lf 64342693)) (lf 34560406209))) (node (node (node (lf 6907426824589445) (lf 198981) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14103628297) (lf 13218342791208) (lf 14103628297) (lf 14103628297)) (node (lf 14918915655) (lf 67216956) (lf 14918915655) (lf 14918915655)) (lf 8882986311862444)) (node (node (lf 72205) (lf 203659) (lf 72205) (lf 72205)) (node (lf 32528492723) (lf 8880229853466676) (lf 32528492723) (lf 32528492723)) (node (lf 32941386437) (lf 11426239368204) (lf 32941386437) (lf 32941386437)) (lf 16807945813)) (node (node (lf 27955371148) (lf 50366010) (lf 27955371148) (lf 27955371148)) (node (lf 10981448363298840) (lf 34141699168) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 47701) (lf 8601226628356132) (lf 47701) (lf 47701)) (lf 33356411)) (node (node (lf 16001549) (lf 17068237844496) (lf 16001549) (lf 16001549)) (node (lf 14112034313) (lf 16795911120916) (lf 14112034313) (lf 14112034313)) (node (lf 8671741968485542) (lf 34420609080) (lf 8671741968485542) (lf 8671741968485542)) (lf 220075))) (node (node (node (lf 6977933276680327) (lf 218447) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 20492646372898) (lf 25813893160) (lf 20492646372898) (lf 20492646372898)) (node (lf 13040393805) (lf 34421712492) (lf 13040393805) (lf 13040393805)) (lf 34288819919)) (node (node (lf 14041895736452) (lf 210303) (lf 14041895736452) (lf 14041895736452)) (node (lf 15719494197) (lf 7473130105772086) (lf 15719494197) (lf 15719494197)) (node (lf 111255) (lf 16374323247118) (lf 111255) (lf 111255)) (lf 34022484661)) (node (node (lf 22309397) (lf 26894712904) (lf 22309397) (lf 22309397)) (node (lf 97855) (lf 8883536441438320) (lf 97855) (lf 97855)) (node (lf 58983) (lf 34403285030) (lf 58983) (lf 58983)) (lf 34560407285)) (node (node (lf 84517) (lf 6415945641256984) (lf 84517) (lf 84517)) (node (lf 31329718981) (lf 28364533802) (lf 31329718981) (lf 31329718981)) (node (lf 33481412297) (lf 16386402865212) (lf 33481412297) (lf 33481412297)) (lf 212253)))) (node (node (node (node (lf 75397) (lf 207147) (lf 75397) (lf 75397)) (node (lf 10347921624810502) (lf 25809698840) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 54367883) (lf 23912542258) (lf 54367883) (lf 54367883)) (lf 28628523)) (node (node (lf 22720877189) (lf 218465) (lf 22720877189) (lf 22720877189)) (node (lf 62750379) (lf 50419770) (lf 62750379) (lf 62750379)) (node (lf 28105874065) (lf 12250336224264) (lf 28105874065) (lf 28105874065)) (lf 12955629021876304)) (node (node (lf 54337159) (lf 17480957361168) (lf 54337159) (lf 54337159)) (node (lf 15986880051) (lf 33855422522) (lf 15986880051) (lf 15986880051)) (node (lf 65385173) (lf 17623363407892) (lf 65385173) (lf 65385173)) (lf 66974455)) (node (node (lf 40185479) (lf 8876926486720528) (lf 40185479) (lf 40185479)) (node (lf 102083) (lf 28356669452) (lf 102083) (lf 102083)) (node (lf 28625445) (lf 16245742149680) (lf 28625445) (lf 28625445)) (lf 17626477227246))) (node (node (node (lf 18098693) (lf 205113) (lf 18098693) (lf 18098693)) (node (lf 14103629349) (lf 12530074283048) (lf 14103629349) (lf 14103629349)) (node (lf 28105345677) (lf 32804497464) (lf 28105345677) (lf 28105345677)) (lf 34019333805)) (node (node (lf 11278859) (lf 203119) (lf 11278859) (lf 11278859)) (node (lf 20905766178832) (lf 14042952397876) (lf 20905766178832) (lf 20905766178832)) (node (lf 108227) (lf 8599298724896776) (lf 108227) (lf 108227)) (lf 17624594501840)) (node (node (lf 21242381) (lf 26222874664) (lf 21242381) (lf 21242381)) (node (lf 16929599868054) (lf 17482177903692) (lf 16929599868054) (lf 16929599868054)) (node (lf 128723) (lf 22027464740) (lf 128723) (lf 128723)) (lf 13237654558650424)) (node (node (lf 29031214228) (lf 8456638163871760) (lf 29031214228) (lf 29031214228)) (node (lf 7473132551373956) (lf 16795909548046) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 25517652024) (lf 27577895) (lf 27577895)) (lf 17695063011520))) (node (node (node (lf 6036999) (lf 206149) (lf 6036999) (lf 6036999)) (node (lf 14107824649) (lf 8878853853308968) (lf 14107824649) (lf 14107824649)) (node (lf 32132931271) (lf 15971289976900) (lf 32132931271) (lf 32132931271)) (lf 15195754063)) (node (node (lf 9434636550935556) (lf 215971) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 92725) (lf 24452822070) (lf 92725) (lf 92725)) (node (lf 8600134121530516) (lf 15961736378380) (lf 8600134121530516) (lf 8600134121530516)) (lf 16807938645)) (node (node (lf 13380115) (lf 26894762056) (lf 13380115) (lf 13380115)) (node (lf 8471737899) (lf 17350644529272) (lf 8471737899) (lf 8471737899)) (node (lf 58043085) (lf 14315952300070) (lf 58043085) (lf 58043085)) (lf 66976507)) (node (node (lf 49886358) (lf 7473262444452880) (lf 49886358) (lf 49886358)) (node (lf 14114132489) (lf 14522670142502) (lf 14114132489) (lf 14114132489)) (node (lf 16267921961) (lf 16380765699132) (lf 16267921961) (lf 16267921961)) (lf 206089))) (node (node (node (lf 9804456457) (lf 218453) (lf 9804456457) (lf 9804456457)) (node (lf 61692587) (lf 17480560999464) (lf 61692587) (lf 61692587)) (node (lf 15187877449) (lf 9638996088840) (lf 15187877449) (lf 15187877449)) (lf 66969323)) (node (node (lf 9505142734590982) (lf 217471) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8201194005) (lf 16517131452470) (lf 8201194005) (lf 8201194005)) (node (lf 126663) (lf 11289874155540) (lf 126663) (lf 126663)) (lf 34021427925)) (node (node (lf 28635900563) (lf 14596229081166) (lf 28635900563) (lf 28635900563)) (node (lf 50691767) (lf 14522125405192) (lf 50691767) (lf 50691767)) (node (lf 118501) (lf 16240641865770) (lf 118501) (lf 118501)) (lf 17626208790764)) (node (node (lf 5263726380768838660) (lf 8878851705825304) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 31329718921) (lf 14527771484202) (lf 31329718921) (lf 31329718921)) (node (lf 32407669449) (lf 34421659708) (lf 32407669449) (lf 32407669449)) (lf 198949)))) (node (node (node (node (lf 99975) (lf 203057) (lf 99975) (lf 99975)) (node (lf 48059047) (lf 17480556805144) (lf 48059047) (lf 48059047)) (node (lf 14651005515) (lf 14527773581362) (lf 14651005515) (lf 14651005515)) (lf 65920747)) (node (node (lf 22722978441) (lf 209251) (lf 22722978441) (lf 22722978441)) (node (lf 62738063) (lf 28504578132) (lf 62738063) (lf 62738063)) (node (lf 32401365705) (lf 34395418632) (lf 32401365705) (lf 32401365705)) (lf 32409246417)) (node (node (lf 4464141) (lf 25809667608) (lf 4464141) (lf 4464141)) (node (lf 15986880039) (lf 14595422988360) (lf 15986880039) (lf 15986880039)) (node (lf 65385113) (lf 7329778860313636) (lf 65385113) (lf 65385113)) (lf 64874167)) (node (node (lf 77447) (lf 11564224630800) (lf 77447) (lf 77447)) (node (lf 13578310213) (lf 15971275296780) (lf 13578310213) (lf 13578310213)) (node (lf 62247653) (lf 16386402865200) (lf 62247653) (lf 62247653)) (lf 17557085609150))) (node (node (node (lf 43324037) (lf 220475) (lf 43324037) (lf 43324037)) (node (lf 7661178377) (lf 14041902782504) (lf 7661178377) (lf 7661178377)) (node (lf 7754883078391948) (lf 28371355708) (lf 7754883078391948) (lf 7754883078391948)) (lf 32408717997)) (node (node (lf 37558923) (lf 215409) (lf 37558923) (lf 37558923)) (node (lf 5514450355327091730) (lf 14182029237300) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15726848581) (lf 9776970865676) (lf 15726848581) (lf 15726848581)) (lf 65923827)) (node (node (lf 21258769) (lf 51206240) (lf 21258769) (lf 21258769)) (node (lf 16255315509) (lf 28504539220) (lf 16255315509) (lf 16255315509)) (node (lf 128667) (lf 16789594468388) (lf 128667) (lf 128667)) (lf 34559349465)) (node (node (lf 79387) (lf 25807582224) (lf 79387) (lf 79387)) (node (lf 20746823) (lf 28358762516) (lf 20746823) (lf 20746823)) (node (lf 62771943) (lf 31703726136) (lf 62771943) (lf 62771943)) (lf 199555))) (node (node (node (lf 37556871) (lf 214345) (lf 37556871) (lf 37556871)) (node (lf 31317117577) (lf 25813873704) (lf 31317117577) (lf 31317117577)) (node (lf 32132402831) (lf 16246171031632) (lf 32132402831) (lf 32132402831)) (lf 12886153900119118)) (node (node (lf 23257750149) (lf 201607) (lf 23257750149) (lf 23257750149)) (node (lf 15718443571) (lf 14044590807094) (lf 15718443571) (lf 15718443571)) (node (lf 45639) (lf 17623361310732) (lf 45639) (lf 45639)) (lf 6705727163172169780)) (node (node (lf 47001235) (lf 50380835) (lf 47001235) (lf 47001235)) (node (lf 5660817894048289818) (lf 14595934693452) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 49759) (lf 14315952304166) (lf 49759) (lf 49759)) (lf 66975467)) (node (node (lf 12817) (lf 17336668045328) (lf 12817) (lf 12817)) (node (lf 5912387943877871624) (lf 28363487270) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267907625) (lf 16244131530812) (lf 16267907625) (lf 16267907625)) (lf 206093))) (node (node (node (lf 4758336132710927364) (lf 214359) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 31855040141) (lf 14041347037224) (lf 31855040141) (lf 31855040141)) (node (lf 15187877393) (lf 7328125834763272) (lf 15187877393) (lf 15187877393)) (lf 8953355324476622)) (node (node (lf 38084235) (lf 12388846814736) (lf 38084235) (lf 38084235)) (node (lf 5552520258781471764) (lf 8953347645694006) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 111193) (lf 19879976980) (lf 111193) (lf 111193)) (lf 8883537143515348)) (node (node (lf 28635900549) (lf 17345008171086) (lf 28635900549) (lf 28635900549)) (node (lf 97975) (lf 28355620872) (lf 97975) (lf 97975)) (node (lf 124647) (lf 15757360) (lf 124647) (lf 124647)) (lf 17626207213788)) (node (node (lf 24337795717) (lf 12527371054104) (lf 24337795717) (lf 24337795717)) (node (lf 8177644761352328) (lf 16795916888106) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 33483510473) (lf 17623375990852) (lf 33483510473) (lf 33483510473)) (lf 207141))))) (node (node (node (node (node (lf 5637) (lf 204071) (lf 5637) (lf 5637)) (node (lf 15692245061797) (lf 14588952212504) (lf 15692245061797) (lf 15692245061797)) (node (lf 28088907) (lf 28371355696) (lf 28088907) (lf 28088907)) (node (lf 8742248285587624) (lf 8390126299830352) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 20573393543) (lf 215387) (lf 20573393543) (lf 20573393543)) (node (lf 31720821900) (lf 25817077812) (lf 31720821900) (lf 31720821900)) (node (lf 15187876369) (lf 17614233421832) (lf 15187876369) (lf 15187876369)) (lf 15195755089)) (node (node (lf 74383) (lf 14044983498768) (lf 74383) (lf 74383)) (node (lf 24340154516) (lf 50380858) (lf 24340154516) (lf 24340154516)) (node (lf 25473609) (lf 16787446984724) (lf 25473609) (lf 25473609)) (lf 8883537139837108)) (node (node (lf 14592727393412) (lf 33337176160) (lf 14592727393412) (lf 14592727393412)) (node (lf 67207870) (lf 16795907975176) (lf 67207870) (lf 67207870)) (node (lf 16661580728514) (lf 26324531248) (lf 16661580728514) (lf 16661580728514)) (lf 6885977045520137278))) (node (node (node (lf 3412485) (lf 202035) (lf 3412485) (lf 3412485)) (node (lf 60649127) (lf 8458838260885528) (lf 60649127) (lf 60649127)) (node (lf 14651005453) (lf 21788728) (lf 14651005453) (lf 14651005453)) (lf 16806894157)) (node (node (lf 7047339141565572) (lf 209257) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31993711758) (lf 34141722750) (lf 31993711758) (lf 31993711758)) (node (lf 14390073069712) (lf 16373517940744) (lf 14390073069712) (lf 14390073069712)) (lf 32408720081)) (node (node (lf 12853775) (lf 14594741413912) (lf 12853775) (lf 12853775)) (node (lf 25683650215) (lf 17481641032776) (lf 25683650215) (lf 25683650215)) (node (lf 63051) (lf 14315683864612) (lf 63051) (lf 63051)) (lf 127609)) (node (node (lf 6564361) (lf 23123227664) (lf 6564361) (lf 6564361)) (node (lf 30789702341) (lf 14522663851022) (lf 30789702341) (lf 30789702341)) (node (lf 62245573) (lf 34406428722) (lf 62245573) (lf 62245573)) (lf 34560930497))) (node (node (node (lf 43330181) (lf 201023) (lf 43330181) (lf 43330181)) (node (lf 14105727525) (lf 17065559781416) (lf 14105727525) (lf 14105727525)) (node (lf 106063) (lf 31999188028) (lf 106063) (lf 106063)) (lf 31869737645)) (node (node (lf 44899979) (lf 205173) (lf 44899979) (lf 44899979)) (node (lf 32662973107) (lf 17343125190708) (lf 32662973107) (lf 32662973107)) (node (lf 6128138514200037396) (lf 8172963624921100) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 125557)) (node (node (lf 19498866824) (lf 14182432414774) (lf 19498866824) (lf 19498866824)) (node (lf 16255314473) (lf 32262643808) (lf 16255314473) (lf 16255314473)) (node (lf 49757) (lf 16377276037156) (lf 49757) (lf 49757)) (lf 17625670865112)) (node (node (lf 10765) (lf 14594336663568) (lf 10765) (lf 10765)) (node (lf 54365831) (lf 14527765717012) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 16383181627448) (lf 62770855) (lf 62770855)) (lf 206083))) (node (node (node (lf 52240007) (lf 210255) (lf 52240007) (lf 52240007)) (node (lf 87595) (lf 14044587137064) (lf 87595) (lf 87595)) (node (lf 16383071587470) (lf 16798746208360) (lf 16383071587470) (lf 16383071587470)) (lf 34288819943)) (node (node (lf 14038137640068) (lf 217469) (lf 14038137640068) (lf 14038137640068)) (node (lf 15717393957) (lf 17343125714998) (lf 15717393957) (lf 15717393957)) (node (lf 111315) (lf 34396987406) (lf 111315) (lf 111315)) (lf 34021435061)) (node (node (lf 13906453) (lf 33874083964) (lf 13906453) (lf 13906453)) (node (lf 32799291) (lf 14596203128910) (lf 32799291) (lf 32799291)) (node (lf 54885) (lf 15965226039334) (lf 54885) (lf 54885)) (lf 13378667733375068)) (node (node (lf 20003) (lf 7470652178059288) (lf 20003) (lf 20003)) (node (lf 31325523593) (lf 16795915839526) (lf 31325523593) (lf 31325523593)) (node (lf 33483510503) (lf 16383181627452) (lf 33483510503) (lf 33483510503)) (lf 206101)))) (node (node (node (node (lf 4650039322884967428) (lf 199979) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85543) (lf 14044582942744) (lf 85543) (lf 85543)) (node (lf 61709003) (lf 31999188016) (lf 61709003) (lf 61709003)) (node (lf 8742248285049000) (lf 17624190737512) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 27017941639) (lf 213345) (lf 27017941639) (lf 27017941639)) (node (lf 44912271) (lf 25817602102) (lf 44912271) (lf 44912271)) (node (lf 15192072721) (lf 18269364232) (lf 15192072721) (lf 15192072721)) (lf 15195230769)) (node (node (lf 54337163) (lf 16518884679696) (lf 54337163) (lf 54337163)) (node (lf 93751) (lf 34141699130) (lf 93751) (lf 93751)) (node (lf 23368217) (lf 16787446986772) (lf 23368217) (lf 23368217)) (lf 31780407)) (node (node (lf 14429703) (lf 13214578389008) (lf 14429703) (lf 14429703)) (node (lf 99907) (lf 14522663326732) (lf 99907) (lf 99907)) (node (lf 27576869) (lf 31972685872) (lf 27576869) (lf 27576869)) (lf 34560929471))) (node (node (node (lf 9705989) (lf 210231) (lf 9705989) (lf 9705989)) (node (lf 6587436581) (lf 17337741787160) (lf 6587436581) (lf 6587436581)) (node (lf 5984586550283113484) (lf 31193878584) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 34020383467)) (node (node (lf 7048439728771716) (lf 207213) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 20905766178832) (lf 13218614373428) (lf 20905766178832) (lf 20905766178832)) (node (lf 108115) (lf 8177086256685064) (lf 108115) (lf 108115)) (lf 16593399697616)) (node (node (lf 6581131785) (lf 17343520503832) (lf 6581131785) (lf 6581131785)) (node (lf 13081309170838) (lf 16520105222220) (lf 13081309170838) (lf 13081309170838)) (node (lf 128733) (lf 12254094320676) (lf 128733) (lf 128733)) (lf 13237654830231608)) (node (node (lf 5047131659050690568) (lf 6415944567515152) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 30791801541) (lf 28357195790) (lf 30791801541) (lf 30791801541)) (node (lf 60132005) (lf 34406430770) (lf 60132005) (lf 60132005)) (lf 34560402113))) (node (node (node (lf 69127) (lf 200005) (lf 69127) (lf 69127)) (node (lf 7663276553) (lf 7049266491058216) (lf 7663276553) (lf 7663276553)) (node (lf 6020685853485732934) (lf 67157564) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 8460567284127916)) (node (node (lf 20191755) (lf 211321) (lf 20191755) (lf 20191755)) (node (lf 16654588274322) (lf 7473129837336628) (lf 16654588274322) (lf 16654588274322)) (node (lf 32939281045) (lf 18805186572) (lf 32939281045) (lf 32939281045)) (lf 16808995413)) (node (node (lf 27955371144) (lf 51216442) (lf 27955371144) (lf 27955371144)) (node (lf 10985778093516840) (lf 17074692878448) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 32815693) (lf 17624978221092) (lf 32815693) (lf 32815693)) (lf 32831035)) (node (node (lf 9998691924977676) (lf 17343115753488) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 14114132549) (lf 34415126548) (lf 14114132549) (lf 14114132549)) (node (lf 119401) (lf 16799258171448) (lf 119401) (lf 119401)) (lf 198921))) (node (node (node (lf 70153) (lf 211285) (lf 70153) (lf 70153)) (node (lf 20492642436106) (lf 16518488317992) (lf 20492642436106) (lf 20492642436106)) (node (lf 15187877453) (lf 34423809652) (lf 15187877453) (lf 15187877453)) (lf 66970351)) (node (node (lf 14041896524420) (lf 211867) (lf 14041896524420) (lf 14041896524420)) (node (lf 7664323093) (lf 8458292531599414) (lf 7664323093) (lf 7664323093)) (node (lf 108231) (lf 34396993550) (lf 108231) (lf 108231)) (lf 33484557013)) (node (node (lf 4974933052512019460) (lf 14595960645708) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 17062196791) (lf 55361072) (lf 17062196791) (lf 17062196791)) (node (lf 52803) (lf 17623368126502) (lf 52803) (lf 52803)) (lf 34560407277)) (node (node (lf 10277415441155076) (lf 12389922138136) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 31325522569) (lf 28364535850) (lf 31325522569) (lf 31325522569)) (node (lf 33481412265) (lf 34420609084) (lf 33481412265) (lf 33481412265)) (lf 218397)))) (node (node (node (node (lf 99973) (lf 208171) (lf 99973) (lf 99973)) (node (lf 10351222039006754) (lf 16518484123672) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 8247326714725514) (lf 28366630962) (lf 8247326714725514) (lf 8247326714725514)) (lf 29152811)) (node (node (lf 27015844485) (lf 220075) (lf 27015844485) (lf 27015844485)) (node (lf 62740111) (lf 26893965384) (lf 62740111) (lf 62740111)) (node (lf 32401366729) (lf 7330599735944200) (lf 32401366729) (lf 32401366729)) (lf 12955629020815408)) (node (node (lf 106127) (lf 26217623576) (lf 106127) (lf 106127)) (node (lf 8470687271) (lf 17349552955450) (lf 8470687271) (lf 8470687271)) (node (lf 56994457) (lf 11429457447972) (lf 56994457) (lf 56994457)) (lf 65400551)) (node (node (lf 48050839) (lf 11842336346128) (lf 48050839) (lf 48050839)) (node (lf 104131) (lf 28356671500) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 16383181627440) (lf 30722629) (lf 30722629)) (lf 17626477227198))) (node (node (node (lf 18106885) (lf 210235) (lf 18106885) (lf 18106885)) (node (lf 7663276583) (lf 23129519144) (lf 7663276583) (lf 7663276583)) (node (lf 31864494733) (lf 67216952) (lf 31864494733) (lf 31864494733)) (lf 31871310509)) (node (node (lf 11279883) (lf 205711) (lf 11279883) (lf 11279883)) (node (lf 91699) (lf 24184386612) (lf 91699) (lf 91699)) (node (lf 124627) (lf 17620139024392) (lf 124627) (lf 124627)) (lf 124531)) (node (node (lf 10884489741) (lf 26216546344) (lf 10884489741) (lf 10884489741)) (node (lf 16930540702870) (lf 14596228294734) (lf 16930540702870) (lf 16930540702870)) (node (lf 108187) (lf 14315683868708) (lf 108187) (lf 108187)) (lf 34559356661)) (node (node (lf 14863981684872) (lf 13218604936208) (lf 14863981684872) (lf 14863981684872)) (node (lf 8036082504795268) (lf 34415123470) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 26324531256) (lf 29150759) (lf 29150759)) (lf 17695063007424))) (node (node (node (lf 10231303) (lf 209221) (lf 10231303) (lf 10231303)) (node (lf 22726658697) (lf 13218611227688) (lf 22726658697) (lf 22726658697)) (node (lf 28105870991) (lf 16246167885892) (lf 28105870991) (lf 28105870991)) (lf 17075330639)) (node (node (lf 23257750155) (lf 217465) (lf 23257750155) (lf 23257750155)) (node (lf 8202250803) (lf 16517131433014) (lf 8202250803) (lf 8202250803)) (node (lf 8599858840176788) (lf 16236615333900) (lf 8599858840176788) (lf 8599858840176788)) (lf 16807930421)) (node (node (lf 39660179) (lf 27431632972) (lf 39660179) (lf 39660179)) (node (lf 8202774059) (lf 17488083483768) (lf 8202774059) (lf 8202774059)) (node (lf 66435797) (lf 15965226033190) (lf 66435797) (lf 66435797)) (lf 66451187)) (node (node (lf 49886350) (lf 8458424870280208) (lf 49886350) (lf 49886350)) (node (lf 5912387943877872708) (lf 28363481126) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021193) (lf 34409577532) (lf 16270021193) (lf 16270021193)) (lf 208137))) (node (node (node (lf 9808650761) (lf 221525) (lf 9808650761) (lf 9808650761)) (node (lf 31452124810) (lf 8458015774642216) (lf 31452124810) (lf 31452124810)) (node (lf 10892382737) (lf 7327988395808776) (lf 10892382737) (lf 10892382737)) (lf 34288291535)) (node (node (lf 18564731903498) (lf 219519) (lf 18564731903498) (lf 18564731903498)) (node (lf 15719492133) (lf 17479207796790) (lf 15719492133) (lf 15719492133)) (node (lf 102039) (lf 8596276678510612) (lf 102039) (lf 102039)) (lf 34021427893)) (node (node (lf 24333593221) (lf 27700019278) (lf 24333593221) (lf 24333593221)) (node (lf 99007) (lf 14522662278152) (lf 99007) (lf 99007)) (node (lf 124645) (lf 34404333610) (lf 124645) (lf 124645)) (lf 17626208790748)) (node (node (lf 24338846373) (lf 12527361092632) (lf 24338846373) (lf 24338846373)) (node (lf 8177645701663940) (lf 15971283161130) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407669417) (lf 34422185020) (lf 32407669417) (lf 32407669417)) (lf 199973)))) (node (node (node (node (lf 75403) (lf 207153) (lf 75403) (lf 75403)) (node (lf 44387975) (lf 7472851201331224) (lf 44387975) (lf 44387975)) (node (lf 10891859469) (lf 15971285258290) (lf 10891859469) (lf 10891859469)) (lf 62772939)) (node (node (lf 27017945737) (lf 199017) (lf 27017945737) (lf 27017945737)) (node (lf 62750351) (lf 50419808) (lf 62750351) (lf 62750351)) (node (lf 28105347729) (lf 13487288907784) (lf 28105347729) (lf 28105347729)) (lf 34557255401)) (node (node (lf 6581132813) (lf 25809683992) (lf 6581132813) (lf 6581132813)) (node (lf 8470160935) (lf 26893926472) (lf 8470160935) (lf 8470160935)) (node (lf 17071611154584) (lf 8174203796737060) (lf 17071611154584) (lf 17071611154584)) (lf 66973415)) (node (node (lf 93847) (lf 8455813530144784) (lf 93847) (lf 93847)) (node (lf 5840188786643076100) (lf 16246153205772) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 34420609072) (lf 64344805) (lf 64344805)) (lf 34560932601))) (node (node (node (lf 51712645) (lf 198973) (lf 51712645) (lf 51712645)) (node (lf 14107824679) (lf 14179341737000) (lf 14107824679) (lf 14107824679)) (node (lf 8317833031813260) (lf 28374507580) (lf 8317833031813260) (lf 8317833031813260)) (lf 34020383437)) (node (node (lf 40704651) (lf 216433) (lf 40704651) (lf 40704651)) (node (lf 5516420955310679586) (lf 14594346100788) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 11967695381) (lf 9776971914252) (lf 11967695381) (lf 11967695381)) (lf 64349875)) (node (node (lf 19499129481) (lf 26222880820) (lf 19499129481) (lf 19499129481)) (node (lf 7664849433) (lf 16521178964052) (lf 7664849433) (lf 7664849433)) (node (lf 17209452237978) (lf 34402758692) (lf 17209452237978) (lf 17209452237978)) (lf 9024343486091480)) (node (node (lf 30235) (lf 14587878470672) (lf 30235) (lf 30235)) (node (lf 20745735) (lf 14523739169812) (lf 20745735) (lf 20745735)) (node (lf 64869095) (lf 32779565112) (lf 64869095) (lf 64869095)) (lf 201607))) (node (node (node (lf 39654023) (lf 216393) (lf 39654023) (lf 39654023)) (node (lf 22726396040) (lf 14591099696168) (lf 22726396040) (lf 22726396040)) (node (lf 16383207118022) (lf 16795926849616) (lf 16383207118022) (lf 16383207118022)) (lf 12886153900117070)) (node (node (lf 27552717445) (lf 211325) (lf 27552717445) (lf 27552717445)) (node (lf 8201201189) (lf 14594346625078) (lf 8201201189) (lf 8201201189)) (node (lf 61017) (lf 11289068849166) (lf 61017) (lf 61017)) (lf 34022484723)) (node (node (lf 47003283) (lf 50380867) (lf 47003283) (lf 47003283)) (node (lf 5660817756472759322) (lf 8458845240207436) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48719) (lf 15965226037286) (lf 48719) (lf 48719)) (lf 17488635880682)) (node (node (lf 49689) (lf 11842338443288) (lf 49689) (lf 49689)) (node (lf 31325523653) (lf 14526159816742) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298765219880) (lf 16381571008572) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 197903))) (node (node (node (lf 4758337232222555140) (lf 217431) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31855037069) (lf 16515252404264) (lf 31855037069) (lf 31855037069)) (node (lf 13040392777) (lf 10188751906824) (lf 13040392777) (lf 13040392777)) (lf 123505)) (node (node (lf 38084235) (lf 26210235408) (lf 38084235) (lf 38084235)) (node (lf 24340417173) (lf 26893914170) (lf 24340417173) (lf 24340417173)) (node (lf 25473621) (lf 12251945788436) (lf 25473621) (lf 25473621)) (lf 8883537143515316)) (node (node (lf 12389946041476) (lf 17482447125582) (lf 12389946041476) (lf 12389946041476)) (node (lf 66944695) (lf 28355622920) (lf 66944695) (lf 66944695)) (node (lf 118467) (lf 27938287664) (lf 118467) (lf 118467)) (lf 130687)) (node (node (lf 30783394469) (lf 8456776676568088) (lf 30783394469) (lf 30783394469)) (node (lf 8177645701663880) (lf 28366627888) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510441) (lf 17624181300292) (lf 33483510441) (lf 33483510441)) (lf 208165))))) (node (node (node (node (node (lf 5639) (lf 207143) (lf 5639) (lf 5639)) (node (lf 15691170269828) (lf 20426290200) (lf 15691170269828) (lf 15691170269828)) (node (lf 20223499) (lf 28374507568) (lf 20223499) (lf 20223499)) (node (lf 8460291869348008) (lf 17623916009552) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 22720877191) (lf 218459) (lf 22720877191) (lf 22720877191)) (node (lf 16241060825228) (lf 13768099663924) (lf 16241060825228) (lf 16241060825228)) (node (lf 15192072777) (lf 11425702497288) (lf 15192072777) (lf 15192072777)) (lf 15195755057)) (node (node (lf 54338191) (lf 14182422453264) (lf 54338191) (lf 54338191)) (node (lf 32796664996) (lf 32262643770) (lf 32796664996) (lf 32796664996)) (node (lf 31769177) (lf 34398564372) (lf 31769177) (lf 31769177)) (lf 126583)) (node (node (lf 14592728181380) (lf 33874049120) (lf 14592728181380) (lf 14592728181380)) (node (lf 67207870) (lf 34415120392) (lf 67207870) (lf 67207870)) (node (lf 28627557) (lf 27938289712) (lf 28627557) (lf 28627557)) (lf 34560931567))) (node (node (node (lf 5509637) (lf 205107) (lf 5509637) (lf 5509637)) (node (lf 60640903) (lf 8740313239693336) (lf 60640903) (lf 60640903)) (node (lf 14649952781) (lf 55343160) (lf 14649952781) (lf 14649952781)) (lf 12815647716463716)) (node (node (lf 7048438653193348) (lf 199021) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 15179469329) (lf 14595954616396) (lf 15179469329) (lf 15179469329)) (node (lf 16520780028048) (lf 34395420680) (lf 16520780028048) (lf 16520780028048)) (lf 34557254353)) (node (node (lf 21242383) (lf 26212352024) (lf 21242383) (lf 21242383)) (node (lf 33201942195) (lf 14183642995788) (lf 33201942195) (lf 33201942195)) (node (lf 6237280849675981850) (lf 15964957597732) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 16271069753)) (node (node (lf 14955029) (lf 25814966288) (lf 14955029) (lf 14955029)) (node (lf 27567426181) (lf 28357189646) (lf 27567426181) (lf 27567426181)) (node (lf 62245541) (lf 14317562918962) (lf 62245541) (lf 62245541)) (lf 34560926401))) (node (node (node (lf 51718789) (lf 209815) (lf 51718789) (lf 51718789)) (node (lf 7661177353) (lf 17340437690408) (lf 7661177353) (lf 7661177353)) (node (lf 14919441995) (lf 32804497468) (lf 14919441995) (lf 14919441995)) (lf 34019318445)) (node (node (lf 53288587) (lf 207221) (lf 53288587) (lf 53288587)) (node (lf 32662447763) (lf 17480564145204) (lf 32662447763) (lf 32662447763)) (node (lf 6128983214411523092) (lf 17612086978572) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 16271074901)) (node (node (lf 14313150027912) (lf 26220216374) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255314457) (lf 33336389728) (lf 16255314457) (lf 16255314457)) (node (lf 24422989) (lf 16789594470436) (lf 24422989) (lf 24422989)) (lf 17625670340824)) (node (node (lf 31253) (lf 25807601680) (lf 31253) (lf 31253)) (node (lf 8106588688450694) (lf 15971277393940) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64868007) (lf 34414305336) (lf 64868007) (lf 64868007)) (lf 207763))) (node (node (node (lf 43855495) (lf 213327) (lf 43855495) (lf 43855495)) (node (lf 14376785419) (lf 14182026091560) (lf 14376785419) (lf 14376785419)) (node (lf 107089) (lf 34420663912) (lf 107089) (lf 107089)) (lf 32409243343)) (node (node (lf 7189451020506244) (lf 219517) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8202250789) (lf 17480564669494) (lf 8202250789) (lf 8202250789)) (node (lf 111303) (lf 14312731078670) (lf 111303) (lf 111303)) (lf 34022484709)) (node (node (lf 22295061) (lf 34142519422) (lf 22295061) (lf 22295061)) (node (lf 32799285) (lf 17070915895380) (lf 32799285) (lf 32799285)) (node (lf 58981) (lf 16240104994854) (lf 58981) (lf 58981)) (lf 13378667733366844)) (node (node (lf 22051) (lf 8737289582694424) (lf 22051) (lf 22051)) (node (lf 31327621829) (lf 28364529706) (lf 31327621829) (lf 31327621829)) (node (lf 32407670473) (lf 34414305340) (lf 32407670473) (lf 32407670473)) (lf 214297)))) (node (node (node (node (lf 69253) (lf 203051) (lf 69253) (lf 69253)) (node (lf 7392742919) (lf 14182021897240) (lf 7392742919) (lf 7392742919)) (node (lf 53843595) (lf 32804497456) (lf 53843595) (lf 53843595)) (node (lf 120427) (lf 17624191786092) (lf 120427) (lf 120427))) (node (node (lf 27022135943) (lf 215393) (lf 27022135943) (lf 27022135943)) (node (lf 62740135) (lf 16517147189302) (lf 62740135) (lf 62740135)) (node (lf 28105874121) (lf 14311925768200) (lf 28105874121) (lf 28105874121)) (lf 15195218481)) (node (node (lf 54337163) (lf 17068640497680) (lf 54337163) (lf 54337163)) (node (lf 8470687283) (lf 14595931543610) (lf 8470687283) (lf 8470687283)) (node (lf 31765017) (lf 34398566420) (lf 31765017) (lf 31765017)) (lf 33353271)) (node (node (lf 40185491) (lf 7469551592681488) (lf 40185491) (lf 40185491)) (node (lf 35395) (lf 28356665356) (lf 35395) (lf 35395)) (node (lf 30726757) (lf 67139632) (lf 30726757) (lf 30726757)) (lf 34560925375))) (node (node (node (lf 18094597) (lf 214327) (lf 18094597) (lf 18094597)) (node (lf 7661178405) (lf 17475181264920) (lf 7661178405) (lf 7661178405)) (node (lf 5984586550283110412) (lf 31730751544) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 32408721101)) (node (node (lf 71179) (lf 209261) (lf 71179) (lf 71179)) (node (lf 40831574544) (lf 8456780434664500) (lf 40831574544) (lf 40831574544)) (node (lf 43603) (lf 8317823746088968) (lf 43603) (lf 43603)) (lf 17624595028176)) (node (node (lf 10876099081) (lf 17480959458328) (lf 10876099081) (lf 10876099081)) (node (lf 16930540709030) (lf 17069861040204) (lf 16930540709030) (lf 16930540709030)) (node (lf 113307) (lf 8597240898675748) (lf 113307) (lf 113307)) (lf 6777679273082794040)) (node (node (lf 20574709896) (lf 13218336499728) (lf 20574709896) (lf 20574709896)) (node (lf 28642216581) (lf 14526153525262) (lf 28642216581) (lf 28642216581)) (node (lf 118375) (lf 8316592432643122) (lf 118375) (lf 118375)) (lf 34559353537))) (node (node (node (lf 3936775) (lf 202053) (lf 3936775) (lf 3936775)) (node (lf 14107828777) (lf 8456641385097256) (lf 14107828777) (lf 14107828777)) (node (lf 6020121941324106766) (lf 16246166313022) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 122479)) (node (node (lf 20193805) (lf 213369) (lf 20193805) (lf 20193805)) (node (lf 32527967890) (lf 17341499883572) (lf 32527967890) (lf 32527967890)) (node (lf 8600134121530564) (lf 18806235148) (lf 8600134121530564) (lf 8600134121530564)) (lf 16808995381)) (node (node (lf 27955370120) (lf 27700010042) (lf 27955370120) (lf 27955370120)) (node (lf 10985778093516824) (lf 17349570787440) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 47693) (lf 22294847526) (lf 47693) (lf 47693)) (lf 33355323)) (node (node (lf 50149015) (lf 17480554707984) (lf 50149015) (lf 50149015)) (node (lf 10890807817) (lf 14522669618212) (lf 10890807817) (lf 10890807817)) (node (lf 16270021223) (lf 14319173532732) (lf 16270021223) (lf 16270021223)) (lf 200969))) (node (node (node (lf 9808646663) (lf 212309) (lf 9808646663) (lf 9808646663)) (node (lf 10492234942923786) (lf 17068244135976) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 10892384785) (lf 5005819820644360) (lf 10892384785) (lf 10892384785)) (lf 63299279)) (node (node (lf 73231) (lf 213375) (lf 73231) (lf 73231)) (node (lf 15718443557) (lf 8458429970553910) (lf 15718443557) (lf 15718443557)) (node (lf 126675) (lf 6274108103346196) (lf 126675) (lf 126675)) (lf 33484556981)) (node (node (lf 24333593235) (lf 27431583820) (lf 24333593235) (lf 24333593235)) (node (lf 21869721580598) (lf 14518635730952) (lf 21869721580598) (lf 21869721580598)) (node (lf 58987) (lf 8315766725174314) (lf 58987) (lf 58987)) (lf 34560404205)) (node (node (lf 10280715587439138) (lf 13218338596888) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 31329723081) (lf 14525355555882) (lf 31329723081) (lf 31329723081)) (node (lf 31333388969) (lf 16386939738172) (lf 31333388969) (lf 31333388969)) (lf 220445)))) (node (node (node (node (lf 71303) (lf 198961) (lf 71303) (lf 71303)) (node (lf 10351220159693830) (lf 17068239941656) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 105037) (lf 28366633010) (lf 105037) (lf 105037)) (lf 62773995)) (node (node (lf 22722974341) (lf 202083) (lf 22722974341) (lf 22722974341)) (node (lf 50155151) (lf 27430836300) (lf 50155151) (lf 50155151)) (node (lf 28105872017) (lf 18269368328) (lf 28105872017) (lf 28105872017)) (lf 32409246441)) (node (node (lf 74257) (lf 13424765463576) (lf 74257) (lf 74257)) (node (lf 8470687255) (lf 14045667170376) (lf 8470687255) (lf 8470687255)) (node (lf 65385161) (lf 11429459545124) (lf 65385161) (lf 65385161)) (lf 65400503)) (node (node (lf 77459) (lf 6415119933788176) (lf 77459) (lf 77459)) (node (lf 100933) (lf 14526153000972) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 34414305328) (lf 30722597) (lf 30722597)) (lf 17626477223102))) (node (node (node (lf 37032581) (lf 212283) (lf 37032581) (lf 37032581)) (node (lf 6587436553) (lf 25814978600) (lf 6587436553) (lf 6587436553)) (node (lf 31863442061) (lf 25523158076) (lf 31863442061) (lf 31863442061)) (lf 34020383461)) (node (node (lf 11286027) (lf 209263) (lf 11286027) (lf 11286027)) (node (lf 7933291059) (lf 13769712373812) (lf 7933291059) (lf 7933291059)) (node (lf 108179) (lf 17624165571592) (lf 108179) (lf 108179)) (lf 30729779)) (node (node (lf 12853769) (lf 24204314164) (lf 12853769) (lf 12853769)) (node (lf 7664855593) (lf 27699232846) (lf 7664855593) (lf 7664855593)) (node (lf 128715) (lf 15964957601828) (lf 128715) (lf 128715)) (lf 34559356649)) (node (node (lf 29031214216) (lf 7471613176998928) (lf 29031214216) (lf 29031214216)) (node (lf 8036632260609156) (lf 14522128550932) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 31247911) (lf 27938289720) (lf 31247911) (lf 31247911)) (lf 17695061958848))) (node (node (node (lf 18619911) (lf 211273) (lf 18619911) (lf 18619911)) (node (lf 31317118629) (lf 7471616398224424) (lf 31317118629) (lf 31317118629)) (node (lf 32132931215) (lf 16795923703876) (lf 32132931215) (lf 32132931215)) (lf 12886153900119142)) (node (node (lf 27552717451) (lf 219513) (lf 27552717451) (lf 27552717451)) (node (lf 7664330277) (lf 17341768299574) (lf 7664330277) (lf 7664330277)) (node (lf 8600133718083732) (lf 34396469260) (lf 8600133718083732) (lf 8600133718083732)) (lf 6705727369736931380)) (node (node (lf 40708755) (lf 27700068430) (lf 40708755) (lf 40708755)) (node (lf 8471209515) (lf 7473132521691208) (lf 8471209515) (lf 8471209515)) (node (lf 66435789) (lf 34403278886) (lf 66435789) (lf 66435789)) (lf 66451179)) (node (node (lf 49884302) (lf 14587881629712) (lf 49884302) (lf 49884302)) (node (lf 5911824443228325896) (lf 14523743888422) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16270021161) (lf 14319978842172) (lf 16270021161) (lf 16270021161)) (lf 198925))) (node (node (node (lf 9808654857) (lf 210263) (lf 9808654857) (lf 9808654857)) (node (lf 23264578189) (lf 8739490753450024) (lf 23264578189) (lf 23264578189)) (node (lf 15192072783) (lf 9776431897608) (lf 15192072783) (lf 15192072783)) (lf 66969319)) (node (node (lf 18564731903494) (lf 51167267) (lf 18564731903494) (lf 18564731903494)) (node (lf 15719492117) (lf 8742241411588150) (lf 15719492117) (lf 15719492117)) (node (lf 126615) (lf 17614236567572) (lf 126615) (lf 126615)) (lf 34021419701)) (node (node (lf 28628560517) (lf 16520374444110) (lf 28628560517) (lf 28628560517)) (node (lf 66945727) (lf 28355616776) (lf 66945727) (lf 66945727)) (node (lf 117443) (lf 8316591358901290) (lf 117443) (lf 117443)) (lf 17626208786652)) (node (node (lf 23264053893) (lf 13218607033368) (lf 23264053893) (lf 23264053893)) (node (lf 7614145052117128) (lf 16246161070122) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481411241) (lf 34423760956) (lf 33481411241) (lf 33481411241)) (lf 202021)))) (node (node (node (node (lf 99987) (lf 208177) (lf 99987) (lf 99987)) (node (lf 60641959) (lf 7473126079240216) (lf 60641959) (lf 60641959)) (node (lf 14649955909) (lf 16246163167282) (lf 14649955909) (lf 14649955909)) (lf 62772907)) (node (node (lf 27022140041) (lf 201065) (lf 27022140041) (lf 27022140041)) (node (lf 31993713830) (lf 32262674544) (lf 31993713830) (lf 31993713830)) (node (lf 32401365649) (lf 14311925774344) (lf 32401365649) (lf 32401365649)) (lf 32409244369)) (node (node (lf 10876100109) (lf 26222866456) (lf 10876100109) (lf 10876100109)) (node (lf 8470154775) (lf 16519568351304) (lf 8470154775) (lf 8470154775)) (node (lf 47691) (lf 17614509198372) (lf 47691) (lf 47691)) (lf 66973367)) (node (node (lf 48049799) (lf 8737288508952592) (lf 48049799) (lf 48049799)) (node (lf 5840189336398889988) (lf 16795909023756) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 16386939738160) (lf 61196997) (lf 61196997)) (lf 34560932593))) (node (node (node (lf 39131781) (lf 203069) (lf 39131781) (lf 39131781)) (node (lf 14103629321) (lf 14591658600488) (lf 14103629321) (lf 14103629321)) (node (lf 8318658068976780) (lf 31193878588) (lf 8318658068976780) (lf 8318658068976780)) (lf 34020383405)) (node (node (lf 44898955) (lf 218023) (lf 44898955) (lf 44898955)) (node (lf 5516420680164066322) (lf 25817038900) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 12504566293) (lf 5780426305054732) (lf 12504566293) (lf 12504566293)) (lf 64874163)) (node (node (lf 28089589389) (lf 14182431890484) (lf 28089589389) (lf 28089589389)) (node (lf 16255315497) (lf 17070934782036) (lf 16255315497) (lf 16255315497)) (node (lf 25475669) (lf 14315683870756) (lf 25475669) (lf 25475669)) (lf 17625670871272)) (node (node (lf 79507) (lf 13769702936592) (lf 79507) (lf 79507)) (node (lf 54366919) (lf 28358766612) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 67139640) (lf 61198023) (lf 61198023)) (lf 201987))) (node (node (node (lf 43848327) (lf 218441) (lf 43848327) (lf 43848327)) (node (lf 15965644998792) (lf 17065010295848) (lf 15965644998792) (lf 15965644998792)) (node (lf 14321487285390) (lf 34415157328) (lf 14321487285390) (lf 14321487285390)) (lf 34288819947)) (node (node (lf 27560059533) (lf 212349) (lf 27560059533) (lf 27560059533)) (node (lf 8201201173) (lf 25817563190) (lf 8201201173) (lf 8201201173)) (node (lf 42567) (lf 11426507803662) (lf 42567) (lf 42567)) (lf 33484564181)) (node (node (lf 7400970914441363) (lf 51216480) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5660817893911712794) (lf 8740320219015244) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65119) (lf 34403282982) (lf 65119) (lf 65119)) (lf 129661)) (node (node (lf 49681) (lf 11565288411160) (lf 49681) (lf 49681)) (node (lf 27030030985) (lf 14527770435622) (lf 27030030985) (lf 27030030985)) (node (lf 6489131342348980264) (lf 34411153468) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 203023))) (node (node (node (lf 4758337233296296964) (lf 218455) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23264315532) (lf 17065010315304) (lf 23264315532) (lf 23264315532)) (node (lf 15187876425) (lf 7328538151626760) (lf 15187876425) (lf 15187876425)) (lf 15195757161)) (node (node (lf 27821153931) (lf 25807570448) (lf 27821153931) (lf 27821153931)) (node (lf 32930883237) (lf 27430787130) (lf 32930883237) (lf 32930883237)) (node (lf 23374409) (lf 12251946837012) (lf 23374409) (lf 23374409)) (lf 8883537143507124)) (node (node (lf 14588969297028) (lf 28505325652) (lf 14588969297028) (lf 14588969297028)) (node (lf 66944695) (lf 14526151952392) (lf 66944695) (lf 66944695)) (node (lf 124651) (lf 31165804592) (lf 124651) (lf 124651)) (lf 13449173917031518)) (node (node (lf 24338844293) (lf 8738251655375896) (lf 24338844293) (lf 24338844293)) (node (lf 8177645701662856) (lf 55341104) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407655081) (lf 8319482677219408) (lf 32407655081) (lf 32407655081)) (lf 197927))))) (node (node (node (node (node (lf 9735) (lf 208167) (lf 9735) (lf 9735)) (node (lf 15692244011652) (lf 17062862812184) (lf 15692244011652) (lf 15692244011652)) (node (lf 20747787) (lf 31193878576) (lf 20747787) (lf 20747787)) (node (lf 8741766846058664) (lf 17624184446032) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 27015844487) (lf 207763) (lf 27015844487) (lf 27015844487)) (node (lf 31720818828) (lf 16516878753844) (lf 31720818828) (lf 31720818828)) (node (lf 13040390673) (lf 7329775102217224) (lf 13040390673) (lf 13040390673)) (lf 15195742769)) (node (node (lf 54338191) (lf 14594739316752) (lf 54338191) (lf 54338191)) (node (lf 32796664980) (lf 33336389690) (lf 32796664980) (lf 32796664980)) (node (lf 25473561) (lf 15962810120212) (lf 25473561) (lf 25473561)) (lf 31780467)) (node (node (lf 77335) (lf 34142485600) (lf 77335) (lf 77335)) (node (lf 67207870) (lf 14519710525452) (lf 67207870) (lf 67207870)) (node (lf 30724709) (lf 31165806640) (lf 30724709) (lf 30724709)) (lf 34560931519))) (node (node (node (lf 9703941) (lf 207155) (lf 9703941) (lf 9703941)) (node (lf 15829951401606) (lf 8951419473799192) (lf 15829951401606) (lf 15829951401606)) (node (lf 5984022775292528652) (lf 28371355704) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 12814822679300172)) (node (node (lf 7048439726935172) (lf 200045) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 40815054864) (lf 17074687635568) (lf 40815054864) (lf 40815054864)) (node (lf 16520780026000) (lf 7331424369671176) (lf 16520780026000) (lf 16520780026000)) (lf 34557252305)) (node (node (lf 10884489743) (lf 16518886776856) (lf 10884489743) (lf 10884489743)) (node (lf 33199842983) (lf 14595959859276) (lf 33199842983) (lf 33199842983)) (node (lf 113363) (lf 34402754596) (lf 113363) (lf 113363)) (lf 13237654830239832)) (node (node (lf 7656974857) (lf 16515797671952) (lf 7656974857) (lf 7656974857)) (node (lf 30791799493) (lf 14523737596942) (lf 30791799493) (lf 30791799493)) (node (lf 64342725) (lf 16241715607602) (lf 64342725) (lf 64342725)) (lf 34560406257))) (node (node (node (lf 51726981) (lf 222127) (lf 51726981) (lf 51726981)) (node (lf 14107824677) (lf 17477876644904) (lf 14107824677) (lf 14107824677)) (node (lf 14919441935) (lf 67151420) (lf 14919441935) (lf 14919441935)) (lf 8882986311862476)) (node (node (lf 7118946179815563) (lf 209269) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 24474904210) (lf 8458017385254964) (lf 24474904210) (lf 24474904210)) (node (lf 32940337861) (lf 11288800413708) (lf 32940337861) (lf 32940337861)) (lf 16271074869)) (node (node (lf 14313150027912) (lf 16518894641206) (lf 14313150027912) (lf 14313150027912)) (node (lf 16255308313) (lf 33873262688) (lf 16255308313) (lf 16255308313)) (node (lf 32815701) (lf 34402760740) (lf 32815701) (lf 32815701)) (lf 128635)) (node (node (lf 31245) (lf 16518482026512) (lf 31245) (lf 31245)) (node (lf 102985) (lf 16246155302932) (lf 102985) (lf 102985)) (node (lf 60657319) (lf 16248963387448) (lf 60657319) (lf 60657319)) (lf 209815))) (node (node (node (lf 52252295) (lf 216399) (lf 52252295) (lf 52252295)) (node (lf 20486199985162) (lf 14594342955048) (lf 20486199985162) (lf 20486199985162)) (node (lf 10892384841) (lf 16799283079276) (lf 10892384841) (lf 10892384841)) (lf 63299303)) (node (node (lf 14041896524426) (lf 221565) (lf 14041896524426) (lf 14041896524426)) (node (lf 8202250773) (lf 8458017653690422) (lf 8202250773) (lf 8202250773)) (node (lf 126681) (lf 16236883769358) (lf 126681) (lf 126681)) (lf 34022484693)) (node (node (lf 22292997) (lf 14183106911304) (lf 22292997) (lf 22292997)) (node (lf 21732013667380) (lf 8954176305952852) (lf 21732013667380) (lf 21732013667380)) (node (lf 54887) (lf 16377544472614) (lf 54887) (lf 54887)) (lf 13378667731269692)) (node (node (lf 26147) (lf 25814970392) (lf 26147) (lf 26147)) (node (lf 28104297097) (lf 14523744937002) (lf 28104297097) (lf 28104297097)) (node (lf 32407670441) (lf 16248963387452) (lf 32407670441) (lf 32407670441)) (lf 217369)))) (node (node (node (node (lf 71301) (lf 204075) (lf 71301) (lf 71301)) (node (lf 13838864935) (lf 14594338760728) (lf 13838864935) (lf 13838864935)) (node (lf 61710027) (lf 67216944) (lf 61710027) (lf 61710027)) (lf 29153899)) (node (node (lf 20573393541) (lf 217441) (lf 20573393541) (lf 20573393541)) (node (lf 50157199) (lf 17066903007286) (lf 50157199) (lf 50157199)) (node (lf 32401366733) (lf 34395414536) (lf 32401366733) (lf 32401366733)) (lf 15194169905)) (node (node (lf 73351) (lf 17343518406672) (lf 73351) (lf 73351)) (node (lf 7664854567) (lf 33317503034) (lf 7664854567) (lf 7664854567)) (node (lf 56994505) (lf 8177087867297812) (lf 56994505) (lf 56994505)) (lf 65400563)) (node (node (lf 78487) (lf 10464712994832) (lf 78487) (lf 78487)) (node (lf 101059) (lf 14523737072652) (lf 101059) (lf 101059)) (node (lf 28625477) (lf 15970863194160) (lf 28625477) (lf 28625477)) (lf 34291441343))) (node (node (node (lf 9710085) (lf 198969) (lf 9710085) (lf 9710085)) (node (lf 5513169417) (lf 12392635328552) (lf 5513169417) (lf 5513169417)) (node (lf 31864494789) (lf 31999188024) (lf 31864494789) (lf 31864494789)) (lf 32408721069)) (node (node (lf 3938827) (lf 197999) (lf 3938827) (lf 3938827)) (node (lf 20905766178832) (lf 25817019444) (lf 20905766178832) (lf 20905766178832)) (node (lf 109267) (lf 8388192490790920) (lf 109267) (lf 109267)) (lf 17624595026128)) (node (node (lf 12853773) (lf 26217631784) (lf 12853773) (lf 12853773)) (node (lf 16930540709014) (lf 17344738949196) (lf 16930540709014) (lf 16930540709014)) (node (lf 108235) (lf 17616119817252) (lf 108235) (lf 108235)) (lf 13237654827085880)) (node (node (lf 14863981684872) (lf 7190000759236624) (lf 14863981684872) (lf 14863981684872)) (node (lf 8036632798268098) (lf 15971275821070) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29151847) (lf 17623371272242) (lf 29151847) (lf 29151847)) (lf 9059872261923008))) (node (node (node (lf 10228231) (lf 204101) (lf 10228231) (lf 10228231)) (node (lf 14105727497) (lf 8738116363905064) (lf 14105727497) (lf 14105727497)) (node (lf 6020685853485730830) (lf 14527778299972) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 15195756111)) (node (node (lf 20191749) (lf 214393) (lf 20191749) (lf 20191749)) (node (lf 32528492178) (lf 25817543734) (lf 32528492178) (lf 32528492178)) (node (lf 7755433910044820) (lf 14312462643212) (lf 7755433910044820) (lf 7755433910044820)) (lf 16271059509)) (node (node (lf 75283) (lf 51167290) (lf 75283) (lf 75283)) (node (lf 8471737907) (lf 17487009741936) (lf 8471737907) (lf 8471737907)) (node (lf 64093) (lf 22295896102) (lf 64093) (lf 64093)) (lf 32298555)) (node (node (lf 40447118) (lf 7472850127589392) (lf 40447118) (lf 40447118)) (node (lf 14112033289) (lf 28362962980) (lf 14112033289) (lf 14112033289)) (node (lf 16267922985) (lf 16243326221372) (lf 16267922985) (lf 16267922985)) (lf 201993))) (node (node (node (lf 5509489161) (lf 214357) (lf 5509489161) (lf 5509489161)) (node (lf 45438603) (lf 17343122044968) (lf 45438603) (lf 45438603)) (node (lf 13040393801) (lf 9638992943112) (lf 13040393801) (lf 13040393801)) (lf 34288293583)) (node (node (lf 18556410139654) (lf 215423) (lf 18556410139654) (lf 18556410139654)) (node (lf 15718443541) (lf 8458842287417398) (lf 15718443541) (lf 15718443541)) (node (lf 108183) (lf 11289873106964) (lf 108183) (lf 108183)) (lf 33484548789)) (node (node (lf 28628560531) (lf 17482178690124) (lf 28628560531) (lf 28628560531)) (node (lf 50691767) (lf 14519709476872) (lf 50691767) (lf 50691767)) (node (lf 6381115388755739682) (lf 22832771114) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 9024618900871388)) (node (node (lf 10280713976038404) (lf 12389932099608) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 31327621769) (lf 14526160865322) (lf 31327621769) (lf 31327621769)) (node (lf 33483510501) (lf 16799258171452) (lf 33483510501) (lf 33483510501)) (lf 205089)))) (node (node (node (node (lf 75399) (lf 201009) (lf 75399) (lf 75399)) (node (lf 5299825683971458054) (lf 17343117850648) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 10891859525) (lf 14526162962482) (lf 10891859525) (lf 10891859525)) (lf 62248619)) (node (node (lf 27017941637) (lf 207203) (lf 27017941637) (lf 27017941637)) (node (lf 62750375) (lf 27699271758) (lf 62750375) (lf 62750375)) (node (lf 32401366673) (lf 14311925772296) (lf 32401366673) (lf 32401366673)) (lf 34557255405)) (node (node (lf 2285640201) (lf 26212332568) (lf 2285640201) (lf 2285640201)) (node (lf 7664848407) (lf 14183106124872) (lf 7664848407) (lf 7664848407)) (node (lf 56988313) (lf 11429460593700) (lf 56988313) (lf 56988313)) (lf 66973427)) (node (node (lf 48049811) (lf 13216725880848) (lf 48049811) (lf 48049811)) (node (lf 11428729413) (lf 14527763619852) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 16248963387440) (lf 26511909) (lf 26511909)) (lf 17626476174526))) (node (node (node (lf 39129733) (lf 219451) (lf 39129733) (lf 39129733)) (node (lf 14105727527) (lf 13767024873512) (lf 14105727527) (lf 14105727527)) (node (lf 8318658068976836) (lf 28369779772) (lf 8318658068976836) (lf 8318658068976836)) (lf 32408718029)) (node (node (lf 19682827) (lf 213361) (lf 19682827) (lf 19682827)) (node (lf 15450533427) (lf 14044590282804) (lf 15450533427) (lf 15450533427)) (node (lf 109141) (lf 9776968768524) (lf 109141) (lf 109141)) (lf 32302643)) (node (node (lf 10884489737) (lf 51216556) (lf 10884489737) (lf 10884489737)) (node (lf 7664855577) (lf 16520373657678) (lf 7664855577) (lf 7664855577)) (node (lf 104091) (lf 16239836557348) (lf 104091) (lf 104091)) (lf 34559355625)) (node (node (lf 29031213192) (lf 8456775602826256) (lf 29031213192) (lf 29031213192)) (node (lf 8036632797480068) (lf 14522665423892) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27037223) (lf 31165806648) (lf 27037223) (lf 27037223)) (lf 17694793523392))) (node (node (node (lf 18632199) (lf 213321) (lf 18632199) (lf 18632199)) (node (lf 31317118601) (lf 8878991292263464) (lf 31317118601) (lf 31317118601)) (node (lf 32132404879) (lf 34415151172) (lf 32132404879) (lf 32132404879)) (lf 12885191691914318)) (node (node (lf 27560057483) (lf 199555) (lf 27560057483) (lf 27560057483)) (node (lf 7664330261) (lf 13769712898102) (lf 7664330261) (lf 7664330261)) (node (lf 45651) (lf 8177086793555980) (lf 45651) (lf 45651)) (lf 6705586425683814452)) (node (node (lf 47000211) (lf 28505374804) (lf 47000211) (lf 47000211)) (node (lf 5660817894048293914) (lf 7473270497516620) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 33880910028) (lf 22295900198) (lf 33880910028) (lf 33880910028)) (lf 66975475)) (node (node (lf 25541815438) (lf 8951418400057360) (lf 25541815438) (lf 25541815438)) (node (lf 5912387943877872648) (lf 28363485222) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15194165801) (lf 15969252575292) (lf 15194165801) (lf 15194165801)) (lf 199949))) (node (node (node (lf 4757210232804084740) (lf 213335) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31855040165) (lf 7473128226723880) (lf 31855040165) (lf 31855040165)) (node (lf 13040393745) (lf 9776435043336) (lf 13040393745) (lf 13040393745)) (lf 66969295)) (node (node (lf 18564731638790) (lf 13420736819216) (lf 18564731638790) (lf 18564731638790)) (node (lf 15717386773) (lf 8882978900992054) (lf 15717386773) (lf 15717386773)) (node (lf 16934037458070) (lf 11427313110036) (lf 16934037458070) (lf 16934037458070)) (lf 32943483573)) (node (node (lf 28635902613) (lf 17070130262094) (lf 28635902613) (lf 28635902613)) (node (lf 66945727) (lf 14523736024072) (lf 66945727) (lf 66945727)) (node (lf 120551) (lf 14317562913840) (lf 120551) (lf 120551)) (lf 17419646130396)) (node (node (lf 30781297317) (lf 7471614250740760) (lf 30781297317) (lf 30781297317)) (node (lf 8177095005538440) (lf 16383600024618) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 31332864681) (lf 8177094309748804) (lf 31332864681) (lf 31332864681)) (lf 204069)))) (node (node (node (node (lf 13351210519684) (lf 197939) (lf 13351210519684) (lf 13351210519684)) (node (lf 24606232199) (lf 7473263518194712) (lf 24606232199) (lf 24606232199)) (node (lf 14651005509) (lf 16383602121778) (lf 14651005509) (lf 14651005509)) (lf 8812479994762410)) (node (node (lf 27022144137) (lf 202089) (lf 27022144137) (lf 27022144137)) (node (lf 31988468878) (lf 33336416376) (lf 31988468878) (lf 31988468878)) (node (lf 32401363601) (lf 15961199507464) (lf 32401363601) (lf 32401363601)) (lf 34557255377)) (node (node (lf 4464137) (lf 14044985595928) (lf 4464137) (lf 4464137)) (node (lf 5588619561984091158) (lf 17069324169288) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42571) (lf 22026412068) (lf 42571) (lf 42571)) (lf 64868023)) (node (node (lf 78361) (lf 12392629037072) (lf 78361) (lf 78361)) (node (lf 5840189336935760900) (lf 34415122444) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 23906512946) (lf 61196965) (lf 61196965)) (lf 34560932545))) (node (node (node (lf 43326085) (lf 205117) (lf 43326085) (lf 43326085)) (node (lf 7663276581) (lf 23129538600) (lf 7663276581) (lf 7663276581)) (node (lf 8318657665534092) (lf 31703737916) (lf 8318657665534092) (lf 8318657665534092)) (lf 32408705709)) (node (node (lf 53287563) (lf 219505) (lf 53287563) (lf 53287563)) (node (lf 5516420955041973266) (lf 16518491463732) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15725791765) (lf 5850795049756684) (lf 15725791765) (lf 15725791765)) (lf 65922739)) (node (node (lf 28089589385) (lf 26219692084) (lf 28089589385) (lf 28089589385)) (node (lf 16255315481) (lf 17345812691028) (lf 16255315481) (lf 16255315481)) (node (lf 25475661) (lf 15964957603876) (lf 25475661) (lf 25475661)) (lf 17625670871256)) (node (node (lf 79499) (lf 14044580845584) (lf 79499) (lf 79499)) (node (lf 60658375) (lf 28358768660) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 15970863194168) (lf 61197991) (lf 61197991)) (lf 203659))) (node (node (node (lf 52236935) (lf 211277) (lf 52236935) (lf 52236935)) (node (lf 31182900360) (lf 17339889251368) (lf 31182900360) (lf 31182900360)) (node (lf 16383207117966) (lf 16248990390376) (lf 16383207117966) (lf 16383207117966)) (lf 32409245391)) (node (node (lf 27560057477) (lf 213919) (lf 27560057477) (lf 27560057477)) (node (lf 15719492147) (lf 16518491988022) (lf 15719492147) (lf 15719492147)) (node (lf 60999) (lf 19073622030) (lf 60999) (lf 60999)) (lf 33484564149)) (node (node (lf 76309) (lf 32263471216) (lf 76309) (lf 76309)) (node (lf 16021045) (lf 8881057708419148) (lf 16021045) (lf 16021045)) (node (lf 12391577405141072) (lf 13491315439654) (lf 12391577405141072) (lf 12391577405141072)) (lf 16809519725)) (node (node (lf 38679883792) (lf 13216727978008) (lf 38679883792) (lf 38679883792)) (node (lf 31327621831) (lf 15971282112550) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765205544) (lf 15970863194172) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 206095))) (node (node (node (lf 4758337233298133510) (lf 210267) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31720821924) (lf 12531149073460) (lf 31720821924) (lf 31720821924)) (node (lf 15192072781) (lf 11288263542792) (lf 15192072781) (lf 15192072781)) (lf 15195757137)) (node (node (lf 38084231) (lf 25807586832) (lf 38084231) (lf 38084231)) (node (lf 32930883221) (lf 27699223610) (lf 32930883221) (lf 32930883221)) (node (lf 31765077) (lf 17616115622932) (lf 31765077) (lf 31765077)) (lf 8742593090398388)) (node (node (lf 14592728181394) (lf 17483252431956) (lf 14592728181394) (lf 14592728181394)) (node (lf 130751) (lf 16246152157192) (lf 130751) (lf 130751)) (node (lf 120515) (lf 31703724080) (lf 120515) (lf 120515)) (lf 13449173917023294)) (node (node (lf 30783396517) (lf 8949357889481752) (lf 30783396517) (lf 30783396517)) (node (lf 104011) (lf 55343152) (lf 104011) (lf 104011)) (node (lf 33481396905) (lf 8389851421921360) (lf 33481396905) (lf 33481396905)) (lf 200999))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x357cd5e6538fc6144990d3f1cd5e653932a47c992e10184526468fc6187992617e993a658934213985223068c2e6569c262c68ec272e534364b83c61018452646817a06198e663c82361539cea74c4fc7357994e47c991a3f1817a06198e60a398f208d934a1b793413f1c3c6357994e64b8406114991a148851e63c9d323fe8f7240a85523f19c25357d92e10184524d88f723fe8d5e74a990d357cd5e4d391f2101935210184aa6559346646535310c95194d3c40612a995635786d24ca91f264b991a186992617e993a6588e4a145934e74b995a3458ec254e954e5548f521c1534f639840612a995647c991a63c828e08d934e4d1c51a342995d357d3623dc8ffa47c992e10184526469d4605e8186639828e63c82364d29d2a4d1990e12a84321468d5e4d08f4a1b59351751d3623dc8ffa75191f21395d4764b84061148c2e30e995e35584aa64383c61898b66109536340a93621018452646817a06198e6750d8f2544c23615353633f19361543dc26154536340a84064ca83f247c845264685521539c2608a852607098f208d98e53f1d1f23f1532b47c950e2cf841201f933e149851e65393627098c2e4ca533f63988b264698f20a382364cf5363101950e12a990e64b84524d89919543d1f264b840622c991a65584be1448432146994e53f995e1868d0a54199265439ce635799623d68e4a5445d3f0f1861e15d51f3646992e13b840611491f214985161479c26643994e4d8c55273a9d2947cd91a64b84ea63984060f984ee11488b263c828e08d91f2153902a3dc8ffa74c990e12a851a7098d564d85d3374a80a66539d3210a5d3b3fe91ae74dd02a1535d332d985226575d2f05e8fc574ac3c618984261088b66029995e14998f1723cb5e3428bb534bceba324996633d8d2e350995e6558e4a7235d2773a855d748c172747c24663c5d1b25b897e654876f1c7886a1db503f28789a13bcd1ae40f4407101992d3b8cee22958ef173fc71e1db5ccf03389ed558cb72302440710198e60e399394d7cb7230151874599185101d93a101996222c807e55884ea13d991265683ca3b0935e1039cfe63e85f664986a67379cce1b35cff0e2993972ecc4a528c552526dcbe453535f65688b26468b3e0ff9956345849a52694924d794a1558d91a64e8406658840a2cf8b4a655995a345849a3b0948251a948a4d7cf56358532b00784e5101d93a73f840613b84ea639932a72e98e665688b2740995221d884a558532b73f840613a98e613b995a2d488b2646932a740840e6548876008884a72699261a7994e14798f20a382364d7532b639991a17e992e649869e653851e14498f20a3990e08d8466187932a1b7932d745cfae72fd1b240b44072d48406102860201f9cbd73fcb5273f8406102860201f98fa744d93a743c3926395cff64483ca2d488b26469d0e6569cfe308993a1419d1201f9cde1039012406860217e8f723df98fa64b992640a914a41182a2156904a15f855208a86161878aca126990e313995620a8b7e071802a1135d136448b521a98506649807e17e840d743c4f6639993a7439cbb1809cb9743c4f6639993a2d4840e0219cb9742c6a664e515b3e39159741d1ae3fe5d030238b561035cff656991a33d8d1670999566599cfb2dc8e6e3015cf734b996572bcf7e40051332b78f8e44c48b372b992622c992d3f7d1663f748b31699939031c72203188b22e0878973ccc221345ce31ce995172bdce263e85a20ab858e0219cad73bc55273acffa46b9029739cb5235d84120088595738dce264b5cdf73784d26398c2213d9959738c5ce64e5cdf05884cd736cffe735d1b24055cd31a89939412c2a215c4f833e09049733dcb641d4fab72d8fa9732c71e0238b561d95cc73c68f69730c71e0238b561da4fc730b84e53e2cf8a3f15cbf6399cbb0e498f972dd1ae4045cb346c904172bc3060bd83262898369220c00e15e48772208a5221d4fb34438fb1426d1924265cab0238b561025ca701f81c1728c61e64b5c9f4548feb4648fe9726cd761665c972d48d761668022104512b3df912a2b75c9316385920088ae61045c8f2d78bb5722c3ca0298429721cd7617e8dfd720c67a1a393e971fc09e2d884296e3c4be12d8b3e30050b735d8b3637c4c174698c1345e90b51f4cc162b88c111edc7d21ed89ed6bfdafe3478d1a6e35aff6be8d126bf5c7b71183ae1fec37e00f47ef1fe89ca1fb5c771c789962d3876d30dcf163da4c3330d8c3229d5c7328b836571bca2e0da5c6b4458bc346f90d92efcbc22b08bbd719c37e0635c6346f9115434c8022134f933e490d1717c2ee0d95c5b1de881224688b9715c77a2305c53204886d713ca320da436f0dd86be1ab435b0db89d20d65c4b3088c49711c32a0de83ad710cb363005c3f3188c822c15c3b286867e3955c373418cfe6f35c330de82f570bd42a570866e5605c2b63e834a64b5c27657995a340991905fc17605f8a75708c2ae1655c1f0f083dd) (ReplayFast.packedGroup 6 0x35799120f2845222c81ee65386a213484324049ce63dc996240a907644d8b0e15486ce3428d16657995a2d28c2a34b41ef22c8ad5056cd5e64399120f2840611488b264b8882056992618784263ff8f76405904264e86a674f8ada134415b220992e357990e64483ca1018452056994e18984263ff8f7640581ee7349cdd07bc4061148d5e64483ca643888264b815a65386261098ffe3dd90163fe8f7244d907612f8b3e22c81ee17e9cd264e99621349cf21b38ac63068d2e65641ef101845264b990e056994e18988b26468d5e64483ca22084263fe8f724178696391902a1548cf63ff8f76405909212f8b3e49a841214e804201f808e0218b72639995263e9b8e058878e1358ac6725873a25f9961056c4ca220815a357990e644840611488b2646993a2b583f217d85fa63e81ee6568c2236c8f720864ad72b5950507bc40612f8b3e47c8b7230a8d2a1328c923c78c962aa81ee35f8ee53c7ca6a3a98f1e2c18cf21c8853622e4d7f12f8b723c68f5233c85367169b8d07bc4ca10184be47c8d2a2cf8c2a3258c922aa8d5e2dc88826439912114926e2c1853635f98f23b981660299c8a3c6900233c8f7e2218fba07b51f31328882101815a357990e644845222c991a6578c2636c8f7240a854e08a932a47c95054cad95e6468d5e10184ca114991264388823098db23dc902a153822a0568ad647cc3f217d98fa0709d1136cc3ca3fe901210a800a1354ad71b79c91132c882357990e64483ca1018452132995e3098ad610a800a13590123dc902a101845264685521539c2613d825e6394ad735799126578c260f28406114991a3fe8ffe3dc8f7640a9016135816263984f654344cb10183e62208d5e64399120f2845222c991a13286161098ffe3dd901614d98f205984d6308995a13d98e60a382361b79359132cd5e64483ca2b59cde47c84ca36c51f310183e635799120f28ad616382ae63e84d6308995a13d9d113ebd1b23eb4ad71018882357990e64484524058f763ff9c8a4d1488364b990e2b38b666578882189994e36c90123dc902a2b54db335799120f293292b5d92e6438882189994e1018b666578452646854e14d9d1d220c40636c990e2d9995e35799120f28452220800a059842263c8ffe3dd993a4059cde1a8853665348831018db20f983ea6438b5a2b58ace2b0992e0568d5e64483ca11488b26468882135992640490163dc8f7640a905e4248ffe108800202591f215486961a498fa33d8e460cf82ae0c09b8e00f896e1e3871e73851f30af8d5e64483ca10184522b384d64048f7241791f264b4db36438b666578b5a2b58ace2b0840612f8b3e64b8d5e64483ca11488b26468db2010807e02380860fc98e64cf995263e816214d8882135994e64990121898f7240a905e42485521a58cf63919b8e1e3873a25b897e721996136cd90e2d9995e2b38d5e64483ca36c84d21359cd205993466534db364b8db210184be2cf84126438d5e64483ca11488b240490163dc8f764178ffe1a48422002888264985f670a4db3357992e2b3990e2d9995e189994e64483ca36c8f72404932b13581664d14fc72aa8ee536cd91a10184be2cf8412643993a3f198fa0568452086d02a153822a0e481c2639415b4d08ad24ca9926086801e6438406114991a64b84be2cf841217d85fa63e993a658815a4048f7240a91364529182153822a4d493422b08b66657934e63c823663981d620a8db26568ec23144db3101845222c8c2a7468d2e36c534f05c9d0d4d0d32a649801e086840612f8b3e1048d5e11485f663e9342643934e6445353007821a10184be2cf84124ca992617d98fa4d08d5e64399121148ace4d3dc8a63c8172744415b4d0815a357990e64483ca101845213384d67348ace309994e722995e4d1c53663c53434ca9926086815a0078d5e64483ca101845222c8ffa3ff8f723dd913646090161358ac62b68c1a308995a2d2841217d85fa64b98fa6588d2e7449d1a36c532b0568d5e64483ca4ca8ffe3dd901674284cd4cac15a2208d5e4ca4883357990e64483ca101845222c8ace2b484d6405901a3dd8f7e64b8ffe4118881086cd5e64399120f2840611488b208699261b690164068f763df8ffe41193422b4992e220c61e22084214d0cd5e08699261b690163dd8ffe4cad90e64483ca101845272884251b6cd5e64483ca7429cdd086c15a357990e64483ca101845208686da6568506308817213598f2421d01a72b9c891b6c21a64e84060f9815a00d8d5e64399120f2845213d98e64ca840635799120f284526468ffa3ff8f723dd902a4059cde13586a2309994e6578536750421b64e815a357990e64483ca10184526468ace2d68b66135995e40490163dc8f7664b902a42185521538cf64d0995a13d8c2a639823663c821a14d8cf26538ef61a886261b65343101845235799120f2815a2b384d64048f7240a991a1538c4274885054cac426185858d47cc8b270a86913f1c5f67289925)) (q (ReplayFast.packedGroup 6 0x769c2f20b8803d768cba61eb5d9f2a98eed766c81229d5d973358f6d764c95e289861272a89a5196d1be466465719589ea1965d8f3f591264725d8b3a58d9a761c6c23b25d477518e4d760c32675fca260d85d7b2568d962625d772899d1975cca5a70a594f04d9c6d51fcbc2466546b047810600f53273d5871141bd46a51f906e0cd86e20ea83ba081932563cce1263c548f28b8361522d1be41a5487256872e26050574759055520cce251b547b656919551dc77243ad1d643a89c151bce2e38d8b05268ca26268546747890cf45e90cd518cc7624e8879517cdea2a98ee54edc9fe497ca9e2568d963b2838a262506f518925e51f89d251a94660dd89f227389ca41b94862ac8a860ed83ba4ed93262898a2e51e946e256945e5239d3e3cf8f4a52294821b18e96365994e759545f2ac906e5218e163a686d63bf91d247691d646f91124408abe29288ca23787fe7479475497d46a51f9462517948e1bb925e0ed83ba4ed93260c783a20ea918e0de81fe00f811e0da545f51f8aba41b9486385925e0ed83ba4ed93260c794663a686d63bf91da46f906a0db945e659c3620da806e0b699650dbc56a0db5d6f0bb89a175aca122e98e5d759ca062428abd758c20a7165d5f3a98ee5756c92e2305d4726f87ad748ce2a39f554f2f78b0651ccc563aa8edd41bd54e751948e51a906e3d4948a3a4947e2a18f5a5208a322ae925e0ee93260c783620da806e041813651b8a062428abe44491d647494725188e1a3bf86d651954731b89c62463837a00f506f751948e41b8a3239f8e2a51894661b58e9a27a836a38289e22ae947e2a183ba4c9813651b8a063bf91d247591122af88ca23d88de51c9d2251d5d572a989a1754ca723b9505b46890593f2d1a23f25d4f3898e1e2c15d4b46f91ba3b35d4741b8e2251a8f4639f89d274f5d4333488b574fc6ee3c98a720e85d333ac8eae2c15d2f2598eae3605d2b2cc8c09748c812747c20a22e5d1b2578aa22685d1325789a1743c7422665d0b248881221c5cf71ff887d739c95e2665ce34499121404cc2a34a9011737c2ae1635cd31bf81573358f2d054c15200681554d4cbde4d444072dc8b321015cbf3388cea2c15cbb36f8dda2c15c973d08e2236d8dca3a89c9541bd46a41b948e728cf461c2c6ee1c25c973c89c9332e8cc62c15c7728c8361718c6e270ac3360e85c2728c934d41bd54e51a906e51e8a32497831e0d8836a51f82ea0b783ba4c99967041803e643c37e07c839d41bd466643945e1af8e9a3618a920b49966449906e4729c265228f521c286d21b8836e15a9461709ca923b2590f5198e9a3618dd2377948a51e86c62a3990e65991264728ec9659c95a438898a27d947d658ca2a2fc8e85657d552436595b47591d1655caaa31d8ee9654c77a1fd594f4d88ec964bd1be46e592747098fa26250df4378eca46891c1646c7b2644d0da42bd1be42b590f0af82ca54693b563ed1a243758f32ae8e924ca8efe639d1ba554d1be476554f4ed83b651f551b28c950f0c78361540cb723c8536371891b94d4ce222f18b063ac8cba3c8534f0c983614d1c95e3758c322c1534336d8dca2c14fd346f8fd14cfd12244991a94cace923b2526b3888dde47cca2239f518f0df83a10f7c0660f7513f2a887422674ffb03d8b8f3fe91ae3e54b8b2e38b8a27b50a338e8f25086cb8e086508301e81d141fc4e22c150432cc8c05405cb3630150132cc8c95139cc2e05e84f213941d772f8fe5073c1ce00781d5400ca2a27b4fbb28c83653e3c9ea0d94f7f28c8e223a0464b2dd8d7a1928f1639a8e413ddd16641f4f730ab85fe7264f1f05984d53a2ca2a2ff8e8139ed10e4284db30ab8dab01e82f535fcc223144d5f1e0803d34bc71a25f87392b5ca1e27b48b32cd8c091b6c08a2658305101cd2a302421b033844d07bc08a71d415b64684061148d5e64483ca05684aa65581ee64e821a65386a273790123dc902a154854e3428d16657995a13d98e608d853263c421b6468406056993a07b83e612a99563579912114821a63984f66568c223458b0a72e85523b0902a6588f7240486da649864614ecd76164421b646840605684aa6558d5e6448452058853a4048f7240a8552342821914ec15a35799120f2853a13548833c68f6107bd93a357991207b8c226568b4a309995e3068ada2b1840605684aa655992e22c888265386a273d8c926598eba3b686ce65890823928daa3e3918d220c15a357991207b853b309821b14b995d07bc40605684aa65581ee2d7995e64e821a14e994d132ce7a2738e8907bd93a101815a12a995664b845264681ee13285fa6588b0e392821a653853a6578d0a1548bb640c8697464913d14ec52e056421b35799127348219132cd5e64499261a9821b10181ee0fd991a05684aa6558d5e64483ca11488b213490123dc902a41d85521b38cf63428d163ae995e6568c2a32441ef357991222c81ee64986a654041ef6468406056992e12a9956) (ReplayFast.packedGroup 6 0x4d2918f04d91730c79c6d215d0da2158a324484857215953142cd17242c50af2568a9e1b29925420ddde47247ab1dc90d21ea90ae430485754d83b654d952627e88565508a9e4f3908254e918e44591be46e9965779cb3e30259672a7926e0ee934a0c795221b18e963b28da66599505420d3ce4209535764c3260d959273b282d26495d6f3888e7e3a18dbe4d450db4369121545c1f2438c1fe00f50db436953e215954241b90e227289f22898a2e54d95325498bb25458f6e1f495221b19bd5545d542365895a5488ab22a783761b18e963b291ba46d91be475911643f8abe29288ca23787fe750952d438d0e254d518f2ac9d6d438d06e215954254f90da43895322a783ba4d2831e54886c6764918e1a183620bb9505463cab2282831e5488e963b291ba46f91162af88ca466926e7798e1654586fa39883a20ea918e2e58bb20de81fe549946a00f9dca02287ed764cd863669d925415de72829e3d551c67a3858e55438cd962568a0a2a7831e54886c63a58eca472912643850db448953e5518e1221595423a4906e77989f22898a2e54c95263658bb24368e4d779dde654d50e34389e362625e433848e922a786ca3669e3f76b8ec9497d19a39350db46691be43691ba4975de754f95463848856550906e282908254e8baa5489de63978e4e1a18d8636595067649531420d26e0ee90824d25d830bb9d8178ec8de7815e370af83613aaceaa3a98b0578cca5a29c8eed78bd1a242c5e1331a9e113f6d08e3f65e133158b05772c31e04d835d76dcea21bf9dc9655cf3a3a89955474ce5e46590c74758aba4748efd420d08278750474649045215d53676d90c63a888561bf9dbd431d54654d952278b953a215906e4318999554ce9a2ae86d63868efd431c31e2a18e9a28c9e1278c90c6549506b554906978ccaba281890a2eb9d66444911a47591a247490b23bf89be1eb80d67135e2f54d8856789c3ba789934978ace2a3a1436f3a686d60db5e2728c926e789908324e831e081839e0de837e51a835e4208285789d26e787c31e0819e0b0a5839e041811e0de87f973dc2060e74857215912376d9535332cd222258c4273d485754d8cca551953e2a188563ce899a41b953a0c7926e782837a0df946a4489c6e5495d1f1de892a74751232ea8a0a2ac9d66448912646a9e1654586fa7835e1719e9df73858e5d215d53e2828a862ac8cca5518ea241b8ede545867a38588562ea8e5e46791a24469d6f2af83ba77d88ea4d2820a54b485733295462a1953a266831e6538855431c1360da48573a89e2254b9e1654f8ede5458e1641b867a2828ab20c7926e5498bb27878772215893a54a880275b91d6431889a22581da326839e3c8837a0df89ce51a836975bd1963968d863b950a32899d6d215cea2788952e54f8ede5458e1641b867a78a88553b7c6fa42848573a89e2254b95261dc953e41b8bb27898c9a22590c6475919642a90be39687ae36180d63b78c4231d952a0a681922155e2b200995654a5e273a886fe3ca5e23334820a3c889e27565e170c78a5a782c6fe0e84ccb5488cca54f8e123bd831e54d8f6a2a18a0a782899a3a68aba0c79e123bf91d247591122af9e16787c8ca49b88f6237952a54b8c7608288120e788ba21e837a0df87866cdc1b600f49872568985332d53e384831e548906e54d8a862828cca54e8baa7798e5e19e9516787934a245854a6079b366ca87d21ef8a2e1f789ee6478e3e1228c062cf9a4d787ce9a2ae831e7848efe47491d64449d66785d94e5495de73a68aba7859195332d53e38495220c7906e2a18a0a7829de61a19506266953e2828e123a68aba0c79e123bf91d247591122af88ca3325de73848e9a2ae9de6785d1d64748efe7848999779ca0a2a18e122ae91964448e5e2af83ba2329de64d25e130c79e11332de1628b952633288de29c952e786c20a0e75e17232831e49b836a76e813629c8cc9779cb962ec8d625498c767795e131b49e0f08183a9782ce9a2968aaa54a8a862ae83ba0e8839e4d286d20828efe54b91d223491d64448abd781c7721eb51734689171755ca227555e033a18b7a27b5dff3cd9dfb3888e7d77dc8fe24288ea54a9526716952d77ccd862684f87005910e3e15d6f37a9d6d268c95e2a989a177bc13624f829577ac95a0af8989332d52623788f654b952a31d881221b8ede2d38d623568cca3035de728b81360a6829605c81d2020807a1fa9de3279835d3f3cc123f35ddf44990e1776d1d64315dd73888f367258e7674b9351755c95e7555dd325689fe0b48d9e2a48989743c95e743513f257913d773cbb228480e61dc88e61eb5dcb3ce917b3358f2945dd17a45d5dc72aa8c763b7547329d8ede51c8c762095dc33898bc639d499b0ee93491d3c74e2665dbf3cd8e223c9503f2578aa637a903d755cdce7555d6f2578aa675b5dbb0c7839e0da836207c82da51a5db70ed93cd76cc95e75b5daf395865b19691b976ad47e3955d930bb9d91))) (q (q (ReplayFast.packedGroup 6 0x61803d7c7cb323b85f1b08988c57c5c8aa2535f133a490ad7c3ccda7bdc91e22f5ec71c98a75789cb7274c4bef110803d2f6cbda2fb8b05761c43612d5c5330a8b05550c43212f553f3a59d8554ed09a1cd55372df801a11355331209b01339d0a63fd4cdf3398cde2c1552f2d1876554ac37e085839d549c78a27b51ab51f8e4d43bd0ee46a51cf2cd9c422bc8df541cc6ae41c91cd35ccd7237d552305c81c1448c67239550db27887f522dc77a22d499b643914d215d536448885628990da0c7899a0da4c5731a8c55541c80243e4f8f2738f8d266c132266476302087614d2ca6e21e526f2d387693e1c77246b4dcb28c8bf63a1485754e9ec6549953654c8a7a27d91227bd82be5489542372953e45f952a31d8aaa3e1898a2f091162af890e237934a54b9c52022876a2ce8b5621581321304f8754c82be45f952a4488d9e54182da0b98f86215517f29e89f623d872e45f4f87448926e3e188ca24388de4d2952e04c829a0a581aa080803d3e1caaa31d8a7a27d91222af91124459dda2f089861ca9c5254b8772266813224e82963e1886d372c2be549953229e89f67898d86372898a2f091162af88de23d952e54a8c762aa9c520228769789cf4e2158bf613255230af953229e89f6789953e365898a63e91c24d195217c2c76a2d18879789de26448554f3d3954d7c1c3ae7c0c212087803d7becbb27855ef754d91220d6899a7bd91217a7de9e3bb5c532479c51751c0e62ec9d457bbcf423888e8554ed53a4d283ba54d553b54d95327b1952654e9eee54f890a27d912249b9efa0af9c7e54188560b682e604c831e643836a00f89ca07f9eff10d80d17bed1220d69ef704c90d97bcc1320d65eef54d899a4488a320c79ede2155eeb3cd8ea27b9ce223c85ee303583597b7c1320da4d2722782423495de32729de178dce1a78d5edb2fa8b057b5cb5673f50b718190b61845ed327a83697b3d0ce4475ecb23491ad7b1d12228b885604f9ec30c783697afc72a3619ce57aec6fa0e85eb743391e23c0591b1cb8a8a646898576addaa2625eb302087657abcaba0c48e1a43b91e63be5eab22594663be5ea746484c17a8c92679e5e9f29a887d051c0760515e9b38e86fa3cc5e973a49e8f3849e8d77acd8677a5e933a08b961eb5e8f3298ef97a2c6f24755e8738c85863604cbf2918ef9270c9c230487ad207cb062078cbe22d5e834769e7f64b9345644cc1e2c28bba313910e44e4c333848ef91ecc7b2644898122bce9a3848efd209cc3222b882577dc67e77d5e7b1de88b979dceaa3b951670ce916571adc6a2605e730e989ea29c8f3171fca7a3679c7d79bc6fe76f517f2618bc24458abd3e4c8963488f9245f5e6b1dc9da1799c32a00f5e4b3849e373a48efd381ca6e2314dfb3818ae637e41d770781d61585d6f200889973ccb167075c7f2af9c6a2625c5f0ca82b93e1c7fe07688992b7cf862b753cf2ce87654d1ca9e3a586c63b251d710c866546fcea23c851b37928f2146bc80222551a320488b9467c432195519301b8076267516b02f89ed459c32e00f4ccb2ad8cc9457cdba4d1514f2899e35451ca3275b504b17a93cd0f7cb2e0f74f1f0f18f1d0f3c3ce412512f11e9c7d449c3ca73c508f2899c5d108c3c6108457b0f3857915dc3ce15d457f0f3857d15cc3ce15c442b0f18429109c3c610944d70f284d5133c3ca13344d30f284d1136c3ca13647371c687351cec71a1ce473f1c6873d0f6c3c20f6489b2ad8899262c95a262498325689812afcab22af4eff2ae8efd3becaba3be4f072ae8f05227cab622748972ad88950f8c3c20f843d70f083d541cd08e41c50ff44990fd43bd12643b4fd74498fd542ed12642e401746480153e7d1923e7509746c90953f9d1b23f9510f46c914d43cd1a243c510b468919d43dd1be43d50c346f90c143ed1d643e50674759065422d08a45a51074229145429d08a4294fbf4438fbd3e8d10e3e8506345990613f0d1663f0510346b915d3edd1ae3ed4adf44b8add292d10629250ff4428a4943ed0fe29250f74408a49270d0f627050f343c89c143bd0fa2704f7b43b89c1005cf7a0055e632d8842f0f1842d759cab27595d0f2878aa27435e2b0c783a13c0caba3c05c3b3859c391d3caa61d35dcb28c9e29721ca2e77259032d49c851d7c71e1d7476b1c78769360c96636042bb25a82b926ac95e26a499f257899d269c95e26948271c988251d8c71e1d847671c787651e2c7221e2415b0569901797c3267135dbf3a89dbd74bce2e74b5dc32e584c9553ce7e1329dc2387954d796ca2a2fc8e814d4ceb23ab8cc64d49cba132477f1df89ed795cbf239d5e532bc8c05793c312190474f2578de21d3550338d9501792cde23709c91315cc5651b5e4727a836178fc77a27b53cf17785ee69850db54d90da2158a2249b83b60ee93ce4d2831e6439e370d8836a0b79469659c7c627b51bb25f981942bcda642b485721591ba54d59271528d2546ec3b60ee93ce) (ReplayFast.packedGroup 6 0x3848e9a3299ea9866c3361bc83a9865ca6e0e75f432a29f417e7c4867e7603b19ea0396e0c46e81b5aff6bf9b817d7ca967d75c7f2829c7d646c9fa64651473d0914573ecb3673e613f0ca839d822c4828216017177a089283c7da2835df72869df57aeca7a84f49972d38995719cb7280548232089c65074c17a07443df0cd9eb90f0c3c20f7474f287874d864ce3638b9d327248f292b5c95e2b548272378772225418b29d818a209618f0c7836a6439469862c9621c88a3238889ed7b3ce9a7b35b973748ee16a4cf5a1c45a6f6a49b9617485e669b5b976dc9bde1769a816a4db966a485ca6f761872bd8aea303a172301618304c8c09437c9f62a38d9643789893b1d1da64b8ec585fc936857617b1c78b022ba8a262679ce60bb8df53adceb629d617704fa16d6fedbfa6c78d026ff4eeb29c8ee9804e0124c0617324fa15d85bc71e1c88a2e1fc616b06ea1670ec92110c2c93a0c24fdb3f68395853ce3a8536163247830b1c787260c2615f1c7872204d8a2e1fa615b1c98722750615731e8ee1854ca32258872238aa14f0c989ed852c3b648e61473748a3277f61434a9872e4ab41fb07e882222e5ee73d09ee584fc9f62af499726587697b6cbd67b6547b286947a77d476f0208b461db613b3338cc22c1613753694ce36594dd84cc3524ef612f30f8b0581ac0a681a512f0f1912d84ac0ba050600f01fa00d849cb3e01f8409848cf9e406611f2fd8f65846cb3e12c8072102610312ba101112c0f63e88ff100cc4e2137844a00c844d410cb7e41061172e1844d410cd4241061131f78149843c6de1c0444b2bd844a00f610b2df844d841c0ba02c853d2fbc4de2fb60a73b9a0a63bb4acb2b28579840cb7e83fc0ba11360fb058a0f730884d5313cc1e31360f301b814983bc6d21c060eb20a8941839cd0a15460e3281963100cc0322c160df027a0b1836c6aa1868575835c62610960d3027842d833cc261355f9f2c58d0a2d79f9e0f660cb3428b5e2ee60c708a81c5830c0a682c60bf02e803d82ec22a15360b70d480ed82ccb6610a60af059a07581ccc2681c60ab3198b05829cc7a3da60a31e59379827d4de1b194b1826d4d253288d253154af18794ad825d1064036093059a07381c854d820c25e820608f01583d5822c5ce1759a89821c04e7075c9f7278c4d820c16281d607f0159c1d81ec7ce7326077309855681cdcd6135606f029a06d745c55674581a181bcb6281ac55673a8429819cac22b38c4d818c0f6817d0a63e959f705884d516ec5ba67d85e269445bb16e85b66775f631b99f61816cd76165605701a82767fa605330a8c8d813ca222a98dce7395c670859c65812c7d62ce80761da42ab28188de2af41830aa818200f60472818a822af60435049d0e505603f0cd86e20ea603b3858bb23965ecf23a8ca680e8efa26d89be2af9ece225603b47891e64339ce222589b22af6037281890a431603301d8b3a1f587656e0db826bd8d166df602f30b8b4a13b8c95074c4ea01f81d180acaa62aa9cfd809cb462d38ee1808c612807c2ae167601b118846e690601734a9041804d3062e992d1803cb4a102600b4c092d223892e57cdc3ba4db41c37cd8e5d05fc17e54581c13cfcf3e1c3600701e8305800cb7639053fb3bd93fe4fe5fff3ca8f2e38d9d317feca7e2af5ff71bb91b17fcca7e23f8abd7fbc0827fac1720715fe705e81c57f8c9467f7cd6222a8d517f6c086023899d315ceea3158ee57f5ca3e2255fd329188957f1dce67f19d117f3dc3e3ba5fcb7449ce60ab9fc702282f57f0c43a2e45fbf1e188b90ccc9e60cc88ba208803d44fca1e44f5fbb28787f51c2cf4a1c2551701e808226751b37e29515315cea231591b17edcb3212e551754587fb7e283aa0e983321fe5fb351b8f2d7ebc122042803d104c07e1045fab3a58ec97e9c86a0a65fa374c94833c994823ca5f9f2ee9f9b4418ff57e5ce9a4315f9329a886d7e3c78608088b97d5c13a7d55f8b0de832a0e85f873398735717c37a7175f832aa9f7f3228ee917cddd20b486be15a85f1450cbba03d906b3e891410dbc36e41a95517dec37a29d5f7722a89497dcc06a0715f6f31e8ee9799c3327995f6308183a5688df626885e0f1b99e0d43bd0ee3975f6b3268f2151dcab651d5f673358d51270cab61dc89c17d8c38a6f55f5f3a58c463b34afb2be8c957d6ca8276b505343f91c917cd05217c5f572fe893e1fb5daf3669dad7d4cc7a14347db28287d97d3cc7a13f53fb38693f91f6c9fe28694411efc7da1ef89ed7d2cb7a2dd89ed5b2ca7a2624a0f5128a0e5b2547f51f89897c7cb367c75f4738690c74318abd104cb4a13d84117d0c72e2615f3f42093297cece567cdd33e2af53ff3848e164ff55e73848e165795f3305984cd414ddde414547b51e955176bddae7625cd7735902d7cbc13e0c99c6d7cacde63b85f274568c4d431d0c6444430b2aa8c7621b42ff0c280220bf5f233658e554d4ce223c993523cb4187)) (q (ReplayFast.packedGroup 6 0x3cc6393279839d8d2ccda8d241573d281558e3c31e0ea638b1e78735681c22a8d596362449685677da0268185e66775dbb76e837a8635f5b2829f59771dc96771633f5858ca658259633d399617bfc11a7bf603b284a03945ec6ea45e56cb27d96c984fc9f68cf5f4327e9f415d4c2765d45cfb34d9cf97b1c37a84f54737b19471349c8f2349417f257817d751ca1275143330ca83314d4cf424d447b327e87b11eac8ce1ea62373888f4688d41571ba917a33581563ac8d5a31b946d205c81630f638731f893221e638319b95c58dfccd67b9637b32994c98ddc7261c7887d8dcce923b3636f25a8966165632333ba34977ecf4277e478720487858c2e3228c296398c8c90a8c8517b3d29179746ca227465ebf7af93da19c93e9898cea27a6a25a33aa2618dacb4a0f98c958a1c13e8a161d324aa1d12f8cbe28da50b742d84c18dacbca2c16367206818d7b1c9627b15ef73349ef58d8cfea81f562f4de88ee58b63578d5937a24596398d7c90e23793818d6c1127646357243890a4e363532a09329395ce12395634f4e590a24e1634b08389228d1c81222f63433228eed448dc3a44893d98cfca7a260633b25a8966167633710da1b98ccc81224788798cbc9323555ef72049ef51d6c75a2675f0f2049f0d8cac0e61eb48b7204891a22d5d43204891e75062eb1dea2e9518caaa518630b242a309888e22221551ab46a89898c9cd9e27f91224668bc2774632323a962d7adcc9a14f51af3299eb646b547f2828a7a367947e89d631f23fa1d98c6cbaa78563170c682da0d763130b28989888cc8a06ea221788cea27885d2f7f29d2d26add1226a8a1e73261938648f258c3c90a23f96298c2c8de59b5cff2d19cfd8c1e3064ef86864f663071a2868e524499703587ad022c08a2655ed32739ed18c0c55673a84218bfd08a40351d338491d18beca2e0ba80918bdc2ce2b762f324d82918bbc3fa13e61b311aa0dd10fc43e86c5d9f37a9d9d771cf3a3a89dc58bac20e3369d598b9c7a6305cc1675a62e34178691790c68679062df030844d8b6d56a5249efa55562d736691213f3c3563f39e058b4c0d678150ef286867e38590ed8b3cc9a3e151a324891a18b2e1c613e62c72e98bb253562c30ed94018afc8f658c595f792995e75e41f70a4829a07da2bb02c803d8adca2e24d87f57c8c9fe7c85efb2849ef98acc04e0f85f0b7c288718abc12a0b98359545c8621d846f738e86f6765519324e82911d4c13a0a640931d491925459fda0244f872338f858aac43238e86f61995d7b2a39d798a9ca122e9877225690ed35ccdfa6fa475737e8a6a2958d721d58b4221b5f3b2829f398a8ccd67a6629f22889ed8a6c93e3584e632e98a124428e6226f9d6989dc68689d62972ea8ba6530629356b867a530628f4d686724d9628b56f867255f62870c39c711dfce3e1df61fb13aa1f98a0cf6e6355e233ce9e2189fc32604f9c7189ecde63718b05540d502300626f732a26e1d962772ea8e51434c8da43462732e99df5357c722357626f2d184fd7afc68a19f9555398d10a78b8e627af87a589ace3a1bd8155899c9ba43d62633bb9e8670f625f3658ec9383ce0e2b7625b3798dc672f5d973c99d963cc5c5724a9c55895cea23ce9f6d894c80277690fa26e91ad893c07e87d553f6dd85e269c45bb16e9a626cf85c2680507341c953d37dcaea2c08df5892cb8a11362472ba8af63014aef2b88aed390caf62c08e428724eb72c08afe1c98eb5890caea2bd8c0176ac9fe76a623f2318d3e22e623b1b488ad88dc6ea0554657199865638c85997b5c08e7b5602743c8a491d7e0261d76233021840d1aec56613186b988bc7de1f4622b0f98611808e02218262270ab85992bece3e38c9c3d28ecae62be485b0429d85214c85228e8859886c3e613e54ab886868e19f94a9888c3e614353cf1f293cd75ec9fe75e621f2d2840d2bbcaee323621b4f1867a4fb47831e0811a1fc621703a8355884c0b20504ec73a48ec5875ce16875620f0d29a11882cb4e0209cfd881ce3a3cb4ec73b19e49880c7821fd61ff2349ff9080c2020a561fb05e81c91c3cf4a1c361f72d4840d1e1c78623161f3336820e22f61ef1de8ad587aca6e22e4e571a18e55879ca0a29f8d9e71a61e30fe850d877cc5e2c14bef1518bee15061db234966d875ce1257c61d31de81f9448ce1644861cf02e814971ac8f61cb9c6a2af5f6b464835d6d6c65a3945aeb3829f692f3cbce2f99d31572ce1638495c96b6dada3668d9655d5adb5618d9e59f46a31a89aea6d686a66e746a31a89ae21a79ad91a8c6aa1a89b4d872c72225889ed871c1a606c803d870c9c6277835d0aec31a0ae61bf27189de0d85e472739e4586ec3220345eff1e09efd86dc9da259859a19861b31e080d1861c136861a16d5d4c0b201a8149040d75227b40ff03f80020404e5339489b639861af0c99edd86ac6f638e832647561a7184860635d859d868cea21bf8f2579ec92a79e619f) (ReplayFast.packedGroup 6 0x2388ca67f48c317c3c2267c35afb1169af932fcdc632f5dab2a482ca76a63a329b886d1bdc6fa0cd83a229c86f58e3e45a3a0638b0bb89a58c4c6fe899c2068e35f7b3a48e1223588027a58ca67de9ea9867cca68678c31414d0527d7620746d9f5d73dc31e73d619f8679f7b89991d97a2c33638a9e89733c6fa8815ab3733a3a1699c3ba27c5a3325a9f793dccf7219851af35d91ad3f1c3220da4ea73a99af66ac84566994ea73a99a461199a313a9c45a11f9aa128ecea63f18a39553caa62888dce55345f3367867217c61d7014a3896adccba30f5a9b6ad84866a660974eb99097dbc93621e5e2738899f27898f251eac72e1ea591b03a82ca6464c572a98ea23155f3736e9c917b2cb3234a8c914f3c8624f35e872ce9eb1722cb622eea0967225dd74408cad772c3265234d2f0188d2d763c2a28f45d7b0278b6211e842d744c07654b5aeb3619fc95e9df0271e4ce733983c157ccf567db55ef0f78a727a655eb081a199578de6627b55df38a8a3277288b239f55db38e8665227c772239889d575ca3277555cf5fe97f618797a556fd7fe3b0981932fcea67a1482732f88254fdcab27b29aea43c43670d993f60ed95e10bcca928c440930bc8091569cdde74650d32a6819a434555b7699d114dbca3276e43670d995e14a3dd8e0e5436755695f24a38a8656f83ba4db831e0e783aa569837a1b48e9a57395ea282a1d643188ca782412b04a8365573ca3286355bf0819f35556d28e0c795be1bb8f3e74f83a20ea95a657b95e257a8a5a2a78a0a55691ca7389dde2af83ba4db9ff60829f6a57695de0aa88d275e95ce91895d591adf4a30263f30c7990e8fc9469556ca9e4d19d8a3618d965569a8a577646736e8dd672f645f28a9e3d1d2ca6e29689361d2a45d918c2be721913e4fd82ca577645f06d88717a7caaa3229e9d7fbc8627fb5b772d49b75916c9ee1f183698e2cb128e264072d98c269015c177419cb67228ace3c75bf710aa0962ed596b65a9c161e79bf5915cb3232364532a8874221b644b1bf82263cc8a6a29c88c627983ad847cd9e76a51f347ca11e3a0626b3d2a2698f1c13e71b62b30c682da71d61bb13e88557cae18a4b259272ea992505dc1760715c371a9983d694c31e0e758df4df854a595423308f823263759df0c8916965bdada5a8967a36995812cacb2a8ac58eb63a825265b50033028c0638a9001639d8e670d9bbe33e9bc1639dbc66f48d126f6508336593464209d7945cc13e45c553f0df839d4ebc48a11c9a2d412d9de412953d179c5e669445bf16f9a59171c5c616c85da69545c769885c66cf4c6b31a9f294eac9be3be53a3384a3c942dc12a42d539f044843686e85462e09b8d42dc2e60fc90b54e1dc26797806e0c153773808e814dad8e67d749f327c93a94c6c6e61c149f34e1870227c93ae1bb9385483c6ee0c79e2a8f183a927cd376912936a38686d63a693864838a860ed931a1b9831e78a83aa060822627c8a2e4e890c6237939d913c6e61c0644b84393854d8d3627fe63bf8ef83a9911cbb223781c1910c60e0af8396064850590fc6ee1c04f533d487111abce961b183761ab643b08983ad8f3cc7a3d39b957d6e3ce8e350733859f591b0ce9615a86c241c64373b984ca39f8b763aa64330c8811671b4c6f31b8b0590bc1ae06f803d90ac8d27fe9506444612f154903272ba0c1421d0863c759f33888f2d67bc9622598a5e298a12d666c83e1e68735664cc22136598f2df8219660cc7e21d421b086844e03289ed65fc7d68fa401f00a801e052597b65e998e0e1838a6648456666597b65f997a0e399e165fd97e0e399f211599ed65fd982115997d663c3860e2998d909c02a0078141908cd02313641f33f8c4d906c2a20b564172ca85ee01783e1904cb160f863d3187a3d1903c45a0f8640b4039026901c42a00284d5900dfee81587e98e5c3368e5a3ff29c83ad8facb3a30354fb28b8d5e00f81161fa53cb53ea3ea0ed93c98fae3ea536a3fb0c79e0d3cfc6ee3cf63f70c7836a863a3f309fa3ef0de839d8fad33a0ee94f98f9c22686663e350883ba4c563df4d683ba55e45c38f785d61709b458f7da0a16a99fd8f6d94a1e79bb9708cb4e7ac51af17f9c21439c8d646b4fdb3f690e5070ca0a070420324a82018f5dd021038b3e1fc63d37418ef28348ad215e4403887850610063cf06083a18f2ca0a2e99d664cf8e4d74fc31e3d18e2274f63c774fa3c327381818efca32060c36a0d880b201b81818eec07288ccb3e10360d725a895e0c15f6b28982ea7da5e0b0c79e0976ccea23ce8edd6ddc60288c5b53026804608b80f5425cb1244b87364258ffd6a2ca2676c4093287809169cc4668355a5b69c9a5a6d485ca6d05a7369c9a8a16a9b7569cc5a616d9a718eddb721879b4d8ecccd23a89ee58ebc48681f63ab05781a18e9c0a610a5a6b02e84a60535a3f68f9a6a11b9a298e8cb8a549639f3868641541cab629f95058e6c95e2598e018e5ce3a)))) (q (q (q (ReplayFast.packedGroup 6 0x48488f2649917249940272bf830a4c087a60c389a61c78af64928a1a0dc870a3cf8cf24c38e9a3848ca67a391da4778bc20d080264be82f2361927285a9e9d0d0de2e4428a1a2698ab6890a01280292d26309e0639787720d090f11c2c9a61e9830a0dc924a0c3930a3a586c64b892fa2a8a1664c2871e1c98afe2ba870a21b887206e8c911c2ca9e2328936890a0124b4870a1c3c1ba49c470b286871e1c9887e3108ece47291c242e910a7819df603580ea4a2954249943730dd8afe4c08aea4b688022358a9a0dc930e3cf930a32386c6311987e41443732ad8e9a867430b1e989a60dc830a49283b2484889a4b693264c286c63a58a9a200924a0ec92120dd8ab61c3870a4c39e4a47690f61b99869226c71e4a1470f1b4889a1c3930d226c6d657a92890c2c3721e989a63ad889a0c28a8628283b648f8f3e234925a3a68e1243186d657a9229226c37628283b64958e961b18f5648f8802234a1fe90a911226e9dda656889a076a03e48a988e5548f4a4964f571c7927a4894eb70dc83ba0ed91ed009ca1e2a9871e009803a26782f673943730dc8e438fe87a52abce9a1b590c50dcc7a60c383721c2831e4c38eb64a28e421b58a264be951a2ab93093ade10e1e943730ee83721e9830e481870a488932649d921e27ca0ee5464aaf3d592ed292c6ee78a437326987a64a6931a3d58f4a44c896e20a8aae2a289fe25688022ad89623ad837243f8a4a90a91ca63e93b64c2529b1e9830e4ba8a264bb8f563d2a17a29692994bbd31a1e952eb69992f94a6dc624a652e74bf8d964c452cf28ba14d43bc31243b42f737a82f5414ce962ad8802414529b0c78e414a1d27249ec93a06e998149dcaa285e508f2899ec130cc93231fa4511e9d2864ae87a60c389a630c908e2a19275423c8de42352774b092ca3848e9a28290c61b592cd30cc30e4b08a0a1e992622698c324af88ea2a18abe446910a8c692cd30ccc32423d2a2861a14930cd2624b088de2ec9db64b18a828119116446992e4429e2e7629efa78e92764a080ea48e9d824d18d964ab47a70c392c2269927a480929a48e92ba1e9871e7d592a22378a0a423911230c995a4b295524b3d5ea4a0508f2a18abd30cc31e04c911664b8c3276d92c530cca82762934649d8d9642392ad1e9c7a6269830e49e92024a6923a4ae92be23a92e64b392c51e9c9a60c3927a480929a48e87a62bf92c24af92ba28281321c78af64b28cf230c8ca6890996a4a852e70c792c228281322a08abe445992e7629276215a3c60f9a24213052cf269830e49e92024a6923a1e981327b089ce86847a74ae92be23a92c24b38a0a04c8f6e7b08a2628b92ae4a89eba1dc91164468bc278b87a68509dd288892754b8c2ca4204c33269830e33d92ba23a8afe4b08af64b28cf23da8e9a3298c3270391e624d9ce27fe92a54b7c6fa8e5525f3b2992e49752cf2e58ba685d92a1349c8f22848ba61dc8d254aac9f671a430f0c3a44e85292b94a6c3b64ae430f913830d179da5a4a685e6171529b69685d2171430f0c39287480927b0ee92b91c0cf4667c430f269830e1c089a61b9830d490ca327b0520b1b19f5d29ec8ea4b7931244c83761b195067d789ae4d8430f1c792ba48292c681392ae25689f629e92424a8a15e04da17e85c88ca85b92a64af8bfe20092627b39eba7ca92ca444911a0c3832676f8ea28518f364159dda4fd92821b4927626fa471490c71e48292c681392426568a32872831e4a095527ca52434ae88de4ab91127ae520b4ae92424a9a17e4a88a062379209490d2ba0dd86c64908e964ae89ae28195064a891b685c9f5e4af5243234920b2a08e9628ca1ca0c792827ca86d67d151333a68e964c44df73888f4273449a74aa920a4bc89a64bba10e4a18e1637d927a4a6a48e490831e44c92e227f8d9642093460af91ca47083627389dde44292e628b9eba84f8e4e1e592cd482d2e68e292e229e8f3e4bd929a3a6a10e4a183ba482932692292e98e2cdf649e90a29215b43289a38937dd29a2c0803a168859a4b98df64a183360ee9e0e4824df716889a64bb867215aa4924bc8df63669b41924cf3e0db92f58eec4b28ee648f0ed92e53d6c9f642b49a7269920a0ee92e5269d29a26992e22a48f524bc8e961c48f5a3d192ea4bd92e692295ea4a1648b0ed8e1a1b5924280d831e65392cd269c71e288a48a37789a64b982ee921648b288a48a4a1a1cb38aa1c9922d29a49ea48a0db9d3e4bd648b92192e5872c33687264870ed924178eca0678e648306d8eeb049829932dca5a3ba4cb332c8ace32d647f0ee939991ecaa673961df31ca1dd422d08a4094b2b1768b2991dc862071647315a866a18f4d273499e057a0d916680c24663b551b7928d967a051330bb9d7d0f1c2ee546434b0f18b6644c43470d19a020d498f50d1c34a0d1992991bdb561879b79918c0720535aab11f9aa9916d48a1ab5ad76d79b921879ad5661c38e0e299858f4c39e29b9d1d7f4c772) (ReplayFast.packedGroup 6 0x10297de5f48b3e5f98e821fc8e4a12890614a2cd4a32352872d8a3a549fc38a5f5527701d9cfd49ccb161188b622ee525309a80f5492cb7249d400f00397d1425c95e49440571e79095003c00e5e897ca11f924a0158fe640b9272153527725989622cc9c5149cd7ca3d5974609a825e5b9922e5c54f5708a8236090824e5c596e65f8806a02e84ae84440575f2847e3d583d60f680562c897e9492d7ca11f8f560f497e62c583da3f9902e49297ea13f8d1641b856213082465d1922e499524b5f2847e3d597e62c583da3f9902e49296e6499922e5d1824615352675f5838e5c54057257806601597de1db9715492d7e65f2847e0f4895e03584c241b924a13e879e1db97dd496d7f227689c65f98e82495ce4a4f252531e3879e1e897de54597e1492c04e3d5847e0f58ff23e8800e5e89f9e48f97ee14c974548fc09a09080f5418c79e53a50075f989da27197f23a08e4a5274f5725985a217585aa5dba2265f3442f01ea0d5003c41600385a23d59249003c00e18797ce259861648f400f10b8fe2741800e11684261088b6602997ee14d97451a4c06e835442f11683da116895e1a4400f116841625789da2778666492800e3ff8fe610b86932cb8b225f797ea1dba08e5c5442f00390064188ffe3f989da2778416199924a5f68626116895e25aa40e010805e5db86920cf82f9003c9da2778416199924a5f68626116895e0038ef23f89252798842e5f98ac2903806601397de81296e5494c45a2578002027a40e90496e62cb97e681297dd493c0a6108524b16885aa8db97cd003d7da189845a10997da189845a2b4924a5f3857a0038421492c9da2778416199a33948fc96a167522f01a896225a81728ae522b5df834e5bd52275dc834e5ba52232d9a0c28bf8cad487c84a627504b21198a5179c9fa52145db28b813e65445c7412921e80599e21769a1516fc5be1719a5916fc5be179521f412a01617285d2679521b1089cda4495217309a0de73684d5096c04609680f5484cf6a3d98e6e3bb52070ab82f947dd4220ec938943cc2be45f415743c8155425c0524254ccb0198cc947bc93692051eb3ac9ab5478c1128cd51c74339dc546acb1e666507319c9071080c10e0804a7f29f92a93d5c96a3d54efb2cb8ef92cac48a2ca517330a9ec944cc27a7fb4d2f2c98d2d10fc07269a433b0ce843d43fc4f680350f38568025433e1620094fcf2858fcd3dec9fe46a4f57277a1b510fc11a10f4efb019873d227cefa519889d1b7c6de8404eb770f8afa397c4461994e4301a9521383cc22058909239e9cb645584da1b18c51332cb2e7e183c1327c0821db886a7ee952d324cb227074aff059a0f529ec3b229e4af727c83ba5104a7b0ed93b11d6caa21d649bb29e89ba68f846611d9a4929eca7a6a6847e1239aa529eda2a689849a68d49bb11584626be49a7277839d260cb22821489b28b889304b835d222c456091854e40c8fea72b9c1e2b0a3a5209c206151480f1549cea10947a72b99e511cccc261a984d11c5ccee912430f385831243a40270c380264a7470f04d9c710dcce1a0dc430f0c380260ee91f50c3c0260c383b648b437332988250c3c0268fe92950c2cbae78140270c380261e993060ed92520eea3fa486402726987a60098a0a2a1830a23a8abe444995a0dc870e1c583b63cf92591c5c70e0098a862698a0a0c288ea2af911664b87161cc934636583b6491471726980260c2870e2a18a0a23a8abe445992e1c587321b19f5e0ed923d1c5c8ea1c587330ed92551c5caa22a18a0a2af911664b8e961b183b60ee8ece48991ee31081ba8dd470f26980260c28a8628288ea2af91126568372445992e0c3870e1c5931229e934649d92e51c5e43e1e9470f1e98f3e26980260c28a8628288ea2af9112656837239083ba488470b28b871e1c887e61fa813e89143733a69e8d0c2c30a1e980260dc831e0ee9e0e48543730ed924d0d0c6ee0bcc3360b3d5da036d5ee14c83a9009c30a1e9830e2698ab64c0837600983424c28e962a786c60dc930e0bc8ca232786ea1c292fa25689fe36590824d182be0b082ce46d91ca470992e43e90ba777910a203888a2248982036928a38595464978f7a499a28680440db27f91ea1c589621c8a14e86a8a2e499a0124b49e0639387320368e0d1c2e17a2969e290bcc3424c286c62a78e9600983760c293020c389a62ad82f24be92764b688d6894a2050bcc3424c286c62a780260dd830a4c0830e269895a27f8d9642090524d182be4b691ca47190ba45d82f2804a00a4b49ee278143734c28ab67a59f7a47692da64b92763b28d964be4343009830a4c087a6269871e3cf930e0d08e9a3299e8e4be91de4788a264288aa64429e2e4339176739927e361836e89d928a499a1ae4848d267cb92d10d0ca9225680260dd8afe0c293020c389a62ad871e2bd8cf24c38e9a3299e8e47691e243d90ce45d88024b68aaa0bca242804a00a4b49bfe1dc894e1c38cc90bce17e)) (q (ReplayFast.packedGroup 6 0x4d08ee10ccc20a541892e0cc96e70a5806a0a4561f529866e4ef55f3334820a24b88be7568a6e8e44333082803e0cca1967e355ef8c19581576ce1607052f357685a64bc55db6d585ce67f55ab009820a54151430278b6245055071c99505568c4aa2dfa2dd564dc1640a5533564953284095a26c084566ae55a31169aa9564da76693849611999068409a3954cd53264c847e64755331229531563c1e2550cfbe40d551f2b08ac632b45e72a285e5546d50a35655071c89506009550b336802684e550724b88b9006c02e00683053f6c2d22a48fda77454ff24281c1467df021fe46570c9919e10c865619982ae7914e8f741a0dd170c5c23a399e953adf4a30354af28c9d21527ce168f254972cf8c05521dc6e1f4546729c8a5a7df54576dda3ba13254532aaa341510ce220f78f254dad5521b19369503c31e8ef9e29501ca6e29681b6248820a21c80760a253f73658a7d4f4dc964f453e73cea1554f8dab219853d716a85b26a552070bf920618253d328a8e223d09e554edc3361bc9f054ecdeda13253638f883b647d535717ea1f5313ccfa31353472c7805a1cd532333e99114c6d3be529867e5364b8f03b8b8e83753132c58492707530f0ed80ed360caaa21e458b1628d814c2ca2227b53030099fa233c4a0f0908afe73585551f6ca0e1f689f628094513acceae3ac9cbe7ec43df90f83dd3c2cd9a3c24f5b6e98f5a6d552fb3ab8eb27249fb14bbc0660754f5b1aa9ae53c2db5a4d14e8f69d85ae6974a7b23f93627d743df4be8a7a29c8e8e0f793e93a3ca7a29c8e8d3b2cc465a14e8f0ed83de56e4a7b3b2930a3ab861616493023888a7a1b18eb229c8e8e29592ee3c28f0e4c3856a1b183b63d6923a50783a228889e60ca9fc639b8dd66cf8b0619a8b9210e93bd4bbceae185859229e8eca1b192ee4c2530f48794214c0d2fa4c0930b4f683b655e53034c292fa3ab8a7216486164c0530b4be8a7a3b286c629c930215a921e6cf867250a53070b482c650753030f793ea0ed95b94beca724be4ecb3b2930272896054c0c3b64c09ca23b2530329c94024bec6fe78a4ecb29e8a9e29c8e8e4be960e5578d9a1b28eca470910a5818a0a8b583de56752fb29c8a4a4be8a7a29c8a4a4c086ca2a78a723a3961e3668eca470910a5029c3a0f795a14c0d3024c183b650353071b28a9e29c8e8e36683b62828eca470910a0f7a2d64f9530329c8a49487c66e48752ff3d29f6529ec6fe4b98a792cecb3a2cd9ce529ed3024bf8ea229e96121af8ea25848eae29c83de16495c68e0921d29ed30229c9f623a88a794c0cea229c942e5159f620ee93214bfcea229c92fe78a93e20ed95994bfcea21bb95854bed3d60ed95654bdc0a62d89bf54bcc5ae68652ef15a9b55228d46a0d7478b22887894a3ca9e0dd928e4d152eb0ed94054b9ca7278a52e3021a2314b6cb4a7ed521f15a9b3d412d04a48798b14aac9da277865d4a7c236155529b62083925e3528708da069269ca66269527f5e398ce25f98a5499cec2631525b297895e2939ed673087ca21e504f11b92853eccfb24135097119849a5ef504b2109049258c38e2584fab478803d3d5c46618784272d98425258c3865df46df126a0e51a7cfaa068459b3b096f5102c52e1974303259896a166400f003979a257896a27789c6499807e49f8f56499840a003979a0c0927e5f483e65f597ca2938a6218084f63bb97f25fa8ec225885f64a7869e1b797e61269259102c00e5e6927e499807e257896a27789c61028f570da82f9102c40a003979a0c0927e84684a6425440b003979a0c0927e5f486024a68409258d7ca258896a537849a11984965f997a25b980ba48ba1c65d18f564e5527f49f976d4a7d7ce5f497ca27689de5e8866211994ad1a7d7ce5f489da27797da197861a1a795a94a6d7ca003979a846906e12697e5425d7e65e897d2003979a27689de271860217d97f23a097ce1988e4a187951d401e1b211a9d39203c46618794a51a4c9de27183690c0c96625a859a1a4880e5c5800e5e689da27786620c096e601c84a6100480f5f397d6003979a27689de01f880e5f48662169900612aa231401c00e5e6807e42590051a4c96625a859a5f397d64a7896625a859a5f386925c597d220396e6003979a01f97ca125929a88c92a94a6d7d65f2880e5b9800e5e6909612a97a2187826a4a650975b997ca003979a10497ea2988a4e5f98d1642592d255a958e54295f20fba39a5648ec25fc52d325789d627187f21fd88627b5480f5f297d6003979a10497ea01fa3ba5f98d164a797d2126900612997a22d8861e20350075f297e6126800e5e6a1f640146930c096e65f586924b4430303597d6003979a0c092d30e4976d0c0c95e25a89de27180860da83014aad7e6035800e5e689d62719d025f787f21e794954a7c5a65f4529b003979a257896a27789c616994fe4d583ea7b783024f4834e5db50631e39cc1102c00e5e680865fc96e627589da2719caa) (ReplayFast.packedGroup 6 0x581836e56e92ba5a38f625a28d9a35c945b1bc831e75c9f6a1b8540b06693594fcd45a4fc979a502589f5a4987f0db960561aca9e63c57f3009a2615fbc3e612e57eb0f7a2a15f8cd4e6da51d70c786f247589ce04a976e5f797e15f9d10a7be576f0b685827174fab73d837a081831e643976e8ab89ca3ea57e38d697a55f7c2e61b857db78a8a5a7da46ef1bba2795f5cc7e8cb508f42390ed073c42a8bf8ca905fc1ce2a8817d54bd52e14357d314c86655f3cc5a21b57cb2a482d284756af020a47532bcb6632b54832ba9e1d313cb0a31342f31be82f14f3c5ae5204aeb1c88ae94c4c04e4c453472129345390c27639051ab01491a9334cb168eb475b2898759331c0824f34cbb3318cba33480262c154fb7ba8cba331a3b200993410c3ca1a0c3548311c9d8d28eca3a3b853232d79321415da0e0e199a1207c9e238c881d2cecb3a3004f7338e87153d0dab23dc46e30c986f21b84f0731d8932206a451229c8a627b481b206913e1d089320b794f9228c31e64388a12c0ce1a3a69056419995a19086b23d08f052bacaea2c096ad47cdd323cc4c573ce8c5545bc31e2664f271c887263c94eb33ac94813e4d1f28664f4310584c67ad4dd70f7a37d2f7ce223d092d677e9f362888dd62f78e751d6c2ea1d64a473488f9245b8a4675257a34fe9e99574c31e38a86f257486655e6c36e4f7555b2888dde55651f30b782ea7c0433338a8a2247c41fb07e83315b3e15245356c322e80255afca223739dfd5aee3ee0cc56b72968a7282954ab52a86095acce26387a1dd5abd50a1c99f1a00955270c7952a4bf952600f56ab2ef906a03f4e870c78a328638e860de9e19593c2be71d561b4e1837a39f55d311097a5565c3220418369552de668fb55332aa9d09549d3c667754ef54f803d52addea18153e38fd9e1d3a1c31e28c8e2a2659c264e1918e25a82ae4f84e7f1bc9c2922cce7e22c8e85513cfbe077498b7cf8989233c7722339dda75b42cf0c986fa0b3544b321a0a904ac2e604a54471bf94427e2802646754431bf8716089917b27a83a93cbce3a1be8f2e45e8f313cacf2e3ca89ea8ff543f1bf8541007c06a00781c550ec4fe5d1850550dc02e0c69525503c4fe8938505501c7be6ac53fb33b802672f53ef61d987a344988118ddb3e6ab86366d853c7299839d4ecc9d20ea53273888dda36f9cbe3cc854610e9d31468c20a46852ff54a822200f52fb31c8be635850ef43ba44e59d50ef91390ee59e524707f80d145ecea23db50ef913967205590ee5a08a0a7fc91126568342699a26688e960143be44e59c83428c49a65438cab6385867e2e988e275a877246590ee7769fd50d0e44e0d08f4b91396713d1ca1a0389e69197ce321974e9f7f984fd33ae45a4764ce324ba1f131bc3e6216a2c929aca5229a8ee52bdc7fe3604adf4bea191290c2260ea489f329889d177db7a68692f21779c9a6fa41574ec8155265e1524db46ef13888151b8df8a7c083a9140c1be0fe9f51055c6e2215850231b86e2055818259d86ee69947772908e9e2b783161dd90e91bbd5b68c492ae0c78a861bb96823a6836e386957680d96320ee89f206e990e721813624d82e60b690e20a245031b88856060815631f83ba14089f11c0cc7e140c31e24e927a06e994e140829a0a4a04a1498d551bbc6d65a046eb0de940600f46e726583591b8da668fe8155140dcc214041b704da181055c3b65078c6e06081560ed93b2699944649186e62a1a32250f88ea1ba87da5128abe7fd82061b8911a06d943678b82862e9a2d11bad2461ba8f461c094423388cea1bb9cba4c093c61328b3e54c46e70ed94465138a861b993ee57a8af51b9ce9a49186d6386a03650d8af61b8c6e61b841572a181824c983b63d286ea3358f2e2789d420098e36382917a3aba23689a944a0558c5a23292fe2e58bce52a81c14c9d3b26a48c6e4c9940e0ed87da2a192464fb944e4fe86d60ee86e643189f223291b208196e5503ce9a3a596cd4bac20a7bd4c6f31b92e94ecd5ea69952d70f79ee531bcc6e580520f24e9e1d31be3fa69949bb54c89b9316cc5a31b51ef06fa1e13cfcb3e2d48e813c9c8c60094c1706fa2ed292ce223cc41ab06a9b351bbcf4638887023c98cea3388eae4ec46e347b91b10d0c3b6507418359396b2699818257a95d1060c1825b083425ae8e125ac8a0a2a1979a50e831e5868e9a4b586d60ee90c627c88ca65396aa2379e0a08296ad0d0d79a50e961a06096c25ac92d628c940e1b895d20db959676e9a65060d64e5ac8c165868f3e5af86c65ac97a25ae834257490725658e163a58a821bb92d60c78a4a4838a720ea8f4a06096b62738a2e3cc96aa1498ba62429d66070911619e992e53b8ece8ab954a31085067fd81754ecdcba4ec57a35ac964e74f8c155e6c3b65ac576f04c9ec1305c3b650e430b238868e30583093bedfda7a94a3f7aa8a3e7ab430b28580ea0c24ce73398ef95d1c07e88c571755786c65615507))) (q (q (ReplayFast.packedGroup 6 0x8f6425b6c69be26cd906e096994a6d68b7234e997e6f29bba20f87ae6759bf6697956249e813653c83b64f05bf741b9be26a3850e679878e5d45b5b6c6906e33d8d5a6f987de84b99d643a975201c850d096d06e33d809e6899be634e9bca09b856240c902a3fa8f9e72d89826a39a5e1e3825a03d99aa00184ea83d9ae56cdd0aa6c65b0301ca1f56bec0524505abf1c494d5558c7125585abb11b84666db5ab70ee938d6acc3ba4e55aaf296a3a16aac09e68f478701c906a1f7894e05290ea1e15aa711c9b716a4dd0237a9ed5695d3064f6534b296934967ec31e0eb592b18686aa567556353493af0ee932d48acb3e558445f48a9849116c45a8259aad116c45a11793ae698445b63f845a64a59e3308a40964fda926a99b6e1169a7d64dd93e6eb87a264d593f1e5879a64f45af16a9a5616b99e116ac5aa17599f96a9e01a6a444931249a7e63f84a26984493124848a123993d6a6e3061a09429124db6e12499296a5cb622c58bb67e6a07d4c2c95e4c25a936b19a2e1239aad69ac5223ac5a6733b80261489e254d7cb3e4d75a5f2dc8b3e3035a5b01ca129693d16619841cf2d981cd692c9da2988f2168fc04603d58ef2589725638d976638823663b5977090825665d4153052815228c99dd68edcae82c5a37622987225f977d68adcb69015a2773ba1b1685da1664f84966db5a17127849a64a5a0309a9a01630c2726f05153630914a4549d063fa83c23249abe000a0b167fcfe640b99f30918555653cb5e2d99ac54cdc2464cd59332c89c9e26058c32c8a421546cf9e82d54a309a81d5096c78e4268f9e4d1825a6ee87ca6f2549b18984214c8c2366e0462f6f89bd620a862e4c8491b2d4950918bc2822c29b1a345882a2469ad211b8b623329ae613a852218b491b01c80ba129a11614c814a0508326246852e0099c794c8dbe26f59b1a6f993226b4846e34594a231353230a080726f89b1a02e84a6052878e630932143ac0b264c50ab1199b7941ac7de41a4e3302e926e2dfa10205281421f187e20c989ee4008e325464ce76b98ccb3089f2690247af346824e81a8556526a06518ec4562c8a41e45291527418fea82c8002324416b6a380666f89b1a2c8988e6258b9649b9ad21158c923328ce63f88ff627e9d0672d915a9089be618e9ae683d80ae002816a6de463b23280d6623989614999d6029a3a602b84222da87ae42a90ea18e99131489ba549bc0ba12b99e9449c52e4c0473f14999d518ce42286c8c4e2c78b1a6b49bd66ee9bea2df84aa02387ca8faa1f6377926d18bc706215416b3088b1e3f88ff23fd9d0672d8e7a456842283d91261cf8c5218c862e05a816e2a38e968094f5b2189bba0148b1e01f882a908914a4549d0672d909a86c87368759ad21e39bd62df84aa2cf97468498c0a06b84ea2479ae60098afe675912603095a214a803e1608f59637c1ee686544f72da0cd422c84a6ee87ca732506b34e9905408c22a09e99d60268afe0598caf51390212dbd94a6eea3da0148b1248f906a8324947114806a0a0a1fa6b998de30882821f799ea25489465d480ba33d8d3a22199d66b49be62bf908a32b41cb6c6806a6f8828287e9ae62db878e1f781ca6f599d63458166091994d2dbc2826f88952251888664499d62db8cda3544b6f33d84b267a8d3a02e8b6e6f959eb01a828284459e720f8cc9668db7a1c4835250958fb73298fa6ee805281891a9072dbe26f58b0a6c68d1601f817209e81ca13a9ae6308999a6b485326f98d528328b5e25291362219dd5666cb622ee9106902598309e9fe2254596b01f895233d8a0e87e9ae5654c242155594f155903240a869672d84d62b18ace2ee593309f8149647c47e6de591301c80b27f784b205259072dc84b277958f36f29be2358883e63c4b472d19eb163ec7a21e69bd663cde866ee58df6f598c31269b7962cc4966de52230649be2143884a488589f211884a6f287ce6ee587f7419cb67cc84ce13499d60028ace309842a6f985326b4579b5e69bd55f2cb7e77952237329bb92dbdad2307922102bcb6e02b84295e6d04e6b4561b59496721cb96354fcd38a5a1854a53453ab2c4a0c9464c06a88450cb8f69bd542bcd966d640df03793153d4d8de5314ecb3b29651397c80232988d62254ceb55486d633a4e3f580960e3659611225caba43d90ca47693aa2254e1338f8e5d03ada8216a9b4d038c1ba46440df037932e03a9379037c0e203794c135ce33e57f4657913865655e83b24e2989e57a95b9249c8e22494a3f0a99fc5249ca163868ca61dc8a3d195cd721958f521958d722498e1256e961a4ae8f927554e135a4987e55e49279139421195e44e42b957a5a4968a38496060db95ba249967277497ca435868665694d222b86d2195492755e9692581836e56e92ba516481f249881e87b50af42b94214e1c36e4d950af84393f135ce44e35c4d9b3a590ad35cd57a50892ba5a496060db95ba1bc8d725169f8a4e14d7355e9692) (ReplayFast.packedGroup 6 0x598afe0908cad128c16a6f8801e6c684fe34088566f9852e1c1416b1c481690cbd0323faa08905ac01e05a845212884aa129994a6de885639e83e667585326f89bd62c29b1a1149be63548b5e154903210c86968a28bb505adae66f8801e1289b1a215850605a85326758afe72d902a154855a090824e6529bca41a862e251416b12888561419ae66de807e2159b1a624801e21192be535849a1259bd66528b7e2cf8c0a02e8e3284087c6871832e05a48476f9807e6c69be20078d52356926e65284963d68a0e4089fea675473f0ee9391128c4fe215443f6859b0e6bc84a2645425b12a8b7e2cf8c0e840a3ba10f9c2618094ad072c4aa1f78072873416b2cf9001011c48e6dc401f1c49ad26f8801e11480466f58b622c29b1a345816a66a932221599d614385060f981ca18e957e6de825e158938e40c81321a594261a28bb5072d322675994a6898f2905ac0466f59be26c68d166b4801e114825a05a81ca3589bca5a1873e13a8ad2390822a81b99d51cfdbe26c68d162c28b626b98c2233288f6666416b09680466f59be26c68d166b4801e114885613f8792675827605a863b1498d51096c73e011dbe200784520968bfe6c6863a3409be621199aa215850e14184b2149994a6759976011854e40b8fae8ea882a48848476f89b1a18e8d1a6f28d026f9801e0968bfe2fa8bd62fd845221184b26528ebe39e99d609e9f153afcad20748c3a2489a6633c4e7b6c69be26b98c2244c463b6c6801e0968bf66b484525a1863a66a885614384b2652809e095804615890323e7930d18edb1a6b49be21148ebe18e99d612c9b7a652809e6c69a261549be640c853672b949a6e9425b00784526c6825a66a885614384b2652825639e90321534e7b6c69ad209699aa0078452215850e12c994a0118256027951a6de425b6c69be200784520968cf63408d1a6f99bca2dc8cc66ee8b1e21184b26529b8e014878e41b99d609e9f7620a873639e903609a854d41bc052090923e3fccfa240d854d211ccc66ee9b1a6b49a8e019885613f852622299d5096dad218e84b26529b7a027825a5a59b1a114885615483e640c957e72b8672108425b12c994a1148bfa0279b1a6f888461549be640c902e34e9cae4439bca10a826e09698f918edbe26b49b1a3af99d61149a8e21584fe3fc994a815882a1499be6454863a3319bc93fcc8463cac5266f94ebf11480a63af9a8e12c994a6de8a0e0909ae6157903272ba1b21089be618999113afcb22154903240b8fea72b910e82183c28e9994a6eea06620aa031339cc1e0734c53749a1b12dadc1674d4ad305e84ea729416f05b9e8125cc3b64c5494b02781cd1cfc4be007425b20aa06505bda0208f99c105ad38e0ee968503ecf2a5a740af0ee91f5007dad2096801e6f59b1a11b9be23459abd007dad20969b1a6f890aa02b994a0079abe3468d026f2906a6f9401f02b994a6f89b1a09690aa41b9a8e14380fa6f287de0a08cc60079bba20a816903ecd1a53d80fa1e387d66799bb903ecd1a539975223d87ae67540af096873e3919b1a42a9be23398ff26f288466f9922a1e387ca6ee80ae66a82566aaa05e4d140af3fc9bca42a88466f9922a1f29bba0148b1e1e3809e41b988e625974601f84ea168927a6b99bea308913267588aa09e894a20a8736424909e39e90a67419cb661f91864558fa690280ae108a0f60dd8c5203e8ad22da831205b8a9e3af8dae25ca02544cc2428244ff342a8d1a09b94f668985626f9903248a8f9e1e383b603f4ce76f89b1a42a906e6a384fe2608fe23f99d0640ba1b26f985266758242153473f6f89b1a42a873e652a22e6f28d1a6af473f1f4878e6f89b1a42a906e1cf935e6f988473409a251cfdb1a6f89a8e13f804e2608fe23fc9d063e8a1b248f873e6f9425b6c69be233d825a39188466f58d623548b622c2846e4bd8bb667591367419cb644c8ce614981ca6b9a0fa66a513344b9949211db1a6f88bf242a906e44c994a6d68d3a6f2916a66a850621187ae1cf516b6f29b1a6f8975267587ae20a98f144ccbf242a8cf66899be634e9bca09b856240c902e3fa9cae426910e26091aa6a39bba7329cc2740882a3779d1a81985f691ba0d10c3c0b645a425b33d9b1a0969bd63588d522d8846e0c38ce607299aa41b8506149928667541cb18b81c9339db1a11b906e13f8526675879373b904d0c3db1a0969bd611b9be22c28b623588cf665291320c3822a8a6893a7329bba8f69af90c3ccf60969bd63588b626c6846e44c994a02788ca6f88b0a623989633999aa09580464ce933245085622a18a0a1e490322af9cae3e79112798830e03b4ce76c69bd611b9be22c28b623588cf6339878e24c8bba07491066789ae5339c07e6c69bd611b9be22c28b624bc99d6548998213a882a33952f311b996a20a88620159bb949edb764d59a1a6de9b564bc834e18793ce8b851336529be22c29b1a6a3804e4c4906e0758ff6143824244199d62ee9132)) (q (ReplayFast.packedGroup 5 0x65299d6090809a114801e0789be63428b6e157885e40c902a3fa8fb63019ae613cc16607741e313c994a675851a2e1801e30a9b1a090809a114825a2d281e2221912513cc0fa6f59b1a65299d6090809a1149ad205acb6210a40fb67584526c68712652816a6f984a212a825a0689bca34380f9068c01e0968c2e2cc81a221984f232541a36a3804e6c6824202699aa057951222e903240b88863e78fae2c2a0ea06844a36c699d66f9994a090809a6b4832f2d9842905ad94a675845205a9ad212a851a096da8e6c682426b9a0921538ac60cb416b2dc801e30a8b326c6994a6758242026845205a84a229a8c522c191724048a3a0969c42716870633c4a6b29a9b1905adb1a2dc801e30a8b32652824202684521c48bea3008c4e31491724048aaa219885e05a802654c9201314c01e13c84ee10a854e66a9a8e2b0a36240c4c4f6c6845229a4c0f13b9ca9301c01e80b93126a348bb057958e54441e36c69ae605981e23ed9d3510add3a10a47231288c2a716877a22e87228144beb090846a3fc8b092c8c26e2c84bb7254878e1f29bba01492512c8cd0e3144b0b1e387ca48f80526ee4a6b2da9ae518cd93618c47234d08a69086cc2a2cc87222e19c6608684050b8c2e240f421b24a9e7a28a84a229482192b4d02a4408cb1251cb8633b9125211c4a60a147b714d93011c8cc2a91581ba45c470733b802669a466f508867e56e46336ef993a1e79ba918bca2236e8e75128c7221c996c10d9c66e03b425b36d8a39086d34290d416b4d09e75007c01e05a851a1c484a2007821a12a9bd66f8816a3549b1a345825a14599d5096d2be12a9bd66f984a61149b1a2db8b5610c85127ff83666e9969e1b59609086c4a205a801e1c4851a21584ea66a9be26c69be6340825a535851613899d608d855a40c902e426910e0869bd61278c4e652882a6279221086d2be6248b7e2cf8c0a301878e28a9d4e4d1821a0cd87b66ee425b6f89b1a6f98d023548d5a14599d621584ea66a8236156903240b9cae443825a652863220a9089096c7de09644a31c4816a007851a6f89b1a128816a0079be6340862e03ec43214585120d99ba658286d603e462f6f89b1a6f98d0212884526a38b220078d5212b994a01394a1128c16a00787126a3851a215850e6f89b1a2c89be634084a25358d523568516331926e6759bba65282424bb44a36479b1905adbe20079ae605a84a26c68d1a3458d026f29bd66f9906a14c994a675809a) (ReplayFast.packedGroup 4 0x968b4a43f894666a8cf222188b9068db1a65298b20689bca05a80fa6c6871200794d6534932e34388ea0a39be608694c9068c0fa0078b3205a8b7e30299d66c6994a62c80fa6c6994a0078b0a0688fa243f903654499a905ad94a675809a6c69ad211a816a6529b1a6b4846a03e99d60078b321288c2a2dc9c661018a6a1488bea1c8930103edb1a652826a03e81e26f29b1a6f58d1e1c4994a1e8963a1fb938e5a1801e0cb966e2349fa6595432f6f29b1a6f58d1e1e8963a17699a103ec0fa114832e12a9b7a1459a8e6c68712652a1ba0f58fe640b854d0f5c04e00783c20f58b2a6ee85d66fa886a637432f0789bca03e84526c687126529ad22c89be6215832e1499ae50cbc09e007854e10a903240a8ac22b38fea72da08a67d9a8e13d99a9078c0fa6c6871207885326f9832e6f58d0a081938d0cbc0fa078851607884aa03e801e14c9be61149b1a1c4994a6b9a1ba81c854e09e886600290323e78bb5078c4526c6994a6b4809e078816b05a9bd5078d94a6b4809e00792da03e84526c681e20cb9be5078cc2a2dc88aa1ed40fb6c68712652801e675824203e9bd60789bca34787a25a1938e58e828e1fb886a32796561dea1d9078c0fa6f59b1a))))) (q (ReplayFast.packedGroup 1 0x535932e538820e8de416b1c480fa6529b1a11a801e081932d007c0fa6c68712652801e675809a05a81a26f5849e5358d0a6f98c2a1468b86) (ReplayFast.packedGroup 0 0x68c01e03e816a6b485326f980c26c68712652a10a73398b2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,55399466),(5,7154040715702963204),(6,28501420679),(7,9023711023757328),(9,105667),(12,1144918902398055750640772),(17,8310947625062949),(21,7225763712521),(34,32935873173),(36,15146926041733),(43,25809723409),(49,32130567823),(54,17549015994006),(55,3609646666648395785),(56,16588953952910),(58,4257672150975017525),(62,17624442671164),(63,9293627408785417),(64,4439155484330061838),(74,7612285319457925),(81,7050432593597062),(84,2301058581694792143492),(85,28479629388),(86,14311925762056),(90,9023710198517264),(91,19094599697),(93,14039614823044),(95,8810965062721677),(96,28507678796),(97,6837538849098884),(98,4512023838823888015),(104,9023723237570576),(106,7226147490568838),(109,4331669437093847689),(112,2183901135422660664),(114,8212343525023881),(115,2273762503968181766),(116,27425327757),(117,2021134442903642116),(123,32936921749),(125,7331700606834820),(126,8493755159618705),(128,27835835015),(140,9638992945679),(170,24202299088457),(174,12252776573075),(179,66940569),(184,17414668774035),(188,130743),(189,4566277651749479556),(191,28501422229),(192,55404723),(194,2183901751477031449),(195,16934037426823),(204,2347284903490343759529),(206,13837221043335),(208,55652436),(209,19899906073),(210,7335878853892539431),(214,40183944),(217,1247231476343127729769476),(219,17061146165),(220,3529349403374287360567),(240,39209685029),(241,33476143769),(243,10770410850248213),(246,20079522631717),(247,66975412),(248,10280715587439108),(256,6344891878938756),(257,16455825723560),(258,8671804097384086),(260,31856872077),(264,20210784423430),(265,20218438504487),(267,28367202957),(271,31174195241),(274,5280754788997532676),(278,11429480527913),(279,14519709497369),(292,15964965992489),(306,34425137384),(307,40012109322),(308,40024699947),(309,40024692234),(310,20492646372874),(313,62215821),(316,18560034283014),(320,8918235094538885),(334,32931145907),(348,10770410850248210),(349,10774259678341171),(350,10774259140945426),(351,10774259677816338),(354,8813030826404499),(358,7433265167522312),(362,6272996782402085),(363,6274108105978421),(366,12254117392437),(367,32795871285),(368,17616119867445),(369,32792193077),(375,9019588663081013),(377,23380213668425),(380,8326480686645),(395,9024343485829333),(396,8177094318133820),(397,6697285059637303),(398,9023792384923279),(402,17694118477491),(405,34138538044),(406,195449),(407,16724382278806),(411,6767926818684985),(420,55390856),(421,203625),(423,10525352085689348),(424,8316592448919611),(427,21594709194290),(430,5662830902002611738),(432,1155014416064719907354),(438,16862759955090),(439,20905646649905),(440,26086290052),(441,3028027445506044105286),(442,3736206640161297542),(443,612899320367614993239730861),(445,17557354545335),(448,8494029762540177),(450,8742244922525337),(451,13833189533841),(453,66972879),(460,20493318252075),(461,11406618723912196),(462,11406619797654020),(463,17068237844577),(466,14114511200901),(467,34017225417),(468,14320673301132),(469,4548476777151961780),(470,28642194053),(471,9024613790093509),(472,14595962014349),(473,15695473642116),(474,15696547383940),(475,31865277069),(477,17999170370864136937159026613852957728838660),(479,8142461598002838),(480,8177644760814215),(481,2217814011341706698889),(482,8424898512916102),(484,3947871806180879),(489,17075108172456),(490,850138490570293909512),(491,1966424600940137999),(492,1071787896534284404744),(495,8671395412546198),(500,17074703667368),(502,33341648985),(507,15970888681608),(510,26088119428),(515,3465179622076604967),(517,8812479994763946),(518,2226676954537881318020),(519,1140215812731444472147606),(520,27827705995),(521,31993711761),(529,5957657219636364),(532,11688643994617868),(533,98476),(534,22725862023),(541,16245767637132),(544,9059734283714751),(546,3372498558468),(548,7613657560721541),(549,600867779539385255236634),(550,13833189533829),(551,1173570164830543028750),(552,7613176523859089),(553,4439156316899716239),(555,26267917515835),(556,2365677498542818693288),(557,31998188233),(563,28391767314958),(582,16868815789733),(585,2292128880022285849),(594,2273762503968181769),(600,55388173),(604,13214578426384),(608,20080727443977),(609,11969020535539732),(610,1173624136215429412884),(613,17135759078033),(614,14663326968977),(615,15147331848340),(616,17418832654996),(617,108174),(618,8600133716494996),(622,17616657270825),(624,558200063828146558086152),(636,28491950096),(643,2021451102655880713),(655,2254473559150470180501),(656,54361238),(657,302766098836366164282346556),(658,17557086395582),(670,2255782325351905339),(671,7984500742729),(683,1173497366922792039991),(687,24202299093072),(690,10773365787747858),(692,20976381255246),(693,16933632445590),(695,9024755127649470),(698,123587),(699,17349582638796),(701,8917891906082891),(702,8918651709779629),(703,40025478671),(704,999244475529507700377138198),(718,2291727934576021056200),(721,16313948932749),(730,1726994548793359),(738,15903245291158),(739,1024516245873188146180),(751,12674635349135400),(752,213845),(755,8989295878964393),(758,8530729728574633),(759,4602449119008883892),(760,8531210907521730),(763,2198664035711895280772),(771,16313001791653),(772,217929),(773,14111831577733),(780,8494098489643693),(781,9059459271852223),(789,17557486938818),(790,8531211309390530),(794,17626206423733),(795,3501173593518449809),(804,20080727443972),(811,20549274964998),(812,25168269336142),(813,34426181787),(814,17556010557156),(815,34020880053),(817,31327619725),(820,20080192932365),(823,8988677133934274),(824,32400839825),(825,2273762504370834950),(826,8744166256178),(841,1740917384944139152167441),(843,22280832846357),(855,13839362495620),(860,8953350884220474),(863,12815647311435819),(864,8917891906114700),(870,8601768064565),(874,12389946041485),(876,12393570708109),(882,9024343485272729),(885,34290918068),(893,66974449),(894,17350658468020),(897,16383070516878),(899,5858521494303561229),(900,31054196374),(911,8883532701166138),(916,25854794059832),(917,6777890585469545001),(919,1173569987465977829914),(920,1990149329748908232970808),(927,93850),(929,8775503265477265),(930,17144231334569),(931,26746785123849),(935,4258587570662873732),(937,14315974336553),(938,17419776673986),(940,17626471433406),(941,2337880961816865888918),(945,2292234987869616190),(946,8458293877201504),(951,34426713271),(952,34426185964),(954,14320667007109),(956,199475),(958,8177921656443525),(959,26267917806654),(960,26267916753982),(961,2337862103750819787396),(962,4406375541927989),(967,20492642438671),(969,62490254),(971,8989089587626167),(975,17144227410085),(976,1163965779447941433207957),(977,3027449751650240311825),(978,55623764),(980,4330646470907697201),(981,10351840919839271),(988,66952887),(989,204605),(990,2183901960995908116),(991,17556950864025),(992,204595),(993,22967089928777),(994,207637),(995,33191962760),(996,14663334834837),(999,203529),(1002,13355916276369),(1004,157453),(1005,199439),(1006,17131724417160),(1007,207631),(1008,204565),(1009,29031207047),(1010,215833),(1011,491865409691184547768328),(1012,213789),(1013,219933),(1014,4263158245241868),(1015,204577),(1017,201509),(1018,203557),(1020,35580563472),(1022,5316783586016496644),(1025,7634448818185),(1029,8742592823282856),(1039,17414668774036),(1040,9059457927827623),(1041,203571),(1042,8318039591262733),(1043,20217631886863),(1044,591339711614090814191130),(1045,15962819579964),(1046,215863),(1048,28505885257),(1049,211771),(1050,16455282543241),(1052,4406374602403381),(1055,8530454177733291),(1056,8606197249556),(1057,3736558609911311),(1059,17074682662996),(1061,8177296429310505),(1062,203589),(1064,34013014681),(1067,13413851968088632),(1068,189257),(1069,4548368741534347909),(1070,219977),(1072,213837),(1073,1173570163732780195902),(1074,9023168515707452),(1075,34020367043),(1076,22825489696785),(1078,8706511870202504),(1079,2256100635178203156),(1080,2183725623458164249),(1081,2291988142534986814),(1082,7367300248048260),(1083,33349019732),(1084,10252243475017),(1085,7516303143849202714),(1086,7444245549811274778),(1087,31853726349),(1088,199535),(1089,208745),(1090,215929),(1096,3471452994019823497271),(1098,7155734524663464994),(1099,39487557129),(1100,3732916477632009),(1103,28642218644),(1104,529875304121149771747844),(1105,8989158429780633),(1107,7507623408116362),(1110,208749),(1111,2301041589711654978714),(1113,13356179985540),(1115,28639310481),(1117,217969),(1118,64846990),(1119,6677217972756),(1123,52769425),(1124,5921439236299401),(1127,26088121476),(1128,27836910737),(1131,32931145365),(1132,26088120964),(1134,8599498025885717),(1135,17626478013678),(1137,17557489050317),(1139,4548371017212727476),(1140,2292129433137478712),(1141,13356187865753),(1144,13629179370631),(1146,8988608013636778),(1147,16245358680709),(1148,4602343361617167550),(1153,8599577370372740),(1154,26130208037435),(1155,16588959462033),(1156,2374991083310519007424),(1157,3908425618297865),(1158,1965613847748300294),(1159,6266949333707289),(1161,7434091261878297),(1163,28357499529),(1167,4758337853920645636),(1168,65352328),(1169,6977933277466759),(1170,32140284627),(1171,20210784423439),(1173,8737284881150504),(1174,8319551822711436),(1175,591423245649162930270268),(1177,4403690527253647421),(1178,17626476948149),(1179,16039733435017),(1180,12674084645129765),(1181,16315023723145),(1183,4403831274281687125),(1186,4638583196686066380),(1187,4406026038945804),(1190,16246155302925),(1191,10703752283561485),(1194,28369841842),(1203,8986473002528409),(1204,8177301155289736),(1205,17556950080692),(1207,34288004750),(1208,16035841395349),(1209,65895577),(1210,17555867409041),(1211,2021135818501933584),(1213,2165675699789123087),(1214,9023791439108777),(1215,7296516771880580),(1217,14594338744853),(1218,17144223206550),(1220,39219120649),(1222,4474338759325807144),(1224,3947871805906445),(1225,2356454088155117998734),(1226,13378805574973500),(1229,4329376527436501007),(1231,193377),(1233,22279759104525),(1234,16245767616140),(1235,29039080084),(1236,8989158429785269),(1237,16860340898436),(1239,8742249091649701),(1240,50409616),(1242,4477020376692279),(1243,17137235473041),(1245,1192337413392952388069556),(1249,3465177982206503440),(1255,2291726770736101399687),(1256,2292093906378340425),(1258,6489096153942221352),(1259,13216725910056),(1260,56982670),(1261,13356180776068),(1265,55389326),(1266,33330098216),(1268,8989434393760450),(1269,9023988833741363),(1272,29041963665),(1273,17557487739565),(1275,8319483106091580),(1276,8457466027229233),(1277,4406374609230409),(1278,34289082084),(1279,8949357888204312),(1281,2273154490202551045782),(1282,6767788294432781),(1283,8636413162902696),(1293,2273100447006618366611),(1294,8319547655673000),(1295,34287998094),(1296,130767),(1297,130692),(1298,8530935485400237),(1299,52239816202),(1300,17419646114477),(1301,4620459319175228041),(1302,28639325849),(1303,17626208774837),(1304,8918235100029580),(1305,17626196957851),(1306,6836301899043977),(1307,17556679805122),(1308,620167088609873187894277258),(1309,7444104398663094806),(1310,4476744286105113),(1311,2183724730905022996),(1312,32401076881),(1313,4476031113879694472),(1314,213819),(1315,27017948308),(1317,8742248285556901),(1319,2183831385153770039),(1322,6131276118674681941),(1338,2291601656901175169174),(1339,6836095739825284),(1342,17557489052401),(1343,1118157698477461639736),(1344,2365785726222466402504),(1345,4620604807452413122),(1346,32543989476),(1347,56701588),(1348,20897308089869),(1349,14596633102989),(1351,25166390020686),(1353,2272847927661497488004),(1354,54340747),(1355,3681987731351738500),(1357,16036109831813),(1358,13975077886396932),(1359,39394443),(1360,156431),(1361,13237654554439209),(1362,13351345788036),(1363,17419511114434),(1364,51304494647),(1366,4493340454054859910),(1380,20965222272527),(1381,29031211655),(1384,16036109568655),(1385,17139791915668),(1386,63276689),(1391,16795905088048),(1394,17480564666999),(1395,14523743890992),(1396,8774264830633092),(1397,4602590409603507353),(1398,2183408072502833207),(1399,2365677286745356193945),(1400,4439156315419907204),(1401,17479206497888),(1402,93841),(1403,4474338621886853684),(1404,34288803473),(1414,7473132550012997),(1415,3465179634828864040),(1419,3718016180863410760),(1427,33460399125),(1450,1108825956367881740297),(1451,14388849351306),(1452,8777914769573037),(1453,4584575942776674971),(1454,8493678775835786),(1455,34291970773),(1458,23380216818196),(1459,4493092096354886282),(1465,27955371141),(1477,17343125158452),(1489,16035841395341),(1492,13766481484425),(1499,24609370771),(1510,5305256326256943631),(1512,17557084555447),(1513,6838845056814212),(1522,8460287827070629),(1523,1145039672581876401932482),(1524,8671805038210191),(1525,8495820101227181),(1526,14662790098053),(1527,13356187857557),(1528,9058976314456120),(1529,28947159215657),(1530,34288791220),(1531,8175235813952648),(1532,4602588412038179501),(1562,4477021460659260),(1584,8317819975393809),(1592,5005819832721937),(1593,8390129546748476),(1594,5005819829559822),(1595,28358809660),(1600,17075369240229),(1601,8460704581503625),(1603,39395979),(1606,1876493624525738521),(1607,17600251974181),(1609,6633563740597932561),(1610,6767914856506923),(1611,213885),(1612,2021455024095250953),(1615,15965241767977),(1619,15965227896380),(1620,10703752283561481),(1621,34291966669),(1622,211839),(1623,4477021452532756),(1624,17419512439497),(1625,4439754863674731657),(1627,8883532701198453),(1630,11429483714601),(1633,15962819579965),(1635,4439754863669760167),(1636,20493049026058),(1638,1034930895610431950887),(1655,8670227166728839),(1658,8212343652946566),(1659,8390129283606186),(1660,20905766178831),(1662,25541816974),(1663,20149851934735),(1665,16519568335377),(1672,34420631656),(1674,13706939178176551),(1676,33612207251),(1677,8599512944781884),(1678,27296540937734),(1679,4758337232223605254),(1682,34426707155),(1683,4438380401116386436),(1684,40448654),(1685,7472305221414933),(1686,5922472849383561),(1691,16799270754357),(1692,10351223251427879),(1698,16797136153241),(1700,8918509842419877),(1701,2165675691735796237),(1702,2290861374406069086761),(1705,8310941580283401),(1707,16245767637147),(1708,17343115753569),(1709,16518482026593),(1710,15950984532519),(1717,9023166107668535),(1718,8881056112505461),(1722,3970782157911961717),(1727,16248989606456),(1728,16860475116169),(1744,16796192172697),(1748,9293627406424585),(1757,32927468181),(1760,3947871805906959),(1765,17626208524469),(1790,4295746327935242320),(1797,26737658318351),(1800,16863704746637),(1801,33468265108),(1803,4474338760936452153),(1804,12390349482628),(1805,4294862994614285867),(1807,8918308121838765),(1809,49882766),(1810,12815647716460587),(1811,33460399240),(1813,16383071298190),(1814,27836912270),(1815,46737555),(1820,13833189533832),(1821,33460399252),(1822,6838845055765636),(1823,4263986241497620),(1824,6767926818665001),(1825,27017947281),(1826,1034912703362023575055),(1827,6489413230045192744),(1835,203559),(1836,201523),(1837,199467),(1840,28506688165),(1841,9059458332065983),(1842,27432946341),(1847,24474904213),(1848,220001),(1852,20080190573060),(1853,40448657),(1854,17693851636392),(1856,26488164517),(1857,199463),(1859,32805067465),(1860,16313948932745),(1861,1034388489199617840132),(1863,27836125841),(1866,8460567150432424),(1867,2356363947584030861464),(1868,17557215627458),(1873,3473900873859744420369),(1875,17144362944706),(1876,17626207205531),(1877,34022468244),(1879,17626207217372),(1880,27836912273),(1881,24204447889481),(1882,13237654829437496),(1884,58031287),(1885,16796194517652),(1886,20217633197577),(1887,28628561044),(1889,22725857415),(1890,13378667592840757),(1892,14868009003144),(1893,4602555294904058046),(1894,8811239547181722),(1895,17419644021429),(1896,3027449752200130366472),(1897,7507627165947014),(1898,4265433512570905),(1899,1155105404916419293237),(1900,34291966647),(1901,66976497),(1902,14869492740753),(1904,34425137257),(1906,27025814164),(1907,11548799724179985),(1908,45665790517),(1910,211791),(1911,219989),(1912,26749511816),(1915,16588411839118),(1916,17414656174197),(1920,4620463863129810070),(1924,8918308660563138),(1925,13237652943826473),(1928,17557486935697),(1929,4620675175792346302),(1930,49886361),(1931,215881),(1932,34021169307),(1933,26267918564407),(1934,11547633910583816),(1935,8670227180917398),(1936,4477021453314601),(1938,26267918594622),(1939,5588619561984085017),(1942,17144231355081),(1943,33468265096),(1945,26077893764),(1947,66976505),(1948,17555460271758),(1950,14252096430734),(1951,56001620027),(1953,16039071025805),(1954,65367721),(1956,794233480274071465295645704),(1957,13449174320472655),(1958,34291178679),(1960,16589230019214),(1964,15695473642125),(1966,47270111824),(1967,6767930584920633),(1968,56701576),(1969,75406),(1972,64828040),(1973,28507736741),(1978,34291970798),(1979,17556950077656),(1980,22722979985),(1982,25854782762537),(1983,13835337014407),(1984,26076585604),(1986,2032968233056112547972),(1987,63282893),(1988,8744173873717),(1991,34426180325),(1992,13237930111314488),(1995,27025822361),(1996,40012109327),(1998,2183901960056381496),(2000,23376050819604),(2002,16042699105430),(2003,17418419524772),(2006,14869495100054),(2007,13378666515167291),(2011,4259152724754768524),(2012,14038137640073),(2013,8460701361315983),(2016,17626208770733),(2018,97427),(2019,14321487258247),(2020,8847524773337796),(2021,1173497366922792041531),(2026,13378666921752635),(2027,6837401410671753),(2031,14321487256711),(2032,8671741968485545),(2033,4403268670215762066),(2034,4403268670215775896),(2035,2365749697011784975533),(2036,6893260554543341129),(2042,14038138165892),(2044,24204447887437),(2046,24202298040397),(2048,8953906156130998),(2049,14592727393421),(2055,32528492181),(2056,16800080816804),(2057,295536007888346133676176406),(2058,17416687291012),(2060,31326309001),(2061,1173570164832963957310),(2062,13237654550507049),(2064,4403020722129113112),(2066,31328406153),(2067,34022468292),(2069,27417975433),(2070,16860746704530),(2074,2021204811648344079),(2077,2021521471400058890),(2078,14389802781321),(2080,3948284123828237),(2081,20079519484425),(2086,7262025237439016),(2087,17343122012712),(2088,3609645011056232976),(2091,2021521471400058895),(2092,20218434833926),(2094,40840225320),(2095,6837263969882756),(2096,20218434833935),(2097,14037734197265),(2098,6489096157701104168),(2099,40026002954),(2101,28367202948),(2102,5516421299310716459),(2103,20218434833929),(2104,7472856573456980),(2108,7048439326118534),(2111,15829951401609),(2112,31320526473),(2113,31988454023),(2114,16036109831814),(2116,4204719950711295108),(2117,16448426692230),(2120,153353),(2124,6766964729204745),(2125,4548368743010462248),(2127,23380216818244),(2132,33471426201),(2133,17626207216301),(2146,17556937978518),(2150,93838),(2153,12531281242258),(2154,34273579673),(2156,20218437193225),(2158,25814452364),(2159,55390868),(2160,28360124552),(2161,6837676288580230),(2163,7048441742037636),(2164,27835835019),(2167,8531211309384877),(2169,4263986240721461),(2170,14321486214798),(2175,24202298039885),(2176,8177645701632135),(2178,16864779537037),(2179,8313696806793753),(2180,5921439236297348),(2181,2584132009701134314516),(2182,12461489607308),(2183,16310719302276),(2184,8915759448543889),(2185,32527967893),(2186,16791891169940),(2188,16035841395332),(2191,9058972856847502),(2194,3898511325723962502),(2195,16860475116173),(2197,17557486942381),(2198,8989433856361653),(2199,6849877880154925628),(2201,49885841),(2203,7191382287799428),(2204,13237654147853849),(2205,13237654560991785),(2207,13837221048980),(2208,4548370948487479412),(2211,3465180458405622288),(2212,3609647630862553145),(2213,7050091137655401),(2215,4439965969909390998),(2217,572496741267790260105238),(2218,34273579670),(2219,24337789573),(2220,33467740819),(2221,4186567089708147336),(2223,3826102565608661581),(2224,25809699386),(2225,8457466021204553),(2227,22984404015689),(2230,3471597533489881215540),(2231,15829951401615),(2233,293118331709358220108138552),(2234,32400839313),(2236,14114508577932),(2237,141381939357543657493976585222),(2238,15146926027397),(2240,2019515961788080134),(2241,6767791535354425),(2242,8458432407454289),(2243,7191381600944721),(2244,66925201),(2245,14867740567176),(2246,13237654151786025),(2247,8458431308800589),(2249,16262655541),(2250,3027142627265470812689),(2252,8495681052187276),(2257,16383207119502),(2258,32400841361),(2259,3465143418608461840),(2260,13378805574976060),(2261,8458019004269137),(2263,7261194142655049),(2265,7224499296082059),(2266,4331810446246236837),(2268,13378805572876348),(2273,4349224717302192780),(2275,2301059779068606886550),(2278,17350251357876),(2279,5588936221332884502),(2282,9434636551461380),(2285,8315758391094823),(2286,31320001161),(2288,8703892328361103),(2289,27022144150),(2290,2183901962205182025),(2291,17419511098029),(2292,14251948843662),(2293,1995876232958808756356),(2295,25817063476),(2297,106167),(2300,14388449059465),(2301,14871509414545),(2304,1996002546301737705101),(2308,10281059184822788),(2309,20081801185813),(2310,4974933056136686084),(2313,11565311006345),(2314,2201175560589974042),(2315,7226151114709638),(2316,52769415),(2318,27832956054),(2320,687824302945611122151028762),(2321,1118157134700453589033),(2323,193),(2327,8777841881485974),(2328,7048441475699334),(2329,8989158978464450),(2330,2217814680606336962710),(2334,17418833472196),(2335,17480554708065)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27050,get4 s27050 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27050 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e80360de9471065e44e1c488924fa86c250aa326507907250b8aa615a83763858a0a48d923202487aa2a180e62fa88ea444911650481c27ce90c22878b0e2e68d86363a47a7f29fc6810872a608829e200a42a213819606787751b0c3b61768e221c585da913809248e88d21f686c250947db2888bdd1b0e44e024889217688d25af942e50087124fa83761b28a225068e222a187da5058aa226b89b215a86d23c686c26ba9b5526cca2248e9f8a9199fc526bc3de24bc6fe3cc48d31c4a44e176809250789f60bf941e4c194021af8d9a50b8f36686489317680920f79e9a1be833638e83aa0cd97d11c4e44e02487111f6c89226b8a791c4c3b64f646f71af961107ec92e1bd89e60ca81f91bdc20a64396b9176c3b691380924f6943257a93ea0db9401135d4021b1942d10ad60e1b196a10cbd67e1b19601080d59e1b195c5024e44e8b083b610aa44e0cb809276d9425024e44e08093ea024942a2828a86039911a442a31a4ef832e206a44e2a2442b9138972024a44e28e832f0ed8202024881a9138a8648e942a4fa94324ff8a0a3a69552176897247990c60819ce223282965b980e60a49426069954a2344203913a2c2080881a0cb8e7e3dc8a5a5fc432f0dd8202024881a913832e31e86f239f8aea29c9d9e1f6834225683b650c8e9a8f9844a506850290a94150cbc20232f8336024881a9138f6a1bc8e7e32d83b648e8eb5080c3b6024881a913942a50b94022828e961b183761bd8e7e3d8943229b988e08089722ed8ce2505a42a506420350a8a0a2a1942603991126569e968f99419024c3b602440df732952d024c42a0378dd2206a3ce9138a8648e942613583ba0399d664c589b226d89f6504941e2a9a04202491b21b48c9650c90e650682020cb44d78f394263749112447995a45d871250c8ea23cd9eea5149b96326941631088fe7708d2110ac0de37483b632f881a913923a0cd86f239f8eb678c40df0ed8e46913942e5008e760378df691389721b1881a1359431037e44e39d942e913942650086c648e881a25c820639e94322a28e22511871610a81265b9806e0378942569941d39ed3ea5008e962a18e1a176936a80d941650481ba8bc4e7791395ea25c40e775980e528ec20628e4e432969d51206e44e215465f711a1a5161c58619743f30fc861110ec43a14691f1118c4626a5479311b87911c9c4526a645cb1c98819106d0ce39043170c584190f5c67e0f540af08a80ad16ac5ca16a40db1be80d918bce1e18b4b471299a592adc276464486b21a8b451ddcab61dd4b031b58b01177c5a21774bef3c98bed206c75a2064e431d68f0538cc3265b34ddb25a943536ec47a4504db73899e0136bc9123d14cf32ba920d33bc6c64a34ccb11b92f5327de3290e46b308980267c046af3a483761b186ae4caa3721ac85663618c42131a441036c33603646eb20489227e39d9a0df86e9325cf3649a49e30c789ce278812a7c091e25e94c538ab9445313c8ca8c2820a204828a0479f0930bdf022ca4c073a68c052c2c8ca5204a4389986d257a963e57d964657294823a68b0922bc8ae7f486d2290938130ad2be4db4c072429d6680d911a38289be78b9e91300d2a24db48d3234941223788f6506a34a50548d348ea2ea043941a06a88d250540e77fc80e52facba653f4bb731f81ba24e93492cac31e8ac94ed233c31e7d641f724f8b2a07d48334a5936d135ce962a085a217693ea1c4837633a91da479856e3f4948a64b9ce222aa3528dc8c222c68206038941620c8dae460918a72d8f8a1358006065a41a0e548332ac88ce20c9eb92dbc5363554b2b24f8ee92c8e3c21994b0b23290c52b3d60e38f93a257d425b28b825a1b840e750580e65044ac74b283ba0ed939a4db9431285ca168854ac327da0e12a5cdda39b9e252a3e2be055432f747a1d22949559039c3ba2af931623a9d6250640df27d8a7a5058a824ef94127598bae4469e2e1c5941a4ef941278e80d603980de06e832d2a2d23a0ee94464c5812210a4a6b3858e962a08a0a27c8d96437865a897925e0af867a472835a4cb9ce2777813e7aea0a284f497302b897128ec6fe0e983aa29c89ea76546430ee9365106ce1619e841a19048cf2568a8e43d48932a590511cbc20a46889e60ea425b0c982e6224423f1cb89fa066825a434823e23390bd262c96e0b29a55196cd962a39f221969fa9251de4a78d95c1086ca8e08648bb82f9a4d22ace9a1ac489f386889d221d3668c6932d1edca1276847071c194251eadebe70b47230cf9c8219d95c11c4d40255493e91c1d6961a2957d097d0ae0684233097823263a425f09a824609798d9176d4021b593e9153cab68a944a32e584c28a5444b7e2919d10ac6fe081832e06c87f90f5ce16793432f0818285096ca8a1ea421b2a58181083ca8e26241e37209319068ca8e897416b1e8844a4c440fb23f937d007d94a6c6826a03e9b1a1c4994a007816a6b485326f981a26f5849e34294d5) (ReplayFast.packedGroup 6 0x4e59df289d46e7913828a08883ba4d6421724580fa44f875a0b78215190c3ba0a2801a088803a91380364d682d251f9f2e4cb428b006918e00d41333db801d006c22200e8a0a391a44e00d8a86006a3562af911a0a286422e986e643b8a261c29cde04c8aa639883ba8a341332008f6e04c9b5600791ce8eea3de4f59b791c2c03600e8e461b990ee0c79d7d1b9c03a0068a86282a44e8d58abe4458bc20889dd28f7464391388ed0a2c01a0bc88ad04cc8023db9bd5006c22200e8e4600d95ea0a28132423803600e822257aa44e2828a8625b801a2af9112445995a2f09dd255584a3554a312562401b9138036232a30a8c3890a082881222f91a24a889ca006428b00d831e6438a0a391a44e2a187d20a284a243b895e289950e5659cde89286422af911a442899645346431cb890a6b595ad128e44e0a28e461f48a861289eba759872e8a49b91128d1164468bc24429dd28b643af29c86e90b3ce462008f6e00781321f4828a6f5422391384a26ad80360b3831e8f180361b982da0b9803a39184a20b38a0a9138a860ee82160888abe4cf8885088c0361b982da0b982be00e8e4619090a243b84a20b38a0a9138a86480932e2ea82162af91164478bc245d96ca0eb8d863da8e424ed421723a80fa08593820889c591b9c0360c7948e0b34217232891623a80fa1c2938200f821671646430b380360c7a3c6128803a391a44e00d86420af82ee1b990ed190c4a20b3803a2828e469138a861d8895243b913e03e8abe446910a25ca31a1904973537a09e29e94c503ec91603e4953913803625b83ba250d3964d986c629a476300d9dca0b344a300d918e0b3c03a39180360b382ee43b82be91384a28d58a862828abe4458bc25b28d861d888ee45f88ae3a8881a51483ba4df47630b382be00e8e4600d82ee43ba44e12886e74209ab1128c03a39180360b382ee43b82be91386e625084a258e917e8889655128c0368c480361b9803a391813257a89420b382ee43b82be9138a863da9cf61d88a7232d88567e08c628da84a1250c03a39180361b982ce0af82ee43b908291392c63ea46e700d8a86913803a0b382be39182ee43b828a42087d21b995ea0a2a3121d8ce463da9cf65728e423618f791b9cf6e5909bd645f88560e3965e06e99b10b3e44e0b39ab600ea44e0b389421b98d860ee8a864de949e4d946e71d886e5250c03625ca1aa1b948ef0ee93791d8e44e88a88551b9ca8600e8a0a91382ce8d58abe44791764469e2e442897239180361f4828a1b990a23a890ee6ad83ae1d88d863938e52385a2924d99d46529476326b89526879bbe700897e0e49bee1d899ad0ebc31e1be8e3a3cb866614c83ae2968c9a32f8ea23488c423bb8de65e846e71f48f6e68842cf25c803a391a44e00d831e0b39ef223b8f6e42886e6232a30a08283aa0e78f1a29b88bd1b9c03a39190ee9138f6e3a8828a1f48036282831e2a18abe446910a78b86e636189ae26c838a6619a1e0a0827a2509de20ea839e3c68e0526cda0e415897e1d89bad1b9ce4e39489be1b9a29126bd45221549974a09e16498472f232a30a8c3820a20488be731872d25cc03a391a44e00d8f6a23b88af2a1803a282a44e8d58abe444995a77680360c783ba4e3939a22b937923bce467bc87d2688828b8a5a2c658e403b913803a0a2873d1bbce3638b9c3e3a89f825148f121bb48b3913873d0a2c8b20a248d323b966d22cc0360c7a18a28c86fe233478b90c87890a2c03a913828a213889300da15228c86f2233484f0eea3de4e19399200c6be5c5428b00e82891f6ce6a65947133a7850d1b0d39a5549365054c06e83c815202c93c50a2c0360c79c768ac83c6913828a1b0871290c83ba1e2ca320c7836a71d806e8ac920230b47139138a868d58ac22af9112656955219046c39138ac50a2ca320c7836a01ba152574403b00da31200e40c700f8d5e491401b0c7990e2e080c60e7837a51a88a2801801a1e2828900ee44e00d8a8600e96965a98e9a57a95c238686d680d918e58f403b1b080369138a861c480391c7c20a8f4403b28c831e7b0836204793e200e871e81383051ddc31e6438e328548e851c4ca320f189963748c2a4db92ae4639ec24a092ca4a889f603586d630146c300da44e1b085da00da44e8c48f651b0c42a1b186be28c95864b19db9176c01e04c8136176969658f93ca1f48bae6f545db28c81360418132624831e0d89b7a36d88b2577844e3879ad28079b561879282529936e51589b9070ccfa6c9419f0c7837a717839e164820a2bc8d7a37641970e2838e66240932598e1e0248151039e2b2490806e1ac409328c8dbe387a38d00dc036913897100dc3b6913871222493ea1b0942a8c9941e3858a0a48e80921ea85da2a1940241c942e2a980360829e2250980e62fa911a504910a287874e71591223378d8674b4037913871222493ea1b0942a8c9941e500907250b8aa615a895e02487aa17683de50681965098f3a6d1858e)) (q (ReplayFast.packedGroup 6 0x6803a0248152055a44e480935a02282ea4d9408b00ea44e00d801a02280923918152055817e4df935a480895e2828a2e0c7877e06793961d39db2207939a4e0a1fe4468f92442a27e268932e3618e55067c03a91381564d681522578092282808a00d8a8676291ca7389f2e87f932e4e09e421de92ce4e6417f28b841a24c8aa21d09d0e17288721d58c3205f4157054808a00d82ee28b81f9054c09200ea44e05481560ee870a27c4157054809200e801a91381560679db20ee83762a18ab227c935a4e6937e25686be0b49dd23f68e9a71f90d620d90f9067d7ea0b34157024808a00e801a913882a24c81560679db231d83ba25683762a18ab24d6939a1af9dd23f68e9a43581922bd90f9067c82a0558a0a0ee93963669359054c3ba0678152024808a00e801a913803627c820e4df809200ea44e022801a00d831e8f1932e76d936619e8e1625691fa47f8a0a0dd8a862ac939a1b08e9a1b591da47790f67e591d22f0910a4168806202882e2e88b9e55183162618d8a0b0a2f5083d366282831e24c8c7665586c2477910a8f1932e5519e163618b9678c839e2db9e29067c036022803a91383ba4808259054c3ba02480360228a2e00ea44e27c939642082be4d38289024c3ba00e801a91380364e4809227c88924d98222067a34e37782ee4e6860e1598ce9024c03a913939202489f6480808a0068036054935a2138d9a4f49395054c78a4e4409327d801a0228bf200d8a2e00ea44e0c78e2a7bb8e82658939a36193961b1964e083408b0ee82de054808a00e801a91392024d6936602482eb0db90724e68c564e542df0ee803a91382de00d920251642df054808a00e801a91383ba024ca0a0dd935a4de89f21af8fda8798d9a0b481924df939671f8aaa31da3320244153022803a006a44e05483ba088d35a4e493660db8dd64e641530ee803691382220d6803a00693925538e2a289895e0c79c2679788ce0b782ea05486fa5498f420cc435b022803a006a44e0d6884e0ee8ac24d693924de89f236682d24e5917e471937d0d6c3ba9138ac2022803a00680360c7935a4e489f23668e2a4e58f4e7099e5e3728151022c0360228a260bb81fb5438035022c03a006a44e02281fa0d683ba4de89f24df84a229f8d864f98855128d37a27c937e4fd93950d6c1fa022a44e2b0803a0d695ca0ee8a864de939a4d9937e23d8aad0d6c3ba00da44e00681fa2ba808a2b0803a0dd831e4de89f24e6937e29f895a3a68d86365a42a1bc8e124e593821619e1232741fb022803a0eea44e00d831e4e4937a27c937e43c9c75067d2024519391022c03a006808a06781fa65583ba0a2e44e250803507ec01a7c3a44e0678a862b0803a0248abe444995a0ee86c1067c0360068aea5f7801a2ba80360d6831e1bc86e239f8e1275c858601a807629b8c5a21f40938d7962d022c03a00680360c7808a22ca18a451408b913803a006819e1cf8aea00d831e71d82e628c9ec28aca44e2b0803a0068a8623386d21ac8b2a0e781122968a6e05480923828e26807808a5f388ca7e5a47d022dcc20228609067c01a91380360c7976e067881254a891e07e82e6088803e4bf9fbd088e1524b041fb00d831e00ea44e71d873d067c31e00986f21b8a19a39f82e62c8835a145806a01ca1b900ec01a00d81fa009916e00d918e00e80368c4828a913819e55d96820db95ea56d419f00d801a07e819e2828e469138a8657aa2662908b0a57282221b4a1e67e595890b3c8023919ada37e8f626fa428b00da3120a2421756c94c619e962a56c94c608596490a2c03a57a819e2828e4600d831e643801a9138a8673d95ca29b837a56a946a0a282be0b991b21b48ce22908b0a0889f9645f96810a2c35a00d422358a95b259296622378aad085ce16911419f00d918e00d801a06781fa009916d067c01a9138ac257a8216088819e58f967a57082d2366836e45f96a25a99956596419f00d801a07e80269138ac22a18a320a282ce0678a8e56d963205596662af836e4449682776a2ce4b5419f00d8a3200681fa009a44e366819e73784a245f95ae590836e5759645128d5b2597836e57596610b3c2be067c19e228428b33c8035088c036006821607e95ea9138a86555956a55c82aa444995a12842179138036085803a088963e59e917e5964223300822245f92ae4db42234a9936d085d5ea9138ac200d831e0af9c7658f95c200e965a23d9ffa444995a554a3125a9403b91380360068702215401b913801a6ad8036463801a91380360c7990e088957e1af92be00e83760b3914e913963a391803643ba1e63f682d2595819271f8aaa313401b0eea44e00e801a0a286421cb8a86282803639182162af91161b9992e762911265686c24e58aa68be94451cbc6420a2822200e8e4691390ee0ee870b4d6a3264d9464300680367cb8a8600e8a0a00da44e391801a0a2864243b82162af911a442911664b86e6762870a0ee92023e4470b91380360ee932e) (ReplayFast.packedGroup 6 0x2b6c3ea143465719595ed21dcb4a2b745732688875004dcb63bc857215d80122b684d92dccc2605984d92dbc172030803d2cdc09e3fea1b129dd6da29d4b2b62f8a750fccb720fc4b2319c8b0b00d95b91c9c0364e2465716887261954b0700d9689241d02a67c49033fa8c9123fcb3653a48d32348d0e3469c19234dc0a3409c0d22dc18227c890223696c5190cd0e82040fb04a80fa190412b22d938a241812922dc90223f938d03ecb0623488b603e9655234c8ea234938d2c1c12a59488b623a48f333d8b0523ac8ea59a88f24e248eb24588ea4e04b078c788ea5924afb00d85051d4c93e1d44af758186c65a3436f2c78d7d0d6c8120e7401b0069671070c1c20d68d160db40e308180e12bac07e01c828d2b7cb3e35541ab68c803e06a808e21c4acf2c4879e36e4ac700d968d2b0e44e5094abf11c9a9d2acc6f21124aaf0068129206e386206494325088192a5d1ee20647131c488191bbc6ee20640df03788191abc6ae20640e303888192a3d7ee2064a8b5ad88192a1d7d62064a7f886881922cc8b220648af22b881929ed43a2064a6f503881929ad2fa20648a32288819295df822064a433058819140c502206483720d881928ee2562064a2389b8819282cbee20647fb1fe88191ddc7762064a07855881900cc03220646eb1ba881927dcc6620649e3318881913dc4f620643eb0fa88190fec3fa20644eb13a881906fc1be20644ef13b8819138c4e220644df137881906bc1ae20643e70f98819272cc5e20649bf31f881926ecc8620649b732088190fbc3ee20649b331c88190ffc3fe20644fb13e8819069c1a620641b306c881926bd45220649a332288191dfc3361df42cf0b3881906ec1ba206408b0228819266c03604ae44e5a141130c7812a0d881120b686b2265d53e00f49872218e8125ccb7e52549537419a290fccc3a1b942cf0fc82cd022c3f202249430fca42d031c3f203146ef0fc86ed10ec3f210e491f0fc89e1242c3f22a548bb0fc88b9112c3f211248ef0fc9a4d238c3f257848cf0fc91d522fc3f25e948b30fc96b122bc3f251248a30fc8c6d225c3f24c941ab0fc81a9224c3f254148870fc9d4d215c3f22b7484f0fc8eb120dc3f287748330fc9fad20bc3f2315481f0fca3f1204c3f2799480b0fca3f5201c3f22f848030fca2591fec3f22be478b0fc8bcd1ddc3f287147630fc91651d6c3f246c47570fc87f91d3c3f22f6474b0fc93511d0c3f2453473f0fc8ea91cbc3f2769471f0fc915d1c2c3f251b47030fc9d311bec3f271e46eb0fc9c3d1b9c3f22c1403f0fc803d1b8c3526dc468719a8686570450f14388191a0d61e19a86824fa46c38c2963659a88e25a146bf4eb93f1195e30653646438d59a064e245db28c8e81172d80646e977116bc0364f745ab31e8819169df4e206459751988190b4c2d216b44ff13f88190c8c32239999de0da457b2959f91061c3f2061450b00d9579141e44e55e44a3289841b23383f391380364ae43af8f388190dec506206437314288190d6c35a0db41c30709b1e6cb8cfe6cc41c30708d123419b39070c1c26c8436f6fe8d0e3469c110d6cd0a3479c05099c26608d824e6674267672826665c433334787910c5c8fa2eb99190c1cca622542eb39ca4690b7c53a75785910b4c5ba16a85ce16999d90b3ceaa7f342c32bc8bd638993750aacd126c3428b63598ae25f9795096c11a88041130448fc5088c6120ab8609085c036195420f1f6a469082d3fa3cc41fb1af865507dca9e76b419f195819e58886be566419f1b286c6559417f1b28655055c59616f41533619e7d024e3aa3ec8579022c50e14183fe41f403b0c89efe4e740270b983f1006e44e009801a58540370ee8036009801a91393728c49615009c3ba006a44e3bd80364dc80260c7990e4a5914d009c03a009801a91393725839602557a32657a959d009c03628c803a009801a913831e2a192964dc960255787760b49cf65678a5a2998a720de88a20c1a006022871e1ba95f645f95f9022ce1a0de8a6e27d929657f808a57d874a57ea1fe444a26607d995a1b48d723c0408b45f82aa57e91125189dda6568372582403b00e8026006a44e00d831e2a192964dc9602643918e57d808a082839e2968a6629b8a720de86ea51a95fa29f917e36182be3909de288f8f69022d5fe583929657d82aa57a8faa446959e5f994b1009c3ba009801a91380364a5831e2669371009e44e022801a585801a913803600996124dc960e580a26672186d20af995d009c01a91380264a58155009c0269138ac200680362a18e3e4dc960e58095f6054809257a8cf23ea8a7e0854157006a44e00d831e38f937258095f60828a7e0e795fa2968a660eb41532b39609022c3ba022801a9139616006a44e00d8a8658493723a48776081a266520959e77b86d22328e1a57d8a0643140935849f12557408b0ee808a9138f66391801a00d96124dc955e1b285d9022c3ba00ec036913801a20c9371006c3ba))) (q (q (ReplayFast.packedGroup 6 0x17a8b1e2128e0e4d14183071801a17e85a21e3896a0a2834e003818248b84f60f987820db87de173977e61c975662098760188b1e2bf883e54e9019173c1c6003a44e17e81fe17386a660b983a5d3983220f824e4df45cf07183e69138a62297896652c9372152960a201891a30f436f13da44e48b836e173978a5de97761a98389173d22e262845e60b983660e97aa2c48c223458721117e44e27589da27789c61a9845e5d7838a040445f1a9a44e7cc901a4119cae0f3845e0e2904e5eb445f615861e5ef438b12694b10dbd87a61297566208d161268afe72d902a154418329981c600685fa0d3800e0a280722588a5e25a89da277971e63b86a691383e652c818222e92aa198852a063434f258868e63b832f0e2970d0a2c1c62588a662988a5e2778a4e71c828a1a397225c38a76125834e91383e64ef428b071801a27189d61fa87f20cb89625c98b520f984f60a285da73e98910cbca6229981c600685fa00389de71c89622978a4e0f9832e5c797225c38a761a984960d393b90cbc1c600383fa0f9a44e00685fa2779c7227189d61fa87f22d481fe25a89da13d828a0cb89a605c8b6e00f88ee025836e172849611793be0d3978d172e44e5eb982611a86a652c445f12581e25358f523748c46173436f5bb96fe5bc96e21a9846618792190cbca66277845d006c32e60681c60f9a44e5e489de006970671c9862125834e4ef401b0cb98aa006868e003981a13d98ce2c79792018878e48b97622bf901a72d909a40a873620f98b61f798c6345986212685510cbc01a0cb85ca91397fe298895e29384f63bb98123b0967d0cbc01a1a3800e01f81c62988a4e0cb987291384f60f98eee6298b1a3b088b61739c4a4529cb62bf836e5d645cf4e5854a537436f25a922e2db96fa29097b50cbc01a1e38a66277836e5df9a3634b909272d832e117896a27589c61e087e90cbc95e27589c627c832e1fa987648b824e5d5432f25789f21a3800e071895e27589c691384f60f983fe620832e2bf828a5d5922e1fc436f2c9801a1a3800e01f81c62988a4e91384f60f985ce3bb927e25f8ec230888b62b0922e5d08afe409915a0db8c4a20f8d165e187de5e24ac325a96de4e582425d08b6e5da8a4311a94dd22dca6625a89d627789c61e0845e1fa468f07f81d1173c01a07181fe1e38a5e257896a91384f613a83e60ff85ce48b878227c832e7a888b61f7868e262e1be2d1468f00389d6276868e2e499ed1a3ccf634f98d21a3976522dca62297896625789d627187e62018c3e34d88b662e47830438775173e44e299895e27589de27187f21fa828a0cb89f2117c27a0e7432f533854a59d401b63ba44e25785ce117801a0cb4183258972212684665cca1025c4401b06085ce117895e9138a4e2988ee61e08f36006478325785aa43b418307f8a622578a4e3bba44e17385ea060967e117c962117418325785d23b09a3606045eb4a69735174c5d221298aa3b09871174d7263b09739117d70e25f972910bca66297896a043827e063803d0b3e44e4d841c791382ce0719b0204f813a4d841c70718bd691382ce01c81fe257842e887813e04e834268d845e55b898a502970d10bc1c62f58a4e91389c60b38072298895e2768eee10b813e10385ce3cf996d173d7925ce8392622442f0b3a3ba29989d627187e601c89de10b839e09fa21110bc1c60de8a6627182ce8ee807225a89de1e081860e742cf91389c627587f22cf89662578a4e0b38bd6071a1c2257842e11793da55d82ca0e3970d0b3e39a37f8e6e2f482cd117c45e5e485ce618445f17485ea5de442f2579a361178bd9104c3925c6428b34e8bca67b41c710ba44e104807e07f8a62297896627589c607187f21faa3d62fe8b3e1d384aa2ff84ea30f828a09e81a6034428b7fa895e2598dfe2988a4e3bba1c2290895e0a28341290cf5e3c68755071c9d6271a3ba1f98282071813e4d841c727589c68ee87e60a081fe01f81c686fa4251a3cc222998a4e2bf90264568c4a2ca826611b9c89176e1c262097fe11798863408ac107fc1fe2f58a5e2938bde21f81fe91389de27181aa0d7889a04fa21d07fca5e2938bde21f84ee268a44e07f893224d89de29083e61768be271d81a9176c95e25a89da27789c60be86020da868e1768f6e607989261998ca2fac49a8274be33db89625cf4bdf25a894290c887391381a907fca5e293886e13d887106aca662988a5e2778a4e4d88936643839e07f81a92f6e44e5074bd7021a0d52f3c5c608882ae16f8af9171c6121718af92edc5a216f8db21714ba31cba1a52e7c5f68894b9b612925662241430c38141034c9de275896a0344b837b18831100c40213e4acf0148acd2a2c1368ad478735d86e51c8c46e666468f12c8785135e44e2a241e307887224c641bf06f8ad910ae09e135868e10a47231c8942905fc5a205f40d3034803d2cad7c25f18ec25ec42672988a5e2ca926661e423b099999666f823a6bd4adf02c8185) (ReplayFast.packedGroup 6 0x2068e823db986500cc95e0049ed629889ae913801629789da29389c600c925a7db887a2068e821f38f6e5c2973e095939500cc95e0049ed629889ae913801621884ea06e800e00c939658486a609c983100cc95e0049ed62188a6226ba44e00589da622982a620987616c8d1a5a68afa79683e6006401700480162579ed6298a44e26b97fe5fd981213b80f1005d7fa310a44e2988a4e3bb80125ff97f6005818e496401760689da2718e826038e4a5a8401307f81c6005860217da44e004803204098065ff97f656f965e212971a063c4ea03cc0f2003410307f81c6005860217d801200c819a31083fe29989662938102063849a12584660998b2a2df86e6086820213899ed086c59a5c14203840852e4aa418f040801200c81c60f9a44e00585f618081fe25789da5318c4617494d613a9e5a003a13652c988a1a99841040c1fe071801618085f60f9801200c819a913820213a800e537a44e12684965978102063982e60d96ee20f87de60c410361c81025bd883e1f79875080cc4259794de1268496080972a62896fa1f79049080c83e212972e5cc87de5b6419b913984a61398626098ec2063800e13a9722212965d063e44e03cc6a65844013071801617d86021688a622938eba3bb84ee13d800e004984a60997221a981621b3907672d84cd004c1c600586022988a4e3bb84ee00383ca25986ea2d68eba17d85a203c981a60197fe5fd8d6a1c68b261a986ce41e9076411912a004a0da30995ce600852e60540f329881c600585f61808a4e3bb84ee00384f625986ea16a83e6913808607f818e03c849a12584665b897b25c497aa5ed97be1f782a103cc9da2778662003a44e03c924a2f480a207881361af40f391389d627689c61fc87e63a0842e4cb8f52536819a03c8e4a5ce418f29881c600585f61808a4e3bb84ee00384f625986ea16a83e691389da2718b7e2e18e8203c849a5358b9a3429c360e240f361e838e5cc4033071801617d89da27780324aa866203c851200340f3071801617d803218583fe913860216881fe1e3818e03c984a618985a6098d6a1a9822e15d924a3e0985e4078731063d81a60197fe5fd981235a8b261a984f600485765c690923e0816201687364078842136981e6028c1a4a240f3071801617d89da00c83e6180808616881fe1e389c603c988213d818e3a0987a1268b99063c4c627689de19892aa2998a5e25a924a14a818e22e836d040d88a25789da2718e82080987903cd2aa1b489da2778662185a44e021895e27180f2610983a13d81023a09836080c49a84d410313189da27786624aa8a66297896a492983e14a8c2606388ba0e040f3913895e25a86a60e296125808012086905e0be833e1a68e463658ec663198ce585924a4109a4900cc1c60ff83e6913801617d8602257803200380f213d98826339812616983a1a9992a0e28e3e584959e62698be2f4861e67b852e2ca403307183fe0f9a44e00585f602184ee604985a60e803220397c100cc96625a803103cc1c60f9a44e00585f618081fe27589da27789c6131837a08080f261297225fe982605886a608b924a568a10a6178102025a0ce08d8cad08bc28a61840f307f81c6005860217d83e608084c60de83fe91385a21e389d627689c603c822e1fc87e63a0a0fe2bb834a352849a632422f91389664928b7e568a10a84088361b98096306836e0e086a608b94b212597050e0d6ee5d3849644c436f61c97265bd98865d5805a0588496833a12248f422f29789d623183ca134901a4078f9e3dd822e5c996f6638849668f422f913895e1b395fe58094b258292923688d92125912a328970103cc1fe071801618085f60f98202131837a168878e60698065ff97f65c68d6a01686a60db924a568a10a84098165d280965ba822e2dc901a4118f9e15d9a3e19d80f10dbc1c65ff801617d97f61a98602606a44e0a2c95e27689c63a08e3d080e44e27689c60a28e820cb834e08097fd0d3d0960d2c95e827a136622432f27689c63a0895e61297fa618985660997ae1a9846e52d94be36594b90a2c4c60dea44e49280a21f7828a5c8984e61898265eb985e058871a2c98d6a309834a409a0cd0a2c0aa080828a0cb9711080d5ce080432f0a297aa5ed82a35ee86a621095f90a2c46682740ab5ff984a5c997b262198761198641028c18202897fe5c997b25bd80aa62141835c897fa5eb96f261780ab058846a48540a391380aa028971d02ac6a652c959e573861e12596e1028d7f65bb97aa60f8256401401b5a8a13619e95c5005c1825ff81c6913801a277801671c818217e80a21a3800e5fe97f648986a650040a30608061005c18200597725ff84f6104401706097fe005800e1a380631049771005c78e071801a06097fe17e85a225583ca0a2922e5fe97725b598065fd98125d282a2018871a1a98b1e0599992406904642680160f3857e1ce873602a80a21888d6e25e897620e8382809428b1e3832e0a283925e0428b)) (q (ReplayFast.packedGroup 6 0x8c0418302780de33d822a03d8fa644181826f38ace49c8dba0849bb26a08b0e0239bde4d5a3b5060c22a6f88d366f68b366c440df03781d503fcd4e6f840df096837a6699b1233da44e03f994212984b26b29bce4c899ce037863903fc3e62be83ee0609b1211480e233d822a15890321a58f9e6dc80fe6f3838a6f840ff0e480fe1a28bbd096c0e20759b121148cf608a85620f990322be8f9e0968bfa12c84aa7a199426b29b726ec809e01483668c0425b6c48cf608a845215890323e7869607583e62be83ee01f80e26f3825a65083922ef80fe1a29b710e4c78e1e787666ec425b0a082761298259075db121148cf608a9a8213f850e05e83926f38b16075804e650883209d9ec50e4c50e6a09b1211480e233d822a2f98bfa7ac9bb20e3cb2e4bb40df6c48cf608a845215890321a5818203887520379bb20e38d4e34f827e6f39bda650879e4ea438f6699bc20a6884212c962a1e59bcd0e2cd3612a9bda4019ac90e0da4616d9aed0ccc3325c5425b0969bc10dfdf8a16740f316f80f10dbe44e2c1401701a8172005434f91387250d2c52614883a90cecd623568a6a0fc40ab02a9556524867a56043331b286f505ac04e05a432f27390d90c0cf3a3b842d32b98af230242c39178a5e79e42ab00d96510a8c0362c296921b59605079c1e600281e90a2cdc237886e5099c26634682a9099dbbe3459b09096db126f399ce0cc9ac908bdb126f38d0a6f6421b91381c5084c09e3fe9d79080c3e61bf9f8a22884de146883212d41df0cd86f9057c15e07741ff2e98a128b941c700d942106bc51271141ab1c28f31066c4aa25c418f9138f6d060c1b22b641570708aad018c0621818af904fc37e084839d046cbce0558af9040cafa816806103ec70247a870a3c840f31828af902ac686536867252940a300d94d1015dbce0159bb1018c2d216e40336458abe6bc401b00d931d005c0b200f40131bc8419003c0163ae8012023895e7b5896627689c600c9d02913801a2178c0e26f88ae00380a21f580626dd85f63a080aa0cb8f6e0d3981d02ac95e25a8b860be81363db80fa62e406300480a21f5895e00c801a1dba44e0058eba63b806225897222fa9731028c032004801a303800e2579ed625988ae217876e740a44e0058eba27589de27187f64928b7e2f4818202a80a271c8429028c9da27785f619880a1006c012913895e7b581aa004895e006a04a1a4401b004801a2579ed625a894291381c64b4401b004803291380163ae895e7b58b5629789da29389c6496887a20687ce0069b763a08f6e04080f20074103259895e37ca28100cc10291380320058eba004895e7b58b5625989da0f98e023a2811a12f87ca1a4996e60698ce61898b63468bfa1c1411b297896a29387ce046894221e410391380320058eba004895e7b58b56297896629389c61db885e0f9881a27d88ae380874e0b084be04f996e60698c661898b6347870503ccec263440339138012129808e00ca1c20f9a0d5006c9de271835e0668011005c95e0049ed62d589662778016006a04a91381023808df218080f1040c012257a04a7b58b56298896627689de91381022688a560038e6e37f990218083e671c9cfa67b8bca2df85da19881e25bc85ca5fe401b0058012023895e7b58a5e25a89d627689c606387f6006a44e2688d8248b84ea25081ae00380ba09681168939b764d585a237488ba078984a5de982611797f9006c01225789d6271818e1fd9ed625aa44e0068942071c11606a401b00580122d589662578e021809ed6063a44e2978a4e20698ee5a68062258801a5cc418f005895e0049ed61f389de063860271c8871063c01225a86da004a44e2579ed61f389de71c81a903ccfba06a401b2588d1e5cb401725780127b58a6229789da29389c60638e820058eee913801a4b480f22068f6e63298d2635981e3928d165b4401b006818e27689c63a080162988a4e3bba44e25780127b58a5e25a89de1f3887a48b89420ce80ba0458666071969a2a1888235841c72988a4e3bb89da2718e826bf842a4fb401700581c60f98301071c95e0049ed626f8a6226ba44e271818e1db89da3a0801674085f62f8418f00489c60058966006895e8128b9e764818d066c95e063c8727b5410313a84ee4964033257801206a9ed5006c96a259859e005c95e0049ed6298801626b803221784ee26f800e040819a0069856612982661486a63479625006c9d627180122579ed600c885e005810206687f62768e8229889be25988ae26ba44e06381fe0718b8600680fa62d41ff91383e604f87a9071c9da2718e820d3419b13b800e25780127b5896622b89f61dba04a492874e2df80a1063c9d627689c63a087f62a2813a078410325780127b5803225988ae27689de111866100cc95e0049ed627689de04080324aa866206385120de418f27689de198896a1108941040c95e0049ed629889ae913984a609818e03ce44e25780127b58a5e2768a4e271925a) (ReplayFast.packedGroup 6 0x759ac9006da820068052016804a65080b2143845267a80466f340676509f8a005405b14384fe6c480520069a8232685161479aca6e7805a3ff9d063f9902a0f085526ec8cc608b405b6c48b6669c9b71014da826dc805211f9b11014c01a01499426dc806602c9a8200a805a684805e13f8092025a4160f89bde2cb9bb21f5a04a01d81462638186026c31a0d840976f08fee3f7a20e00d83be09c9b11024c4fe6a0805a684805e00680526509b7201980b26f08c9a00a9bce6398b162d7a4122be8fee3fd86123f091062ee878e1e59bb201d8b4e1da8146061896e0cf829e0b5405b6dc805a3f884fe014994201b801a01980b214581866b2829e0ab9b4e18784263ff809272c8ac9016c052650801a6dc806674184fe1459aca2be806e6dc801a01685fe6d38f566c4405b02c822201640930f69a81019c0b26a080ea1759a1201b82ae016c1860058371014db129139bc209b804f00a8725006da826739b120149942120801a6f0888e343995240c902a3fa9102547a085006d9ce6c4805265082426a08482013809a143801a0cf80ee3e68fe6016401b6739b120149942090802a1b88019016d3120f09bce3319bb1014c05a0148cf614384fe05e99ce6c49a8200a80fe6f384865ab80926ec405b14384fe6c499ce326802a6f0824e223805a8d1a44e4e0405b05e802a7dc405314384fe05e9b126738c9a00a80526f0824e2238d0e4e9a3467dc40536c48c9a014805a12b822e9138065024d9fe0f04067673802a091938d016c052114850e13f817a6739a8200a9aca0298059014c50e13f817a6c499ce6a0802a0149aca0298456016e0b23ff8fe60f096ae6ec40531439b126739a82326802a49b9bce08b84864cd404b1229b7100ac05a081802a13f804a08b80660149aca14495ea54d8755014c02a6a0850e0169bda6c4804a3439bc20a09942013822a014406700a9a82016804a08b850e6f69b123439bc23319bb22cb8282650848208199ce026822a12d9a8201384326dc835203b8f9a3f983e269b80ea17591ae684402b0819b12016802a6b2853e07582066739b120169bda8309d0640a84ea54499a500ac02a019809202580ca033e44e53540cb0198206211409766982066739b120169bda00a822a343822e6f084aa5f2878e1f799423fc9b51024c0660de85126c480920609941024c20601c8755019db120199bce057805a019822e0169bda6c48206673822a13aa0ae6b8406701f805a6f69b1200a988206684aa2cf8b7e302a44e0698a2a6f88e6a019998e535876234387be6f0406728a9b126208e6a6dc998e12587621f69941016c0660169aca146837a01f820614b8755019c05a6b2851a13f405b6c48206673805a0249a8214381ba222804e019994280c9bb1024c2066739b1208a8092650828611a84ea2da9ae1024c05a2cf820600a98828ee990612c906a04387e24d782926f8877639b820e0ac82a6183405b6f39b1208199ce4139d0640a846e82e40531b8846a0278b8d012c99a00adb12016994200a9bb20249bc21e68052012822a08199ce03280966f840cb650809a6ec9bc21e680526f38d56127923e1468f966b88fb613c40970268d366f6888e060923e3e58fb607a409300a9bb20169942037893e03f9bce1e79b12127a44e530402b01699420799bce6c4849e024804a03780e208a98826dc821200a809603380ca0969bc209f816a6a0427f7329ed60cb8ad5096db72024805a65080de24f9516913874284c42130208212845844e3558ae224f8765084c08208484fe05e803e1d88bce07b9c2288280621c3893e287899291385820ad86563558b8a1c742130209cca74081a61dd893e0cb85821d8840a35541e7081805a03f8295060c4966dc4093016804a024837a145828d024c0e224f9cca143405b012805a037893e02e8282143881e918405b060804a038822a6f08d562dfa0328409bb218581e6669850e0de8842016807221da3ba144851613886e628285a216099ce359829e0249b4d079c1826f09bda6c48cf608a8276673888e1569542079418301280ba037a116146837a13f807e2ac415f1269b71012c0e233d822a6b2804a650815e6eca0326f39b12060827609641830389aca01299420579bb280c81823559bce6c4846e2d88cf608a837a81a852667341830a0a07a143415f6b281826f3804a65080de0389b1211b815e673827609f99a66f0884291394c5057c46e2c48b62012994233d822a029904e402900e3ef91062ee87966f0828205799a5060daca33d822a0609a826c484560e3418303f9aca012994233d822a6c48182669827613a99ce6b89b72119959215441836f08cf6210805a6f88d366f68182075c4666dc418374585560029a3a40c404b6a980de0388cf608a804a060878e0759bb273282126f387a26f09b12143827a096db8267342130389cca7a1850d075ccf608a8ace1e69bce03f9bc1012c09e014804e0129bb26a09a1274085f66dc9b4e6c4861e)))) (q (q (q (ReplayFast.packedGroup 6 0x2849db203a99563ce95ba594882e38596725868a9a17c957a31a85aa28e8a062948d8637185e632e8bc246f919a38da03a03e94d20ce8d522328b961ec8e5a0359ed219b405b913805903ae44e00d9605038cb4a32340df0c78a32388986e6e6894e8a788a62928a7267e40cf38886fe1c5894e6e640cb2fd83e613040af913813101ccbae244a329017c06a01c850d010e44e2b1402b913805d008e022046400791380062f180ae0088afa02580421b2802a2b140436c6991e6a3402b16a85a61388891001e44e00a85aa0cca44e00a89be02b802233d8e466c69bd66a384860109ae60019be63368d328269bc900ac022391802a91380cd02be44e2fd80ae03280cf3548cce33088920cc40cb91380ae16a833102bcbf611480222be8cf63919a8e6c69bd600a88b227289b237280426b980066f98cce542862e0bf85c2686878617b9be9001cb16723913644e9cb63f9a0ce0019cf1010cb1613999aa33484623fd9ad2441851a7239be500adbd66a38b166c68cf613f8d5214685266b48cca675402333d80420088d523588cce330889202b837a03383ee2218dca0329b1a0029ae60b3802a09e99d5033c04233d80223548cce330889202b8a6e13240af91384ea14685260cc9b1a6f599aa6b49322675402391380422be8bf62f18a7a4b8a2321388022224833217740a791380ad010e44e16a8e4622c84f613b80ce0cca21e01c804274084ee13d8cf66c699aa6b99bba652816209580a60cf80de34a8d466f99bca83388421a740df6529bd6432849e5aa40a78878afa02982ce1bc82061508d322ba40cf9138dd633d845237280ca6c699aa0b39ae608a9e8a08182a2058a07615599d66e99be640a9c1614b9ad1032e44e0cc40a791386826de409f16a94fa0c0409791380a1024e44e0aa408b91386c1019cb062e9805f00d9635016c03659a405713e886613f40533a889ae3718de61bb8209013df8a2db8755012c1ba0b340470bd82f900ac4522bf8a0e406994a72b84a612c9799000c0023bd8cf60028cd614384fe00a8046014804a14780562ad845a016804e6a198fe3078949013ccf601389820198fe23a39b15013d94663d8c1e2d9805e0138ca9019ccf602789823f88fe6741902e837912e10885566f99ba26f4862609b97e1016c45a33d9ad26b39a9e68b990a307898264c8fe23f9910240b8cb232a855665388da3539ac1012cef61518f0e6c69a8e6b48456012405713f851e4b98029014c02a0f78cd613f8512145850e01192de197402b335850e00a804701e944500ae44e4d89446143806a3e3892d000c50e00084fe147851633584e200a84ba01a944500acbe61e281a9000c4fe335850e1148ef633d800a00a851201280026c599d26b380461e49bd1011c4522fe8be63539bc61eb882a20f9eb26ed40031148cf6307804666d99ba2d981ce32a8002013c9024584047307845233d80466a7804e6b08d4e6538caa4408905013c24e2238ad2155404b6f999d66b480470298ce500accd645e8f3229c83a5006c1e26de400b913804e6c4801a0029bda00a852613f402b0029bda149804600a800a6f69be234f9f760de886214c9aca14d882a0128056019404b011800a6f69b1241a826a65040476309b11006c246673400b0149bc200299a6098a44e013400b0149bc2011801a13a9b126b88d0e00299ce093a0ad002c01a6c484ea6b880526f08d0e0118c9a00299420129bce35580ce1299b720249ac9012c01a01484b2012400b0069b1213a9ae230980526f08d0e01f804609ba0761558006002903240a8f9e72d895203d84d26b287a214a8b6e6f386a212a974616095a1014c05291399426c4826a0134053913801a6c480460149ae20229aca01684b26f39b72024c95240a86dd016c08a6b2805a02c9b120149ae2309837a006807232690ea67a878e1f39bce08b9bb22c48721022c01a014837a016801602c8072011802a62084a62d1a1ce28b831a1f0a24a27b852a19386a252c405b0149ae200680726c4804600a99ce059805a6b284a687381ca1e387ce6f39bb22c4a0ca5139135016d9ce6b88c260118b66421405301680526b2405b00684ea66980726c48046326802a129a1ce072878e1f39bce08b9bb22c4a0ca441903a4a78516673405300684ea6699b120118c9a2d9805a673823681a805212c822d016c01a0169d0640a9b1201c8046326802a02c855208b84b2844405b6c48b666dc804669ca0c26e7851e6734053011802a4cb40476dc801a014807e6c480461148c9a00a988212684961199bce6509aca13a8b46840a1ce1508a2e0c987c619489ed014db12006802a0de80526509b7212684666f39aca8ee8b468408b7e14483261618089011c04665080530609b11011c452006802a02c80720529b120579bce1f7801a11480466c4815e6f384ea012c01a00a807288480160c680b20528a2e32698822cf97461f187d67d282da27ba4026ab857a0ae881635e86e5011db120de8516) (ReplayFast.packedGroup 6 0xa803a2cc81b61018b7a2df8ea6230808900ecbae6ef88fa00e4057025808207890fe0d381e669499c205d824a13980566c2408307890fe02080960308ab65d4a05628b89f626e89a2079899a063831e5ff80b22219e3e07140c303082cd079c34e152899902cc0b26c240c3124845a030a10a797904102cda4202c99ea0799b0d020c1e243f827609e808200a886a18c9d2a2df81fd020c27643f808207d81ff116809507dc27609e87ee03095ea842408309d90fe02080961168b6e14a9f8907ad0fe1248095078cd4207a81e202541eb43f9a426c38096079c48e6bc41e335081e235090fe69f849a69841e3025847e1219b6d075db666da87966db41cf6c29b0e1e59b0504adec626540ff1de802903dc12a03e80f624580fd072e44e0a8401b9138019071e44e23a41bf9138b0906ae44e078412b9138129061e44e23c41839138af505ae44e251416791387a9058e44e19b415f9139211051e44e30d413391392b5046e44e4ac40ff913965503ee44e59440f7913937d03be44e59a40df9139605033e44e3d840ab9138f65028e44e3da409f9139691021e44e56e4067257800e73040073d383ae001406391380365a4405b04d8029009c4721259aa1008c89a00a4003913802202582f2019802600a80422c280022a080620db8bb219e95da24388de23d872601692ea024406337d8065000c0660008df60db400391380262bd82f22c28022025806600a8a122ec8e16785867a465800207198460c494764d895f2016400391380ea0098af60108a9e3a5802a28482f22c280220258bb2785919a64b8ece310867a0979672385925e36180620199a8a6d08aa2732a312000406391382f20098042008809601980ea00a850a37580aa0db8bb23c2402391382f2019802603a802a008850a375836e2848b220108b0a38581f5008e44e00980861bf82f2019809e27989ea0ca831e3358f323ab878a1679fc21c083f600884c20188dee2d0805e0be409f0bc806600980ea027874a0db80a23359f8a0e88a723cc89ce3828e2e167a44e01c9b626cf86aa6b783a229680422c2865a18d834214584363be86f901ce44e01c40a30098066128874a42d9445027cbe62fd878a2158d363508f3238b83e600884fe000850e37c817a2169f8a2e8408700d8af5019e44e00980ea1bf82f22c28086028850a019a3120719f8a163921d019e44e028809e2e580ea009944202282f201980862c282ce037853a3df40a3913899a00a809e2eb80a22e580ea009944202280660bc80862c286fe03b894e03380de6da86266b0837e3888eae36f8f323a085324ec40ef1bf820203b8eae29240df510894e0379b6903bce221bf8206080943e209889603f8439037d442253811a033409f91380ea009944202282f201980863888b0a1bf809e02580ee03d80fa19d81c68c480de253811b1869b4903edb6e6129b7a18d8e7266340ef91380ea0bc8b0a0098066021809e03b809636f82d26db8f7e19d81c503dc6fe0df40ef9138096142856a19a9b6e6cf82d2164409f91380ea00a899a0098042510808a019808600d8a9e388805a1dc86fe03b83de3cc8c9a2918c420278ec903bc02601080ea510808a01980862a786fe3a580ee46d91ca4198fd603d889624282062539bbd03dc3e60dd860a18485660af86b60e584c60648a7d03bc02601080ea26680862a78e967d78ece0248c42027c1be51140871b18041019e44e0bc8b0a510805a02286fe0098042266802a3db8b060198a1238580862bd83322a0a3ca2138d862b983fe80840879138f6e02b988e6e99b7a035862a27040732c2867e071403b06e8091009e44e03b8f362c180f62c28e1600a8a12027899a2e9944201687720098096785830a46981c6304a31201c8725009e44e510805a03b8f362c180f62c28e16027899a00a80861c980fa32680261428b2275a91964699dda30491763494027913802a510805a027899a03b8f362c180f62c280fa32690e2071831e3c486fe3a88802009811a16288be1ac8039046d3fa03fc3f680840fb91386fe03b8f362c180f62c28e1600a8a12027899a2e98ea23cc8e2e03e8c124699d6a3938b22361850a0f9a02103ee44e3a886fe3cc8e2e0279442021894e1c9802a016877202280f603b8f362c1899a03a87b636b81c67e2a44e45e821e27a8b0a167891e14288be15a9b4a0fa826a0e04087913802a510805a1dc809e02286fe03b8f362c180f62c28e162668ea28c481c67e2867e89c831243881fe469854e326872a30483423cc88261ed8aa627389ea38d8436035899e2ce88be02184c103de44e03b8f362c1802a027899a0cd8f2e326944202280f68aa80a103de44e510805a57a872664990b277340ef913809e3a880ea00a8ede03b96be2a9945e03d850a0b7a44e2c2899a2c1856a2e99b5d03bc0ee0278e4603d8ea200a899a2e98a56913875e6fc803658640f73a89f1e54040ef9139e6e2c1409f91380ee0278b0503bc036913802a)) (q (ReplayFast.packedGroup 6 0xac0ea03f805e01d836e374833e02980f286681be018955247690c27b1802e0438192036810a03788ca024835a00f9e3213d8c422149d861ca802a02540770cf80a603ca19a06f80ea03f806255491de4168fca38681ca0178312286807251e83d601d863e2e58416159860e0af8356035847a2a3809503fc33e02980f286681be79b9db65108122511836e26680ee32680da43880b600b40bb0af82ca7558f4901dcd8637a9daa3d2402b2a6800626680ea3a683768138f4a2568316397807600a80ed026c2da026402b03f80ba00a4137042857104bc0f2866412303c81221bf9e71034c31e04840c703480c60c780f204a41270168369048c6fe03c83a9047c29a0d341170a4834d043c2960d340bf02f834d02ec0ba0d340b702d834d02ac0aa0d34083020834d016c05a0d3410b06e834d041c93a0d34103248834d03dc1220d340f3081834d038c10a0d340df069834d036c1b20d340d3041834d031c11e0d340472688045030c78e1da402b1fa802902fc93600a40bb24a802902dc12600a40ab04e8029022c74600a4083043802901fc11600a407b04b802901dca2a00a40672a786ad017c03607e8af9012c25264840173558155000c04a00580760008711012d276744805e1ee87ce80c808a28789b627880820db903e16a82ce04e810e266809606a872e2eaa1d20129b7d017dd1201d89b680a927627880160178eda07b8dce0a2807a059806501eca1e257877d019db7a69d9a0a1788af9017ca1e7f285be16b83b6141401780c80762d580667b59cca81ea02a28787ba01789e216a807a005807e0208166022c7fa0cd8ad5020cdce261407f16a8a1e01f8ad60208eda03d9b89020ca3e26a407f278870a0d384f608e85aa2ab807e6df9b8a6bd8ed63b68d0a26a9b8670c818901fc5aa03d40170d384f60f98142884801608e407b01784ee13d9cca7b580762d5a02a81e813a0439a9210089aa1cb81f20a4405f7329ed62d5807601782ce04e810e10382e21dd405f7329ed601d8b5681e837a0b3813a10382e22b78291015da52086404f28b8029009c0de02786d68e7400314381ba06c84fe05e82828158026266804e0708056204835a04a8a5a29c810e000815e2349b29015c02614381ba8158055013c50e13f817a06c8079009c50e13f817a06c807a14381ba81584fe05e8b82020804e1438282356807e13f817a06c80aa009810e02d808a3b49d9e28d805d009c50e06ea05600940ab06ea05606c80aa2f3877502ac10e0229e320d6408b00080cd020c07e013850e0a084fe06c8bf62fc814e02d80be0208d5a39b8e6a171930a481408305e807901fc50e0a084fe05e81b2355807b2048349013c50e06ea05606c8106003401f02a801d012c18603e88d603b40471cf8aaa3bb403b24c802900bc28608c834d005c88603887fa06a400f0c78129002c2ce00280960038282353843d003c04a00b81d2025801600e843e06988122ad812a04380ba00a8a220739aba075800e6b1403b00e82060a5403b02580160698812012802e074800a34d8ab60258016013a106053402f002803a353802d00ec09600581a6124993e2ad80ba00cc81204a402f02580160698812025803a00584fe00c8ab6013814e00b805e39c8a360e780022968a7203395ea3bb9d9e0118101017cab61d5839e01e864a2998e6a23f80f1013c10e04a403311685160a54017002803a017807e124845a13f8d4e14596e5003c49a11d9a9d002c00a003803a0b3831e0059c4e52140170c7806a0059a5204a8a5a29c8116000815d005c06a05c801648b97527e287c61f887da05188e1002c096003834e266854a00e800a00c806a0b3831e013811604a80167e29b0e14d8cfa6c5404f003803a002809626680320b3806a00a814a00097522eb80a202a9a5261e8a320c89e3100cc34e152816e6c38cfa01385326c5400f266800e00c404f345991611e9a9d00cc03a002809610f8282099400f01387d2003827604380277b18775003c04e1f4899a025803a00280820f4807e525819a00381a62dd88121ef80323468025020c04e025803a02089d202880ae1168b7e03690168b79e320e74083025808a03089ea0208459030c096022804e1e9803a13f845a14580820ea86523c5a001022d79e5bd84825ff408357a998d013ce6a39c804e01ec2767b1806a069877620493c60c3404f39b8e6a39c899a025803a0029ec201383d201f8b3e1d681a6204807a00c8d1a009827a7b180d203182e9009db6a009815901ed7ca14a82c200394060a5404f02584fe1168bb614581ae0138daa0d185ad013c61201e8512013403b43f808200e816e0d382960228096116904239c8e6e39a880a2ed8afa184860a01e9206013895e191998d022c1ea00ec03a02282cd02cd44602a408b43f81e20258282020808a0159ec669e877611580ba6b0408b0a09b0a015dec6069828201a8776204810e02f839e87a808900ec09601a808207890fe26680560a08136) (ReplayFast.packedGroup 5 0x1f8015001c0ea007800a01389a2008831e04f805e0018032694821e2a58017026803d001c01e002804e00d80220178112025809e3a683762aa89a22ae801a2a4895a001850200e836e1128ab227f95e61b480863bf867a47691de47490f64428b961ff9546005886e3618cce0228045002c02200d809e007801a2a489fa00a80ea0dd8e9a017805200185020db844a2ac95e61b480863bf91da477948a2f0910a0098009014c09e26680326948e7e0768226021889e03b4033268859678c8dd2028402b268802200d809e007801a2a4896e256810a00a80ea143899a0dd8e9a418810a2aa89a204d887e23281021ff830603b402b268810a143802a0418b56023811e0308059008c03679b836e76d899a007801a00c8afa0c786fe510844a034805203b82e603e823e0084033007801a774a3263678bc2021919a86aa276025402b0418135009c3e652a86ba169401f0008219006c00208680363d28a2600990a20bb83c64d380420db831e04f835e06080c6007806207280ce61a801a361806a75da0c5007c31e00740270c780ea017801f1bf97da511401b0659a1a0e199a9002defa02540030ed8002060801a002836e000833e0ec80f2007802602b80e203d9b7a05886f2077402700683b2007800a0db833e6c6845233d855e40c9cae03c99d6009861610c924e6b4402701c9b79007c00a0008025006c3b2007800a000833e03ca19a006802706380ce3358121007c002060400b0ec80f20008042009802a06f83120cf802e03a8182036810a5118092018801e067936a032809619d800900ac33e029812d009c3b203c802a0258002010833e86681be060831219d800a33d803201b80b26de400b03a837606f80f20258a9e04681322668df601881ca78d8cea2c091da477856e46d948a416932a8dc88aa0098c422c68c22131841e44a837a40690320028f1e15699c500cc0f203aa19a06f80020108032024936a482809e46d9442048944677680ee3268f8602d4033000804203c80ea3a5a19a06f86760c48182035810a04588ca02f81022eb80ee4158fce249a1020b1809e65e8afa0fe944500ac3b203c80f6038802a037803100ac0027b1944600f819e1378a7d000c33e03a80a603ca19a7b181be03f80620178e9a55491de3f280760db800602e899a00a800202580f602a80e2249803e03b84de0378821000c0d60c480f27b1833e19d8a160d580b60208a02112812a00f8f4a0e684de037a366000a04d))) (q (q (ReplayFast.packedGroup 3 0x2c01e001804e0b982da1ac9ec201f800d001c00603c800600689fa000804200783ba08980ea06080ee3668e962398afa002836e36581a246d91ca470995a42e910a751809631488ce02781ca05a400b0c780e671d400700d8002010801e0c783aa86680ea1b486fe021805e02795524768fd2522992e0194003007801a000802200d809e00180fa002831e03a8016866805602195524768bc27d085e60af8d8671d84d5005c036002800603e801a08980f208f80ed002c01e0138006008831e03a805e049831e04f804e002a3160d782e683186b200b400b0c7813e013807a) (ReplayFast.packedGroup 2 0x1e0008006013801206f4003005806203a800e00280020108cea55485664768152183401700780061bf804e106400f0078006013800201080362be817e1bf8419002c002010800a2be86ca0068da60af8616007821603a9cde51180d233b856a01b8049)) (ReplayFast.packedGroup 0 0x0))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z551:=zu 10 1 [8,14,42] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z657:=zu 12 1 [14,8,44] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h14 h16 h22 h32 h64 h78 h79 h81 h87 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u15 := (R u79 (m.sepC 14 (by decide)) 79)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u109 (R u107 (R u79 (zu 46 1 [44,42,14] (by decide)) 79) 107) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27050 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z930 u81 81),(R (R (zp true [11,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨bk45.1.1.2.2.1,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2675,(zp false [39,51,57] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z167,(zb 44 1 (by decide)),Z167,Z167⟩,⟨(R Z1144 u88 88),(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2064,(zp false [3,17,39] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨Z333,(R (zp true [7,31] [32] 0 1 (by decide)) u32 32),Z333,Z333⟩,⟨Z1353,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),Z1353,Z1353⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z509,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z509,Z509⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(zp false [3,54] [40] 1 0 (by decide)),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk113.1.2.1.1.2.2,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨Z35,(zb 24 1 (by decide)),Z35,Z35⟩,⟨(R u87 Z979 87),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,(zp false [24,57] [40] 1 0 (by decide)),Z1956,Z1956⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z188,(zb 51 4 (by decide)),Z188,Z188⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u32 32),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2096 u112 112),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨Z359,(zp true [11,38] [32] 0 1 (by decide)),Z359,Z359⟩,⟨Z1385,(R (zp true [31,35,61] [] 0 0 (by decide)) u32 32),Z1385,Z1385⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z573,(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),Z573,Z573⟩,⟨Z1768,(zp false [6,9] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zu 63 1 [62,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 29 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1001,(R (zp true [19,21,55] [] 0 0 (by decide)) u22 22),Z1001,Z1001⟩,⟨Z1995,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1995,Z1995⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 57 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1283,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1283,Z1283⟩,⟨Z2176,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2176,Z2176⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z392,(R (zp true [26,31] [32] 0 1 (by decide)) u32 32),Z392,Z392⟩,⟨Z1427,(R (zp true [31,41,62] [] 0 0 (by decide)) u32 32),Z1427,Z1427⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u14 Z677 14),(R (zp true [7,31,38] [] 0 0 (by decide)) u32 32),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,33] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 37 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [19,31,35] [] 0 0 (by decide)) u32 32),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2047 u111 111),(zp false [51,54] [40] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u87 (zu 54 1 [55,52,22] (by decide)) 87)⟩,⟨⟨(R Z294 u78 78),(zb 61 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1315,(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R u14 Z466 14),(R (zp true [31,59] [32] 0 1 (by decide)) u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1526,(zp true [37,41,62] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1870,(zp false [18,53] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2654,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z2654,Z2654⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 20 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z934 u81 81),(R (zp true [11,31,35] [] 0 0 (by decide)) u32 32),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨bk109.1.1.2.1.1,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2679,(zp false [51,53,54] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z175,(zb 47 0 (by decide)),Z175,Z175⟩,⟨(R u87 Z1185 87),(R (zp true [21,25,59] [] 0 0 (by decide)) u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2068,(zp false [3,20,39] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [61,62] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(zp false [5,18] [40] 1 0 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z989,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z989,Z989⟩,⟨Z1966,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1966,Z1966⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨Z192,(zb 53 2 (by decide)),Z192,Z192⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R Z2101 u112 112),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z364 16),(zp true [11,59] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1404,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),Z1404,Z1404⟩,⟨bk109.1.2.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1772,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1772,Z1772⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 33 0 (by decide)),Z87,Z87⟩,⟨Z1005,(R (zp true [19,25,31] [] 0 0 (by decide)) u32 32),Z1005,Z1005⟩,⟨Z2008,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2008,Z2008⟩,(zl 53 1 [52,55,49,61,21] (by decide))⟩,⟨⟨Z247,(m.conC 2 (by decide)),Z247,Z247⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [25,35,61] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2198,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2198,Z2198⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [28,31] [32] 0 0 (by decide)) u32 32) u93 93),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1434 u32 32),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp false [17,53,57] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u14 Z688 14),(R (zp true [7,31,59] [] 0 0 (by decide)) u32 32),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1847,(zp false [9,57] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z2626,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),Z2626,Z2626⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 38 4 (by decide)),Z139,Z139⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2051,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2051,Z2051⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R Z298 u78 78),(zb 62 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1320,(zp true [26,37,41] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R u14 Z478 14),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1572,(zp true [55,59,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z883,(zp true [11,25,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1877,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1877,Z1877⟩,⟨Z2662,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2662,Z2662⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z957 u23 23),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z179,(zb 47 4 (by decide)),Z179,Z179⟩,⟨(R u87 Z1189 87),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u22 22) u32 32) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2079,Z2079⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨(R u79 Z344 79),(zp true [7,62] [32] 0 1 (by decide)),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),Z1364,Z1364⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,11,61] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z993,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z993,Z993⟩,⟨Z1982,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1982,Z1982⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 54 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1227 u22 22) u32 32),(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z368 16),(R (zp true [19,31] [32] 0 1 (by decide)) u32 32),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1410 u92 92),(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [7,25,55] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1779,(zp false [6,57] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 33 4 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨Z1009,(zp true [19,25,61] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z2028,(zp false [33,51] [40] 1 0 (by decide)),Z2028,Z2028⟩,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨(R Z270 u22 22),(m.conC 8 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1307,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1307,Z1307⟩,⟨Z2204,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [31,35] [32] 0 1 (by decide)) u32 32),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1468,(R (zp true [31,59,61] [] 0 0 (by decide)) u32 32),Z1468,Z1468⟩,⟨bk109.2.1.2.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),(zp true [7,38,41] [] 0 0 (by decide)),(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1856,(zp false [18,20] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2643,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z2643,Z2643⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 41 4 (by decide)),Z159,Z159⟩,⟨(R u87 Z1072 87),(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2055,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2055,Z2055⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨(R Z323 u23 23),(zb 62 3 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1324,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z1324,Z1324⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z495,(zp true [38,41] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R u79 Z1604 79),(zp false [3,18] [40] 1 0 (by decide)),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩,⟨⟨Z907,(zp true [11,25,61] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1883,(zp false [20,39] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨Z2666,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z2666,Z2666⟩,(zb 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u87 Z967 87),(R (zp true [11,31,62] [] 0 0 (by decide)) u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1946,(zp false [24,39] [40] 1 0 (by decide)),Z1946,Z1946⟩,bk113.2.2.2.1.1⟩,⟨⟨Z184,(zb 48 5 (by decide)),Z184,Z184⟩,⟨(R u87 Z1193 87),(R (R (zp true [21,31,41] [] 0 0 (by decide)) u22 22) u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2087,Z2087⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (zp true [11,31] [16] 0 0 (by decide)) u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1369,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1369,Z1369⟩,⟨bk107.2.2.1.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1745,(zp false [5,51] [40] 1 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.2.2.1.1,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z997,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z997,Z997⟩,⟨Z1991,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1991,Z1991⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 55 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1275,(R (zp true [25,31,38] [] 0 0 (by decide)) u32 32),Z1275,Z1275⟩,⟨Z2169,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),Z2169,Z2169⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1417,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1417,Z1417⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨Z618,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z618,Z618⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 35 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1031,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1031,Z1031⟩,⟨Z2041,(zp false [39,53] [40] 1 0 (by decide)),Z2041,Z2041⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u23 23)⟩,⟨⟨Z285,(m.conC 1 (by decide)),Z285,Z285⟩,⟨Z1311,(R (zp true [26,31,37] [] 0 0 (by decide)) u32 32),Z1311,Z1311⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [31,47] [16] 0 0 (by decide)) u32 32) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1490,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1863,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨Z2648,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 42 2 (by decide)),Z163,Z163⟩,⟨Z1131,(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨Z2059,(zp false [3,6,39] [] 0 0 (by decide)),Z2059,Z2059⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨(R u79 Z328 79),(zp true [7,25] [16] 0 0 (by decide)),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,(zp true [26,55,62] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2242,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2242,Z2242⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z505,(zp true [38,61] [32] 0 1 (by decide)),Z505,Z505⟩,⟨(R u87 (R u79 Z1615 79) 87),(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),(R u87 (R u79 Z1615 79) 87),(R u87 (R u79 Z1615 79) 87)⟩,⟨bk113.1.1.2.2.1,(R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z923,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z923,Z923⟩,⟨Z1887,(zp false [20,57] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨Z2671,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2671,Z2671⟩,(zb 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z931 u81 81),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2676,(zp false [39,53,54] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z172,(zb 44 2 (by decide)),Z172,Z172⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u32 32),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2065,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2065,Z2065⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(zp true [7,37] [32] 0 1 (by decide)),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u93 93) u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(zp false [3,57] [40] 1 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u87 Z980 87),(zp true [11,41,55] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1959,(R (R (zp false [27,29] [40] 0 0 (by decide)) u92 92) u94 94),Z1959,Z1959⟩,(zu 53 0 [55,61,37] (by decide))⟩,⟨⟨Z189,(zb 51 5 (by decide)),Z189,Z189⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (zp true [21,31,62] [] 0 0 (by decide)) u22 22) u32 32),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2097 u112 112),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R u16 Z361 16),(zp true [11,41] [32] 0 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1397,(R (zp true [31,35,62] [] 0 0 (by decide)) u32 32),Z1397,Z1397⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1769,(zp false [6,20] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 30 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1002,(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),Z1002,Z1002⟩,⟨Z1996,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1996,Z1996⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 57 3 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1284,(R (zp true [25,31,61] [] 0 0 (by decide)) u32 32),Z1284,Z1284⟩,⟨Z2177,(zp false [5,9,51] [] 0 0 (by decide)),Z2177,Z2177⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1428,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u32 32) u112 112),Z1428,Z1428⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (zp true [7,31,41] [] 0 0 (by decide)) u32 32),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,39] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 38 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1042,(R (zp true [19,31,37] [] 0 0 (by decide)) u32 32),Z1042,Z1042⟩,⟨(R Z2048 u111 111),(zp false [51,57] [40] 1 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R Z295 u78 78),(zb 61 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1316,(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),Z1316,Z1316⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R u14 Z471 14),(R (zp true [31,61] [32] 0 1 (by decide)) u32 32),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u14 Z1529 14),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk49.1.1.1.2.1,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1873,(zp false [18,57] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨Z2659,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z2659,Z2659⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z936,Z936⟩,⟨bk109.1.1.2.2.1,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2680,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨Z176,(zb 47 1 (by decide)),Z176,Z176⟩,⟨(R u87 Z1186 87),(R (R (zp true [21,26,31] [] 0 0 (by decide)) u22 22) u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2069,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2069,Z2069⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R u79 Z341 79),(zp true [7,55] [32] 0 1 (by decide)),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1360,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u93 93),Z1360,Z1360⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1678,(zp false [5,20] [40] 1 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z990,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z990,Z990⟩,⟨Z1967,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1967,Z1967⟩,(zu 53 1 [52,55,61] (by decide))⟩,⟨⟨Z193,(zb 53 4 (by decide)),Z193,Z193⟩,⟨(R (R Z1224 u22 22) u23 23),(R (zp true [25,26,31] [] 0 0 (by decide)) u32 32),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2102,(zp false [3,39,51] [] 0 0 (by decide)),Z2102,Z2102⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨Z365,(zp true [11,61] [32] 0 1 (by decide)),Z365,Z365⟩,⟨(R Z1407 u92 92),(R (zp true [31,37,55] [] 0 0 (by decide)) u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z589,(zp true [7,25,26] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1774,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1774,Z1774⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 33 1 (by decide)),Z88,Z88⟩,⟨Z1006,(zp true [19,25,35] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z2017,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),Z2017,Z2017⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨(R u14 Z256 14),(zb 59 0 (by decide)),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1304 u81 81),(zp true [25,37,41] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2201,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2201,Z2201⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [28,31] [32] 0 1 (by decide)) u32 32) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1435 u32 32),(R (zp true [31,55,59] [] 0 0 (by decide)) u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u14 Z696 14),(R (zp true [7,31,61] [] 0 0 (by decide)) u32 32),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1849,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1849,Z1849⟩,⟨Z2628,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 41 0 (by decide)),Z141,Z141⟩,⟨(R (R Z1065 u22 22) u23 23),(R (zp true [19,31,55] [] 0 0 (by decide)) u32 32),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2052,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2052,Z2052⟩,(R u87 (zu 54 1 [55,62,22] (by decide)) 87)⟩,⟨⟨(R Z299 u78 78),(m.conC 6 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,(zp true [26,37,55] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z483,(zp true [37,41] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1585,(R (zp false [23] [40,46] 1 0 (by decide)) u88 88),Z1585,Z1585⟩,⟨bk49.1.1.2.1.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R Z904 u22 22),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1879,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨Z2663,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z2663,Z2663⟩,(zb 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z958 u23 23),(R (zp true [11,31,55] [] 0 0 (by decide)) u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1939,Z1939⟩,bk49.2.2.1.2.1⟩,⟨⟨Z180,(m.conC 10 (by decide)),Z180,Z180⟩,⟨(R u87 Z1190 87),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u22 22) u32 32),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,(zp false [3,24,39] [] 0 0 (by decide)),Z2081,Z2081⟩,(R (zl 55 0 [54,51,63,39,23] (by decide)) u64 64)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1365,(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),Z1365,Z1365⟩,⟨bk107.2.1.2.1.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,19,21] [] 0 0 (by decide)) u22 22),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z994,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z994,Z994⟩,⟨Z1985,(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92),Z1985,Z1985⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1254,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z369,(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),Z369,Z369⟩,⟨(R Z1411 u92 92),(R (zp true [31,38,41] [] 0 0 (by decide)) u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,26,31] [] 0 0 (by decide)) u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1780,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1018,(R (zp true [19,26,31] [] 0 0 (by decide)) u32 32),Z1018,Z1018⟩,⟨Z2029,(zp false [33,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z276,(zb 59 3 (by decide)),Z276,Z276⟩,⟨Z1308,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),Z1308,Z1308⟩,⟨Z2205,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),Z2205,Z2205⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1471,(R (zp true [31,59,62] [] 0 0 (by decide)) u32 32),Z1471,Z1471⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),(zp true [7,38,55] [] 0 0 (by decide)),(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1858,(R (zp false [18,23] [40] 1 0 (by decide)) u88 88),Z1858,Z1858⟩,⟨Z2645,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z2645,Z2645⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 41 5 (by decide)),Z160,Z160⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [19,35,55] [] 0 0 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2056,(zp false [3,5,39] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R (R Z324 u15 15) u23 23),(zb 62 4 (by decide)),(R (R Z324 u15 15) u23 23),(R (R Z324 u15 15) u23 23)⟩,⟨Z1325,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1325,Z1325⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z499,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z499,Z499⟩,⟨(R u87 (R u79 Z1606 79) 87),(zp false [3,20] [40] 1 0 (by decide)),(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩,⟨⟨Z920,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z920,Z920⟩,⟨Z1884,(zp false [20,51] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2667,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z2667,Z2667⟩,(zb 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u87 Z968 87),(zp true [11,35,41] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1947,(zp false [24,51] [40] 1 0 (by decide)),Z1947,Z1947⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z185,(zb 51 0 (by decide)),Z185,Z185⟩,⟨(R u87 Z1194 87),(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u32 32) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2088,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2088,Z2088⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z356,(R (zp true [11,31] [32] 0 0 (by decide)) u32 32),Z356,Z356⟩,⟨Z1371,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),Z1371,Z1371⟩,⟨(R Z2294 u112 112),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(zp true [7,19,55] [] 0 0 (by decide)),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1754,(zp false [5,53] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z998,(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22),Z998,Z998⟩,⟨Z1992,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1992,Z1992⟩,(zu 53 1 [55,61,37] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 55 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1276,(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),Z1276,Z1276⟩,⟨Z2170,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2170,Z2170⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z380,(R (zp true [25,31] [32] 0 1 (by decide)) u32 32),Z380,Z380⟩,⟨Z1421,(R (zp true [31,41,55] [] 0 0 (by decide)) u32 32),Z1421,Z1421⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨bk43.1.1.2.2.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 35 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2043 u111 111),(zp false [39,57] [40] 1 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u23 23)⟩,⟨⟨Z286,(zb 61 0 (by decide)),Z286,Z286⟩,⟨Z1312,(R (zp true [26,31,41] [] 0 0 (by decide)) u32 32),Z1312,Z1312⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [31,47] [32] 0 0 (by decide)) u32 32) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1491,(zp true [37,41,55] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1866,(zp false [18,33] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨Z2650,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z2650,Z2650⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 42 3 (by decide)),Z164,Z164⟩,⟨Z1140,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1140,Z1140⟩,⟨Z2060,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1341,(R (R (zp true [28,31,35] [] 0 0 (by decide)) u32 32) u93 93),Z1341,Z1341⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [38,62] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1616 87),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z924,(zp true [11,26,55] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1888,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1888,Z1888⟩,⟨Z2672,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z2672,Z2672⟩,(zb 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z932 u81 81),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2677,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2677,Z2677⟩⟩,⟨⟨Z173,(zb 44 4 (by decide)),Z173,Z173⟩,⟨(R Z1146 u94 94),(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2066,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2066,Z2066⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R u79 Z335 79),(zp true [7,38] [32] 0 1 (by decide)),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z511 u78 78),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u87 Z981 87),(zp true [11,41,59] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1962,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),Z1962,Z1962⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u22 22)⟩,⟨⟨Z190,(zb 53 0 (by decide)),Z190,Z190⟩,⟨Z1220,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1220,Z1220⟩,⟨(R Z2099 u112 112),(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u16 Z362 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1399,(R (zp true [31,37,38] [] 0 0 (by decide)) u32 32),Z1399,Z1399⟩,⟨(R u45 Z2312 45),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1770,(R (zp false [6,23] [40] 1 0 (by decide)) u88 88),Z1770,Z1770⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zu 63 1 [62,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1003,(R (zp true [19,21,61] [] 0 0 (by decide)) u22 22),Z1003,Z1003⟩,⟨Z1999,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1999,Z1999⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zb 57 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1290,(R (zp true [25,31,62] [] 0 0 (by decide)) u32 32),Z1290,Z1290⟩,⟨Z2178,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1429,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u32 32) u112 112),Z1429,Z1429⟩,⟨bk45.2.1.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u32 32) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1833,(zp false [9,51] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 38 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1062,(R (zp true [19,31,38] [] 0 0 (by decide)) u32 32),Z1062,Z1062⟩,⟨Z2049,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2049,Z2049⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z296,(zb 61 4 (by decide)),Z296,Z296⟩,⟨Z1318,(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),Z1318,Z1318⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u14 Z472 14),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1538 14),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1875,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z1875,Z1875⟩,⟨Z2660,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z2660,Z2660⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 20 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z944,(R (zp true [11,31,38] [] 0 0 (by decide)) u32 32),Z944,Z944⟩,⟨bk109.1.1.2.1.2,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2681,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩⟩,⟨⟨Z177,(zb 47 2 (by decide)),Z177,Z177⟩,⟨(R u87 Z1187 87),(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2076,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2076,Z2076⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R u87 Z342 87),(zp true [7,59] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1361,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z1361,Z1361⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z991,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z991,Z991⟩,⟨Z1969,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1969,Z1969⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨Z194,(zb 53 5 (by decide)),Z194,Z194⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(zp true [25,26,55] [] 0 0 (by decide)),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z366,(zp true [11,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R Z1408 u92 92),(R (zp true [31,37,59] [] 0 0 (by decide)) u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.1.2.2.1.2,(zp false [17,24,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,25,31] [] 0 0 (by decide)) u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1775,(zp false [6,33] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨Z2575,(zp false [24,30,53] [] 0 0 (by decide)),Z2575,Z2575⟩,(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1007,(zp true [19,25,55] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨Z2018,(zp false [30,53] [40] 1 0 (by decide)),Z2018,Z2018⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u14 Z262 14),(zb 59 1 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2202,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2202,Z2202⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1436 u32 32),(R (zp true [31,55,61] [] 0 0 (by decide)) u32 32),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u79 Z762 79),(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),(R u79 Z762 79),(R u79 Z762 79)⟩,⟨Z1850,(zp false [17,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2633,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z2633,Z2633⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 41 1 (by decide)),Z151,Z151⟩,⟨(R Z1068 u23 23),(R (zp true [19,31,59] [] 0 0 (by decide)) u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2053,(zp false [3,5,6] [] 0 0 (by decide)),Z2053,Z2053⟩,(R u87 (zu 54 1 [55,38,22] (by decide)) 87)⟩,⟨⟨Z300,(zb 62 1 (by decide)),Z300,Z300⟩,⟨Z1322,(zp true [26,38,55] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨Z488,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z488,Z488⟩,⟨(R (R Z1594 u23 23) u32 32),(zp false [3,5] [40] 1 0 (by decide)),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨bk49.1.1.2.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R Z905 u22 22),(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1880,(zp false [20,30] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨Z2664,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2664,Z2664⟩,(zb 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 0 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z959 u23 23),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1943,Z1943⟩,bk113.2.2.1.2.1⟩,⟨⟨Z181,(zb 48 2 (by decide)),Z181,Z181⟩,⟨(R u87 Z1191 87),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u22 22) u32 32),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2082,Z2082⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z353,(zp true [11,26] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1366,(R (zp true [31,35,37] [] 0 0 (by decide)) u32 32),Z1366,Z1366⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(zp true [7,19,26] [] 0 0 (by decide)),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1731,(zp false [5,33] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z995,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u22 22) u32 32),Z995,Z995⟩,⟨Z1988,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1988,Z1988⟩,(zu 53 1 [55,49,61] (by decide))⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 54 5 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1255,(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z370 16),(R (zp true [21,25] [32] 0 0 (by decide)) u22 22),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1415,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1415,Z1415⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [7,26,41] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1781,(zp false [9,18] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 35 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1019,(zp true [19,26,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2032,(zp false [33,57] [40] 1 0 (by decide)),Z2032,Z2032⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23)⟩,⟨⟨Z277,(zb 59 4 (by decide)),Z277,Z277⟩,⟨Z1309,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1309,Z1309⟩,⟨Z2206,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2206,Z2206⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1477,(zp true [35,37,41] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1859,(zp false [18,24] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨Z2646,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2646,Z2646⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 42 0 (by decide)),Z161,Z161⟩,⟨Z1127,(zp true [19,35,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2057,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2057,Z2057⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨(R (R Z325 u15 15) u23 23),(R (zp true [47] [16,32] 0 1 (by decide)) u112 112),(R (R Z325 u15 15) u23 23),(R (R Z325 u15 15) u23 23)⟩,⟨Z1326,(zp true [26,55,59] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z500,(zp true [38,55] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u87 Z1607 87),(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z921,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z921,Z921⟩,⟨Z1885,(zp false [20,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2669,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z2669,Z2669⟩,(zb 17 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 23 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z969 87),(zp true [11,37,41] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1949,(zp false [24,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z186,(zb 51 1 (by decide)),Z186,Z186⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (zp true [21,31,55] [] 0 0 (by decide)) u22 22) u32 32),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2091,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2091,Z2091⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z357,(R (zp true [11,31] [32] 0 1 (by decide)) u32 32),Z357,Z357⟩,⟨Z1377,(R (zp true [31,35,55] [] 0 0 (by decide)) u32 32),Z1377,Z1377⟩,⟨bk45.1.2.2.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,19,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1755,(zp false [5,57] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z999,(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),Z999,Z999⟩,⟨Z1993,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1993,Z1993⟩,(zu 53 1 [55,61,21] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(m.conC 9 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1278,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1278,Z1278⟩,⟨Z2173,(zp false [5,9,17] [] 0 0 (by decide)),Z2173,Z2173⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z383,(zp true [25,38] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1422,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1422,Z1422⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (zp true [7,31,35] [] 0 0 (by decide)) u32 32),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1038 u88 88),(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2044 u111 111),(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z289,(zb 61 1 (by decide)),Z289,Z289⟩,⟨Z1313,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1313,Z1313⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z455,(R (R (zp true [31,47] [32] 0 1 (by decide)) u32 32) u112 112),Z455,Z455⟩,⟨Z1492,(zp true [37,41,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1867,(zp false [18,39] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨Z2651,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z2651,Z2651⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 42 4 (by decide)),Z165,Z165⟩,⟨(R (R Z1142 u88 88) u94 94),(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2061,(zp false [3,9,39] [] 0 0 (by decide)),Z2061,Z2061⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z330,(R (zp true [7,31] [16] 0 0 (by decide)) u32 32),Z330,Z330⟩,⟨Z1342,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93),Z1342,Z1342⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u79 Z1617 79),(zp false [3,33] [40] 1 0 (by decide)),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z926,(zp true [11,26,59] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1889,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1889,Z1889⟩,⟨Z2673,(zp false [39,51,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z933 u81 81),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨bk45.1.2.1.1.1,(R (zp false [23,51] [40] 1 0 (by decide)) u88 88),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2678,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2678,Z2678⟩⟩,⟨⟨Z174,(m.conC 4 (by decide)),Z174,Z174⟩,⟨(R (R Z1147 u88 88) u94 94),(R (zp true [21,25,55] [] 0 0 (by decide)) u22 22),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2067,(zp false [3,18,39] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨(R u87 Z336 87),(zp true [7,41] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,bk43.2.2.2.2.1.1⟩,⟨⟨Z512,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z512,Z512⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp false [5,9] [40] 1 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z986 u81 81),(zp true [11,41,62] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1965,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z1965,Z1965⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u22 22)⟩,⟨⟨Z191,(zb 53 1 (by decide)),Z191,Z191⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R Z2100 u112 112),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨Z363,(zp true [11,55] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1401,(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),Z1401,Z1401⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z579,(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),Z579,Z579⟩,⟨Z1771,(zp false [6,24] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk113.2.1.1.1.1,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 11 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1004,(R (zp true [19,21,62] [] 0 0 (by decide)) u22 22),Z1004,Z1004⟩,⟨Z2006,(R (R (zp false [29,63] [40] 0 0 (by decide)) u64 64) u94 94),Z2006,Z2006⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨Z244,(zb 57 5 (by decide)),Z244,Z244⟩,⟨(R (R Z1301 u81 81) u93 93),(zp true [25,35,55] [] 0 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2195,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2195,Z2195⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨(R Z402 u88 88),(zp true [26,55] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1433,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u32 32) u112 112),Z1433,Z1433⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (zp true [7,31,55] [] 0 0 (by decide)) u32 32),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1837,(zp false [9,53] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 38 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R Z1063 u22 22) u23 23),(R (zp true [19,31,41] [] 0 0 (by decide)) u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2050,(zp false [53,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,(R u87 (zu 54 1 [55,50,22] (by decide)) 87)⟩,⟨⟨(R Z297 u78 78),(zb 61 5 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1319,(zp true [26,35,55] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨bk107.2.1.1.1.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R u14 Z477 14),(zp true [35,38] [32] 0 1 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1541 u22 22) u32 32),(zp true [41,61,62] [] 0 0 (by decide)),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u22 22) u32 32),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1876,(zp false [20,24] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2661,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2661,Z2661⟩,(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 20 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z945,(R (zp true [11,31,41] [] 0 0 (by decide)) u32 32),Z945,Z945⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z178,(zb 47 3 (by decide)),Z178,Z178⟩,⟨(R u87 Z1188 87),(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2078,Z2078⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(zp true [7,61] [32] 0 1 (by decide)),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1362,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1362,Z1362⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,39,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z992,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z992,Z992⟩,⟨Z1981,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1981,Z1981⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 54 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (zp true [25,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z367 16),(R (zp true [19,21] [32] 0 1 (by decide)) u22 22),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1409 u92 92),(R (zp true [31,37,61] [] 0 0 (by decide)) u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨(R Z613 u80 80),(zp true [7,25,37] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1778,(zp false [6,51] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zl 63 1 [62,61,59,55,31] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1008,(zp true [19,25,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z2021,(zp false [33,39] [40] 1 0 (by decide)),Z2021,Z2021⟩,(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨(R u14 Z265 14),(zb 59 2 (by decide)),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2203,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z406,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z406,Z406⟩,⟨Z1467,(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),Z1467,Z1467⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),(zp true [7,35,41] [] 0 0 (by decide)),(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1853,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1853,Z1853⟩,⟨Z2637,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z2637,Z2637⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 41 2 (by decide)),Z158,Z158⟩,⟨(R u87 Z1071 87),(R (zp true [19,31,61] [] 0 0 (by decide)) u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2054,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2054,Z2054⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R (R Z321 u15 15) u23 23),(zb 62 2 (by decide)),(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨Z1323,(zp true [26,41,55] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk107.1.2.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z489,(zp true [37,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u87 Z1603 87),(zp false [3,9] [40] 1 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2505 49),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z906 u22 22),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1882,(zp false [20,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2665,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩,(zb 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z960,(R (zp true [11,31,61] [] 0 0 (by decide)) u32 32),Z960,Z960⟩,⟨Z1944,(zp false [24,33] [40] 1 0 (by decide)),Z1944,Z1944⟩,bk113.2.2.1.1.1⟩,⟨⟨Z182,(zb 48 4 (by decide)),Z182,Z182⟩,⟨(R u87 Z1192 87),(R (R (zp true [21,31,38] [] 0 0 (by decide)) u22 22) u32 32),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2085,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2085,Z2085⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z354,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),Z354,Z354⟩,⟨Z1368,(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),Z1368,Z1368⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,19,31] [] 0 0 (by decide)) u32 32),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1742,(zp false [5,39] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 28 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z996,(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22),Z996,Z996⟩,⟨Z1990,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1990,Z1990⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(zb 55 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1267,(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),Z1267,Z1267⟩,⟨Z2155,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2155,Z2155⟩,bk49.2.2.2.2.2.2⟩,⟨⟨Z372,(R (R (zp true [21,31] [32] 0 1 (by decide)) u22 22) u32 32),Z372,Z372⟩,⟨Z1416,(R (zp true [31,38,55] [] 0 0 (by decide)) u32 32),Z1416,Z1416⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [7,26,55] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1782,(zp false [9,20] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 35 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1025,(zp true [19,26,61] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2038,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2038,Z2038⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23)⟩,⟨⟨Z283,(m.conC 0 (by decide)),Z283,Z283⟩,⟨Z1310,(R (zp true [26,31,35] [] 0 0 (by decide)) u32 32),Z1310,Z1310⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [31,41] [32] 0 1 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1489,(zp true [37,38,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R (R u79 Z776 79) u111 111),(zp true [7,41,62] [] 0 0 (by decide)),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1862,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨Z2647,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z2647,Z2647⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 42 1 (by decide)),Z162,Z162⟩,⟨Z1128,(zp true [19,37,41] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z2058,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2058,Z2058⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨(R (R Z326 u15 15) u23 23),(zp true [7,11] [32] 0 1 (by decide)),(R (R Z326 u15 15) u23 23),(R (R Z326 u15 15) u23 23)⟩,⟨Z1327,(zp true [26,55,61] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z501,(zp true [38,59] [32] 0 1 (by decide)),Z501,Z501⟩,⟨(R u79 Z1608 79),(zp false [3,24] [40] 1 0 (by decide)),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z922,(zp true [11,26,41] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1886,(zp false [20,54] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨Z2670,(zp false [33,39,51] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 24 0 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z970,(zp true [11,38,41] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1955,(zp false [24,54] [40] 1 0 (by decide)),Z1955,Z1955⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z187,(zb 51 2 (by decide)),Z187,Z187⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (zp true [21,31,59] [] 0 0 (by decide)) u22 22) u32 32),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2094,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2094,Z2094⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u16 Z358 16),(zp true [11,37] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1383,(R (zp true [31,35,59] [] 0 0 (by decide)) u32 32),Z1383,Z1383⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z565,(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),Z565,Z565⟩,⟨Z1756,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 29 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1000,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1000,Z1000⟩,⟨Z1994,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1994,Z1994⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 55 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1279,(R (zp true [25,31,55] [] 0 0 (by decide)) u32 32),Z1279,Z1279⟩,⟨Z2175,(zp false [5,9,18] [] 0 0 (by decide)),Z2175,Z2175⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z386,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),Z386,Z386⟩,⟨Z1423,(R (zp true [31,41,61] [] 0 0 (by decide)) u32 32),Z1423,Z1423⟩,⟨bk45.2.2.1.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 37 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [19,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2046 u111 111),(zp false [51,53] [40] 1 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z292,(m.conC 7 (by decide)),Z292,Z292⟩,⟨Z1314,(R (zp true [26,31,55] [] 0 0 (by decide)) u32 32),Z1314,Z1314⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z459,(R (zp true [31,55] [32] 0 1 (by decide)) u32 32),Z459,Z459⟩,⟨(R u14 Z1525 14),(zp true [37,41,61] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R Z2456 u64 64),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 61 0 [60,57,53] (by decide))⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R (zp true [11,19,31] [] 0 0 (by decide)) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨Z1869,(zp false [18,51] [40] 1 0 (by decide)),Z1869,Z1869⟩,⟨Z2653,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z2653,Z2653⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨Z166,(zb 44 0 (by decide)),Z166,Z166⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2063,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R u79 Z331 79),(R (zp true [7,31] [32] 0 0 (by decide)) u32 32),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u93 93),Z1343,Z1343⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [41,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u87 (R u79 Z1618 79) 87),(zp false [3,53] [40] 1 0 (by decide)),(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z927,(zp true [11,26,62] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1890,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),Z1890,Z1890⟩,⟨Z2674,(zp false [39,51,54] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 18 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
