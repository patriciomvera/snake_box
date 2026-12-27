import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s37432 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007723) (lf 1062972119417978928) (lf 90117)) (node (lf 1269899) (lf 100066497314844) (lf 1099008062188847212) (lf 1269899)) (node (lf 1432179870104207390) (lf 9150666008041444212760) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 9224371956932425629850) (lf 123159530176596) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13745036271621) (lf 3522841) (lf 792721504474628104) (lf 13745036271621)) (node (lf 100066766635142) (lf 15033983072) (lf 130853695766576) (lf 100066766635142)) (node (lf 57729259986953) (lf 1008918473160097820) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 7822347334334842257472) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204103) (lf 3293511) (lf 9002749775282748817420) (lf 17043571204103)) (node (lf 1062944631225090188) (lf 918813493921382416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 9150503881753393463326) (lf 16040714443) (lf 16040714443)) (node (lf 16040943819) (lf 950349690724188172) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237060) (lf 3424627) (lf 6567833605142233874452) (lf 83418980840616371656237060)) (node (lf 65425170178103) (lf 8264852997332330070040) (lf 65425170178103) (lf 65425170178103)) (node (lf 581655) (lf 8855247897879028072492) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 14161281080) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 134154579509304) (lf 1204363)) (node (lf 105014031999119) (lf 878300893987373086) (lf 8560081973902582349860) (lf 105014031999119)) (node (lf 1441187619047669808) (lf 109955994943516) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 7379562419573154644020) (lf 794719) (lf 794719))) (node (node (lf 110511187370117) (lf 3326245) (lf 6494001586253917896712) (lf 110511187370117)) (node (lf 57727649128485) (lf 1008913531129298998) (lf 8781713136357328388164) (lf 57727649128485)) (node (lf 15638143177) (lf 819741997224230942) (lf 15638143177) (lf 15638143177)) (node (lf 7986864231) (lf 9372062994310682837068) (lf 7986864231) (lf 7986864231))) (node (node (lf 927828394254614662) (lf 3440975) (lf 8707745985290935238668) (lf 927828394254614662)) (node (lf 132503030833297) (lf 123154966773776) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915785) (lf 13690830888) (lf 16174915785) (lf 16174915785)) (node (lf 130307900154029) (lf 1071979316256817164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080579607) (lf 3441021) (lf 792723705108496420) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 7527046284777389129752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 9371873825534146887724) (lf 2023575) (lf 2023575)) (node (lf 136905641320629) (lf 1826976) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 1062977070374420584) (lf 4630814725)) (node (lf 864779649745617040) (lf 107215269134376) (lf 792724797640802342) (lf 864779649745617040)) (node (lf 46734412161093) (lf 13825064988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 9372062981116543303732) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 3162419) (lf 127552476479496) (lf 13624254603)) (node (lf 1417261) (lf 954875284275494988) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150359766565317345310) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 1004384089891045384) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 97317584773263) (lf 3440987) (lf 1098966279539032078) (lf 97317584773263)) (node (lf 12282388627) (lf 7379562399781945344016) (lf 12282388627) (lf 12282388627)) (node (lf 696403) (lf 1144014369366392872) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 1062965520066510862) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159239) (lf 13087408144) (lf 1062942981286101034) (lf 12282159239)) (node (lf 35737953443865) (lf 139648178307096) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368537) (lf 136351522422836) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 1098994318561935396) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2617368583) (lf 3408145) (lf 16376389748) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 12080144436) (lf 127554758180906) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 1116992771199516700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 9150539923744552026166) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136398098442) (lf 3211583) (lf 792721504743063564) (lf 81000834017453136398098442)) (node (lf 7315234853) (lf 7822104113566684741648) (lf 7315234853) (lf 7315234853)) (node (lf 13758931085) (lf 9371756724247253647390) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052579048063176) (lf 1044951121154342920) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82814444134824463330082835) (lf 3228009) (lf 134149948997646) (lf 82814444134824463330082835)) (node (lf 7852171301) (lf 900803493189877784) (lf 7852171301) (lf 7852171301)) (node (lf 134705007206549) (lf 1144037459110920232) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 950367283447365652) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 720660063086346376) (lf 13087473688) (lf 129753110380600) (lf 720660063086346376)) (node (lf 137450900242586) (lf 8265006119719660945432) (lf 137450900242586) (lf 137450900242586)) (node (lf 614427) (lf 131954281152576) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 14966636582) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 155659) (lf 17114816747) (lf 14966718512) (lf 155659)) (node (lf 10478164980977407000588) (lf 112163272884252) (lf 16375873652) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 819741997224149020) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 131956428636256) (lf 794717) (lf 794717))) (node (node (lf 40133852274697) (lf 3522845) (lf 1071944681372106760) (lf 40133852274697)) (node (lf 26940786663461) (lf 819754091852234787) (lf 129754318340146) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 1117005965339246620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 9371900858127027437632) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961376916589078724614) (lf 3424585) (lf 8707628891700623392780) (lf 9961376916589078724614)) (node (lf 62126769446957) (lf 6641602564839673528336) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 9150539910550412492830) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 950356287794053132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 3375481) (lf 96766955749396) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 10200875032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827033) (lf 7527091331768779194412) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 122608701145156) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 1062972120357503038) (lf 1597587)) (node (lf 8191210140627843072142) (lf 900827138461597726) (lf 97867541135396) (lf 8191210140627843072142)) (node (lf 12953567392) (lf 131948911853596) (lf 12953567392) (lf 12953567392)) (node (lf 1843423) (lf 9150449850652492824628) (lf 1843423) (lf 1843423))) (node (node (lf 900799099506311300) (lf 3309863) (lf 91268592222216) (lf 900799099506311300)) (node (lf 31339370061833) (lf 918841539252813888) (lf 129757942218856) (lf 31339370061833)) (node (lf 1663051) (lf 1008893184392364062) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 9150593983432754987092) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 3375445) (lf 9003074034455920082956) (lf 26939175854089)) (node (lf 1080969475564863632) (lf 6715425569931664982032) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174915729) (lf 16107044904) (lf 16174915729) (lf 16174915729)) (node (lf 1080994218402152652) (lf 14966423564) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691175955) (lf 3408255) (lf 1062939682751217700) (lf 3691175955)) (node (lf 35737953558569) (lf 9150359763266782461976) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 9150593961442522431532) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 1004396186398179364) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1099005867393450088) (lf 13221568645)) (node (lf 1008911880453030032) (lf 131954482479144) (lf 1062940778772758566) (lf 1008911880453030032)) (node (lf 97926681079912863791333380) (lf 16643981340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 7822284278442500816950) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 3309875) (lf 6051171644292049518604) (lf 11476885643)) (node (lf 59926672416811) (lf 1008922877850550356) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 105563719991326) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1004392885984198664) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 97316510998665) (lf 3440993) (lf 8781388847497343172622) (lf 97316510998665)) (node (lf 3825639475) (lf 9371810759746200797200) (lf 3825639475) (lf 3825639475)) (node (lf 1728707) (lf 954868679756480552) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 14161133582) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330428896601853558792) (lf 900827137522073616) (lf 96767761121328) (lf 10330428896601853558792)) (node (lf 94300641436780481642561560) (lf 8855247886883911794712) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16711885001) (lf 112162400469046) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 116009617260582) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 630578718380752904) (lf 9597689991)) (node (lf 125906229502117) (lf 13087719478) (lf 97868346441776) (lf 125906229502117)) (node (lf 5302198343) (lf 927847081589604380) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 9372062982216054931510) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835723) (lf 3375425) (lf 1062937482385784844) (lf 112711552835723)) (node (lf 97318390292621) (lf 9663905808) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 8264961087021922041886) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 1071972718918615048) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1220629) (lf 3195245) (lf 87970862792724) (lf 1220629)) (node (lf 134702322573461) (lf 1008889885857382424) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 105564659515436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1657386792527921200) (lf 1062965520469164052) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 972865490711134344) (lf 918841536568459288) (lf 1062953976402378814) (lf 972865490711134344)) (node (lf 532525) (lf 7822320290746845429784) (lf 532525) (lf 532525)) (node (lf 1810643) (lf 131954818023496) (lf 1810643) (lf 1810643)) (node (lf 13872496542763149099064) (lf 1062965521945559082) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1138821) (lf 1007733) (lf 14161428530) (lf 1138821)) (node (lf 10551960982613777399830) (lf 131954482479132) (lf 8560036937906308562980) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 954849988058529820) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 139654083887216) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760533807327459983364) (lf 3473695) (lf 6272631650169745866760) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 1116991671687872547) (lf 12751192120) (lf 31339370061863)) (node (lf 15638012103) (lf 1144030862041055260) (lf 15638012103) (lf 15638012103)) (node (lf 16443547845) (lf 7822347338732888768584) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124972175) (lf 3375437) (lf 8707655913298387664908) (lf 113810124972175)) (node (lf 62126769446929) (lf 9150359758868735950864) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893214353) (lf 9150666011339979096094) (lf 13893214353) (lf 13893214353)) (node (lf 7584194661) (lf 1004407179904008204) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3473785) (lf 9932570644) (lf 810731505810817156)) (node (lf 93696104730989123407757334) (lf 1008889885857480728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 9150404810258172526636) (lf 1728711) (lf 1728711)) (node (lf 8121131109) (lf 129757338665068) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 14966833214) (lf 1409359877)) (node (lf 123705863954585) (lf 1144021518340046878) (lf 11006312484) (lf 123705863954585)) (node (lf 1597507) (lf 918828887084204060) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 9150503893848021368884) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3244331) (lf 9002803816279254106120) (lf 1138699)) (node (lf 1400875) (lf 1144019866924613667) (lf 134156257230956) (lf 1400875)) (node (lf 5302214667) (lf 94568603549726) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 9150666047623862812768) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225005488064806920) (lf 3490133) (lf 8781316789903305113614) (lf 1225005488064806920)) (node (lf 11289920813158069854242) (lf 8855247882485865283600) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 16175079569) (lf 864790088797028392) (lf 16175079569) (lf 16175079569)) (node (lf 1067481769849749676) (lf 950349690858405902) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268893331) (lf 3539327) (lf 792724804620124198) (lf 10268893331)) (node (lf 66524279136297) (lf 105563317338136) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 100067638165556) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004367540) (lf 122606552809508) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 1071986468652433516) (lf 11074183301)) (node (lf 417827) (lf 819749693805658147) (lf 127554489745446) (lf 417827)) (node (lf 112713432342661) (lf 1008905279020367900) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 9371810780636921724982) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3506487) (lf 6493920523659648335884) (lf 15944059559947)) (node (lf 7315234859) (lf 1144037463741677664) (lf 7315234859) (lf 7315234859)) (node (lf 12249124504285601153036) (lf 116558836432926) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 108807751456828358694338600) (lf 950356287525617672) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456909) (lf 3539297) (lf 96766553096206) (lf 11879456909)) (node (lf 7852171315) (lf 9150539902853831098384) (lf 7852171315) (lf 7852171315)) (node (lf 64327403610181) (lf 1144019866924613672) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144046262788374734) (lf 950349691261059092) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028832560988168) (lf 1144021517400522768) (lf 1071953479075741744) (lf 10330573028832560988168)) (node (lf 12819194011) (lf 7379517368183718068248) (lf 12819194011) (lf 12819194011)) (node (lf 761931) (lf 131953610063926) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 1044951123167608870) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 3227925) (lf 720654014831771656) (lf 10134610055)) (node (lf 1026915284114751620) (lf 13087801408) (lf 11811618864) (lf 1026915284114751620)) (node (lf 13490512007) (lf 1144019866924613660) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 8855337980866691924032) (lf 7315726437) (lf 7315726437))) (node (node (lf 774698310208405636) (lf 3547567) (lf 6272631652368769122316) (lf 774698310208405636)) (node (lf 130303739125901) (lf 6346391609265000529936) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 7527136360068471586846) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 9127485448) (lf 7315742763) (lf 7315742763))) (node (node (lf 29139004497941) (lf 3285391) (lf 1098966279941685268) (lf 29139004497941)) (node (lf 134152566751380) (lf 6346391613663047041048) (lf 134152566751380) (lf 134152566751380)) (node (lf 974937) (lf 116559775957036) (lf 974937) (lf 974937)) (node (lf 16175194345) (lf 14161182740) (lf 16175194345) (lf 16175194345))) (node (node (lf 1946378259) (lf 1144021517937393688) (lf 1071964474192019524) (lf 1946378259)) (node (lf 434205) (lf 9371864807339775852568) (lf 434205) (lf 434205)) (node (lf 2056415) (lf 123158993305676) (lf 2056415) (lf 2056415)) (node (lf 136905708437736) (lf 14966669354) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1138823) (lf 1711434936395595868) (lf 127558314950712) (lf 1138823)) (node (lf 88521357615247) (lf 107212987236382) (lf 765702100364902436) (lf 88521357615247)) (node (lf 1581121) (lf 1144001175226662940) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 8264961099116549947444) (lf 15101305045) (lf 15101305045))) (node (node (lf 110510650499207) (lf 3195173) (lf 8560027915313891016712) (lf 110510650499207)) (node (lf 57728185999399) (lf 878307492667850806) (lf 15838576696) (lf 57728185999399)) (node (lf 15638012101) (lf 1144046255204073500) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 8855446071655795523656) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3490125) (lf 1098955282677432332) (lf 7600770206283894702214)) (node (lf 11216124835161333661712) (lf 105562780467216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16175079631) (lf 12080021544) (lf 16175079631) (lf 16175079631)) (node (lf 7315497005) (lf 1044957718492545036) (lf 7315497005) (lf 7315497005))) (node (node (lf 954862087049461892) (lf 3219847) (lf 129752305074196) (lf 954862087049461892)) (node (lf 1107989974220161190) (lf 94568200896536) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023647) (lf 7822338316140471222316) (lf 2023647) (lf 2023647)) (node (lf 7852564565) (lf 134154579869812) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 1098994320709419076) (lf 2483134469)) (node (lf 106113677861009) (lf 107214463729704) (lf 127554355527716) (lf 106113677861009)) (node (lf 1614019) (lf 12214255644) (lf 1614019) (lf 1614019)) (node (lf 193520556818524) (lf 9150593965840568942644) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 2885804043) (lf 3178801) (lf 1062924286098341896) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 954873085252239432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980235) (lf 7527046288075924013086) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 950336496316022792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 3424599) (lf 87970460139534) (lf 97316511015053)) (node (lf 100617462112403) (lf 7379517363785671557136) (lf 100617462112403) (lf 100617462112403)) (node (lf 1080987069697327248) (lf 864791188308672552) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 69826572574823) (lf 116008006647822) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546515) (lf 107215269134371) (lf 11141382182) (lf 10671546515)) (node (lf 66524816023605) (lf 116558433779736) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901657) (lf 113261777895476) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 1044951123033391140) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3293453) (lf 15839518828) (lf 1105927)) (node (lf 1466531) (lf 1116987273641295907) (lf 96768432144426) (lf 1466531)) (node (lf 117111747289221) (lf 864791188308672540) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 9371846809433940754486) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3244349) (lf 81373255860236) (lf 42334217707533)) (node (lf 3288702989) (lf 6346364587667236257808) (lf 3288702989) (lf 3288702989)) (node (lf 130305886871749) (lf 139648580960286) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 122604673761288) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879587985) (lf 3260771) (lf 9003056021156922195982) (lf 11879587985)) (node (lf 7852204085) (lf 10200776728) (lf 7852204085) (lf 7852204085)) (node (lf 102762974726248130400632852) (lf 1117002666804314152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 950357387842568212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520954929289) (lf 107212584583192) (lf 1098976176351641650) (lf 88520954929289)) (node (lf 104465551409306) (lf 9150404799263056248856) (lf 104465551409306) (lf 104465551409306)) (node (lf 680011) (lf 112163071557696) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 1071972720931880998) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 78074452492296) (lf 13356032135)) (node (lf 10847144912192706764834) (lf 13826023502) (lf 107763951239216) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 1117002666804314140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 7822338327135587500096) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828891447050372) (lf 3260741) (lf 7231862344203410636812) (lf 918828891447050372)) (node (lf 130303739076749) (lf 9664004112) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 7822320294045380313118) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846266603) (lf 950340894631034892) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3482023) (lf 9002749779680795328532) (lf 46732801187861)) (node (lf 34638441930803) (lf 7084261376612771282968) (lf 34638441930803) (lf 34638441930803)) (node (lf 679959) (lf 139649520484396) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 122606956314666) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579283) (lf 286748) (lf 1071984265401319528) (lf 10671579283)) (node (lf 35738356211743) (lf 9150539907251877609496) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728667) (lf 116562057658446) (lf 1728667) (lf 1728667)) (node (lf 136905574121688) (lf 950367285326413872) (lf 136905574121688) (lf 136905574121688)))))) (node (node (node (node (node (lf 155653) (lf 8523833459) (lf 1098994319367241776) (lf 155653)) (node (lf 1946378261) (lf 107214597963804) (lf 15839002732) (lf 1946378261)) (node (lf 1432213955031851062) (lf 86864103194652) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525))) (node (node (lf 40133852209157) (lf 3375389) (lf 87970057486344) (lf 40133852209157)) (node (lf 126456052375714) (lf 16107724912) (lf 134152230699056) (lf 126456052375714)) (node (lf 57729259970569) (lf 1117004865827602460) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 8265096213702441074752) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3342663) (lf 90169349013516) (lf 43432789811215)) (node (lf 1062946280693858444) (lf 954842291477217296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714383) (lf 9371864810638310735902) (lf 16040714383) (lf 16040714383)) (node (lf 16040943787) (lf 1004392886252634124) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 3228021) (lf 792714902036152340) (lf 99516071190675)) (node (lf 34638307680279) (lf 8855148807692109463576) (lf 34638307680279) (lf 34638307680279)) (node (lf 974871) (lf 9150395803058917769260) (lf 974871) (lf 974871)) (node (lf 111830139851395719213236274) (lf 14966587448) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 679992) (lf 1335435)) (node (lf 8191075032088930599054) (lf 819744752982736926) (lf 8707655926492527198244) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 112155286634524) (lf 106115691323553) (lf 106115691323553)) (node (lf 778319) (lf 7527136372163099492404) (lf 778319) (lf 778319))) (node (node (lf 110511187435657) (lf 3162407) (lf 747672308692598792) (lf 110511187435657)) (node (lf 31338833158153) (lf 1080971125167358006) (lf 129755526299716) (lf 31338833158153)) (node (lf 14564270217) (lf 900806791724859422) (lf 14564270217) (lf 14564270217)) (node (lf 7449927751) (lf 8855392031758801862734) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3457359) (lf 107761535320076) (lf 1187857)) (node (lf 132504104607889) (lf 131951059927056) (lf 132504104607889) (lf 132504104607889)) (node (lf 13758963857) (lf 13825065000) (lf 13758963857) (lf 13758963857)) (node (lf 132507057823917) (lf 1098994316951322636) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910023) (lf 3506557) (lf 801730904363253796) (lf 1677910023)) (node (lf 31339772813353) (lf 7600833261072361553944) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002143725928598) (lf 8265096202707324796972) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706483601589) (lf 950350791846445092) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1071984268823871592) (lf 9463472261)) (node (lf 1008894837821472912) (lf 109964249595944) (lf 8560081975002093977638) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 14227767324) (lf 55530505183301) (lf 55530505183301)) (node (lf 843877) (lf 7379562420672666271798) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 3195187) (lf 129751499767816) (lf 10403045515)) (node (lf 26941055131685) (lf 1008918479804039244) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 9371720695450234617886) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 116009215262728) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715087) (lf 3318163) (lf 10738581518) (lf 10805715087)) (node (lf 16308953267) (lf 7527136352371890192400) (lf 16308953267) (lf 16308953267)) (node (lf 942163) (lf 900825483422728232) (lf 942163) (lf 942163)) (node (lf 140203907735783) (lf 1062972117136277518) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 810727101253836816) (lf 1098971778305130538) (lf 6715326495144419672198)) (node (lf 66524816023593) (lf 6715425574329711493144) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272265) (lf 139650057355316) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 14161313828) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764852231) (lf 3440913) (lf 720652915320127496) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 13087703092) (lf 129753781469226) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 1144014369366392860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 9371900852629469298742) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3244351) (lf 87970325921804) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 9150269686876188377104) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 7379517371482252951582) (lf 14832738445) (lf 14832738445)) (node (lf 1117024664621465828) (lf 1044957718224109576) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403094675) (lf 3309929) (lf 765699907515662356) (lf 10403094675)) (node (lf 7852171285) (lf 918817891967795224) (lf 7852171285) (lf 7852171285)) (node (lf 134704470204565) (lf 1117024657037197352) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 1004410478975811604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969714099905612644488) (lf 878301993096364056) (lf 130852622024760) (lf 7969714099905612644488)) (node (lf 1126004372394033306) (lf 8855301930079440338968) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1007643) (lf 136352327729216) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 1004399485335765034) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 548883) (lf 2089211) (lf 116010422566962) (lf 548883)) (node (lf 1302559) (lf 116559171977244) (lf 6272640672762163413028) (lf 1302559)) (node (lf 106115691372703) (lf 900806791724777500) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321693) (lf 136354475212896) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926016521) (lf 3359007) (lf 1098966279136378888) (lf 40134926016521)) (node (lf 31338833174565) (lf 819754092724666420) (lf 134152364916786) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 1008922871206674460) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443613413) (lf 9372026958916594040896) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961593089371192508422) (lf 3457353) (lf 93467883945996) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 6715389541134645952528) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893214409) (lf 9371900839435329765406) (lf 13893214409) (lf 13893214409)) (node (lf 1941613) (lf 1004399483322499084) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 3408249) (lf 9002812830075578630164) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 819738698689347608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777863) (lf 7600878308063751618604) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 127557510103144) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 1071979319612260414) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 918841536971112478) (lf 1044925280483213348) (lf 8191210140077751713934)) (node (lf 106115624206496) (lf 136347495235612) (lf 106115624206496) (lf 106115624206496)) (node (lf 1827023) (lf 9371810779537410097204) (lf 1827023) (lf 1827023))) (node (node (lf 900803497552822404) (lf 3326247) (lf 792708304966385672) (lf 900803497552822404)) (node (lf 57728186064937) (lf 954870336271843392) (lf 130857453863016) (lf 57728186064937)) (node (lf 5302231115) (lf 1080950779504033822) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 9150666041026793046100) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3391829) (lf 129751768203276) (lf 26939175837705)) (node (lf 131954281685136) (lf 7084360451406527102992) (lf 131954281685136) (lf 131954281685136)) (node (lf 16175079625) (lf 16643981352) (lf 16175079625) (lf 16175079625)) (node (lf 1080994218402152620) (lf 950340894765252622) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2080563207) (lf 3441023) (lf 1071946882005975076) (lf 2080563207)) (node (lf 35737953558553) (lf 9371720692151699734552) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 9371954890327439704108) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 950356289404665892) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 15570985064) (lf 10000375941)) (node (lf 303139) (lf 139651063988264) (lf 1071947978161717286) (lf 303139)) (node (lf 97926681115941660810297348) (lf 17046683676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 8265006136212335362102) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3326259) (lf 6493893502061884063756) (lf 13624500363)) (node (lf 3020251173) (lf 1080980471888609364) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285601153092) (lf 109961766567966) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500509225) (lf 950350789967396872) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731940489) (lf 3473761) (lf 90169483231246) (lf 9731940489)) (node (lf 31339638579221) (lf 7822320286348798918672) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 1008911876090232872) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 14966439950) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 918841536031588368) (lf 882802294725836848) (lf 10330573011789929414664)) (node (lf 12819259563) (lf 9150395792063801491480) (lf 12819259563) (lf 12819259563)) (node (lf 14564270233) (lf 113261912113206) (lf 14564270233) (lf 14564270233)) (node (lf 16712130743) (lf 122606687027238) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134560903) (lf 3358995) (lf 7231754255613330292744) (lf 10134560903)) (node (lf 125905692565637) (lf 12885426211) (lf 855780690384846896) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 954868679756480540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 7527172407557188288576) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3440961) (lf 1098966279404814348) (lf 95117487743109)) (node (lf 130304007577771) (lf 819734300642738192) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 9150404802561591132190) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117024664621449416) (lf 1071979315988381704) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 15944596496403) (lf 3244397) (lf 1044923084413141012) (lf 15944596496403)) (node (lf 134702322458773) (lf 1116976278524887064) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 109962706092076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 1062972117538930708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972865490711117960) (lf 954870333587488792) (lf 12751994942) (lf 972865490711117960)) (node (lf 532509) (lf 9150485864056349065240) (lf 532509) (lf 532509)) (node (lf 1810635) (lf 136352864600136) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 1071979318270083114) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204357) (lf 958573) (lf 122608297689144) (lf 1204357)) (node (lf 10551960982613777399822) (lf 136350381572124) (lf 8707610890496253411364) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 1008893184392282140) (lf 17114325175) (lf 17114325175)) (node (lf 761933) (lf 139654620758136) (lf 761933) (lf 761933))) (node (node (lf 79791760605864921497911300) (lf 3490079) (lf 6493992579054663139336) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 1116991674574110772) (lf 13153894456) (lf 26940786663433)) (node (lf 13490512009) (lf 1117015860944044060) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 8855392028460266979400) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 3391821) (lf 9002803818478277361676) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 9371720687753653223440) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101190345) (lf 9372026940224896368670) (lf 15101190345) (lf 15101190345)) (node (lf 7584194637) (lf 950367282910494732) (lf 7584194637) (lf 7584194637))) (node (node (lf 954846693886673028) (lf 3506553) (lf 9002893894868871446548) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1080947480969150488) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 9371765739143089799212) (lf 2023635) (lf 2023635)) (node (lf 8121131093) (lf 130852622024787) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 1044951125180874820) (lf 2483101701)) (node (lf 106113677910161) (lf 327715) (lf 8707718976887310499876) (lf 106113677910161)) (node (lf 565315) (lf 954857684640038940) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 9371864822732938641460) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1006739467) (lf 3260715) (lf 96766150443016) (lf 1006739467)) (node (lf 1342096881098178570) (lf 1144019869408149568) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 99740291179273090748661770) (lf 6641602572536254922782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 9372063005305799114848) (lf 16040911015) (lf 16040911015))) (node (node (lf 1225005488064790536) (lf 3539285) (lf 81373390077966) (lf 1225005488064790536)) (node (lf 92487031301390908245950482) (lf 9150395787665754980368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080987069697327304) (lf 900818886352863272) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1080994217999302828) (lf 1004392886386851854) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10671562903) (lf 13086556195) (lf 91270202982438) (lf 10671562903)) (node (lf 66524279136281) (lf 109961363914776) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 105565196386356) (lf 6510288921) (lf 6510288921)) (node (lf 9150688575524852891828) (lf 950363985986175012) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13221666949) (lf 3178765) (lf 1099008065611399276) (lf 13221666949)) (node (lf 1351843) (lf 878301994438541356) (lf 129753513033766) (lf 1351843)) (node (lf 125908377215173) (lf 1080962874132037660) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 7822320307239519846454) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559941) (lf 3227961) (lf 7231790286609372577804) (lf 15944059559941)) (node (lf 59926403964941) (lf 1144046259834699888) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124504285601103884) (lf 123155906297886) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905372803303) (lf 1004399483054063624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 97317584773257) (lf 3162467) (lf 9529917454) (lf 97317584773257)) (node (lf 64324987412501) (lf 9372062961325334003728) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 918844280247222312) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341966) (lf 950350790772703252) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10330573028832560971784) (lf 89620398440472) (lf 1098975076840013872) (lf 10330573028832560971784)) (node (lf 16845889707) (lf 7527091320773662916632) (lf 16845889707) (lf 16845889707)) (node (lf 1007709) (lf 136351656640566) (lf 1007709) (lf 1007709)) (node (lf 17114783927) (lf 1044957720237375526) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 6051171642093026263048) (lf 11208351879)) (node (lf 1026919682161262724) (lf 13422362659) (lf 8560145030894435418160) (lf 1026919682161262724)) (node (lf 15503843527) (lf 927851479636181020) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 9150485886046581620800) (lf 7852597349) (lf 7852597349))) (node (node (lf 918813498284261508) (lf 3178821) (lf 6493992581253686394892) (lf 918813498284261508)) (node (lf 97318390243469) (lf 86871082516496) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 7600923336363444011038) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960523) (lf 14161084424) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190542357) (lf 3375473) (lf 10738630676) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 86871619387416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 123156845821996) (lf 729111) (lf 729111)) (node (lf 132507192074417) (lf 14966489108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1946378251) (lf 107212987154460) (lf 1098986071956291652) (lf 1946378251)) (node (lf 368669) (lf 7822347312344609701912) (lf 368669) (lf 368669)) (node (lf 1826971) (lf 131955086458956) (lf 1826971) (lf 1826971)) (node (lf 136905708437720) (lf 950357389721616432) (lf 136905708437720) (lf 136905708437720))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 129756532932664) (lf 1204359)) (node (lf 105014166282395) (lf 774708756708950046) (lf 8707628904894762926116) (lf 105014166282395)) (node (lf 4362592305) (lf 327708) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 8855256909476329340980) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 3227941) (lf 8707601867903835865096) (lf 110511187370119)) (node (lf 57727112241161) (lf 900827140072210486) (lf 16375513144) (lf 57727112241161)) (node (lf 13490495625) (lf 1144050653250650140) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 9150593976835685220424) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 3539277) (lf 9395699724) (lf 927820697673220230)) (node (lf 91882494649641645356941328) (lf 109960827043856) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101190289) (lf 12214255656) (lf 15101190289) (lf 15101190289)) (node (lf 110016382146554406048989228) (lf 1062965519932293132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087250813060) (lf 3375485) (lf 130851816718356) (lf 954862087250813060)) (node (lf 1107989974220161174) (lf 6641602569237720039448) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826967) (lf 9150503889449974857772) (lf 1826967) (lf 1826967)) (node (lf 7852433461) (lf 1310803) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1099000917779185732) (lf 4630618117)) (node (lf 123705863905425) (lf 107214597963816) (lf 9003074047650059616292) (lf 123705863905425)) (node (lf 1630403) (lf 12885426204) (lf 1630403) (lf 1630403)) (node (lf 193520556818520) (lf 9371954894725486215220) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9597722763) (lf 3211569) (lf 9127264264) (lf 9597722763)) (node (lf 11611234443) (lf 1008916280780783688) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 7600833264370896437278) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 1004379691844468744) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3490135) (lf 882793497424855054) (lf 9731956877)) (node (lf 133602945179827) (lf 7527091316375616405520) (lf 133602945179827) (lf 133602945179827)) (node (lf 1080987069697294480) (lf 954863182198259752) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 69826572574799) (lf 1004407180038225934) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 878285499884830736) (lf 792727003643379754) (lf 12282159251)) (node (lf 31339638497305) (lf 123155503644696) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101272277) (lf 116560312827956) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 1044957720103157796) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 15972810835) (lf 1006706695)) (node (lf 1351717) (lf 1116987273641484332) (lf 1062942977796014122) (lf 1351717)) (node (lf 125908377182341) (lf 918834384642424860) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 9150503894947532996662) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3277117) (lf 738678309214519308) (lf 42334217805837)) (node (lf 7315267629) (lf 83572547584016) (lf 7315267629) (lf 7315267629)) (node (lf 130305886871693) (lf 6715425577628246376478) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 950363984107126792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6493974569610265067656) (lf 3309923) (lf 129751902421006) (lf 6493974569610265067656)) (node (lf 31339638464533) (lf 810731499300290584) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771141) (lf 1080976068271767592) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946225) (lf 116008409301012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954912905) (lf 774702701744513048) (lf 11946688562) (lf 88520954912905)) (node (lf 137451705614506) (lf 9371765728147973521432) (lf 137451705614506) (lf 137451705614506)) (node (lf 1007699) (lf 113262583201856) (lf 1007699) (lf 1007699)) (node (lf 66528440295481) (lf 1071979318001647654) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 7305658333200028598407) (lf 3424537) (lf 720657313366704136) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 14227767331) (lf 127555160834096) (lf 10847144904496058220550)) (node (lf 1646665) (lf 1144024264971190300) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 8265060184905422045248) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891648401540) (lf 3293509) (lf 8560027917512914272268) (lf 918828891648401540)) (node (lf 792728653582860428) (lf 819734300642836496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322848423038629232654) (lf 8855337962174994251806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726091) (lf 1004384090159480844) (lf 15906726091) (lf 15906726091))) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 90169885884436) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 7379409281792660979736) (lf 31339772796967) (lf 31339772796967)) (node (lf 778311) (lf 6715425585324827770924) (lf 778311) (lf 778311)) (node (lf 16175177905) (lf 116010289201200) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579275) (lf 1335324) (lf 1099005863165591656) (lf 10671579275)) (node (lf 69823350956087) (lf 9371900836136794882072) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056395) (lf 123159127523406) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 1044951123838697520) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 90119) (lf 8523833451) (lf 1099000916437008432) (lf 90119)) (node (lf 1946378253) (lf 107215269134364) (lf 1099009161700474990) (lf 1946378253)) (node (lf 12953575607) (lf 10603446300) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 136353669906516) (lf 6510321749) (lf 6510321749))) (node (node (lf 40134925950981) (lf 3391773) (lf 1044923083607834632) (lf 40134925950981)) (node (lf 126455045701766) (lf 16644595832) (lf 11945836594) (lf 126455045701766)) (node (lf 12101532535098123534404) (lf 1144026463994478620) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443580645) (lf 8855392024062220468288) (lf 16443580645) (lf 16443580645))) (node (node (lf 43432789794827) (lf 3375433) (lf 91268860657676) (lf 43432789794827)) (node (lf 1450033) (lf 1116971880478474256) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 7822347315643144585246) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 950350790235832332) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 3277173) (lf 8560081965106489327636) (lf 117108257235091)) (node (lf 34638307581975) (lf 9150296712871999160344) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038938879508502) (lf 9371756731943835041836) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443662515) (lf 122608298491966) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597579) (lf 14093884494345342271550) (lf 1728568) (lf 1597579)) (node (lf 8191210140627843104918) (lf 878301993499017246) (lf 96768029491236) (lf 8191210140627843104918)) (node (lf 106115624206496) (lf 116553870016540) (lf 106115624206496) (lf 106115624206496)) (node (lf 1040479) (lf 7822284277342989189172) (lf 1040479) (lf 1040479))) (node (node (lf 684626317392527492) (lf 3211559) (lf 8560036922513145774088) (lf 684626317392527492)) (node (lf 57728185999397) (lf 1144021519950659638) (lf 130855037943876) (lf 57728185999397)) (node (lf 15638012041) (lf 918821190502776862) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 9150539936938691559502) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3490127) (lf 8707908114877520871436) (lf 9346855575561)) (node (lf 131954281685164) (lf 136349106503696) (lf 131954281685164) (lf 131954281685164)) (node (lf 16175079629) (lf 14227767336) (lf 16175079629) (lf 16175079629)) (node (lf 132507057627309) (lf 1099000914021089292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691192343) (lf 3359103) (lf 90170691354660) (lf 3691192343)) (node (lf 31339772813337) (lf 7822194189957278826520) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 8855392013067104190508) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 1004393987374891044) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1071984269629177960) (lf 10000343173)) (node (lf 1008911880453079192) (lf 112163272884264) (lf 96768163708966) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 15033171996) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 7527136373262611120182) (lf 876645) (lf 876645))) (node (node (lf 11476787339) (lf 3227955) (lf 134149546344456) (lf 11476787339)) (node (lf 3288703019) (lf 1080976073842098252) (lf 3288703019) (lf 3288703019)) (node (lf 42336231399437) (lf 98966650126366) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 122606285029384) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456911) (lf 3375457) (lf 6125057700878335901710) (lf 11879456911)) (node (lf 8929043885775664726162) (lf 7600923328666862616592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679955) (lf 918839882200645672) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 1071979316391034894) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 878301992559493136) (lf 11409817642) (lf 1253401)) (node (lf 66524816023577) (lf 7084360455804573614104) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 105565330604086) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 14966620196) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617434119) (lf 3457297) (lf 6051162634893771505672) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 12214255651) (lf 134151828045866) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 900825483422728220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9150593966940080570422) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 3326271) (lf 882793497290637324) (lf 81000834017453136398098436)) (node (lf 7315234829) (lf 711647907975233552) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 7527091324072197799966) (lf 15906480269) (lf 15906480269)) (node (lf 1080992019110461640) (lf 1062965519663857672) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3342697) (lf 792721505279934484) (lf 12013707411)) (node (lf 99517816152213) (lf 927825091356753944) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 98967589650476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171696) (lf 1044951121959649300) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 972865490711134356) (lf 878307490654584856) (lf 134151156957240) (lf 972865490711134356)) (node (lf 4362510365) (lf 9150449835259330035736) (lf 4362510365) (lf 4362510365)) (node (lf 104576584825608356753915930) (lf 139650862661696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643491687329514818043960) (lf 1004410480452206634) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 1004410480989077554) (lf 77978150488493595035746308)) (node (lf 34636696838159) (lf 116561319460892) (lf 6494001601647080685604) (lf 34636696838159)) (node (lf 140200686117047) (lf 918821190502694940) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 139653010145376) (lf 6241820749) (lf 6241820749))) (node (node (lf 40134926082057) (lf 3408159) (lf 10738532360) (lf 40134926082057)) (node (lf 22542605918217) (lf 878307492533633076) (lf 1044939574134423608) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 1080980466318344220) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676933) (lf 9372062987713613070400) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3162443) (lf 7231916387398939181068) (lf 87420906365067)) (node (lf 62126769446953) (lf 7379472327789397770256) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101190349) (lf 8855446048566051340318) (lf 15101190349) (lf 15101190349)) (node (lf 7584194667) (lf 950357387305697292) (lf 7584194667) (lf 7584194667))) (node (node (lf 117110136316053) (lf 3424633) (lf 97866467393556) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 864774695634141208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 8264961094718503436332) (lf 2023641) (lf 2023641)) (node (lf 8121131123) (lf 127558315409512) (lf 8121131123) (lf 8121131123)))) (node (node (node (lf 1089541) (lf 1148553160883421374) (lf 1099000917376532542) (lf 1089541)) (node (lf 88521357598865) (lf 954870333990141982) (lf 1062939679261130788) (lf 88521357598865)) (node (lf 106115624206496) (lf 139646432772124) (lf 106115624206496) (lf 106115624206496)) (node (lf 2089183) (lf 8855337974269622157364) (lf 2089183) (lf 2089183))) (node (node (lf 900803498022609030) (lf 3162411) (lf 8560081958509419560968) (lf 900803498022609030)) (node (lf 57727649128457) (lf 1008913531800387648) (lf 134155988795496) (lf 57727649128457)) (node (lf 7181279307) (lf 1116979577059868702) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 9372026969911710318676) (lf 15638257863) (lf 15638257863))) (node (node (lf 1224988445433233416) (lf 3424597) (lf 130851279847436) (lf 1224988445433233416)) (node (lf 1466419) (lf 7379508356586416799760) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 17046683688) (lf 15101141137) (lf 15101141137)) (node (lf 8855504637150434525356) (lf 116009215311886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 3473791) (lf 1098968479770247204) (lf 3691241495)) (node (lf 66524816023607) (lf 98966247473176) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 9150666019036560490540) (lf 5973385241) (lf 5973385241)) (node (lf 1117027414004498644) (lf 1004399484933111844) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 15571083368) (lf 11074117765)) (node (lf 319523) (lf 11543085091) (lf 1098969576328593446) (lf 319523)) (node (lf 97926681115943859833552900) (lf 864790088797028380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942187) (lf 8855301946572114755638) (lf 942187) (lf 942187))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 78074720927756) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 1144030866671910996) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052438445024641036) (lf 112160789856286) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 108807751488355205487820840) (lf 1004393985495842824) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 97317584773261) (lf 3490145) (lf 91268994875406) (lf 97317584773261)) (node (lf 3557187621) (lf 9150485859658302554128) (lf 3557187621) (lf 3557187621)) (node (lf 1728659) (lf 1080969471201902632) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374758) (lf 116009215361044) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10330573028832560988180) (lf 1008913528579162128) (lf 1044931881311469616) (lf 10330573028832560988180)) (node (lf 12819259547) (lf 9371756720948718764056) (lf 12819259547) (lf 12819259547)) (node (lf 16711884953) (lf 116560447045686) (lf 16711884953) (lf 16711884953)) (node (lf 17114783987) (lf 950367284655325222) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3391763) (lf 8707493781512778776584) (lf 11208302727)) (node (lf 810742502000967812) (lf 12886237248) (lf 1044931877552980016) (lf 810742502000967812)) (node (lf 13893181639) (lf 1008911876090232860) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 7600959383852160712768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3473729) (lf 10738565132) (lf 112711552868493)) (node (lf 95119232770189) (lf 954842291477118992) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 9371765731446508404766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 1098994316682887176) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 3309933) (lf 1062937482922655764) (lf 46731190509587)) (node (lf 99517749035156) (lf 1143997876691763224) (lf 99517749035156) (lf 99517749035156)) (node (lf 9003002017000365523092) (lf 112161729380396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 1071972719723921428) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1044942876427747396) (lf 1269787)) (node (lf 3557138461) (lf 8265060162915189489688) (lf 3557138461) (lf 3557138461)) (node (lf 2056413) (lf 139651399532616) (lf 2056413) (lf 2056413)) (node (lf 136905641238745) (lf 1099000916034355242) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1335429) (lf 958557) (lf 116011630624824) (lf 1335429)) (node (lf 10551960982613777367054) (lf 139648916504604) (lf 91270471270436) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 1080950779503951900) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 7084369478396991160372) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 738665109437841416) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 1116999922052169780) (lf 15570108472) (lf 57727649128487)) (node (lf 128106595147913) (lf 1144037459110920220) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 9150539933640156676168) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 3440973) (lf 96766418878476) (lf 113810124955783)) (node (lf 11216124835161333661736) (lf 98965710602256) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16174932169) (lf 9372062969021915398174) (lf 16174932169) (lf 16174932169)) (node (lf 7584194605) (lf 1004410478438940684) (lf 7584194605) (lf 7584194605))) (node (node (lf 954862087250813074) (lf 3539321) (lf 9003056024455457079316) (lf 954862087250813074)) (node (lf 135802505322663) (lf 1116976278524985368) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 9150485875051465343020) (lf 1728663) (lf 1728663)) (node (lf 8121131061) (lf 130856850292846) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 1062965523690389572) (lf 4630585349)) (node (lf 123705863954577) (lf 548904) (lf 8781532974780047196196) (lf 123705863954577)) (node (lf 581699) (lf 1116987273641295900) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 8855392017465150701620) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885787659) (lf 3309867) (lf 97865662087176) (lf 2885787659)) (node (lf 1342130966025822242) (lf 1144021520621748288) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 13893214411) (lf 6715389548831227346974) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 116007604314120) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724190736521) (lf 3359063) (lf 747685508603494414) (lf 79724190736521)) (node (lf 11289920812058490978322) (lf 9371756716550672252944) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1008919579920498832) (lf 1080962874132037672) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1957999) (lf 950350790370050062) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 1597475) (lf 1044926383753330726) (lf 10268893319)) (node (lf 35737953542185) (lf 112160387203096) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901705) (lf 109963242962996) (lf 8120901705) (lf 8120901705)) (node (lf 1103514964915290292) (lf 1004407181514620964) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 13221798021) (lf 3195149) (lf 1099008066416705644) (lf 13221798021)) (node (lf 1368227) (lf 918841537910636588) (lf 134151559610406) (lf 1368227)) (node (lf 117111478853765) (lf 1116991671687872540) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 8265042165009354391606) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3178813) (lf 8707529812508821061644) (lf 24740957921293)) (node (lf 3288703013) (lf 684626310076760080) (lf 3288703013) (lf 3288703013)) (node (lf 13758980293) (lf 131951999451166) (lf 13758980293) (lf 13758980293)) (node (lf 132506789404873) (lf 950357387037261832) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805715081) (lf 3195235) (lf 107761669537806) (lf 10805715081)) (node (lf 3825639461) (lf 711652306021744664) (lf 3825639461) (lf 3825639461)) (node (lf 102762974726248130400632900) (lf 954873077803057192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983758) (lf 1004396185324437524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954929301) (lf 107212584484888) (lf 11812470832) (lf 88520954929301)) (node (lf 12013887643) (lf 7822239225953552613400) (lf 12013887643) (lf 12013887643)) (node (lf 761883) (lf 139650191573046) (lf 761883) (lf 761883)) (node (lf 16577781943) (lf 1062965521677123622) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3293461) (lf 6493893499862860808200) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 104465416306736) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 954873077803057180) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 9371846814931498893376) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 738667308461096972) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 7379409277394614468624) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556239) (lf 7822284265248361283614) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960491) (lf 14966390792) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3441009) (lf 6567779561946705330196) (lf 46732801155093)) (node (lf 134152566636692) (lf 6641539518842936737816) (lf 134152566636692) (lf 134152566636692)) (node (lf 680007) (lf 131952938975276) (lf 680007) (lf 680007)) (node (lf 16175194289) (lf 122606553661476) (lf 16175194289) (lf 16175194289))) (node (node (lf 2080595987) (lf 13086556188) (lf 13154648132) (lf 2080595987)) (node (lf 1423172670111186972) (lf 8265096191712208519192) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1728715) (lf 136353133035596) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 116010288349232) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1335431) (lf 69826975227967) (lf 130856044576824) (lf 1335431)) (node (lf 105014166282391) (lf 878296495940796446) (lf 93469494558756) (lf 105014166282391)) (node (lf 35738356228145) (lf 100059182333980) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832804045) (lf 9150404814656219037748) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 3260709) (lf 8781388844198808289288) (lf 84122371432581)) (node (lf 31339370061861) (lf 918841538581725238) (lf 8707746012778725933118) (lf 31339370061861)) (node (lf 128107668906181) (lf 10603528222) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274567) (lf 9150593979034708475980) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394321764490) (lf 3359055) (lf 8707718963693170966540) (lf 927828394321764490)) (node (lf 106114751766673) (lf 112159850332176) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174932113) (lf 12885426216) (lf 16174932113) (lf 16174932113)) (node (lf 132507057873101) (lf 1062972117002059788) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3391869) (lf 747687708834709540) (lf 1237015)) (node (lf 1107986125593821334) (lf 6715389545532692463640) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 9371864818334892130348) (lf 2023623) (lf 2023623)) (node (lf 112434528969722038816768052) (lf 1728672) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 14161576004) (lf 2483200005)) (node (lf 123708011454617) (lf 105557411561507) (lf 129753378816036) (lf 123708011454617)) (node (lf 1663171) (lf 13422362652) (lf 1663171) (lf 1663171)) (node (lf 15101304993) (lf 9150666023434607001652) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403029131) (lf 3244337) (lf 8707718961494147710984) (lf 10403029131)) (node (lf 15772000427) (lf 1080973874818842696) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 8264916051025648255006) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 1004380791356112904) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 88520417992841) (lf 3359067) (lf 1044923084010487822) (lf 88520417992841)) (node (lf 12148170899) (lf 9150404794865009737744) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069563076752) (lf 1008906378532012072) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 69826438324303) (lf 1004410478573158414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 107212047613968) (lf 93469226237994) (lf 10671546503)) (node (lf 66524279119913) (lf 131951596797976) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564368585) (lf 123157382692916) (lf 14564368585) (lf 14564368585)) (node (lf 8121147447) (lf 1062965521542905892) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2617319431) (lf 3162383) (lf 15973736558) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 12080021539) (lf 11408965674) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 954863182198259740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 7822347328837284118582) (lf 1990887) (lf 1990887))) (node (node (lf 80999653353768227677749252) (lf 3309885) (lf 747685508469276684) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 6715299469142098378768) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738501) (lf 8264952079822667284510) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899593) (lf 1004407179635572744) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 3342691) (lf 9003083042754686468110) (lf 3422724115)) (node (lf 64325255864341) (lf 819738698689249304) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 1080980466318344232) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913457) (lf 950363984912433172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 774708756306296856) (lf 107762877497400) (lf 119307280490633)) (node (lf 137451705614490) (lf 7527136356769936703512) (lf 137451705614490) (lf 137451705614490)) (node (lf 679963) (lf 116561118134336) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 1098994318696153126) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1122313) (lf 3473689) (lf 8781316786604770230280) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 14227767363) (lf 9003074054247129382960) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 927853678659469340) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 8855355995265201438784) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3342661) (lf 8707601870102859120652) (lf 1171471)) (node (lf 1062946280693907620) (lf 864770297587630096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920488879339945998) (lf 9150485867354883948574) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906726059) (lf 116009215295500) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980840616371656237074) (lf 3359091) (lf 6494001592850987663380) (lf 83418980840616371656237074)) (node (lf 34638441930791) (lf 7526983234382605828120) (lf 34638441930791) (lf 34638441930791)) (node (lf 778263) (lf 7379508371979579588652) (lf 778263) (lf 778263)) (node (lf 16175145137) (lf 122607358967856) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302683) (lf 548892) (lf 15570567272) (lf 1302683)) (node (lf 69823350956063) (lf 9150593950447406153752) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 136353267253326) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1044957720908464176) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 155655) (lf 17114816755) (lf 14161412144) (lf 155655)) (node (lf 1946329101) (lf 109964249595932) (lf 15973220462) (lf 1946329101)) (node (lf 12953575583) (lf 810734797835190300) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 139652204838996) (lf 6510321741) (lf 6510321741))) (node (node (lf 22541666230281) (lf 3440925) (lf 1062937482117349384) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 17047249022) (lf 127555295051826) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 954876376337989660) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638241477) (lf 9150539929242110165056) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789794823) (lf 3408201) (lf 6494019602851450667020) (lf 43432789794823)) (node (lf 62125695672361) (lf 94567664025616) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 8855392005370522796062) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 1004393985764278284) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283283) (lf 3252619) (lf 8707655917696434176020) (lf 117110136283283)) (node (lf 65425170161703) (lf 9371657641756916432920) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777875) (lf 7379517379178834346028) (lf 1777875) (lf 1777875)) (node (lf 16846348531) (lf 116011631378500) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 1335443) (lf 1148555360443678942) (lf 1826872) (lf 1335443)) (node (lf 8191210140627843104910) (lf 878307491057238046) (lf 9002812838871671652388) (lf 8191210140627843104910)) (node (lf 12953567408) (lf 123151745089564) (lf 12953567408) (lf 12953567408)) (node (lf 778271) (lf 8265006135112823734324) (lf 778271) (lf 778271))) (node (node (lf 7379382255801213173892) (lf 3227943) (lf 8707610875103090622472) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 900827140743299136) (lf 134153572876356) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 954849988058611742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 9371900865823608832078) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 3539279) (lf 127552744914956) (lf 26939175854093)) (node (lf 131953275011216) (lf 139647641436176) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101173905) (lf 15033172008) (lf 15101173905) (lf 15101173905)) (node (lf 130307497500845) (lf 14161117196) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 3383707) (lf 1044925284241702948) (lf 2080563219)) (node (lf 66524279136309) (lf 8264916047727113371672) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 8855446056262632734764) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 950352990869733412) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1099005866588143720) (lf 11074084997)) (node (lf 1008911880453079184) (lf 116561319460904) (lf 1044926379994841126) (lf 1008911880453079184)) (node (lf 46734143692805) (lf 16107044892) (lf 46734143692805) (lf 46734143692805)) (node (lf 942181) (lf 7600923349557583544374) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3277107) (lf 720654015100207116) (lf 13624270987)) (node (lf 26941055131661) (lf 1144026468625399884) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710733) (lf 100066161770526) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 950349690455752712) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88520417976457) (lf 3408225) (lf 7231862345302922264590) (lf 88520417976457)) (node (lf 1482805) (lf 9150449830861283524624) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 927847081589604392) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 1098994317085540366) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759285257) (lf 878307490117713936) (lf 801737501433020464) (lf 31337759285257)) (node (lf 66524279021593) (lf 7527082313574408159256) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272217) (lf 109963377180726) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 1004399485067329574) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 6493884492663606050824) (lf 4765048839)) (node (lf 99517413499013) (lf 12214362166) (lf 801737494453698608) (lf 99517413499013)) (node (lf 1630279) (lf 918839882200645660) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9371954895824997842998) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3350935) (lf 1044923083876270092) (lf 95117487743115)) (node (lf 97318390292645) (lf 79167521783824) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 7822239229252087496734) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425608) (lf 1062972116733624328) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 801728704534691860) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 954846689523630104) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 100067101294636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662138928) (lf 1044957719029415956) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 972861642219094152) (lf 900827138058944536) (lf 1310776) (lf 972861642219094152)) (node (lf 532533) (lf 9371810764144247308312) (lf 532533) (lf 532533)) (node (lf 1827037) (lf 116561655005256) (lf 1827037) (lf 1827037)) (node (lf 13872496543862660726840) (lf 1044957720505810986) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 1062965522482430002) (lf 1106053)) (node (lf 10551960965571011592206) (lf 123158389325852) (lf 747687701855387684) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 927828389891653660) (lf 140200686117023) (lf 140200686117023)) (node (lf 761941) (lf 136355548954736) (lf 761941) (lf 761941))) (node (node (lf 79790579942186610048679940) (lf 3440927) (lf 6125057697579801018376) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 954870335466537012) (lf 1062953972912341048) (lf 57727112241189)) (node (lf 128106595147973) (lf 1117009263874179100) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 8855355999663247949896) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3342667) (lf 8560081960708442816524) (lf 87420906365063)) (node (lf 62125695639569) (lf 8855211853688846254096) (lf 62125695639569) (lf 62125695639569)) (node (lf 16174932173) (lf 9150593953745941037086) (lf 16174932173) (lf 16174932173)) (node (lf 7315742797) (lf 116007872430092) (lf 7315742797) (lf 7315742797))) (node (node (lf 117110136283269) (lf 3449251) (lf 1098959680723943444) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 954846689523728408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 8855256905078282829868) (lf 1777815) (lf 1777815)) (node (lf 7852679253) (lf 129756533358700) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 14161526846) (lf 872488965)) (node (lf 106113677910169) (lf 1080971123556745246) (lf 1098968476816965668) (lf 106113677910169)) (node (lf 12953452704) (lf 11543085084) (lf 12953452704) (lf 12953452704)) (node (lf 1826975) (lf 9150485879449511854132) (lf 1826975) (lf 1826975))) (node (node (lf 900803498022609028) (lf 3195179) (lf 8707655911099364409352) (lf 900803498022609028)) (node (lf 57728185999369) (lf 1080971125838446656) (lf 130857722298476) (lf 57728185999369)) (node (lf 7181295691) (lf 1144001175226744862) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 9372062998708729348180) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225005488064806924) (lf 3473749) (lf 134149814779916) (lf 1225005488064806924)) (node (lf 11289650596080848748562) (lf 7527082309176361648144) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 16174882961) (lf 819754091852234792) (lf 16174882961) (lf 16174882961)) (node (lf 1080994218401956012) (lf 122606285078542) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3691175943) (lf 3506559) (lf 11007164452) (lf 3691175943)) (node (lf 31339772715033) (lf 100065759117336) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 9372026947921477763116) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498612) (lf 116009483042852) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 1071986467847127148) (lf 13221601413)) (node (lf 352291) (lf 11543273516) (lf 11140530214) (lf 352291)) (node (lf 117111747322053) (lf 954862082686615580) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 9150449851752004452406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3424567) (lf 720657313635139596) (lf 1155085)) (node (lf 3020251149) (lf 1080987068958376032) (lf 3020251149) (lf 3020251149)) (node (lf 12249124496039062568972) (lf 113260301500446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 108807456308923179341512744) (lf 1004396184519131144) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10805715085) (lf 3514795) (lf 8560081961807954444302) (lf 10805715085)) (node (lf 3557187605) (lf 9150503874056812068880) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 1116998268757737512) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 122606285127700) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84628054252196339615170568) (lf 1080971122617221136) (lf 1062946279820984368) (lf 84628054252196339615170568)) (node (lf 16845889715) (lf 7084369463003828371480) (lf 16845889715) (lf 16845889715)) (node (lf 9150593986187708924056) (lf 123157516910646) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16577880247) (lf 1004410480183771174) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3178773) (lf 76974940848136) (lf 13355786375)) (node (lf 1026919682631049378) (lf 12885450816) (lf 1098975073886732336) (lf 1026919682631049378)) (node (lf 15503794375) (lf 1080969471201902620) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 7822320312737077985344) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3522881) (lf 6125057699778824273932) (lf 112711552835717)) (node (lf 130303739125925) (lf 1116971880478375952) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 7379562407478526738462) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 1099000913752653832) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496389) (lf 3342701) (lf 1071944682177413140) (lf 15944596496389)) (node (lf 134152566751396) (lf 711652306692849688) (lf 134152566751396) (lf 134152566751396)) (node (lf 729159) (lf 113261241024556) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 1098994317488193556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080612379) (lf 1080971123154092056) (lf 1062957274937262148) (lf 2080612379)) (node (lf 434221) (lf 9150503878454858579992) (lf 434221) (lf 434221)) (node (lf 1810587) (lf 116561923440716) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 14161362986) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1597573) (lf 893021) (lf 127557509644344) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 139651063988252) (lf 6494019616045590200356) (lf 86441664369572064459407374)) (node (lf 1144019871287656606) (lf 1116979577059786780) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 761885) (lf 7822239241346715402292) (lf 761885) (lf 761885))) (node (node (lf 84122371432583) (lf 3178789) (lf 7231862342004387381256) (lf 84122371432583)) (node (lf 31338833174537) (lf 1144021519816441908) (lf 1099008059235991608) (lf 31338833174537)) (node (lf 14564270277) (lf 1117024657037197340) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041038983332) (lf 9371900862525073948744) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 3457357) (lf 1062926485121597452) (lf 711647915559436422)) (node (lf 11216124826914660876304) (lf 100065222246416) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 13893181585) (lf 11543085096) (lf 13893181585) (lf 13893181585)) (node (lf 62129722466349) (lf 1044951121422778380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230218758660702340) (lf 3187075) (lf 127553281785876) (lf 7822230218758660702340)) (node (lf 855784546461073558) (lf 1143997876691861528) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827015) (lf 9371846803936382615596) (lf 1827015) (lf 1827015)) (node (lf 66528305913909) (lf 134151156957267) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1062972120760156228) (lf 1409392645)) (node (lf 123708011454623) (lf 1597480) (lf 8707908128071660404772) (lf 123708011454623)) (node (lf 614467) (lf 12080021532) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 9150539922645040398388) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 5033271307) (lf 3326251) (lf 1044909887320424456) (lf 5033271307)) (node (lf 10994736873683535806474) (lf 918844288233209928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772262603) (lf 7379472335485979164702) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 630578720192692232) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992845) (lf 3408215) (lf 792721504877281294) (lf 88520417992845)) (node (lf 12282405043) (lf 7084369458605781860368) (lf 12282405043) (lf 12282405043)) (node (lf 1080977173958426768) (lf 1116991671687872552) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 69826572574827) (lf 1004399483456716814) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12282175639) (lf 107214597963811) (lf 1062940782262845478) (lf 12282175639)) (node (lf 35737953542169) (lf 113259898847256) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973286937) (lf 112162266251316) (lf 5973286937) (lf 5973286937)) (node (lf 1117027413064843444) (lf 950367284521107492) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 7231862348606289805445) (lf 3244301) (lf 15839420524) (lf 7231862348606289805445)) (node (lf 1400995) (lf 1008913530458210348) (lf 8707655929791062081578) (lf 1400995)) (node (lf 125908377247941) (lf 1144013269854748700) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 9150485880549023481910) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3195197) (lf 8781316788803793485836) (lf 42333143965709)) (node (lf 26941055082509) (lf 684626310882066448) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 136350046027806) (lf 13758980237) (lf 13758980237)) (node (lf 136904835915977) (lf 116007603994632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456905) (lf 3228003) (lf 8707908115977032499214) (lf 11879456905)) (node (lf 3825639445) (lf 83565568294936) (lf 3825639445) (lf 3825639445)) (node (lf 102762089264516544363790356) (lf 1008916274136809512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 950356288330924052) (lf 1974385) (lf 1974385))) (node (node (lf 84122774184073) (lf 878288798956634136) (lf 97867272749106) (lf 84122774184073)) (node (lf 16845791403) (lf 8264961083723387158552) (lf 16845791403) (lf 16845791403)) (node (lf 778315) (lf 109964048269376) (lf 778315) (lf 778315)) (node (lf 9372063017957968363702) (lf 1062972118746890278) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 8781289765007005958152) (lf 11208417415)) (node (lf 10846928731713944436742) (lf 13691805772) (lf 8707746005082144538672) (lf 10846928731713944436742)) (node (lf 15503777927) (lf 1080973869248479260) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 7600977398250670227520) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401546) (lf 3227973) (lf 7010501415318493364236) (lf 918828891648401546)) (node (lf 130304007577741) (lf 7526983229984559317008) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 8855301933377975222302) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1004380791624548364) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3457393) (lf 738671706507608084) (lf 46731190509573)) (node (lf 1499191) (lf 6715326495137909162008) (lf 1499191) (lf 1499191)) (node (lf 974931) (lf 136350985551916) (lf 974931) (lf 974931)) (node (lf 16175177961) (lf 122606687879206) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080595979) (lf 107213926793244) (lf 1062977066146562152) (lf 2080595979)) (node (lf 1564735) (lf 8855392002071987912728) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 139651667968076) (lf 2056403) (lf 2056403)) (node (lf 136905708339416) (lf 122607358115888) (lf 136905708339416) (lf 136905708339416))))) (node (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 130856849883192) (lf 1597575)) (node (lf 105014166282383) (lf 13087522846) (lf 792723698129174564) (lf 105014166282383)) (node (lf 4362543153) (lf 105557411561500) (lf 4362543153) (lf 4362543153)) (node (lf 123160135106764) (lf 9371765743541136310324) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 110510650499205) (lf 3309861) (lf 90169080578056) (lf 110510650499205)) (node (lf 26940786647049) (lf 954870335600754742) (lf 129755123646526) (lf 26940786647049)) (node (lf 128106595131529) (lf 810734797835272222) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 9371954907919625748556) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764486) (lf 3408207) (lf 104463000387596) (lf 927828394321764486)) (node (lf 132504104607917) (lf 116557896908816) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101173961) (lf 13422362664) (lf 15101173961) (lf 15101173961)) (node (lf 132507057873069) (lf 1071972719187050508) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677910035) (lf 3416479) (lf 765702107344224292) (lf 1677910035)) (node (lf 1107989974220062870) (lf 7379472332187444281368) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1630359) (lf 9150512896649229615148) (lf 1630359) (lf 1630359)) (node (lf 136905641320661) (lf 1310815) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1062977069569114216) (lf 4630683653)) (node (lf 123708011454609) (lf 105557613084712) (lf 134151425392676) (lf 123708011454609)) (node (lf 1613893) (lf 13690830876) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 9372026952319524274228) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476770955) (lf 3260721) (lf 107761266884616) (lf 11476770955)) (node (lf 1053936882281627786) (lf 1144024269602144328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 8855211861385427648542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500755017) (lf 950340894362599432) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956873) (lf 3391835) (lf 1071944681774759950) (lf 9731956873)) (node (lf 16308936883) (lf 9371765723749927010320) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1116992771199516712) (lf 1728595) (lf 1728595)) (node (lf 69826438291535) (lf 1044957718626762766) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 107212047712272) (lf 882798996190953514) (lf 12282224791)) (node (lf 66524279119897) (lf 136349643374616) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885013) (lf 131953475846196) (lf 16711885013) (lf 16711885013)) (node (lf 8523800691) (lf 1062972118612672548) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 16376291444) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 12080930868) (lf 107763548586026) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 1008906378532012060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 9150512902146787754038) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3162431) (lf 765699906978791436) (lf 81000834017446539126980612)) (node (lf 3020201997) (lf 7526956208386795044880) (lf 3020201997) (lf 3020201997)) (node (lf 15906480325) (lf 9150395795362336374814) (lf 15906480325) (lf 15906480325)) (node (lf 136905372803273) (lf 950367282642059272) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3422740499) (lf 3211625) (lf 130851414065166) (lf 3422740499)) (node (lf 3557072917) (lf 864774695634042904) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 1144030862041055272) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 1004407180440879124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119307817394313) (lf 774702703288090648) (lf 127554087092280) (lf 119307817394313)) (node (lf 137451705548954) (lf 7822284261949826400280) (lf 137451705548954) (lf 137451705548954)) (node (lf 1007691) (lf 123158187999296) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 14161330214) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13745036271623) (lf 3490073) (lf 81372987424776) (lf 13745036271623)) (node (lf 127005875298439) (lf 14228676692) (lf 129754184122416) (lf 127005875298439)) (node (lf 40136939708425) (lf 954875276826345500) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 9371864829330008408128) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3211591) (lf 8781388846397831544844) (lf 17043571204107)) (node (lf 1062946280693907596) (lf 900799095143464976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339913230) (lf 9371846796239801221150) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846282987) (lf 122606285062156) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 93468420816916) (lf 83418980840616371454885892)) (node (lf 34638441930775) (lf 7822131139562495524888) (lf 34638441930775) (lf 34638441930775)) (node (lf 974919) (lf 8264952087519248678956) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 10738098232) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269907) (lf 1597468) (lf 1071986464424575084) (lf 1269907)) (node (lf 69823216672799) (lf 9371954879332323426328) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056347) (lf 139651802185806) (lf 2056347) (lf 2056347)) (node (lf 1007731) (lf 1062965522348212272) (lf 1007731) (lf 1007731)))))))
set_option maxRecDepth 524288 in
private def p37432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50462bf848aa81f1f2c3f9540d8ffa4ecaa05c5810395502604481caa80f1a2413754018c5e50029f6c7fd27da4af2a02c5af0c69500e2cc85a12803101c54a53ff8c1603029afc54726bd4ff606081a112a2084444ac8f111294fee1b09228919f263c46753f98c1616cc06081cd27ef25249fac98f10f54fce38992b0a7e31e6c9cf53ef8f921f14336539b934e4e6a9f6c3db27653ade06b85b7011211a475b81d10b0a21dc4d389349307261c4c153cb8c5a103c11285ff1051222e9e5888aa7d7140c3a753e99012201c33653e78d061b929f2c62d1016105441753e38a8e18742b453e18a8e15a29efc44f0ac94f76341872aa7b7151c2b253d9929e25329ebd2cd039902be0de84710b4502b6056800f015d4e4e36c9392a7ab1e843d3866ca7a71fdc34287b4a7a30cdc1ec53cf866e0f723a0c7410e8619b29e6c5cd03c94f1e31293c6a797269c4a2539b8c4a4e6a9e4c7b90fed4f1e31b8945134e4e6e44589a527354f162e69390a75f18a49d741fb83f60434111539f8b5a15049cf53c38b921b7c3fb53c18ffa4afc9d993bf928a4ef64d389a4a777049410453b98f9606fc9dbc33707354ed631287c307f620829d2c17927494ece31287c307fe20829d8c411037e2a529d7c5bf0c3219029d6c99f13394eae06b808920c54ea624693a79256241e4cf8906a74b18449d1c5410b4e15649d0d2e7257d4e7e2ac81cd273b24ac4cf8878a73708442c18820a733202c3e393978c5a102441453958d52209a96bd2d713394e4e3e3862d0da619b44048741104d4e460db81e49127253c449538f87ee0842442c99f11094e364a6894f13254e2e44589a711d14e260db87d307354e1e0d98a94a70b1ea49c1c5bf0fe509860208260a70318742278566a6ff0f142dc81d09147024c451899710914df635b86b50b454dee381874ca6f3202c3e98828a6ef012c07c53758cf61c6a9b9c99326e3253c43f536f817e03c29b6c6830dc54dae34286e2a68f04e407840fb8d5e4d1a07bc0f7002203ea9b4c5c90b454c46359870326220a1a9b3c5a103cd4d962e687c70fe94d8e34887ae856f1bd415b48af8d5e4ca2321c061049622bc13d86430c92097c47d82b6915f092c45188a5132e266444b88af04be191415b536180e2168a46dc97111b50ade05c82b6a6bf18642b4535d818a0afa226c4330992113247dc8ad112d13ae4a188fa89b7136c2758600a6b7012c0c8535988e200aa9abc4330aa6112a9a7c0b9269d4d5637a82b4a6a7092c33f836104bd4d46059812701b94d3e12582c305654d363ab8728a69716f42d152ed8d0a1b923fcc05325d91fc63f8858d0ff125864c38960a69308040ff802aa68f01cc1435345849e106c46a5343883e0c5242ac99910a920c6418800ca683081c617533f824e0c4a99ec1ff07b920ce419800ca6771a3c39542218442045a99cc75d0d994cde4c3896a88cb10e42748464a66b10cc33e85530899139e27384d90c0123064378881932e2302423c84711014cce21c8464a66301e42d1532f8d521b92996c6a90dc5261647c897113094c9e9938968a6570c3c68e47338de2093c399532980e60a12993c999117525be32788a513322552421c84312dd4c964cb88a28e6702d426487330571229e12980550d2a09ca41bc837114d2576327884312b94c8e39486f90df61802990c8a3132e22e298fc66d005609fc336802b0faa07041cf531d933222ba989c253263a09c4328865326254c760078011050a196c15f531b8dfa0afa463c15d065d20ee41d88c691ab081c05a82cf07ea0acc45688d4a63322b442953178872015434a846090eb10e402a869508c520fe41f8874915b265c45653158dfa1cb2461c8a51332230a989c2852623006415f530f81c64c364b6885992862162985c8572613261c47b530784a6015434a82709137261c44d4957906e255c3275305818a4c0e38182be8e671c6c456899712cd1cbe39786530e654c06127806104f5047e4d3888a823b047400c811ea5ff0f0c1d683c517154bf61d883c7179d2d46599879b16a14bee02e869f04f533f685d87dd218933ee35986f70ea9328e3dd87e7084226344c788ea8dd71bac6518cfd0d8e33ea97cc97912151bae3758cad0d8a32aa375c6c90d963442374c6eb0ca21ba297bc2950512426224ec6290b8a1902247c49d091e168a97ac7030e9d1c1638282be8f0f168c30087870cda20243eb52f387c24bc6407880d0cd94b1e963822b25df07ec01552ed8872158c34884648dff1c0437f8600a5d7172c0f352e98b9607a2973c94725cb267c49552e383f60332970c6110aae4b7e104892d925a4b764c78886a5b7182c104863525b3221496bc99f128d4b5625584cc924b12f42844845908a2492969c18d03cd15f62c1857d10414b46405882a8ea74284855829921591d463a9865b0ea14b3e0e892cd9116269c43b52cb8b9a07a2964c82107b7224c4a789ae83d71c1c30041e183d6163c0f043d987b617fc1ec52c7837207e411552c58c4e07bc9604a9583fa0892549ca95152619b2961c5b907661f8a960c3f925794afe31085a70c0a18da95ec1ad04214aee31085b30c754ae630386338c4203062d98632817b02f40608600856b093c15a52b782ca0d1295ac24b04c143e687c8039006641aa87cd0f9005e425a959c04b01e5) (ReplayFast.packedGroup 6 0x193a2f2c9410bc9243e49e85e4921b24fc2f2458592721612481c93b0b09240649b85848967243425948ff921e12ca235c90108d521b647f846a90d7240c235416190d60582420c86d02c10036420800c907320e40064835906a0032a88c69f04fb093413e54058c425012a87c1ad0423189c10853df8b7a18749ef550d83660892412c62510494b0e3de92c2a583189c96053958c5a4e52a67c5cd299d4e1e3179386a66b00fc99a40fb84aa03ea15bc24f056d4d7612b935ca6530954994550b8d664bd2382c2570e094b4631692d0924b18ac492427584a609d2139c25304e5117621c845c88c710e423147898a961e220b3c54d02cd09be129826e84e3094c138426d84a609b2143c255050d19063148640850b0954142428384aa0a0a140c255050115b62a3856c8acf151c2b3456b8a8e15aa25fc43d097d117e21c845e88c310e42304479887611e215fc257057d14263158508905f18b441748278c5a209a415c62d10550d1612c8344a56f096495b5509836e4b2a114c62f0451088e3178222952b18bc54a42258c5e0892113c62f044d20a63168828905b18b4416546d882251b2457c255115d4c4e1739312845718bc11555078e264a62a82c3f729ad540e10785e109f554063978713240553fe0d294fd8b66030631081d127ee0302a7dc5c90dbe1fbaa7cd43d0fc553de34287ad29eb197437153958fa24e522b2c6cb0ac953ce3c587f4a9e307940f48185288907ee31781faa9df12542d154ed875e06949cf54eb8aa6400aa3fc621075e51fa99bc30f0ecd23de99b88f692eb07bc9f6490992ea242248cc94f123124c649889a2a9d311a496a8487120f241c48953ff8d121b924c8c1b703cd25363e387f30fee1e849c9490ba74e121243dc621018225344a4894f131e264c43d94be90ff18849ff45658a8e02342dc83c71322160c2bf81d110fa21fc4bc894f1216264c24487e9087e1e2c2b247e5a88e1f92a73c10d021e00aaa28c5b90c2e5142a5fc5b9078e023436594bea9cb06cca0f46378c4218daa71c3b10f7a1f8a4c8c5470b720f1c36594e10fce16044c8899312f2253c485887f0912072421f81690acd53862dc83c7011a1b2ca6fc1d126e61f9aa6ec23103c9536e11893b0a9b30cdc1b65459831a5162a6bc62703420842a03c253280d53560b493e091e3263c484488991e22222586c08d161952fea5f81d0934b269c31289a5104123164c388c4a9a74e343f354d181ae41ba9e3d3c70ae615c496454cf8f961fdaa5cc08b297153361d894cb8f7a1f9aa64c4410919531e48e8904a98b04bc154812c8aaf15042ab54c38a620902a60c173273d4e2e313938aa97f160c3f354bd92e61d9a8c2c3c324e1443e8c28207221d52ee363927aa973521409894b79212263c43154b58d9249eaa33c61528cd25d64c78974a9670c3c93d54b1a89e359aa57c5cd0fe552b6129836ea9571fdc35685a2a9531f1c3f9549586de52541b8483d801a250c41e538988264e22a53c60b03de4ff631393fca94b0804981c2572605528e0d081cca71f189c9c754a1840212e4300538f8f72160c9c7839aa93f021c0e8549d9626035c6ce4d899616035c6c4549b866e0dba95ec62707fe4af2a27c62d289d5266157909ea92f15040b48558a92b014413854938b3e078aa48d2f910f9523e10390e69263253c498548d81ee035c88a486991e221a248ec9a71239522e02180f0a63718a411885c70c81074e12b931a8393074c2b981c88c6b182c31084ab290e217c43289a712f224744a584fb0ade18d2a44c5410b5605e43cb86110ab14f7e2a393dea90f035c09753818a8e4e02a42c6cb0b6a022ca41c469091525de4bc8976a903163c2d087f2a8ff06949fc547d8d8e1f9a9c4c337271151ee31687c710514c163e9930527c951e64748420a85316b4a145477836618bc116822303d2079408694768ea7490c1578752a8ef060ca22499d834a0e3c14d81d08ad3151c2b4439987322672982c80b082607f4982946ca5931894964545f8b72517aa3ac1cb0c2a035c96ec87b25ba0822a39c5b90c2e15040b987930ab251c6a2387e2a8a315040b99450a8df063c0c3802aa8db18bc0df81fd045551ae362848aa8d3167c2ce839aa8cf035c1045465896a1802a31c5fd09d951863f183630399508631086090ffa5082495c60f1255517e0e6945da6e61f8a9bcc4050c524de21ccc99f13150e5e1cb85a1073124ae3fe87bb0a8216ac3c9892aa8b706849cf5411a8221f7a964d2c9042151660db94578b820792a2ac5ed0bde0f72a29c54128a31e4c2ac53b18c5e4ec2a27c41326f14e2e108938b08415136362871323ed512e20993b6a893028c974492b8ab224ac498899f129e262c4d489a30fbe207c3ac8818a88f4b944c55445813a025c0155443864610baa20c54108821552466c9a7119950fe4c587e2a87b4ef44c4543b88d224d64d389350b0950e63e687d10cd950de2f193b2a86b0d348d248ef91e223baa19c9ad124725e4491543182e650be3c9939ea85b1c4c06b84d0a85702240e8542982e60732a13c0d721d94fb631383ff27d95096204842aa84716c43058636a84320849df8636a60b4c141ef541f8c5e105454a4569831a15a2a0ec5b50d8a1f9aa0dc33706e150662a58600a82f1abc3725415817a00aaa09c7511f29)) (q (ReplayFast.packedGroup 6 0x570608195c109f95596ab281d0ac231784268560f820604b293cc103041d368e14f9270974b49e45d285b31b4549e62d685a7174d462604392e08e9349e42a991888e8f1d243a3866cac1b1b142da87bb0c4a12ac234873b09f2248449195f1135a176c40f52bd83de4af2b05c1ef0421582623c85a2ac0f1104951560582065552b01c60d25aa54ec2aa4919923226bab00c5552bff511c3ef55f191e21614245819d2be15716ae2820eabfb521c3ad84d0abf719743d755f98d221172afbc7132255265644a8994a5b34b6431b55f5817603c2af9c3a70fc557c603e81e8abdf06dc0f4498783f6261aaf6c61d27c6159c3c5843f29fd57ae2ef84d0abd324fc47894feab471c4cad184caabcf050c28455e5a7b218e2af1c5a103c9578623494f0abbf18142d384412a71577636594ccab2b11a4aca541181161b2ca0855db8f8e1fdaaecc88b0c6d575e3e38826abab162c2cf81e6aba71f0ca9948e791ce0032aa8c8f1127e5542ae8c4b50a11573e2e681e6ab9b1a5499955cb8b4207a2ae4c9231295571e0d981e8ab8b160427d55c38e7613fc27e85812b83178410755bf88da14e2adec8792aff035cabf55bb834a0ecca1455b9877e1f8aadbc6a90e9d4ea6220860d2752155aadad4710ab121be044886eab671cd440f493192622062481c625034a1f0c48189af103d56c627c9433103d56be0d08103039656b69fa95609eff3dfc49a55ab8b420892ad4c469020656a4ab05517aa2e1562ad4c8f10915569e4788486a817123424585532815569626895a38bbe2062ad0c60f02ea1e6c2ac559f887e05a42b3559d8b020742acdc5fb09d95666ab29428ab031ff43dd9580ab2f0684acac1031319564e397959181ee562e389958aab1f1054ac6c80b1051562e06b912aab13248c44855878ffa552aa4bc78b292d56163fe881eab070efc0e685830fc5560639d881eaaff1854442891304121784266557d809603c2abdd4890f2e51c219dc7cf06761e22abcc5df103d55de43b9437823e4ef4a1b92bca6bb07f419b946d07ba0f64407935caaeb1bbc33886cf0e3655ce4a1895eaae3248c27e556f8ffa55b63dd881eaad711f43ef543d87ae18029d9d3b3287a4b0a9b9d55926e6532aab4c1fd0455559e0108190aacb211c4d855638cba1eb29d3c48d274e155219cc1bb06714c0e0629302aac3223c490898caabf55649b992c28e231c4440c554b87fe552c9d9486f8d8a1234245843f0b0215fc0e587df02d221baaaec7bb104153563c594d48a0b1bfc28284bea9970ecca65555b8882551aaacc1a507660742aabc7bb2841555623484faaaa71b3449b895eaaa31e4c3629410aa9f1a2c395554d896e18024ccc1c11331552e4d78893042954fea9f8928a5bf185c0b992df28a155260d081ef041d551e30287932a8b4afc9738554aa87182c31b81ef2a832514a9fc11f041d54f62208557099654ee48b892eaa73155c97289470c6d242e30684411216155a422c4f90ec221144bd4907890a241c265552daa5a20baa9bc1b9005554d63dd95338ffa2082a98c1fd044554be3898764aa5b1cd427f552b8d761fd219cc33902cd1ede34884608f631edc32a87b0a87f16b43c9860f0ab24e7c9728583287d54a62f084faaa4f18143c995258c6e4b9c2ac5523a62e0dd2988c61502e650a42209310aa4320f449c551f8fa620a2240c481126954763438460aa371d6427c55198b7205cca289517a73a072aa7fd4ff0fbd5456389876090df1e2c2b64831906221baa89c7932585540e02a869504e953fe2bf8484a9e312ac27c5423866e0e5a9fcd3db00a611829d1d2fb01bd4c469ce8556a5fb1cec27c52fb906a215a97bc7cb0fe94b861d794fea5b71e2c40c52c7808a01242b349a7838201be03785a2933f115c9ed499d8f1605a42b54999837600aa4cbc713099613e448e8910931f0ebc4ce498d8c46540a4c3c5c129e126062e6894c92ff18849fc48d5849e23524bec62f258d25e62a092e092e3188496d49698c0a4e8a399c2d30e650986340826092cb1884a1140af8c5e02ba226c6790899256e12b931092b30f0c97e495585264bda463c251118d254e14d92fa929f170496942138c4e084a13bc24d04ed18ee310863a86670944199433184a20cc219ac25106690cbe128832e84f7093413d4279849a09e2159c24f05650ae612782b8889310cc224444b8866112a12fc24b04bd0996125826489f7188c27d45598a8215622aac5410aa918e631086389043189441042178c4e085a107c627041d0856313821490471894411481f8c4a207a27fc62309fd13e631184f889fb188c27e42638496098a12ec24b04b9240e4a7890290cf253c4334835930e20d2438c98710e121364c3884c91a7261c4694937933224da419c999106523d64cc88f491af266446b4899933222624a1c99912d1245e4bc891690cb25e44324783931e1e0a2c2c98f0b0924fe4c7898c927b267c49e490d933e2432420c99f1081244e4cf8912921f269c49f48ff934e243a0b0c9a702c1239e47388fe90d7239c435494191ce259247ec8e711f911ae4a1846a909f250c427487392e221ca49dc997127512ce4cb84b29063265c41848df932e237a42ec99710b91e0e4c08782927f25f43c1493d92fe1e0a327c9590c9d24ee4a9864e9273256c327493792aa) (q (ReplayFast.packedGroup 6 0xf1c04381c8832b066c00981949aff0f1c68b4cbd880e109a5d2c0d712e12e6e0b9897e926f30bc03f8d69126e2e624edc7930fc524de5d28cbd174a24dc6c689db1afd24de5d28b9b126e35fe6c383f11afd361e202890f1afb090c584c323084d24de5d28b9b0f964f0c0b98611257e367c1f88947126e4b94119840b037e15641cd878b0fe602b4b1283411afa2c240ca808920fd2e6e5cd8d729b0306943cd964c973705cc30892bf1b3e251c4a48b9b25ca23c49fa85590f161fc435d86df1a2e51fc5858d87010e502a65ec1730c22369c65e92bf07e2251c6c092e50ab21e2c6d596531b1d276e95f8d9f13b536a60d283b3285d067e0cf93f11b093686a8284269b3f082c6cf8d9b8646090a65ecd9b1b592e6e1198b9b1979367eb2194a693b7276c4a34d9b9b2a369a6c6cd77100236346cad2bf25ce51426c8c173287d01fe03f8d709b170d0c19b87b4975700440534ba18e7644b252dc7d3081a20a440385c527a501fe6b48c2f00fe296c11f875717412ea62e2940e974706840f785ad02e61844a8b8559125224cc08f88892776083a5d0c405064e109a5cfd37919852e765d38b1096274de45894ad98b5254f252dc237047e296c5ce8b7103de2b649f68bab1742147c5cf8ba327322ea25d1c1ad0b561e4c3de86c50fbe262408f891d2b2a14345d14ba195b21d5c397959117412e9e9cc8b1294b705cc11b823f14b60de65d38d8306f1362696692bc86f30de465a4d83834207bc96f94512a320494a9f4ba78fb22774a1f4a5b846e08fc52d8ba6997725d46c84a5b8b5a15044438cb50ffa296c28f8cb70a1a32ec39d84691205296e57887570e5e03dcac58cb8910f16b40b9861103de06846c18a5b041252944434a5b83de360c9f68d890a3e361c286808914b6362a6c1d3ed16152e9e2d68173046e08fc5d34b098b5a56845844ba78eae2e9c5888cc11b061cbc07b958b1b35360e28f8d950a1a022452d8d9e974f1d5c9cc8b1319862e9c397949d01ee57dc6ce4ba78a3e365c28680891b42296e23495ae94b3013407849df818a00aa4eecb0b07662c42361c405084d067e6c283a51b25058634187f080ff2e946178161033e1b0c6b8400d92ba01fc00646c39ad21b0c4ee8ba7197a36a40b989db0f26262c43c9583121e35fa4eecd69257e25144a38949277a24fc9d6861113b627745b88ba90f2658549828baa93b74b94a2895a11982360c487c40b26b91b0e3618ba71b1a36a4400c17306f11b0e95f8949127e251c9d692e5122625149de86110a8229644ed89df16e22ea45ce82330f26551cb0a87bd15b215645d587df02ee103c40586c50d861af40fe83dd065a243c2ef87ff100224ec4799650921f206448787130e1a586a52cd2bf129625dc4a493f5128e4b9448989450c4218442a0817328a215642ab8cc114b2296c6c8878f0f3208cc0d28b1103960204044807f2cba25c406b812b1026204422487650ed223fc47986f30d3624eab2ec5e103e207cc00688fd2ca350b4224419f9ae2067c5cc4a518e2613420cfc161174a30bc0cf8d731ad221fc4a3893725ca56843e5840b037e0e6c19b8d64926f18440b992e50ab21e2cad096531965067e0b08ba5185e35cc6b48b9b1ad24e64308817310fe251c97285590f1e155c33e8433110a25149de86210a8224dc104803b102223fc05b8dab14a22c2c6c996510b06067c0d1881f107a1ce439b8938acb724ec47949378c2205cc43f894725ca15643c785570cfa10cc4a293bd0bc636ac5288b0b1b2659442c19421103e1ce439b893711c21002b28c17310fe2524a52d3f50396021c68b4dab82e659425cdc1730466594465a4161974a30bc10582431b5635c40918d690c2205845d38ba907e21e4c95f8b9b128a251c4a493bd275a24fcb0a8bab0812202c9d18b9d066e52929d1d4e31a2d05860b093a31ae5595619b880b294b58643e983d9294a20ba9d1c1a102e618440f786270eae529c43f897f07ee25144a3888525ca15642ab8359087e1e2c0b986110412033c2a094511022360c47f8337095213141ec945506de366c276933b8dfa4cea0b0c17302c236346d48379876650fa0b0c1a102e618440f78627294e21fc4bf8945128e252408f888525ca4fd410782090ab2155c0e580b3006a016c21981730c221504a28881114b2364447f8379098a05849d14dab9ae230bc5d28b991ad236ac3e584052caa0fc46bf96252cb30cdc3fb83970736595e35781c1050959560b9861107e221fc4a392e50ab21e2c6b296538f96589419b87f506e20dbc028868904e136ae6b493991b5625d46b34dab82e636ac6c99651a8fe345ab27d58909fd59361d2939eac970e940e6549f878e527ab24c0bf057d591ea1b8944ab731e54adc56458d261eb2b21c3f7084d59069ec92beaa27544cb1fd38d257d58f60458130ac7706741cd563992a221a409856378c0a18dab19c88b257d4f4e3e9963327a652a2b1ac7932abd58ce3e594a9081a1fdc414882d0f4e58c635493e8ac5f1684115562d81121b149b9562b905220b4a5487f71012201cb14c6a90d0a19b2b13c70701960afab12c58f0b1a10149db56238f761f8a435c86b00195886345961f8dee19b2b0ed31307b1586e49c84eb0891586619b961790160f72b0ac7fd0f7620643ef8759103d584e1e386c70fd1) (ReplayFast.packedGroup 6 0x30c01556d98b5e18eab6bc0732ce95b562da86c52bd15b4e39d96d1103e15c42bf86372b9213e2b68c9ad135e248c9ec84f90ade18dab67c5af1b195b363e581b70fea079cb65c0490d0e127c23056c98dfa1a3c177872c9aaf1b1c3628d56a3ff47fc8e8875f23f103e6176804d01f15b1e18f82bf2cb94fee0b9947ea1334fec9159211052e42629fdd3fb05160a8c85253fba16e0a349234aa395962a8c4f793fb142152e608194b8ad8b25dc4a556c3802a008c07856c184ae09641ec4c7798ee1b1c61050a198521b146104d339a6a1b146995093a1260a8414a82ad211d424e84982a7051e4282b4cd6c12d85424eb4c9092ad87489416f9114ad830b5416c91029be72c8c06b8df2ad7f42148da828d234d5af6b5d921d05be442ab5dc2cf0596440a87ed0fd059e0b7c90d50fda2120b2c87e56b988320c7411c807ead6f00440108192ad6b003c00d8192ad6749841659238ad63076c05256af803a007ca1c56ad8d1e09c2b55c86912a15aa611782249c37387469786c71c355a9e06b8132ad4b0ec4b4b56a3863a109a86fc69304dd436e86f82cb21b55a86026826cabb3049caec820ead3f489488182dd24795a76876920305a64712b4dc2a7055a5a6614d920cad2f16c43639695a9a618dab49c0bd25de03c23f2c7970fc95a46347826ead1f012c0cc568d8d561f5ab45c5b10c6d5a2627e96878ba218dab42c6070c6d5a0e08a811300555a060949142acff02fc079567d8b66022431d93f72ab159ee02880550acd59e632f86650e9d59de329874eaceb0a1c3e886b3105d2e7e0d687bd0b620ffc5cf8831ac8e18da018c03129ae08542ee81ef03ee07d402d858502fe10d441854d5829e44529c0c93f27ea5352587c5bd27be4e043c58169161d59ce1268251071d59c66d68946acdf2244491888f0c4e040c23485852cdb176427d566b8b720732b34c5bb0c321902b16c5b92c5953562dc94d52585599e2ef84f8a9ab53540e6491989561cec2688919103d2c3e3de8b0eaccb1a2c3d7565fa7b6597c9f0566383fa090ab30d3e127b60594b2fc053032159762f685ef07bd596e9be8286aca7035c09654e78b7a4e02977c04b009e159a113c6c5255506e60dc94e7037208a411381bd25dd369e0268da688d702ec08d405f8bb212ac25689351272017c235565189a2134c256965b0895593640984d0a72f202c9cb564b8d9e250445056338466101c215561b880e07f41ee55f783fa089aadac58f0b3e129aad7d6332a1d56ae961938d10fd56560d08b9a90d711f434e886aa8c318dc4a4893f27ea5182ac5c7c3284106e60fc81b9044955ee3cd8968aa4b1814a92553f880e089aa9ec6cf0126213c4b154039016500c4144a1b834a286aa9bc1a512fd546e02180f2aa0b12ac27e54f981ae110486954ed8f16517aa60c5ab2af552960ff8344a93b06f4a9b52fd895611a497e54718956546ca9e531d82e616b40f7931ca8b716ac2da8be8a87f06940d08c08a8771ef43dd8c62a79750ec320858d0b1e4f2aa1dc5ef0bda103cad5840f105150be311943aa7671e4c9d947e58b561f942ac53fb8c220694a6053f183de535a9ebc5b9011255629e9c44123e94ecea388554996b05d465a53a9897e18029cfd64f042d4cce307945aa63b06b49eb950ea59b11a496653059136215a879d0f305aa0b2c16f9106a1e74c1487982cf242d4c1616282d921e14b9e028869304e92fd62d88bf4a5bf014c99952cd811256ba5fac5ab0b722fd2945c6ad0d56168a91fc6050ab136be5fc85b31d5136b648984d09b570b2c16a9258973b2e741a893fa973b2e7491f4da98f8636366c686369b4f1a3c17c82749b3b06940e64d97a0b2204c8304d938882155a6c7c3ff1b99360e3fe8795276536063ca8d7f8ffa53e44104cc38f761ef47314cc18fc632fe9c6863699771e1495b4cb987ba1c141ec4cb780220afa65ac60f1b0132ce2209602974f0bc40e94b9f8baa174c9644b9d869a4a2a589c2bd0cd92c462d587930c1e56d2587c1a528bd2c363c98e1c9617120c8fa4af1a63a22ea52dd0c720e204ac89b4a1d836e4ba203fc07f1ae1286e0b8897e93bb035c88d494d82e2592a03fc07f173124de06b84412245221e36590c0833f101419b945480ff35a449b8237047e30bc03f8b0f1ad205cc0cf8887129a27746608d7f287d27760b98611034227745d1939f1afe2c424eec7931aed25362d681730b8a2ea43e585250f164f0c3fb86bb1a2e25345788cb9196e021c9d4494d8b5a05cc30881a117462c34a8b488782e618444a688870f16277465a94ed1a2d27760b986110b5a1564494811f17464af4585494d82e618444a68d8f198125360b98611034225345d189dd273d25363c98cba910f149407b8887196a2bc465c80d70fe21b7c68b80ad075e021c834437987fe359a0cfc19f06f235dc5d4878b129a330c50d8a1d14b525365d18b9c86f3067c5cf819f1b062c4a0cfc3791aee17140cf8cbf0f162e9c6618a1b143a25325d3cba3174d067e0b98611033e32d46c08cb2833f05cc30881a12732067a1bcc17306f1363e6d48cb4997f16b42e287f10a4a52a436f8d9d1986364c68b8d9703420ebc9884b0f846e08fc5878cbf17461e2c0f78d831b5a17145d494a91b1e4fb46d74d9f8f964f0a6c6c9a51289361e97394888337)))) (q (q (ReplayFast.packedGroup 6 0x129405445978c5618bcb86403d8c5618bc3b5803d1fce3b8c2cb970d1e7d165e3b5862b0c5a190c67d8fd2807b18ac316867704be226445d803d1d9e165c75e864319f63b322cbc62b0c5a5be4315862f062e0486091811c807b18ac31484e50eda052c29c400580065b341608347000a0bc4790876b1e3219dc12f8897264a00f44698f06807b18ac317869f04f601640308ef7018a0482002c0031df60c14b6683c905820d1c181803d113222ec160800502460c5cb7d8eeb09d3051c7ca4005858218ac3148005062a1d5cb7d8eeb20a21d7c822802d894a14ea002c41b0c5e10642cc862d0b36107c80984170796407c469839c80070b04b668efb1e520d1c7f6800305e20014274814b005900f6125826104ba097c9a9803d0cee19ec7b5402d85823bec1a396cd1e523fb400182f1000a00b4274cee70eb60c5420f8ed8805b0b04b668efb1e520d1c7f6800305e213a4016831489d318ac31487570eb61d7429d84a5208100b677d86290c5e106420f82471f0500161a382c1006609744508843113e213c27580bf05e23fb4002847b005a13a4091813b062e024c3ad805b1e8513a631586290a721d5c18b8129056f18ac3179708805b00cc160862b0c5e130407684e1005a0c5c049875b00b2016c15b402d806618ac314862f025200b412382430832071418a80950eb6016415bc1191e8500b67c88f890cf61122002c2c10c5618a43178005098203b429d8757062a10641238f910dde4dd2002c62b0c5214d42cb853280070d1cb668efb1e523fb418283c905820bf40018897113e4c94456884f000a00b402082b709d21394323467f8dea0ae2323c62b0c5214cc32385978eae048c18b44e980fa18ac2cb86290b1211ec25384e50eee14e4091814f0276024c02d8f2e856f0b047f684e908f619fc15b44e98ff2139427447f985820c5c09186478c5618a4272853489d318ac31487570a650ade9aa8ecf094a3f9a016c2b70dea3f92002c003068e013c274868d08c211ec002867f0059000e1a3825d0006097a016c68d009e13a423086470dea225c456802c800b0d1c23d867f0c8e1bd4019800511f6097233fc6770eba1a6cb25825e800b11ec1a3803304ba227c450884f1282001433b875d0d361b3a002c0050c8f12647f3400588f6013c15c80b1000a024c322c12301e50ade315862f1fca0adc15c8f3d01620014b8396f31f9d00b602784e908c20ad4767849f1fcd000e33f86770d02191c322866f068e00b40008003006600f47aa82b9116223143fc8f6320760da419a900c8ff313a42308ec10ff24124b658eee9d833b0424f8f669fdb092c16088bd1172226c456826104ba097c0008033007a19bc32286770cfe19ec7b582f105723d567f28f551fda13a42b192de9ed73dac8204efba0123bec1748f289df7402481b9031068e5b3477d8897115a18ac316862f0dda0c7418f8423023a504c1608ff1056e3d2a376c62d0c5e1bb420b570d826a047282ac06d0055002e19a800b12b940de2f985f107ee0f7419b8f258c5a18bc78acd1b193a0ffc6964efb84960b04130825d04be00cc01e86770cfe19ecb868f6b05ee3c5475d8efb2e263c927b5cee71ed6415481b97138ac65b72b88c06104f55c3e315862d0ede1d42b86d04105ee3c62b85c3212e1304747a557078d4a09ea3b5c62b0c5a1dac3a857058c5618b43178cd91bfe040c5934af18dea2bc2b81c7572dc55b361e48fc4ac6f018434f827a91a718ac316870311a50f261e482ed1e51561e0f7860b04110f261e48f28a00b079c12243c985f20bcc1e490050be617c41f05005a0020d9c409900491170d9c1f046ed8be617c4b1b43c98792222c3764f798fee1fcc36993d49abf1ea4b66488b8be617c431686290bce16247bc8d6107c20f7c19b836506ce0fdc6a093e1035a222c6af4f798be617c43148f7907c20cdc69e81ad2b0d3de62f985f11ef23f5e1fb83de9ef33de42c18215023e25147eb5637866e0f827ebc5710c753de62f985f10bce16241f0833706ca0d9c9f08f789117169cb1b888b04293de63fe94210ae6169caa58d3a8ddb18bc64e43c99ef20f240a38af90c9318ac3178c9d0206348a1e4cff101720be47bc82c10c5618b4b8184190792048c57883130dda192437886f5117a414441b93011fae234e359875487933de47f89703083202e417c826905820d1c314862f15f204a476c8ee70de20ae445888ad11a622e418a87570eb61d7c7758ee30d52090c37181c50fb20f22b81c6290c5e09142f985f10b3616240f3970186ca0f82b7fc6cf2dfb25044554af195e20c4a7bcc2c11dfe0bb417c82f31ef23e447be8f83083e5bf47ca8f7d1f06107cb7f56fd8de21d6cb7e56ff8de20b04b7d96fd862a22e445682b4adf718ac31696f98eae1d42b7bc03904b95bd606296f380e604821c5c38b20323fdc1508fb0ade3171c3204ffd8b9a1fda1c5c38b1ffa0a947d6438b853a0aac7dd43898716160c1c456ef85420a9c85556ed8b92173405553eb8dee1acc3b693eaadd7126c98b4af195e20ae2990c0610d3e0c5c990827aadd305c41dd897eadcf171c11e81e4adcb1e141a256e38dee1ca21add173235e0d6c8f356e188ce5b7e39a8508adbb127c343804908c55b362e6818d27c65b342b5492d8ab224b4a3356db8d061a2c3f740c382c6) (q (ReplayFast.packedGroup 6 0xbac3964f91955211045554f89958e2afc2208acc9efb0f14b354f73a5e20f72484c9090ed13cdeb7187290df2209a790c4690c2a16dc22081730aae242c494891d28e124c630789310ab13c7630c85668ac7158c2314f118b8a1f1cb154f0b8e2a1d9247dc8fb1add1bb62d895268717000c1c586ed1a2d3bfe0f793c69d93182c0f7827e91f7040c583476b8ba6178c9fe46ed864a3dca1c5c32507151196027868d08c9165e19280030c8635a42cb8f0b0dda3eb416582e11fc62e9c80046ed864a000c3218d690b2e3c2c37682c505b63ea45d38fbe8ddb000c32182d51ad1165e00186431ad20c942cb8271009a01440238f371efa0b6477f45978d1e1a4c6cb43799a9e1e4c6a443258be617c41928fd7064a40c43b586ec864b000c19285970dfa0afc00880bf2d5a0de47da8f1105be5c3c815862b0c5a35bc6bc873b0ef635d21bcc597064a0de400186fd057e0044b5680bf11f63ca22cbd059064a165c1bc85f10be60b846cb8fc506ce0f722cbc32520610de6001862d0c5e32c46bc88d906f113a61b283dc864b3e8421183cb09d23e8421180030c8635a49898597029a054c78183251a3a1de47644f039e423c0c1708f1c9f0b096412b83e0974f02fc5d349538e1219b2126c24d12a53bd67f08fc5051a3bd27bbc65b057d3dce80482d51f893dae02696ac9ecf194c1384f638d123d7e0268270828f051c1234f559f8a3fc416190089e8b050408e4f438d5e0a0a79fc78106693c2e79f8f0b05aa3c0a79fc2df05b23eb279ec019057d23ee16f8fc48c87190c7d0841911f53cee3448f329e6f18a42cd862f0b124012799c04704e13c8616f8f209db30cdc20b4ec99d923ec476c82a720313cbe427889e9e4b196c3964f2185ca3efa78ccf751eee0a2c7c14f07807202cc132c7f904c93bee1d7931c9def1abc14347338cf21cca777c6af1dc701b41434edd8342537a3c4c6b305051db639d8c408c9301cc140402d867e1e22001c003005a19243b6862f0c565c2a3b6c6490eda0cac7a581411f411db6315862f063a5c22324c76d0c9240c2769ccc91bb6040c58c48d38dde1c6a324c6490eda18b431788d911a63b4c66c8dd507f23792769ccfb19920fec6634cfb87fa0ffc6e248d38c560c74b8288d307fe372c0818b1691a718ac316831f0ea20c74b82862f199e234c66a46498eda33ec0018649071523662f985f1279d1db63b690270dda192446c4ec99d920abc1518fba9d933b8c1528ec891b31bb4001862f0c5a105c19b8ed30b3616641ce8fc5054a0a8c46c4ed38006165c324838b02a63bd41518fc49d8b1abc1e448d99d8a0c4c7c6438b8716236476e8ff705160a8c76948d987163bbc7d6476d80061db446c830507163b74777cfb105220aa47d283131d913b76144829d053e3f2c1898ed891b31db400188d91dde3bdc76e8fad08463dd277bcff708463e0a76ec00305160a8c769831d08463ddc2cc839306da0dbc3458ec500da01141428edd01493b4e1c58fc706263b4a777c003204e3f14777831d20113bbe6cb859905160a8c7f0839306da3bd40368045050a02943288edd8cba1abc7fe818d0f593af6036828491b323642118f831eea0a9414582a31d7923661c58fad1fee1aec14582a311b23f1a75ecf7711b30a0c14086af00da3b8a46bc06d05011db6001876d05ea00b23b6c6490be617c44458d968ed7108c7d0464980060b9c016c02d1fc2402481382a905563bd403682850d5e4132189c06d056f1abc142402da0120a4481340038ed60adc32484190582000c46d88bf06264022001c76b08320b041a383f5056e00b4001836506d6418415b802d0be617c4409905905de0f82001c003040e3dca324c62b0c5e048c3249708856f235c3b5862b0c5e0c74211811d15f21924797402d8ed6106400182c10c5618bc016811d02460adc1898347117a226cb7b81431ee90ade0a18f7c805b000c3b583470582033c181802d08324024160933f117a226cb7b8fc4805b10647998f372dee226445d8313005a3cfc3b682b71e891db6315862d0eda1d42016c62b0c52048c0958ebd0eee00b215bc4190eba0c6c09182b691af1dac20c8003058217cc2f8862d0c5218bc1ee83371e4a235c42588d91dde3b746b08caf294e2e5a46cc5f10be60f7419b8f2507be1dac20c800305820d1c1fa88d911365bdc7da82ef06ce40a4409902c9dbb0714315862f040e3e147af823906ca076c08e8fb51dba3cec01c812500b6023a46bc3471132235cb7b83f51f6a081c1b28f5e9ddf17c42f983dd066e18bc775cc9d1a3625d460d4ee78bce16241b2836727c13b3e09182429d9b1d7418a4ec188f614ca67dc5f30be20f7a47dc1590b2d1dae3b58d1c91a71cec82e48a18b5e39ba421ccd907f237523fcd30501b91dae7d0859702b2190e813841f2011165e314862f048d13a62f985f10b3218b42cd862f07ba0e7420b43c9850a007c3364317840e306a13fc7fd278d09e613f839c81730174b83403d8d660a12019c37d04f1001605c82b880070b0477d8003000a0d1cb66803304ba226445d803c84bf017413e403d807a0c5cb7d905c807b18ac317812302525c22002c0031df60c14b6683c9068e001417e82fb058200f47f58eeb09d20b042cb8f450c863f6c021876b208a19dc12f8897115a4d3a3b5c06d0c8f) (ReplayFast.packedGroup 6 0x4b9497c898b29fd5e0636387e0aeff040c25583fd2efa26b44d78923112613ec2c082148e0f1c1c25f577d87fa54d2bbdc43f090958162559604aef31b1442057778f2a1e4c6dd535f8b764d7abbac7951b7d4d6621d9358ab4b244c9d695a4aee710fc78e57718b764bbcba3576f93125072bb6c855109523ae4758420aed715d44865769887e1e2c7f341f7887e132a031c06303ea07dc41c887302f55d9e3de83ad0fc54dfe34186e09efb23ac467c3c5127e4fd4467884125863df49bf838d07221e040ae97669147093402e88a2aecf0cd4461824ca01b0dd4345900c9db30f8476c83deaecb1f444174031878a06842dc86270f760ff43fe88212a4e26ac4d7898910ee224c3f1937f039a1e4c0185527823e4ef4a9357638cb219ac3d75761809a5bcaafdc6512bf548be1af922eaebf195c33487aeaebb17d4284575b850e11cc3598508ae5b1944b9657598cbe19a43eb90a0aeaf195c32f86e09fb7197c21d8665087a3f6abaac6590cc21b8aba9c3b11c315d46175872e971f01a408b4ae1971e022c57055cd80aa5732ba7c441011a42fa2f2c5850bc95d36329865b0dc55d2e02882729dbb021c76e545d894a1ba20e7c5b928ba073aba4c281050601dc9be57478b764d7c3db8f1cae8b0a1403b839aae87126c9638460839f16e40d081ce8a0b11c4282574185aa48f2b9fc25304ae0bea269c7172405133e26785d109a5499e1a79266ae7b1024b098640ae4f5c9c1e383b31a755cee04386c725bd5ce63638d54ae6f1d5c3638d32aa3b1264a8e573582ca0f72b99c5ab28a51bee34686fb0e515cc6b988bcd0766387ab98c3bf074e2f6a131c68f04e501060208681089613ac44f824b07de098ab97c6fd0e515cb632d8728ad034234b4091d4ae570c7c217572990264aa2b93cb8f07622f52b92c58d0b1e0e6ab91c3b328bd5c8632986630f5d5c7e08184faae3b5c2cb32571b80d202927f5c7fd1fd5547e206951ea2db45b48f057198ca6198c3d657178d260bcc7af516da2da071c843571585ea1cbab89d70b2ddd5c3e0d092789fd73faca9a570d8f0a57aab85c6550cc61ca2b84d6d11049560e3ca95829b030e9c6c042758d1e09d2b82c7bd076606b4a2f40f5817e03d2b7dc32308595be615d83deade71a4c1394d818f763602b77c68b0f595b9e1d987bd127e233c961838d0f160cb41b856cfa4b20b5490e56cd88ea1422b58c40925a15ab61de87e2ad530c7c21356a5881a109ab25c71f0cd958ae2048428ac3b1c6406c84d0ac33102421355838b6218dc4a4893f27ea560aadfd5bf094d584e2c6958cabe71ef4af944c3a75a4b9430985ab0f2615542618a24aa8b1104aa255eb8d261ebaaf1c50908da14f269ac3c7077e34d2ad0c7930f2a38d2aafc405066e109c1cb961d06d9130e2618818aab7094c1b655598ed62082aa5d4a327ee18caaa3c3fd0ffa54d44d489ad13624eb44bb88ef10321da43ee84209947003c008811691d30ff44748573194554e62558103041e4e2eac484fa934b047c9de95388ba7174caf548e98f760ff4210938b11d2178c4d2553987fa549eaae85e329ad3b762dc8edca9bf1f7c1ccc3991031532e91182cb24ad52a63de87bb1ca1527e3ca87931c49413e7ff903f0eba413a850c43b0a92168a63bcc770d964282a49c607280951c607380eb00553c969b686831e49444e19e8166a1a3444c2a990d0a8b7194c32d86e682cf06c40b3544b8b0e16540f254318b1a578aa09c1b500f5500e12c825507394f2e2c59492a5374a6c8c892938aa64a4a512c5410c1a2432505ca0b141a00aa500ca03140200aa3f0c7e10ae21fa2511ca23144a00aa9bac7d30f9a0d12422c7130d8a12ac2348844a6e7184c22093b2a6ab18949de89350bb655726c9c60d1b250f2612a83c89d8b09547625321852a4c829a9c60b10614d3e3de96a4929b06944a6534b8b72527a98ec5b92abd4c162d7955aa5cf16e4b0952df8b724dca94bc1ad2a95242e2d4890a8e5b1bf4396523b808a5ac2869c2a52ddd418620a94029b5f2fd46d7505d8b4e551a49ec4132c3121062dc94ca8f0716e4aac45458a8a21022a1c5430f0521b62a1893c896710dc2594435886a21b27fbc62d1fed158e3488562a0b31ff49da505183665aa207cc0bf01f14136023826ca09316e4a2d50458b8a52a2130c5ad2b41092e1258260889b00ec226492b8c4a24aa81dc5a70c0a54e280cc1b320313c762dd8f1ca06f08dc9e5503186d64b9a816c617286140ae0db96e6a0531cecb338822a03f50144a589770ed1406611794008e831f443e693e90e8220aa282c5472695031e30080c70a09404e3e9944a932f12ac3098996a01b0dd41b687850f593ec62698fb1257d401611681b303d207eca225001895655527fbc549087617343e385a29fe33fc41ac836124593fc694b835524753fb63e196ce9fd726a49d688189fcf16ec30c93da9fcb17147f1c61b0c813f8621c86690cae17042b393db031a1eba0ebc1d70b453f6e3a685089faf2a0c7d6c73b150d25568498fad12aa484414f90a49fa7172c2534fcfab6a4ba27e5d6792bad3f1e2c182109f8b0c742174fbf84b60b8487e4fbb87a218027dac0d721a53e563e98f949f63245c4a54fada12642b4910828d24853ea62df85669f4b17342a4843b0f963e560db85a28e5b))) (q (ReplayFast.packedGroup 6 0x7bc3c983f10c76388c4a28949023e24fc19b9449271e39ac3ef86cb1a892f9e01887d917ce1ec4a4f920897cf06dc2d88031289218ec4a48c69127e2f9a634cd49260a350a5f3c5b1006206dca2497b90c76251408f81ef17ce479c19b938f24121f7c15282ab055e46bc8ea908d0d26011c190827097cf00c43c98e6f0d9647f4409877724051fa601887d918d22f9cbbd8c6d0fd239ec71387130f2a480cb8e92088fd3185cae880310b6218ec4a4893f2f5a1fa470a91e7269e0e9c6984e1587e238523f4c1b7289e1fa4a24977d2f251fa63f486c718dd5eb61f88bc498db57445f38c6d0062479c5d8818d03c2028cbbe9790af331a3434593daaef75f245f3cbe718d200c4b56c3f11b6552a63ca95f2a8b30fc47134c6f87e234c23f4c7e90fce1e54bd64be798d25744018862718de31b4b5685b10c7651644a494a91f362f9c2e0818d03ca14bc0ce97910b0a11a4bbd935307623542bbdc51d1c8d2f9e5e7935317cd5ab672583b11a955166ae88c6918de31b40f780310b6218ec4a2811f123a31c42e0818d03ca50c4297819d2f2208441fb882d0e6a1d14a2c83b11a39516672295e11c8d31c6ae897be98df00c46ef95d118da00c42d8863b129224fc63787bd0fce14bc6eb86cb1a3931be2d8863b129223c449f95d100622f3c2e0818d1a7214bc72186cb0fd21f9c3c5857f2ef615aa636c03128b22ec2634d5d100621f646368b5f18ce16c4304863b128a252448e893f18d231bc389920318e23134b8e979898e3516460f934f18b131a62d897cb189a1e54af98c59183e5ab4638857f0f72104c41687350e8a53c463457cba8b2307c62c8b110a5e3192bddc04b03255dfe4938895041d5746ae885272f7657440d080312efe5f2c8168793078e14b46a294ff1a855f2e0188ddd2cd25742bbfd77f2f9300c46f057c78ffa1eeca6f57c58c3a1802be1c0311bbd5dfe29895d1806257446ef4c6d806231b2ae8d7bb034200c4bbf97c52ba25f0cbe355d1af9600c4bdd81ef10fe5dfc1f881a1128a047c10780fd277a529c1fb944f2f920f1c6988d4d1aa20cdcac087fd2ada51a46a387352ba15f2e294977eaf9300c4bdd977f2f8a0684be3d0ed040e25fabe2c0ed2f795dfe0188dd900625dfc8f397c387663712bbfc0312efe14bc8f3944f078e16c431d8945277a35346a895810a2e351abbfd7bb00625dfcbe0537f8e264dfcb969202af835df46eb537f8fb21c4c362920326fe47f2bbfc1ef0b6218ec4a286090062189c7cd944f0a3a376cbbf8de4af7f00c45d857bd87e635a2638c7bb18e15eee0188c3aaf7331ac9828c64af5b1eec715577f89561ff447f577d8fb21ba48fe86c50d963532b99c65b0e554d869b08992ace726acaeec93f0fbd4d869ec97a8a59f0684967820e80eb01d49b047a38f460cea9fec60927f9568e18e8424aa971824aa5554780d200aa4edc5ab13b54ece3c994fea227184cad14f678b6a4dca588c5b52bb925e62d5879329c5230e06b90e29183035c2208978907f07fc8894391883e479a0bec18903c1018e02680bf05da3d9c15f4031af421064105806302fa206c1fe91eb07d6105c1bb977d135e4f64bd489a925ca0d1c01881c528b20e449c891730b4a0cdc64591db0c1e1e4c4608554872305a47478c8a80635df44d793d92f520d1c19b91db04a200c45b4417d87d62c440be83eb072109ee2d8863b12a223bc4a4893f128a233408f87bd075a09ea1c8c391075a30e21c8d7a1068e16c431d895111de252449f8945119a047c61c87bd04f70fe40d688d12f4e4b041c887e7084208543c681f500c21a7c14a8335118609ea0bed7ad2f420ddca2c9389066e476c1f585b10c76251c9728609038a0d1c0be9733192105f6463815d119220fc0be817b007e4172588c0631889230601f88c095db48248fe87dd23cd018ebd083472f5a07142e38b110f765df44d489ab25ca24fc9d983eb0a4a2bb42d5860f0f265ccc03187e302d20f0c9c88c1c95db0facb348c7f0a621464576977f190d4ece588977d13524b941fe881b2f5a171c20c820b2cd25bc48f586030c364eccb9981692722105a9d9c3eb23ce323463f8713083e551a588d7ad038a5e841a397b907d6018c61c93891895018e3c9860f0b56150431387bd075a0fe40d6976727662c444c48433007e047c466893525820854b3980629183057419788c102f55ee6b3483eb18855ede15d83e0af6b1c4c3c992032e264822bd9c3eb187d5eb6bd683c523cd5ec61fc8c38af5f4bbc079576989965da440c57ad87d62d62bd5c9452f464b22bd4c5b10c753a3e30797329ab713543004d539aa63a3c3658d5a9aa71b1c3628d52af4b0f145d655a7ab4e2522468c7bd035a0e3446893d911265e92bd3d7671312264c08f93d92f4b4b04bd1c5d50c6d33062d88cc0a6c7159c9b193e0af430f9cbcfc3eb186d5e768ea908d053e46babcdc17317595e663ca9208af2f0f0cb4b579587860c2c2105781877a5e02b9cc6c52e715e4e71083bd1a855e36220978caf23390c1d88d42af1f39341d88d4ca9ff183422086c529fd5e362d5860d0aa95e2e88a90b3024a45429c5c10309564e2a07ac2ed01e95e263e98413105953fe2da94fea6b34d64253578782062edab00c5ab2c015e1641b8856af071c5c874538ba7160852a7fc555125e) (q (ReplayFast.packedGroup 6 0x1e4c31385ab0a8206b43de86410c3635b4bc68929126a11a46b7851929fe35d2ac8c7932ff635cc28f8d6d0a5614b46ba872f2b222c1abfdc5ab257e252449f93a2aff3101421455938eae564c2939501aa0235b2af8d5b10bb257c2ac9c757160e171c61786410c36564c6b657f782e630baba2c3970cba1f3cba257f583820e6a2bec3fd0af95fce0db87cb280515f69de811f0af95fc610a82130ae65e8abf3c91d023e5702b1ec30b2c79511e4489447124615bc27f57bf8c7218ec2e897e6ae3f182431c523faa522514b8f499f8f4a16fc4cf4d938b4e48fa37dc1ff2f7d15562d3855489b3136437d45d78b52364a02fc5d700bd57c62da95f0abdb16d4af6538187664e02a05c5b72815002e128800a925b184449656938a8e5a4aa08c5b5282155462d49550961f0ecc58756358b5658d2af4c5b52bd14e9e2d493a6a62316b498855178b5a545a9cdc5af02064e6a25bc4b70e1142c640990b0afdf0d9cbf6c7850f695fae18786c90262122c07e95b388ce15fcad98508afd3083c0818dfe9bfb040c6fe537b8d664deabf2c1ad2fa15c7e08197e50c7617542e8856f04265624b8f57e78ae65a1abbfc5d50c715a1e081977f09f94e6e23496868bc70ff49cd457d842608542f1857cafcb18e4a948944afc705d44b457e18dbe1fc24c6c1030b5e501423489452d0e24744c657df823e4ef441188250bc63f1a6aac6930f692c0e58180891aa95f763e486d70fed5f6e9fb81ca9ab31a2c3da4b05960a02246ac442187521082814c8250afe40a2becc78b12d15f5643b93f5023e2524bea56cd896a5b32bd5c0872f555f5e9ec88932fab18cc2ea94d6afa716cc0d083ff0f8620c43b585d525915f463e192c8af9f16fc9f1554b8b66552aaf2c609281b5034af289aea5c3023497057ab875e074249cc78f0f3224e2a94c91d023e040c10a82130b0254a2a93c76b034216c43dd95272f555f360ce81e68db71b6cbe640f5809a03d2adac5cb2b6a079abe6c6d50cd95f2e1d683f908415f2625c80ccac8b59141b657c38d8a1d82be0c4ed096a14eabdfc34102cd5ee64369520aab70964aad57b581364baa468c87311f11556302855484f7234413d546180fa079a1dfc3bf0f7616c430494608d3b16c431d8949127e251c97289450f261a72a32c62b28c95716081891d023e178c2ef95c488b311642b3469da9c61a743ef57ada5320b4492e57a7863e5862239c4730d71570e08195c2af4b539c9ef94ed82d253b2a29c59d00f51a7630485b10a82514c82e8935007e19d434e847d0d9e112447a895eaf2712dc15f55c182065702bc7c3c72d2d594638984cf08665942ae0d5c10b0213fabc0c95711c5453e18786c7229d5df63c987deaef7022409856879122047c49189452d0e13eaa0cc66d25e25062bb7c7d3081a20b2b44c4ab2913040cae254479122047c49189452d111f863cb9489288e1f82ad3d5a72809407e362901ea5b3182c96c9586abff57fc2ac54158b2a06d4a0a571d88e6168a6c3cd87257d25be94586e28d4b5c1c352896eab971634ae557138d761d82b06c6c72999078e0d8818303c558060b98558aba3081c26754df91be100a9c7c3f7105d4dfe2628a24a6e74f842b685bd262d1d063a088289a6311642b64bc59a622e341de8bc49a630efc1e38d30a60b471416892029c431ef41d68e209cfb059473cc051033139c61d683c517ad0e461c891d48ac7014c2b149a58f762694bb74e6f98ba110462d4e4d973e2d72711c9452db1388696289952839385636287668f6f159c3db93e0997f11a4b6c8945123a53c2638c05104d90ee61dc97a498db42348d7828d237120fe0c1883e98d306b41fc821491d30c3436388e898cb5b143b34be782ee548205cc293017123461dc85b107f25e9c1a888d0943b4be44a5498b8b5632fc3ef47e9840e43b2244c4890a461fa401897c08fd314a4244c0311bb21fa40188be70912262c3c985ab0a5a2874a7f8e4d0f7a5e3c9b94a1d93162f9c50e80311ce21c4c73887930fb21ba46a186c723f65c4c8fb498b806228746ee448997ce1fa463885c70c2600c40db898b0b6a31943c994ff088235342aa86cb125e07a497c807d091131964c587e918e2171c5f38a1d006231ac7428c6927123a24b06851b1d01262e3f48c7117ce00c46368e150a5a39c46328e751a861c4c3dd86c7131538560db94490f2639c46328d4327123884a4494472f0131b63f48c710b8e28740188e6f014657ba634c3f11c492f9e29887e8891316d4b00857f09112f762348486931716ac3c986130fbe537c4c5891325ca174c1039452943b59a43f4d7c30fd2574401885b10c122f9c5ee8a1d18ce39f473c879307e218ec7118945128e25249de93ad127e585473f93891a8a4d3c7224a1daba21fa45f38bdd0fb216c4018862718d207bc31d8949127e287463692092e26480c3898e4d29c63532636c0310f26377250ecc6d01462872636c5b10c76251c304944f18da1e4caa284c30ffa39d2636ce8526fe39ba634cc6b2f72028c5f1c6ed02d207825eec7d900622f745f197b517bd2f9e2d887e90062189c5f38c691c8a39e40d687bd0a821e4c82e863b128a25242978935127e55ac7354c698a5e16c431d8949127e18246ee87932a8a390ca718d4297cf31c42d887e9006206dc5f38c671cf2) (ReplayFast.packedGroup 6 0x2c1c6588c2f0342073c47dcd6b0a56144c28f8d751ade45dc6b641cf90d6241420c8237196223ec6b381cf26f235e247dc86b047e2c1c0448c2f046e32c40f785b907664b3c47d85192c5a35d2199c333134b10540fe880b07bd241643589a5046a2c1c61789051ad20f142928d6d01ee27724d2c905038a530c4354905934a35a46ba886b185e388411a8cb1120a14b46b54905878a2412710cc2f1ada35d46b48b0706520c44a4649a59ad235d41e28527160e0ca41889270920b269471094b11af121aeac98b9910d6147c30d8d6b0b6e600c6ba85270c822c1c2e2850d011235dc6b786c508d2520c482811f123a565c65897f71ad20ca418891d490d721aca808d74ab275f442989592afa3171c5838fe31ada184cac9852b0a3259a46b58d6f185e35c422080d70b5253a40458d16ab27564c6ba448f8d564a2c24784630b7e1ba29b4c6e50dc61f2c9b4522f881248bab94d729255948be7068c450ffa0fdc203840519a6373c0d681ef2fa1262e4c58363245d612e1f98c44b09336f41f68c44b08f101495b584581360284b7cc02b26925be29d3c441274d4e7e2348103273d610e11694e4a7271dc49c94f45843e3d12a9fc2372a7d601e39d98072b01610639d87fd2a5e25ccc1fc91d277a53c4c1ec57f103d36963e5839a8e331c643898da4b07716cca104f73880a4edc0db94230f960cdcb12940f08521fdc3d396630d5e3dcac1cd3c52a1201140cc58378f9610140db839b0b9a503ca6786851b1560d632886af30671ed43fa5831848610a2a0ec7c5256d08a61d9941c8187030c11457cb8332079aaabc6cb2d293df62d8955687f306841fc87bd2f960f9c7be48e9878623a2c17d54d0cd94ede3e593b6b05b01e41425393a726201caeb582b8cba1ed2c14c1b501364ba20e6c1a507660732ad3c5950b0e079a913c5af08d2569a3dbd2c70f6d462e07480ef00552d2e3e3882c92a715242a585f50bee254a581cb0322d20d648b84b0386ae0d8c8f24ae195c22c0c046808716952b865708be8800b1bc400249858aa64d5c4c2879ca2eb006400880a8869b45d41af8361069a462a8bad175069e0d8c9135175a2ea0d448bc50fd8032004405250f1a1fa0b9416890f0849700d4125809284bf0dec12f4d9d87563672c13c23b2de150ae2db942ab04b01a423546b5866e508c1cd86b526514bf638984ab0c2e1cec3fe862508d24bf4ad8891f0aee244c486820509a1608e11e96f0ad13247408f81ef2d1160860da822d021e088aba1d74303c105ee0ae817ab03b60748c6d5bf0a7945ee8c6917b069e48a28c6c35f069a4632c0fc369256d60762e485c50a7912ee25d8508b0371d743af92aea6db5cb49b65819847210ba63fc6050c0e182c63f554183de550431c4f2f99561c4c652424b9e5e092ab4ac5b12d29605e1f88cdcb02b182cac38885128e18e2c09c8a704e61a24253581187e236f2c07c5b12a85603611c8fc4ace312ac38996710c7156462e891a1ad5604ba325d59123410cce20a81fd2b1a4b442d093030455097e992888104be192c199538d8b621b14a02938d0fbd030e2e681e903ca01a402280c2b017011cc04c68904e55cde2a68547033138b63ee905e9a675cdc69986cb1c59601ea1984feb00b0dacba556d78cea093422488f511495a7e03480a72c5f004408d55fdabfa5a7a063c0c72c5d59d6b3a96d7037a08aa2b4c5c10ad15fde81b82371af25fdcc018d74afef59a46b8892b2fee35c2c01c52510d5073ec018d77300a35a411f823d185e2c1c5cc83f11aca0cdc202839707b2109caaf931302d2345c1b78087078e1e2c0e758039ad217145d48c2f300e600c32058079ad21864bfc823d00fd60166b497f91ad21eec6bb8c2f1752600e11e807f0f5260061f88d6482ff081c0bf4033852200ca34ecd731ace35dc34e8cb0afff24749de84fc87b70ff43fe882307b6535abfec40b08515fc637e86f907bd5efe00c8284aeff1ed47d487aead0f00dc10380dcac2702cc06f5609a43e48ac14a920ea34346848d282ab234d30c61038c30abfb0b5417082df22215646ac882a1053a477aac8d1cd054a4722abcd37d2c11522648e811f2911174630386388adf25cc4bd891d27b218e431d85d10ade13e20b1c163032155162a3854b0f6915d611881b32a6113c62ba84f1121913f627f84fd0afe55e2a7fc9490f7606941fd88cea8ef5f9c4a2977f2f7d4e8ea949447231f2514bf851778956040c30a80d703de083cb43888d1122244c43295fca00b202c4134a4f890611224c5d18f06c245da435c531160e35b461780f7284d07e6a3b81f920091a764358b9f1af21024b098c2f2f52251c9728d650d3a2e64a288d7112924fd40d6893f10822e7c6bc8409128a23342d887bd27025154196898f1a2d1a7661797a9129224fc34e8d710b8206344c5878b149b0dd4983856a931716c49d1486b87e230ba34ec6270b5618443c997fd1ace06b43de886b2b2235aca7f8d732a8a262c362869c90d75ff46b387bd035a1e4c0f786270b5615045268a4f047208f45838d73257e4174a928945129205b40bb811f126a24fc10787df020603fc080886aaffb1e4c2d5854f0fb206dc1f88d65080a0cdcb12839707361f3c3ea97fb047a35cca9281692c8b59141b857fb9d7a07a2a7fcd6b29fe5fe46b354ff8b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c8fe59078e7645bac82c08909f5640e3c59044b20310e400b80291e3a3f9cc7fc7a9032163f63e598eab1f716fc3e590a0b1f316fc3d4856ab1ef513cac798a6b1eb1ea4c6358f38b82159ac78d6792f1163be11e8017005240aca588198b1db18647f058c78b82631ac75c6290b8a4282c74c65f003e0a12c73c23331a563963e5862f037e4282c71c5f70be2168ac70c5af2905238e41a88e2a90f040c42f9486b1670684c59564b8e46592a4cbc4690882265ac6fc60b2d2e160c4bf57ef8d265fbac6ec2e71e65636e0288270aefb16a4362977cb1b3049c831562f987a30fc2208c42a98f003cb1744fb88d211042558bdd298e13eac6bc917099935fe1d98d7e97672ecc5c480891a3d2ece043808b1765515e0c69456ae4706943e19722b09718ec2b89532a92b612c0e75061875e479a6bad4ad292935be1d88c389ad7101c80c8d17046641841198b99075e06946bc87c32bee04443fe8d6f185e073c2d9887f128a25249de93f5103e074439d808d1aea14bc6b558d5853a4912c69c4070851634639d983eac8359044d748eb834a23aac67c3fb034a50ac9aa8876b19b0674ab448eb811216dc1d588eb03a151e618883fb205251e2963c9a7258e0292b33c195232155b6234873b2cce55b2c65c28b24d963263a89280890306943de884109021e0ac63c18d0ad5631619b942307365fee3ea97faacab1024b2a58c3831a6172c60c7a926bd40a69de891d0e7640a2bb5d2fb01b956063fe87bb0956560439d95b12ed626a2ab8c3c51b212466ac084ab0e762464c2089ad024e55c2495c173125562fe39d98bd8e264abac5dc1a122ed593e234873b0206593c93c45ddacde16142ee9278b17307bcbe8d7d128cd50262db9408ab2711a4ac955ad820611a40d095ad285562de30d9822a18f035c86358b58f162e8ac59c5b731630224ad455798c62073a998d3312af162be9af8fe70d0e014ca8e84990a4a1b92c56c7cb0b451f163e294ae83d707ac1f1581f8f0a607a9cdc5ed0e1146768da82a52339463e081939b2a52463ac55c7c90da61fdac54d08311ae46caa1ad43523ad618e1919862a88708e4a214a4f806a293ac53c01f0052070c85058a5881a0e7ac51d24705424902c50c2392df5627e1078945313b15cc31b56318f8e2d2cb188828a9d31104a74589b8c5a1e24ba485f72bad62662d9894cb12f16ccc4ac1a52f55624e04593a68fcb05e43f253a78c1a4e9a3f2c6110fc9624611b93b0a73f07bc9cf56fd811223ea980c69f0d9e5bf49804091838a0242c47c5c127b5623628596ff9bfa335ab6bc29b0d3e120c01a86792dae093438b96fe859b0b441665357807e4d5a8cfc2c1260d097e0ae825e859b0b348cf988d0e165a74b8b88132385623616d91ba91a34cd401f855311a1622e00c80f09e7f057479f534781764d1a166c2cd2389214604a884b10a223d44a084490e2e1b3a641c2cf05be467a56fc6630f692b5656f80d901b62b5256fcadf01aa2d8a5a7cb4f01aa03646414b4f969e036c5775889a1da475416391c4b10f198c3985885858203da468c8d10301620e23d80a688430c2c2105881831a4d7a9c0c1a5270122461fe97de89fb22544d888911246040c39d84fcb0ff08f4b15587d80e6046a006c0810019131e263812eb0d761ac2eb587b8492091c0d995688d5b151c2df85a3073e1fdc3569328b0f352742d158778fa60e7a10bc1ad0f860ffc10b44ff88d213fac3ac4ab2c3958f6b55963cb0e7007c012811ab0e316ac6bfc7930f7635fa821c75b0ebe410ac37c813200561b60b985568913091424441a380b6068c0e5586b92522474af058698f8e5632c33c23f0939619618e986384661092ac1c61702e2560ac30c31d2c6550f61ea943cb0bf1844b00560f81ae5a2442f960eb0bb1ea4be7585b8086029cc2cc01901e5615e30881730411615630a80d725a9614e3e3958eb0a351bc9f0584f83fa06cc1168224b09b06cc1169530b0670784a1884a51ff932ce2da8793196560163d48568b00701f4ae757f7a34218e2be8d68911051c06057802a897f1c0425f48eba7ea23aabb2c6870fdd5cce32886a9306536860f78da0ac231a4cc0283d92cba0d9c3c288a72efd25be344896eab431a4cc0244958b4612540f4559784b209541cb4a4f8cea293aac9c3fd03424e2aaa7c3c30d961eecb4a50f9806a43e2a95c2830f125d92a80c0d72c2225c2a61c1b103064f32a58c337080a508c1ec836f293f4c4c21253378d8e4cdaa46c125039551d60d98222842f59bc10b541590261da29e4d0e1024a42029dcd30b01c53e563168f948cf706d4037426585c619ec13252cf8ca25cca743d7192a9d2d465a88793163d35cea4f8e870f3638a26b6d5a11c7a1e6c755486b836250520e7cd73039e2e644358c2f047a35b276ec0d72199073e0e78d729c431b1c1e38edc839f073c6174d9d8b6e36726bbc4112771073e0e78d6d87d635a26b2c7cb270923ee23486230b6e15040b986112a2e072c3c5887710fa24d497c87b92a56520a0e7c86b047e08dc5838cb1185e068447d81cf1aee35944358c2f046e32c40f781a1047e2c1c2e285b70112388428694751ad9359661781c510d6106403f816902e24d7c3d48d649c432c1c04485b7034235bc93c95a92cde241635d93c8839f21ac482823f046e) (q (ReplayFast.packedGroup 6 0x29c44e0860930a618e44a2993d277a2634ca189b9154a462452549f38b92129a4dcc6090c7225149de905914d12636c2981fd0c5e17340d990a10f7206cc012801f023608ac1fb9533150d0f9680c8a791382005c01280f313c2101c80c8609002e00a42d98633128e244c97283e5032629fc4c69875141205cc06a90d8931b26dc4c696a914a92636255898c936f5aa44fb498d81ae5934c2f43e5880e40642df98e507ca16fc21c8665004a1ea421396c727b50f9621c80170cd200a40c8834528aa3ea21c1ca8507ca270453c8a8507ca18c44db8383137227cc4fa991b144e285ca23992d0cbe007c2908abf231e26341fb819d035a2a943e58285073d289e1f2838313ea007c012811914f2040c91f8f4b07fe3e9453449f58706287a4f9d399048d26e653c83831042007c1f280250232450a410c103143d0e0e1f28a79004a007c0d98383088f046ca984383b2262a1cc8990190c62646c31c8945277a18bc2e681b321421ee4c7284390ffa208440f83f70e7661ec51380fd0a420e0c22393b5140a2aac7fb818d0a870fc45464447802e00a4012801f088d0e0e00b8029004a007c1c1844794020fac54c43838b4e15043fe8631323618e44a293bd103e1cfc39e8821123a25242e6862308624ed44dc8aa708d2555449a84b1070606a40d784472076489c0b49460888f1114223883d2a4224e42a149b793c22a144db83e5003e27cc012993b14f263fc1f289f3002e00a40c9801f014e00944fa8a9b14022a7c044991c93eb16cc318991b0c6e25249fa89450c46005c0148025003e06944fa8a0b140e15042349853126a1f0c50b49f5834a16cc311989913ea05cc55c8a8f08d20224c2998f90f863bc449a49f5834a5eaca048a42936f2a144f985b30c62172429098e5323618dc4a493f5136e37440d297ab149126de2d98a79150a18c44f985c931ca27d4c8d8637128e4b944a293bd07ca09249cc841931fe082c51490290e7616cc21880170052009400f87fd2b0a2884b6987c10f7e28044db8a9f080212bcc2f87992f0128a65668a17154a05ccca64a279ba22b4c9da8aae93eb27cc2e498e50a4216cc31880170052009400f991b31fe18dc0c9894927ea288c5138a01312e27d2513c173153e625c5234a2394f2614cb3c8fd722dd286639d8a8293e70f943188a79002e00a4012801f0232646cc7f8243032628642e48521144627cc5168173144e3d3c3e398f1314d288e0819142943316cc31b8945023e005c01481930c62090c00f80a71432068493c898d03de281a50cca2913e628b40448a1894431cec3e1881e943305cc83d43e593fe288c50c81b70b9a1f2c32f83e5080a08e4af78ebd073d0f9651187cb14323e940db80170cbe195c00f8285073a0cdc1398a2114820f9451c4a219e32055477a4a1994f218c4ca7991b143227fc31c894725ca251400b802931fe064c5118a21150d28be2978a829443288439d852915052886bef97ff041a29fc4f085a730be2e6c3c583592836298a50cc63120b6653cc8d8a2314f2005c01489f3144228644eb98ff145a064c0b98529144f28c453c86650cbe1d2cc838a2e9433148ca848a2900fa28642d79405129214a44788a2f0d92520a510d05b1446289c82d89f31446005c014823913ae63fc2d98a2d03260fc40b9952514421e2ca0d4a278c62289c12286438c863e92511d94f0c62005c0148025003e646c5119951142e28041ff87c30ffa36342d79946b2a3288c0f7994f150e4fb45344a238c62646cca7905b14f2005c0148025003e28c451187c332a214a451759518e7656144d793d9280a148c51458ff8872005c01485bf0c3a4f6cc7f8ff78c3a3ea2108c1ef294e0844a87819d1fee278aca7c80b0cca197caeb85290e9d652e11c842ca0b729e482d9853276229a4ca489ff32962ad480c89f1152e6536a3f8a4ab2971f0c3fe8a71080e40644f0887f128a4ef440f8fad30c62a0aca4c3eb13fd651e2918a06a0b7199432f852920b61f1c3a793e4a0b714a4119822d0c62646c53c86650cbe1d2cca389e5156a2abc31c85b30ffa1cec4a296d320b65ffc2798143120651b454c5947b28a18c4116991b002e00a4012801f0ffa0fac4ea8a110c7216cc39d96d3128a416cbff84f30286240ca368a00b28b0fac50b59438c72278c4f89941928a64fe9de9058952f05c4c7c8a96b13f07f4a9f54478c1607bc08194472fce627ac9ec025003e64ee08d946cb27308fcb3458df878e637ac9bc793047a4822c9aca0d163e2ae4044960eb26764cc36286cb149164ce55e86c7148564c63c98accb25f1e4c565592d9f5a2b4ac95c9cf0a5a2b3aa13c0f3284d64a611a85272cd23e22c93c10322c1649630e8fe09f2b152421d85c11f29648e0b99132b2433c748188fe6b23f046c115591d82e641fac7cc43902d205ccc7c8acca1e32c24b3c4fbf9f7e43c2c8dc6090c2e283ac8cc2a9052e4912863c103218d62fe50b84c114f2199432f86570e961ca4c5f8a10adfb5bf455349978e76265ac8bcaa9047e272ac8ac439002e009456985310a4a14acb3489d1158e03cc7c480d721c9644e0d98ff6b223005c0148025003e280450589bd1412281c0d283ab0b5a50ac044844110fa643e97c8bdcb21b149428f8abcb217272c29289ceb21311a4c7081d1090e19d41e095529617) (ReplayFast.packedGroup 6 0x4640fa8439088614942958aa71f22455210bd949150a07d410b8a048887206c53c86650cbe2abc3a5873b22bd085e21c8fe70f52150a10aca8503ea020c53c8025003e619cc118119320208545068b1f13d607bc0d082170a4a147c565964f1571085e0818a0d002e00940798edd1581085654281f53046619c40d8a79042e27544de85ad0206110c50482150e7628442959905140d08563068a790956040c0d097e72a0a24444938895317e0854b0e83f7136d110e4de89d5003e020c0128119103607d453c80170cca197c292851f0e96284450380a70e76022483b421783ea2a1410b98671381085e00b81f5150a608c01499010326007c041802530ce046453c8103042e03cc76e8103324627a210bca79020607bc40d81f5150a199432f85250a3e1d2c22189ef13ce593c2d48217033a63f44f14443820616b40b992cd22621cecc8644318b5a184444692e5320658021f2ca190a4a29da109ca850cca197c3e3874f200908460f782128107020c1088a8087070b348e74211870608445428a79002e00a42e298e507ca08c4c8081930886111c218848509ee614c56944f78b8a639453c8017004a149429580f33222614c21c8ac71f122a5c7da4485b0a627c2218c5c531ca08c422399010872005c012843113aa27bc4f585250a5603cc4f4893713cd10c6c8085c531ca12145088525086112162e298e5088e005c0149901032610e401284851ba22a7c292852b02e603cc54e94f9153512162e298e5088e64041d581a509ee121456544f7834a0eac3e199010c46005c012801f0a4a14ac07980a709ee2b0475b8ab889ef06941d58485a85264fc43b4447b202271458f89bb137a273cc8583ab034a14ac98889c888872a141f2823132021714c728383042229e4332865f0eae614c3a599450e76110c4e28b1f137626f41fd87c307560694acc882488871cec00b82310052064c8cd89e109ee280c0b98a9e87cb0e0c1088a8507ca110c3ab9945093a17b47e544438b8a0f9432098e514f2111cc29991508850f9640d83e50b8a639453c86650cbe111c24287570e960c4400b801f308214cc28f80a70e760c4421c91f1211215bc4f189e707f6120c81494bc8adf022427b8a9a8a6727a454e84f7875651e2242c49d07d6110e30d861914222754218c52b32210f961f589bc87070844542838307ca110c22389e50862005c0148a0532022aac0c981731445110e4e38a790b8a639454c80170052009411889e53202064c50281a5155605cc221851f01e62aa406b90d8888727944e385c52df910c621c8017004a007c292852b01e60f944e38aa9154e281406b843104622794c8080a701123e448354431938e2aa406b84392cd23e4487243e5804a007c08d989e8707020c556840707065aa40418a0f150a4e64568901913da08444e68a79002e1994014865f159e1d2c39d844307ca035c2188ac28887283c80c89ed002e00a401280f3086363fc564819302e6466a1f2c083141e27b45428017005214e4c7f8ac9032605cc86b43838106283c542939915a2101c80c8211139a29e400b8665004a197c52b80f101aa0e0cab483e5159e1d2c5d043e58b4206742c78083141e27b44e68a8514f24f0c55d80890a6a23ecc7f8ac8870761cc108c083150a6524540852704220e0c4c686570cca149c298872914f210e432f90370e962b4c29699291f5a1c4c9504383958e40dc55442118a4e14c453c86650cbe206c3a58a770a62195c33285270e522864c5e8a8283eb2a04041ca85010607d4c298a8683eb0e0c1f2808314ee29e430384ab03ea10c43e197090f8607d430386230e76110c2d981a50c6e36344a285db126a11a41084443842216bc3038637128a247480080fd309a2782218c10714d107d608383f7086229a41fd81f48863181cafb938713c203f42d98637128a2474bff90010e7608465178a7483eb08cc5384107a762050ca364083870629dc542838307ca020c5418443143e048c9cc87c714f259e4bc4882d07ee1c4c30384ab086218e4b388945128e047c4898211099629c44da8a6900760fa463492c1020e04140fa976a88872a0c332865f0e962a1c53c873b0c6229e421c843b0ade481c9528155029e14cc89685c909925c4c2534083943e29e4542838307ca20842b889b91452020c543838307ca14bc2218ab71536181ca064443adb22514a1b8a68810728a429787570c8629c40d08083158e2afc5258607011a0f04a7e4083834216cc218873f0e7a0ff43b5863b2fae5f544a28947129226bc2be85e3122623c4aac8107020a13dc27a85d503ea1efc5138a45148626cc4fa9909010654842218484944f0f040e8808d14e9190e538864313c126e69cc852f14ea16bc53b9685128a047c4dc8323150e27fc4f092bd3296101453449b9864606844ff96432c1515c62b88cbf14ed208653b8a790e6a32fc2b8c52f14e90f961c18a8514f227041f289b91042289c39a8a790ae21f1cac683f7274628aca8295c92e3d15c639a8a7928ee28ac51887fd0ae1289e5138a8714531f1c8024a2790421ff450f971f252e251448e8a772c0a29a46cf8a748ae3181c25596d1307e207c4a285710c6d27de4a8886902590f96542838307c927d6aa986750ce2132a1f2c3e5137318c429c498db0a62ad2223c1b3004a007c22343e587ca))) (q (ReplayFast.packedGroup 6 0x111cc77856f153e4fb4c3f8acc8adf020c02089ff14f264dc223c4391fce005c01481930ade279c2238ab902e62e8c8b8823f139115be21c8fe70ade16942ea85250ae11756824992f0d8a1e4c56089eb0342149cc588b1e8b4b10642ea85db0a4a16922edc01708723f9c014819313d205cc5d1991722e1169600b84391fce00a40c987d92eae16944f781a102e654648c984832329175621c8fe70fb22b042928acb2eae169636292ac8adf11a421c8fe72092188c2b785a513d60fc4c9a8a8f047e52c47cb8a9f0a621ef41d982151546262411445a5802e10e47f3802903261104b0191f32326035c11f8173137515be3c984c10fb2199432b89eb326a08fc2988729325e5d5ca264533958a1cec56344f7939627a49668ab6843b553c51b421794d22e7c54340418082287c012801f042e4ec42d2946c842f287c0fe8025003e14cc2ea84f70106287c10b856f043a279454c8a050f7a0ecca399669155514ce2998a790106287c10b856f043a1684296967927ca3f5c3ec9757326647e2299c5310106287c10b81fd0ade087427b8525004a007c29585330bab046ca9f4533802e007c053802501e627945548a05138e4eac55344f78106287c10b856f033a08742ea84190fb210e400b86690052195c8fa9669032613dc3d691732412154c29989ea8bab287c2b785cf8b42563a10ec5a1033a08dc10e85cf2b1a17541f589d48bab10e41e2853309ee2a9478e8fe70f7a53b2299c0170052009400f85330f760f9c1fd9059119e26aa2e7c2370872279454c8a050f7a0ecc8168aab1e3a53b47f3456f943e009400f856f082a507cab485a5846a046a2b7ca1f042e18bc04187d92eb216942e185bb329215bca008a9513ca2a645558ab507ee35fa2b7c235046e271c4f28a9915562a9c5028089034a546210bca1f0c5e020c3ec81b3042e01042e394db2eb101060208a80842f085c50f44e9924226acab64041943e121480c8040842b1ef40d289348083010404185b10c6218bc3ec8a79004a007c20398d3046613a42e7863b128a25249fa811b28da55a42b78215033a16842ea808331ee64c22eac4690b62188c3dd89350a8229fa2b7c4e931a608cc041856f0bb61752274d8d30466009400f993b31a608cc203804101061f6421c8025003e046cab4858f1042178c2748566904318c441044e9b1a608cc20381fd008218c431780830872278427493db1043187429a44e98f1613a23b5d3db06d6159a1f2c36506ce15b2020c0830082101c11995f72802163c1f287d90cbe195c3718603864658ca2b8c79315810f9621c843b027e129a020c57100821e2c04185b114f210e400b8029004a007cc9e876b0b7a4f7c2b593db02d2180c31b89471292244c49f93f510420f945008a9d0956035cb2648218b6207344e2476b8ae2010400b8029004a007c3b58a0b010616c431d894927ea64f421c8a0307664a4c0e6476bb27a15c4020808310fe25249fa876b163e56ec4e2476b8c1664f40418793153e462452345718082020c2d88a79137615c43c989ea8c87154c86c45718f164f7c4ea89e90c1212acb4280d7128e204c6d6404181061f642b885bd0bc627842de840703fa10e43328025008257dcc39876b1042190c2b3482186d2568c65c476b8872199401293db0c875974ad182be8083020c2de840703fa16c43178a790872005c0148025003e08ccc9e804109d2539c2b380f30c06515431b8367128e2524489893f258628044e28a9d0956035cc3a967109a2294c6e8870b063e0c0a274c7d902d20da41ee880b2eb206742748a032e46285a274d5ab12fe0f1c51d40418b7a153c23d85b10872005c0148025003e4f7c2b593db01e617b430184e90c6e251c4a48913127e4b0c50089c5153a615406b911922020f1c02045e38872005c01481912ebe15aa2b8c08313c215c411985db327a17522edc0830b62150c95f8949327a24fc9618a028ae316c49d885710bab2a7cad58a0c8ae318142a18a030f7a0ecc660456f810627ac2d88233257e252449f993d0add01fe1f9807e8adf278ca7189d88a8705cca92453387d6280227bcab5159a285cab889f0890b652453844478f262ae2221d87b2bed0f96961899d0399085e20a81fd004a007c0d99843323d085655c8a07153656ec4f34213866e59120fac6650cbe1d3cb5840838106287c54281f514f2652410a8217156a1f1cc349005042663ac1fb87350a5606742988a05154e4e7c4e34217842a07d45428a792732285c0f783e5042e14942958ac7157e11a4a9c853113a1085e10a8a85273207d410b83e5833a06b4c7e8aa4842f2a149cc821503ea285c0418a79002e00a4012801f042e619cc11811913a227c4c808103152e064c899421795a610e433286570c32186c56387290e2645dc4e8823f0a5a3e248f7421583ea085431e81f5042a005c012861b042e03cc00f80830232206c53c844307ca270486389fe888729e4221913f02062702221c6650cbe1d5210bc1f5042e206c53c86650cbe08fc298874b1432481a10bd94903ea085430c8aab140a07bc53c86230ffa186c55484ab144a26a448f8217155e14c422142178e7653c42bf9584842b0854ca481f514f2085c5558447304e14c4296852713ca2abc5028aa71e422aa2223c215042e110e53c9949138e040c00f8083004a) (q (ReplayFast.packedGroup 6 0x27040798a750dc2035c3629124890b2a0c38986570cca130439480d3008210e400b80252cd229fc28d851313fe03cc4e08a7501ae110489042278082034c2898a75136e270400f8017044e278405380890082143453b89c1002e009420ec9ff01e65342113c0d3136e01042868a771382007c01289b9022e005c118942713fd034e0208a8101a6089c538841d13722a1c07e81110a2e287c53a857d1c4510761138a7101a6195c3328a831502010421e843b090a287c08885170a1229d439a851113ce16bcb6c8a770e5225244a593f512ee1d843b281fd309a10544f1822b13c215ec241819d083a0742242c0d3008212142888a76890b2a0c54080d3044e29c42428a752db2252c4bb8945023e010421e843b0e2621bc28487350ec21b2451b49e38e2610e4951486f808203f42818c692f1229a2242c5170081089e06980410a2e089c50f80d31502010453a85af090a26e454381450286144453b8607106229a4334c4050855121606980410a2229d406986570cca2a0c020843d087629dc39484850e2614240a19202890b1cd45418a8114ee524c4a589770e265f0c4f1422781a601040888233080e57da069c9e90a7a1214437865f0cae19945418a81138227a453a96d9129625dc4a493f5127e19a407e82270e9a034c54286e10d8a279411791fc93cb29d44f094bf146d034e54089c114ea5b644a8886913fe25249fa88f1128e4b9400b8029003e034c80c89e1014e63fc0448a7f032605cc4de907d0eba502a069c1312ef601f406989e0844f121411389e3a7322a12113c86f090a197c32b8a8313822a044f48a752db225244a589770cd21f643708a75150218244e0822713ca407a113c0fd080e2a044e08a752db225444348041087210f43858503044e1d6c097977b019e278427685ef20a1089e1138a748cd329d45418041087a10ec28489b90e6a4e6454297c30876010421e85090e6a4fd4478893f14ea2a0c32f86570fb219a2437c65f0cae2a0c54089c1090a27a453a96d9129625dc4a493f511e224fc020843d0876009400f81170a1226e429e873513c64e6454286698dc21b143b3866910de64944f04669950a1b14334865714fe1eb43c99551025245624f1c43b008210f400f8025022e278c28449e9950627044f28a81138201044f480fd13fe646c4f597f693d32a0454180410a1629dc2e8894b12ee27a24f5c0d70a1629da4f4c041087a10ec284850b0e6a54bc53b49e7808214742888a830e2629da437c5b900821c4c53b850b0c3a21bc53a49e38e6a2704540860913c6252c4bb876513cb0c3c51b49e38c722a022bdc439253a010428b8a75090642f40aa91e8827702ec09d850330f9099601c826489e315ec278417f806e05fa4ecc60b2a81150e2d38542839b16e40e649d58b6e4b324e8c6072311273e0db9876859316b4c364005859200124e6c2ef2675272e1a98f3e939301f487c49bd8b5a617a4ddc67d26ad26e67ed8040936f146c02049b585e63d8a383c2f91ed5032e0658706933f18744cf49b38a3a010221bc6132ca1017e21b805e933b0694b73498dab2e4c7a4c4c5ab2bfd26163dd935492ff181c7d849378b7256e247dc60d15b10ee61dc8bc4919f1864bb844ff903e50cc27f48218f921abc7fe47d7a3aa479c14891b88ea758f4a02474b979a05cc62b46f18de202d447988ad05711d26915829b241d114622a84510c3d116630e84588bc71d2494145378a6e3f8c29d45db8cfa26122eac5d50bb61d4c15582a92149176e2ea90a324820ab492345d58baa176c1498295216d176e2ea90ab053649b22eac29105320a5c85645a58baa1694b048291053248822eac5d531460a7415292428bab483c90682ab24211696144828f3195160685d828d246115c63298ade8a6747fc299875b0eba47da299d1cf0eb2473227bc65529e907d6a0f85a127c9034e2e6822f2b8d020e30880d302ee0822020d94914e227fc27b80830a6601044ff81ef27da2a1a041c44703ea2a840418533042e0102299c533008229e4b58873528ee2704b58840921e114ce0fa8a8089ef0fc45314447880a197c00f8337050a0e5a0fac0830fb219a432b84470f5a64e4334865701061f6422384390f5a3c740b498ed0f1601044ff8a7909ee07d44ff80410c6207bc0418a790a66147c2b889c9139e27442da86c509d21eecaee45718b0215bc4f785711579160655f89f10ae316d4966456f8206601c27e858124f114ce4ff804103de020c53c85370ade06842b89279317222542998ac7136255ba2b8c6233256272c4e886172b0113de21c8f1d02d21494295856f0b7213dcc5c89c08adf07bc4dd97d113d1111e53c8083008227fc223856f003e082c012852b0a5a046432b87930ae25ac428f96e3324e273c9f989ca8ae315c40418a79008227fc223856f0f26007c10580250fb214ac29681190b8618a433286690cbe195c3eb874b314e08f428f9141240a14cc394810324021c4c4e74571810629e402089ff088e15bc3c9801f04160094295852d023210e47f386650cbe4de4c77874b0ae227445d189f08ae31e4c2b889bb1256273a2b8c1031746457439d89ee8adf14ac29684391fce07bc5658b1f0ade2a7c9bc98ef159a27ac27e970e8adf14ac2968b1f159606b48bb851f1581111e21c8fe7008227fc0f7808314f2) (ReplayFast.packedGroup 6 0x3fbc12b85490a9a0bbc13382bb0056016432380691836081c7b28f691d7e107c3af8671025600bc18d88bd12c220dc42686cd04fa0ecc0474647862e3cac7b286471ed1024614882ab1fa100ce0038fef0e06095c18280cf089a0b041ba83030aa20cd434c86b30b4a0db40038fef068e0cdc1e5803301223d447d18fb3040e1a861be8c1c8067225c44e932511b61e7401986a11eb91e767a986a1883e081c1fa4647824e1d7c99045e59ed213247b0444d800e3fbc3818257060a0db41ba833712b6154416c844c8aa3152c2a49628889b169468b40079ee2001c18280cf05620bec3504007819e40940af8259000e0ac4182854b0a92151c1b3844d04d20bfc37b89e50cda1acc1038551208e3f441488c250aa640cc26f95cc8aa3161c2c987f5055638b4615444d82be0d9c16385470b26161c1038c3320be1fcc3c98c34856700e401b8f5082bf1134808400b852a306a003c2b10bf217dc1f085e5058e02d42a38367000e3d6c80e9021006e081c33f88b510b2038c2608a072b9a4052003c551000e3db47ec82070522306a003c5510bca107c1b382c7016a0ac42a3867f116a22b442c88b90016057c7a98fdd1fa200dc10380070566038a0afc2c70bca107c05a867f115a22e400588b1106e1e7413382b1068e0a4405c8af12e0e048c02c88d51eca191c0af479d9ee21a8616393408bcb0b1c1588305019e0bec2f293411ea117962a88347058e00e41028897012209741448fc8840b0b1c05a82048aa311342a8841f1eb6402c20f901d040e00dc20f82c7016a0ac418280cf0a8e19fc45a885901c613042f283672b9a408450390148bcb0bec6174551858e02d42a886af0bca3db47b2867f115a22e40058f5a8bcb0d1c46a4551868e23542268f590a7f0cdc141444d8bee17e4158832d07c10cd62a585492c410ace4fa8fcc849f0a547dc4205915a0aca048c039053a0972005c2ab1d99001e226843f019e1a247f785f50a8e17a418282c7000e13b40058ee5099202441388d9900a2154c75f4091819e0bfa005c0cf1fde0b1c18282ff019e17a421f85f509da151c1388d1700a20aa47ad89e92035001e12989e51fde0b1c226867d007610cc05a83470d12093c2a585490a8e1534437800b1dae3d6c80e812b00a20d9437a867f04e2402c4588781118a21344ab83350d32001cb2586e508f602440c9400b889a3fbc163825313ca21bc05a800b02be04ac10283651eda107c57842058bf217dc1f0415f8bf217dcb808ebe8017094c4f282c70cfa00ec05a83470d12152c2a4853f05520a4475a8ee91d7e3b2c37a867f00a20d94357841f116222dc45982711daa592c37188c52612260c46d87810dca1f641fa833500161e7423d8815102208140af86a30d42154422484c50bc921be3c585530b0e16540b481e7058e02d41a3854706e2081c9a28c2516ce21bc76b901d025619fc98c968690df151c154886f05220ebc765839318b9281e2a98547040e310a226c44d0f16164c2c387770fe65172502c123024e02a40348f2a940717e42fb9700889b3cec1608fef089a204c2fc85f72e023da2226d0570aa61bc422649ff8fee1eca4fac4c12b9927c6148837b1a7127be09e971a93db151c2a685950b0e5f2a4f5c5470a9a39e24f2c6a913c927a62a984c91b31279e62981731c6927962a585490d06587a4f1c76f13c31bdc3a749c1ad6a0a124dbc05b0252024a4c5c04b2e6d02ee02185490a9a02ecaa3494f929e3ef41688fa6929f0b841658fe89123151c2a697ba90df3d740e38eda8e9b3d5c0e38ed08dc31b8417282d1220d1b8688882cf24ad199698b95a127b5195e1e08d36822f1944329874c803f007c01281168afb3d1410f81410846091c28c832a8af716a4a204485927e4fd4a5f443d8036008408b443b93160d5c1aa835922f110763e587c7082d089e1e98fba843b4344886421783fa585a069c45d2bf25d92053c22715021074542860901a6010428a8a75042e2a1c053821d14e1085e21d8041087a034c3a2850901fa143c53b841d150a089c54085b10c1218dc4a888690a3a270410b965313fd085e06980410a2a29d42878a77083a2a141138a810b62182431b894725ca075453f8949127e14744e0821700fa02244f081b31f2a253c53494a914c5029e06980410a3a27040538217883a2a141138a810082034c2878a770c0e147428a8a75087a10ec012801f143e045c28494050e6a1d143ba8945150e085c44886c314e110760698041083a2a1c3a28a28883b089c540804101a6143c53b851514ea16bc28e843d0876009400f9685128a1214538841d143e045ca1b850914d21dd4361441d81a6010428e89c1014f145453a850f14ee005c012801f203227840538089083912161138a8101a6010428a8a750b5e143c53b9685128a4ef428e89c10c5610e400b801f20b229a47d289e1014e02242428a1f037e63ec53f8441217d1216020843d0876009400f820b1122045cb6f422781a6146402041d58f265e32069c04101a607542868a7683ab15ec54187130cae19942608729090a089c06980410872005c00f87c731d6197c53a857d14fe3c7428d81d51382278405380892185197e28980408afb2a0c38986570cca130439484392c0d15ee5428a830e26195c33284c10e52034c0208017004a197c4ff851b0a26)))) (q (q (ReplayFast.packedGroup 6 0x28b48ef828b234d28b61478299234928ae36494c8944f10a42048429080a34b421484071dd5288eb1c92ba943f468495d4a19ac4a285e0db98c4942306dca8492e90dd127a64f48396941f508cbc4833713d31acc4f44a0d831a0782505d37d1d79282645b89aa93ef281450489f71606004cb724a09940a611cc0f86552e9627d2503d669033128165038349140a0d541ac91a32b424762503d1d7286a0d3c1a891692b424792502d1d706ae459a4fbcb032de60d6a4fac9f506c20d648d249f5a3ca0d548d649e985060a143e997f4933b195413949839016547a4b6c239013a0782454c1b52f6920ee4059394907318742df93da818708bc0d980c32a1915660bc8558871f1ef4ad583b3108205ac3c1805b107220f441d88a9049b272c126838e8e83202c3a04961880a08e421447b18f625ddc904495b929224fc4a392e50b5e155424187de91bb1f2ca5748db87f636a246ac9f7257d234e2a98818918f03f44ec485f90be219408f894b313a083a45fc1692f9922ee9de93d9309522de9fa899d116b05a40e648b3857e589c1008600916330741e18c60913f216497f889e914702f49bb489f87820ea45ec40c78b26031a44ec7b90afe54b2243c5b711e24fd4ace8486842f105410b489b86ce5bca44cc75911a5225e33c803b089121be3ac957490bb031408d485990b22e3497f8b9490b3216469c83b31a9d21661d592ff1a7d088614d802f114501c62d180710441213634486e2902b377c1f58c448f3b1eac9f047899b5e2fd42d385ad17f91b3671e8d3517911a9eb938e048d3357d4007846a8c8f59bc93c421fab42087a2f2c0112acd0e860db9331074115269be83a0889b16fc16b87a50fdd0fd62d8879526c257ca19ac40d1e210c6e96b881884fb09f4a0743178b1e09f4a4042d78d0e1a149ed42b3802602a213ec6850fed09762e09362843f229c349977e82bb3f1ca99409186b20d5c4b44033843e050c123400b8b2616541cd400780160d1c01980910566057413e80071fde17dc2c9882704ba227c42c889d11b6225c4408f71040e4d447a483f50832106c7ce902f043e105c1e58377118e404213ec0911f85057604882d71f85024604880330016001c7f782d91a2e0bbc0ae8f65207e081c821827c82bb002c019809102ba001c7f782d91a2e0bbc18b827d040e3db47b4831b0d3619c40309573267109f6182827c8637151c7b68f691ec21a6cae68875098211ecaba4317860a1d7c827415d85b2057213ec77f185105760198d1704d21f64048854b0a8e1eb418b8f651ede1f747ad40b9817240fa085cf6920a6154c81a40b9a0a61f7480d409181720244127803302161794103903d0a8e309422084a51841042e79d82c1008e033c2f480910bea093c27680330016308c1038f6d1ed23d847a6867900c200ec4b5896d26122164224847b140a2c0406f813d01663caa05cc0cf0bd202442fa824f09da00cc05c8ebf1dbe3b9410384c9184502e6048824f017240f4264905681730b6406785e9012217d412784ed0066002c61182071eda3da405c8f610cf2018205cc02f0256259c4b6932510b202e406f8f5301661abc9948f2a8123001c7f782ef00660b6468b40338016001c7f785910b2600cc0ae8293012209f408582ef0d723cec779427d82ba0a247e1409185b205741498289060a033c2fa85470bd209f47a880911d8e3ef4b6e84ed1f6e13241818c3084fb057414a8291019e17d42f48f5b2036405c103824f09da0c6c80a415d80663f7a030c75b0dde132438d403380660184357815d1f720aac7d7415d853a0a8480b406180663af40308ec705523eba030c29d053e3b5a019c0071fde0184085803304ae033c2fa85e9040e0574bdf827d1dca3b5c1558ee1049e13b476f831b899230fa13ec5490a9a011c82a42779026411a0aec10b05520ab413b820705b200dc1b3900b202e09440ae88af049e3ce413e901484ef09dc810427d8166016c9a8843325f509de409901a849f151c24c88748217095c2a585490dfa1a3c33640618d5e018415482ad202d018635780611dc20aac76b4061800e3fbc328804704e215242a6825700da0aec015403380661abc7b282ab1eb500ce75e8ebf05523d6a005cf71000e3fbc12b800b00664c0c18280cf060601844f282071fbe306c048c289049d0186359833506e900ce10380610066002c0038fef060a033c04883030899024612b89e506ea0cd43598fa305423f42019c2d900160acc01983471e724d4442b889b2dee3eba030c0071fde002c15982d904ae1c0c03082d91e624d4442b883701223ee4084c2952c6d02464f285511f7a204c7e040618e6a0d1c144825d112e227c44c932510ba216445d8f490166049c030971126a2037c99f82770212042c35392c50956562427c408f852a5e14b1b400b800e3fbc12b8703011e00cc80b8f5b0a96152416c8207185e09a433686b300163f22019c2d90065023e2a585490d521a2433640338066001c7f7870304ae152c2a4808f0d6619b4349941b0f11023e01980071fde1c0c12b854b0a92023c33682690d12024468b408f8066001c7f78257068e15242a686a90122023c7a98fd10f3a107c103803711ba236c42c88bf26a23cd4062930305de099c7ea802b0ebe01a418d812b1d95023e35480910d3200cc68b8091000e) (q (ReplayFast.packedGroup 6 0x3412114c34115a605c411483a18a4a147c7f2861b2e7a3aac7578d091d2a1ff49d8989f1cc203f43e1850d15b23a92114c34115a605c4292851f0c365cf41d082292802627c0ce80fd0a4e2c7c28684e9198641243fe84ff17d23a4c729973b144d13fe31284ff17ee3a8c6e8846907664f5c7bf887689ff2b645f9962d1cb913a6756890517f508a6661851f16fe341c6858cf919ce08a449f84e90a1a34121d0c34115a66244668434195a605c4292851f1fca186cb9e89370a4e2c7c2868341191a323c6488c75190e2bc43fe87bb020613fa1a0cb1f0682279c5d081ef074207bc4ba8dd10ade39721d0c5b51986398c75381ad0c8d0d062e38629205606dc20295ef008a28640cc973706820e84bfd8396926f2b4c0b885250a3e3f9430d973d159e2d9c6468c8f192231d42dc86c50f762bc4ab789ab127e24dc42087df189e31743c594b095e31cec2868c86959f2b4c0b88fe51c0a2b4c0b8861b2e7a2bc45678af115a605c430d973d1986068428f89e729c2381c4ba8d3a95e32ee40f78ad302e2149428f861b2e7a149c58f850d15e23a4c74b856f1d212bc654f8b1f080a4f4419b842528464c4c1b6816913aa37e2567cba317a9279e74b89751ca505c6569852502e12416731962d1d2d05c6569823f163e08f426080d515e205c45b38acf191a323c9cc85c50a3e14346488c75190e1ff439d81033166241427f417195e22b4c11f8b1f046e08f45818bf71a0e3aac9cc851f0a1a3ab47498ea312ea27546e8816902e2557c4f34b0395a608dc6688af115a62c0c11e8b5b17f22f549cc8ba392ea2fea5adc1ef047e2c7c0d08b5b0a3e143470389751ca6593c72e4ba19d5e25d47304b5b834208fc58f93990812202c414851f0f723a5428685b70c8e3a92581cad3047a2ee40f7823f163e0684581851f0a1a379cb278df896074de47034b0183de2ab65568e0695e32b4c11b8cd11c0608f45dc81a10b7208fc58f851f0a1a5ce45708de72b5237e250cc40514312b7e917842895b31cec27f4ad389822b4606a8e00959f322c11b8c10959b17343fa8acb83ce0c4c1cf4ac98c1618e2563c26713312b163dd978e81ab03546214ac1845a4ec2557c40d30d1035606a86a695571a2434987f4942f37347028b9f1c0d111eb4c8105974e29c206acdef020a40646688aaf15561014acb81b7153e0cdc0cf9625284651a400583d90736285c46c937d0f9e08e4109844702d2076c58f86311c0a16c496c80cf01aa35c415e866d04d21c9c1b783030d0a1a4418f84a72f812abec1b8aab955e2ad45558ac11b992b0e3b488130fbd2b063058e07157a2c7c55f8e050b6225944a4893f1c0658346924abfad621cd43a294771bf12af655b8abb9c0a380c9a78d24957338141fa8dba956f1024c504aafa0322abc6684ab5a0323342557c1ef155b4fb46e64aab94fa40646688aa98c1607bc553cd8f04fd041662181050d4d2a8e9a585832f1d04160828405154606fca3686b5153d2a963288d8b0fe12a8e08284050c6210a421383f315435ae41214a9f87e236ea54ecd7d085104166f78105153920be3e3882e953b310c353c3eb1bb904166e6810518850e3e284859f2ad104165dc81050d4e0e3c43f894927ea24fc4a288cd0b6629f470287bd10823494b06898f153e3ab253ed3991c0d29ee27083028d4f21fc4a293bd0c161ff41c78e03144237e42858de725c234921c7c87f12924fd42039863163e625c6924105977221fc4a493f5127e251446681a50b662a743538aa12a86380c7038a7b14fa4e6470287bd076608a4b358de702de0e3c28581051bf12a863058d071a164e64684934f194d1a9e43f894927ea24fc4a288cd034a16cc55095431c0e29ec53e850f273237e470286a7020a59ac0b7838e95434fd449f8d0b2732342465394bf312e33e42918b1e953f0cb410b4a9b953a2a6c6734a9dafa6334254dcd8f294d173e2e7941e818f202c063476b9b121e0a063c1fd0c5e1054ac780c725a119963b5866495331ba4516428f851e428a54bc30305f65e64b974a8f8196089a3b5d3170ed5240e274873b08d257c22ecd5b10bb2240a546c73b0ffa184c38984ab307e24444cd97688ccb59ec33296f326e52a1e30d9464950b138478e4a83809a60221dbc3b70cad29fe14485a4876f0ee41db83b51729195e1dc8bcb0cae38a2399d20321da471439991f49497017434f953c853b0a7491c909f055a48922c5c58b0b1a1ae2370c6e114964962110c483044129de2f783e0851329dc14e8eef14f249c4144924e94f30a2cc6a4a77a46248941548291213e3bbc90a4a75853a48c491282a9213d0a7653a90bb053a42ca53ac2a31b4529c6b678dab058a4892534ca6914e20b1416d921a94e3488c168921694d30b5417094ca94c70cf499e4a57857e0044138457b8c1a15ea52ac015004e064caad4a5394aa294c8c14a55a4ce294e1ab83492301292e16791148dc30b1416c910a83bb1b8416282db05b244220ebc1dd2e6e075a524c441099d291e16691c0885b102c2164a45aa4e2d6a521d28b0dcd0a7e52190f5053e41a2521c29d05524192520c021002603c251cc1a12dd123ee25588fa946f1944ab145e58bca058c9d44a31a7321024371932d0fa220b2508c6af1d7a28424e7c40d139d28b6516919d236528be1d78dd2945b) (ReplayFast.packedGroup 6 0x227a13ec7cb04f90d2e3e998a484bf0d2c12f43e390160f8a44bc4c9112d00b6406802c862f168418b4dab86ce5c32164c611059131ae03f8c6a9a0b170468244818b721202356c7cb0d5936a6b609844892b172c24a486b8cba60d2247c651091d166e2cd886a842b16e410a425f852e097a437c69b10dd296e52d93c9025263626d1c0bd2f5d367e0fe86190b7618a42a38337037e1044b6085490f4720343d14d258b72633a2a4cd250faa15226ccc12720f1363ea819920899b05a4bb984cc9b1718640634d8987aa180237dc18f08b106160c286fa9aff203c15e8708930f08b40d989869afb18ac3ea971c9ae33acc69dce6512ea343a69ad58f15422a9c3e8811125ea2692692d2f103d619b2685c19d039531d62e687a9031a630cc7a81e1286231d2684c709096e17ac9fc93e09a0f010431598fa99f30fc467c4cc38f52330a682c18b08b133ee1ec94a507bd33e670c89751c75339e1f88cc499a316bc5bd4cc3a902323265fc259295932e62a392c6994f16fc3d49850992365042e84c8d8f520634c7a98c32b9e5b2c3f84c8b8e8a575a63ad6cb0fe931a6978982e98a71f249f792f12a99115622a856a986b151cbcc93229867114c2b54c3181da043425c82bb25c513ee2d484fa95e32bc41b743c9866e4f441cb972500160af49be83c884f30af415d866d00561f5413c4c258312099c1b64bfb92ea373a5fcd3ef1ef12fde1f88ce097eb2b841cf4bf392ea2eba5eac0a700552f1639e873f12b92ee6a79854297473fd4ba49240974310641fd8cfb198d2b363e581b715992dfe570839c96b7021c68d4b03836a025c0f44b018b52022c36484412d4e52dc2464af1a92e0db2570c5a326fa60b256cc1cb01fa6332569c20702651d2e0bc874a959f1fcc97687f68d6f4d240db8337107e0e740158ebd05761adcc7183e0957f07044cc93492f6d2af63898dc8918316a44604ab984625392485c46912152ab6ac78aad154d2ade0df9012956b1844a14939d05912ab63e892f48283173c124814115412aa612485ce953f2a7c9f24aa7882a4b42550d58f153f10542d0956887c710540fe83e29537010c8ba80f294fb135c271860094330bf454182fe942f18b4bf98fa51301274632e89d0941f4fa4aeb49e782f255ea4e8c6630e9d104e2098a0e92db188c2dc93d708d221dc48e966d042923ae1fd88ea8e331054221442d846a173a1d0c3eb02e3377403fcc4302e22ad403f42f7855a53320b8c42d00fe05c46f783a10e3218543ec81ef154e0bda1d0c1711bde01fc21683a112da2c7c38c81ef157e2ab24b6c07f02e237bc21683a10e322adc50b4719836e60dc4b08b1f01ae60540b48a9f080a0cdc235c2130f9e0e6a1d0ca9f00fe406466883a108d6274421643a1885a05c46f79399074211ae03f81711bde10b42358b1f0ba2254443480d7203210149e89423084e1c64aaf83052ea24c4c1748169026644ac881911b302a0a8c797446b80fe4064668896d02e201fc216846b13a32aa4703446b9bde11ac9cc8ab91b9925b64b0807e88d740646688239143218545548e07047228649cc8abd1b9910b6216846b00fe40645674919acfe0bf2235c07f30fe3802216d7f900fe08f4700442b831225b2112c7bb0e261ff4309891880ff310c5dc842d00fe05c46f7842b03fa101c11b989f044a14ac0de85310a322c7c06b846b2d3e2b84831442b80fe10b40b88def153614ac5508b1f01ae10ac18f8a7c88572a8403f842d153614ac0b89425085610144e889e6954301fc54d8aa1080a0c8ca128acf96023342550c07f2df62a6e216807f0a322a6a4f3c9e719f12a6e216823f163e05c46f78d25010e3344b078df894fb03dc5708aa09357003cc2c407f9c0605c46f78a7d163e035c03f842d046e101c54a858f13561904215965d05d243b24d5cb1f1bde035c4d54a7d885a01fcc4f81452c6501fe03f8bb885ef29f4702407f9c0605c46f78a9b163e01fc21682f719a12aee15e8ec485ef06848bb8de70a2637e203fca9b02e211ec4e88acf085a01fc2e283f11c0e334423d89751b76373419b84050f9609f41cb94170fed01fe0b88def1536380c03f8b1f011211ec06b87131576101421380ad21860bdc8374acf953610b49cc9379272e1ee455d8d071d560684a708d5c95772c7c702962d1b9919a618e8668953710b455d823f0a361d449038e07153637e255dc42d047e1024405973d272e5ac42f787d10a364bd41ef4aa1815a418a54dc73b1c0527466f78b1f01ae0224876985b211926ae39780f72f0655e249bc31f2d4924163e396db1e6d01fe20c807e8e3337bc39780f70e3244aa481d12b05a2442a216c42d18851ad606b95908adf578c29c442d977205c46f78e0107e615bc21684071ae2619458f8dcd13a23492323c6a300bd15be2168a9f09d306fca3684070d6910b65dc84e9085a380454d8e0689ff17ec2fe83dc89d30fcc2028427154210a2216ce0127320fc4a27842d1c6e385cbbb95aa885b3804a2793991016102443f894927ea24fcb60842d2d6254ac3a280410e820fcc6e68e050d3a34944208783063e09a4b4d442d82e23804a2793991bde0e8630a8abb1b990d06119831d085908a61fb96a882e32b4c30d81712e7a147c29283410452171c80c83a11a0e342c67c850d0d8a18943dd87fd1206))) (q (ReplayFast.packedGroup 6 0x21fc4a58977128a4ef44c78b1d143e574c5db820706fa54da5adcb5b17822efc56485b10f762e244a4894b0d8e24fc4bb8ac296b7639c5ad4bb78fe2495435d941496b735dc5db4b1d96b6101c43f895110d225249fa85b314465a9c07e8dc92ad2394c685498f962e1f0c57c887f129625dc4a493f5128a23342d9947f02d2394c1b88b1d065a1c4c4c78768976f101c3058adb175e2f0456487c30ffa25144a38951277a244c4348a21103e2edc39a9043071e03f481d5043895212d4a168bb4a0771ad40988bb50a162eca819c649050206f4ab4502f8f161ea42a1807ea057169c2d98b6688ff15040b982c9126a11fc0e550299c960fac62f501f836e4eda80ed0a9213e0a2c85d499b850629fa45dc99b1176268a80bc5ef28c540561e3947ca02316cc5ac500ba30e49dc2a9927c9143169c4504fe98e6a4e3cad743e384b2095c1f149df84ae277c4be4fe3ae9249127efc08d0d92502a7edc5470b7e2b82785d2bf2d8a3c2a790c7a90b7e4bda19dc7a10675122610584889a631e2c3c98d309c070aac8fe4d319c0601fa67bc2ab052246d2679c3b1252930ce3c587931a6201fa608c18f08ab16f422a4c0b8b7a30ca1d3c7bd074d2de61f58b7919ee30446798f21181530ae1f58dc4916322c41d483ad18553f6605081e69faf58bc8fa4fd1925e1784c6b4fcd81ae1c4c5244fb58b523ed26ccd03d20ae13247934c0f8d761e2c9d349ad9b3241ba112cc0f044a3062491c4692c0a4e2c4918583135a54ca3dbc1db0f6d2f7604481328fb73f9c9af843f02d21f6c5ee46278f9606dc1ce45dd88d216d431381ad0f7a1774ab04c8f8742323a2ecc7fd0bb11f6ea4881c88c4711a431185b90342040cad698b32ac21f6c2ee4fb1aa6a574c727460f8c1e3ec27e5d26b251e1d7c9464fc98b5a05cc0e54cef8c326012608ccf507d63042605ccef07d6302a7e3c5b528d5363e2e38619031a1e746c74fc1a3a61f748e64fbb8b8e57ba4acc1c512b20ebc727421183de084410783f72c753ee672e8de48f2f2d1c58f879716553ede98195f69d4b0fac7524d8187fe36027dac60d29d13ece1f58c049f63184c6f74faf87d6312a23ec47d126939867308bb09f5b256442c4beb87d631221fec3fd18092e561f58c38969b2d34043808b17d52d365a6808d15c52c165828b949f530fac60d4fa787d630f27d2c6fd05d63cf439546e788f61b9a7d1c2ef260d3e5e30392e090531bf4177868f14ad201e2a588071f1220a27cac13530493e465f083b31c953e263168226975700645d541618d160582030c6790eb60b740938061264e0c627bfc6891e863cde35782b700f23cda79ec6510ca63cf41424f77a612293a7b6c1170ea2142c9974f6b801e622a15fc2c1057d3d962d094529ec302fc1768a589ebb0bcc52c4f5988f614f27a9cb191ea30fac57447cf8f9e311a037c06b00dd3d2e02396f28fdb1fac3f694ef1dad03c616080f0812701740494f459e663cec65bc6930fe109be137826d0ca632da79fc5ed2b353ce60d9822a9a9b35341f58c289e6f01dc9b44f35a61e226258dcbb316362b6a78cc3b9076e0eec5f24ef585060a04328800f04e13bce140828300323dda778c7032b6d19962dd86648eab5c6451b87549d6f132475b4ea79d4e311a775c61d05ad3ba635486b10fed3b867b1826d04e21e9c3f84e278cba5cca65ace4b1c4e32d47414edf8c5e61e276ed49d045503964cc839c81c33a8c602400181c2000407248278b2617dc4134093805e024a75ac12b1d693b6e03580a49daf02a405685cd0cf5118623d84609dab095c9784ed185ce0c9a766c2e92c9123de47b84489d5f01a47574ec7894a3b1a765c499262d3b1e3b88c209d8b19441424ebf8d1e0bd47994eb780764ee42244eb580760b74264889726160392757c13f0151308635493fe840b08144294ae795ce2d5c0448c2097430df4a8848439742210a29ac47b0a693ab628192f49d57010cb8d4ea798763a961888ae88edb1db46254e939d26383258dcb1b011a2be2751cae90206310257ac44115e93a5e642844118f53a5686790e50aa643aa27cc4ab09f1247e255873b09f106462e3819089f31894486891f135260f427c4d8f9e3a16ec30c9742832306cca6e41638322058cb9a432985820ca2334c2c11b1e16ec30c96690a4e14c40a781590cd13a4e39d8dfa8cd30b043344e918caa621a334d5fd21e65e6498a438dacc2597c0dd8da486bb08e4334435386a60d741c64e6387fe5f926d1c5471b4528b60368a2c89fb13f439d92792b86160c49189ad2b09398604480871a8535465a480871aa139766f0873b1bb536b69788dac9ca705a40b997cf00fd17662db87c30e7611a42ec4e3b90f2502271bc12909151f3e1f58de084bb17040db825d27c21f3c3c2839a9c6b0fac6d94e2d87d6378a1d3c3a7298138a61f58de49c470fac5d8498584924ec2033c7bd075a1f9a032c06700ca261270bc041022226cc4dc4e078d963a6207bc0f70c3a5a4a702c60b16464d3c57c4e038c3a15a2700c2d70dc537e69f193169bcf2ebc9a78b889a63063c30e8d308e9f2a84ac78aa7134a04443e882bd0e9d373638c941f03ea06f43a2885c97a32f442208bd29b77184430a8dee9b5f1b1493d4dad96260f7a2edc03f0bb50ede20c83b6913319c444c489f8832) (q (ReplayFast.packedGroup 6 0x1eec52e8a610eae1ff44a4893f128e4eb42d9820b0c160fac1bb946d080203f447088e511be250c45c83f3062a36dc287824d1b710c5643f895110d20fac06b86b5025a021c18a454988ee0ce4083887f12924fd402b860b1b8236fc5518d1886730fc4083887f12924fd402b833909e336c4c4b8d188673101c31781bf28da1f2c356839f00fe01cc19c854288ef074402b843787e22c5219cc78b0671041e1f8810686730adc3f842158f963f6c1cf40fb92924fd407d41d1b1ce015c0bfc3f11c69050602b8e34827b182c318807f0f121e6c2ac410780ae2eb207dc94d1b8902061f88bac80af02043188057134a03ec08382491b99041e3188057010203ec0a09853138a269415e82bb042e0cfc4058ab703fa1054b3a83eb07c6277c43f894927ea24fc2d9860b1366173c0838d1d034a25640e8807d011a175435d86db299a39ca083ce4f1a7221ec72186db0b4a1754133813d1db903ee02b80810c622aa44e2874f00af041c318808100ae09249d889df10fe25249fa83eb01f63e6c0bf8e511d1a35443c1417f90fe25249fa893f128a4ef44a3860b0c420fac6158e2d2b5608540e6956f090220441018dd709e214546ed410793be18c4040805704924ec443f894927ea07f41f580fb14660e846f28f9b10fe25249fa893f128a18841f58dc51c5a56ac0e68f7d09021e2c409816907ee375c9018b0f18165fc439440fb81020fac6f280810c62015c12493b113be30ac2d9958b133e0fdc3d494811529015e083808102fe277c4e2805706420b043ab812310fe25249fa893f128a23341f58dc51bc606943de83b32b5621040e6878301f622f418c91d5040e535202bce1702fe277c0fe89c5010218bc20881bf28da4ec419b96c1021a043c09e813728aa0f742fb880d086e0e84a3783390056099c1b980570f56156c2a4443790fe251c97283eb28a2378a083c08102fe277c43f894927ea24fc4a3891307d6041c51983a108ee2ac47288e8d1d1656ac42081cd2ef21af43c8878d02de39d45878207086e39fa23bc87f129224fc4a293bd07d63714716956f1bc23974bbc86fa82ff27140bf8d7713be020456c83eb15c6385c5368d1d08ee37647cb852f1bad2b8e6bb8dc495b330ac4cfc3eb1bba05cca3f8d1c82ff277c04083eb133e29b46bb887f128a4ef42d983eb1b8a385c6f28de12b161f0c3fe8a2107ee56146ed8735022205fa4cfcd7713be21fc4a493f5128e4b944a285b30102188461581a5277a0fac6f28de11bba1ff43e18a2108fe376c37dc5171bad11de2df87a90a8e07f43178c312f9e267c30e86fb15b251bc4fb84771dbd271e70b89c695b31ea42a3861d133e27dc0168c6895af10449ae4a3387d63714add8de293bf020471149c581020facbde49bf814e51ba44cd3f5312d20de95c96ab2d4d0936126881911321f7a126c7910f1a2f1207dc8c5106e0932040c0fb010232f418f89bf06820c7c43f894927ea0c8cc4b83f3160d26fe0408cbd063e13a44df416b8f0621040b5829b248926fe1f98d6681f7020465e831f01f524f606b85b10d6a0bdc096470193de3b7222ac3f32f52252449f8947275a16c430586210f261bb440c87df0406130c44c416b85ee1e0a07dc3f31731020604080fb03fa24f46e8816b177a21fc4a493f5312e34a20b5c08101f605ac58e8b2282d7020407d840f15c608cc59140af8f56063c1ba408188aa02bc0b580fb081e104cb8f894927ea251c972860b0e022a8ca2883a11a361e0c04080892e3e251c97294510c1625249fa8aa3127e244c5198d1b17660734ad58841161e081c3c8878d0d7a10dc69047018e020c3c6954701ae3e2544434894927ea1c040438d2a8e0316cc0998a23040e2b6222ac4550c1603ec55b8de688ab2efc0b5cad701f502be07d816b16022c7443f894927ea24fc207860b16962adc59296c1134a085c15e82bb067a02bc9a795bb039a56acbbc89bf074205a43c58aff0a8e302c22a85bd28721c02057c87f129224fc4a392e50c162bec4e2978f31be121497394510f7205a459c878b074216f422a8547015e52744ef4b4b90fe252c4bb840f169640bc21387350fe20c1435d8766963b103cc324b01866603ea1a0c3f31a2d05ae07d834115ae2b6c0b58bbe868303ec56b860b2caa103c571823306812b8e0fa8fb713492b5e20798688f6f17043db4a4b8eae3ee251ace711f2112e625c9792943f01347704a1187d65ec24acc3c112b1199630c8664826b04d4755438b9dce0e2a13cc25704f11796b9b85e493ef164c62943ad875a34924c7c6531a1122c61a389f690d70c3c58047398536292a0ebc04503ad07ae40781ea8de328447a1464f8f9252aa169c2d30de112f63e4886a871f0fac458434195c62b5c9a78adc82ff55a41c781bd0bd612f4653416b8c160d046f340fb81f60c1465e40fb81f605ac5de887f12924fd42d984e91ba22c8cc4a8d2882d703ec1f982332ffa37448ea831d1ad503ee27498e716b603ec305898f143e1ff443f894927ea251c4898945277a182c1a38b1d034a1f0c8c4881f1a5628cc51a87370e7224acad5967d0f221e341d98783039a193c03f8d1f2f4a02040b588731a4205fc21b4b1d9ba62b1468d4a1f964a1eecbc78af881f740bc3058d7701f6263e6ea8b27231234b207dc7f1080e5204ab480fb01fa) (ReplayFast.packedGroup 6 0x3f40628059022a044c1bf896512a221a428a82028227015c0d48059020e610c9c483eb035e044c5a38b3712ca252457e893f162214545a04059820e00fc02b81a90c62610c38c80fd10164e240fe83eb0c5e182c1bf8965128a24740bb8059025a151c6a19555200212a4be284f680b300fc02b81a9020e18c4c21871901fa0dfc4b2805902ee25244789389031a1704a42817d025b015c0d781a93086041c29086310e3203f41bf8965128a2474405841500b205dc44e812c82fb25944a88869129224fc2d8860b07d6390ca71893d0f164f8c27b417787d6041c6a383eb00ae06a49c481071c8e0dfc4b2895110d2252449f80590c62610c38c80fd035e2c4449e8e6d0a4239da02cc107007e015c0d4863130861c6407e89a510164e240fe83eb031a06bc089862f168e2cdc5a285b112ca25144a4891d127e05f45a0852115fa2d0ca7183f32a0a1e2c6b487351816217415e96af27c900fe08386db02ee041c31880570352610c38c80fd07d64e241bf89651292254449f8869007e0354724893d1a9100fe02b81a9020e18c4c21871901fa05dc01f81af0e8a4f9428783eb06fe25944a4893f128e4b943dc938900b235144ed81d50a2a5e4202cc96512a221a44a4893f0b620fac3c989db0b9e035ca62403f820e0fac6ee81070c62015c0d498430e32269442e81070c62015c0d498430e3201a402c81b306fe25944a4893f128a24744a385b1042e0cb49c4817701fa202c20a811307d60e1444e840f06f228fc51e905d0dda0e9c3ef803f088a05b435f8368881f25944a488f1127e0fac0838057036652141d3c6ed13b605a49759790870b391c3c994e31a8d0dfe08984f082ef041c02b81a93086044c1f58b47163e05dc2d8896527121e4c4a48b37127e538c57e4369aaaa177c25784b12f7107ee1b488a8835f06a4083863100ae610c38c81af0a062a9a0d7c1a9155a26920bec5472aaa400425497c51685044e0be810707d6614c5598112825b2544434812c8353041c1f58a6d022505f608383eb14da206c0894177820e0fac58f8b2b0f2e4e92089c1071c5205dc0be81230c62041c0d4805707d613c41f88f7d07ee110c07e81fb06fe04540898db30b8206cc317883f031a06bcbac8fd900550dfebd48945277a55bc4a888690f76041c1f58e5d0a4204b630583eb1bb6376468e80d70c6a04b4a6282ad2d2907ee08384f107e20fac0fd8db3020e18c40918f7d07ee110c089811501fa5ea44a8886900ae20fc101c3eb014e375c0158d051bb23474045965283f7041c1f597a9129223c46ed8dd7290a34720fcc60b0c6e25444348949127e251c9d686210dda1e4c4ed8207040620643ef83f311aa5314261895b10dd05de0d481f908f6041c30586210ffa13c43dd97a9128a251c9de93ad2ade1a9c82e86ed0f2605dc101881908aa130c33c88f683f306a40be8631020e048c2788f7d07ee110c07e860b07d6228431b8945277a55bc3dd87fd129224fc4a386211bba4174376879308aa081c10187df12d623542618f76835f17042a381b328da10446be81ae82fb0fac08389c700ae05f44c38b18835f4ca4a11417d820e06a402b81b307d6271c0d78e8d16923a240fe822d03f62b04c108e51074e38ac41f944502fa00aa0d7c1af020e015c1f596411632613c56083f71f6106be08386a6835306a40bfc10702fd06a6356805703f2103c0d481071c5106a602b81b3191a1ff46bb81fd00ae20fc08381b30c620fac0538ddd1b8a169cb2087c32b16207c1fb8735088603f40d48ddb022a044c01581892b9e40cc02383f306da0dd46b4833f0f4e36b43e486d308e506a608383eb1bba4afc4a392e500ae06cc39f873d0e72041c1f58ddd257e251c44289450b4e35dc6e2958b0f8629bc53581a907d65f846eb41a9923a0fdc2a08d77285e55540d781a906fe0e142f084b1010620f449c903324991ce63c58d93040e1bee0b4980311a9103e08383eb081e5ab236dc3eb1bba279c6d9440f80ae041c66183eb081e169c6ee440f80ae35dc20781f90c16041c1f58637128a4ef402b883f0c6237840538de507e61f0cac58d692b0a0fdc5258443022a044c015826706560a0453f8d1c8d5b015c0838f5303f3173470b81f88b9f3914a718d448ab305b45f34549831a1ea4c7a98c32a4513de7228d45076239ac7228d450f7a555a278c1071c5912562e081e503ce57b43db448192320c0a23bd4050d923192207c107185510066e183f51ba909368f391db06f646e20fbc6e90b9625ba0e8d1e723723e7414c91fd0dd213dcb46849482df1fa48b94107a032015a07dd06f22360abc893405f84b21964129866b0f5a0dba02bc3eb00ae017c083887f02de16cc07d416f8c62074402b8984828342348ea812b21d9017e0a0805787e2041c02b887f0802017c4a493f509e1017e02b824d081e61a4083887f080225249fa893f128e244c4a281fd10160744305862116522ccc42092c3039a1e0c1d9867316a205bc02f87572cea408c92784810e71017e03e92c30f1a210433986bb0f7a06944e185b30c622cc4bbc86bd165a2c3c2de8b2f2b7e1c4c02f81f68803260c1264339814e36b2039c07326520adc5524315810e0c3c511424d87e2093402b8dc2849b0fc423b83390a92041c43f894927ea015c6e084f110fe25149de956f1efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ba05bc961005201fc95f894725ca04f41bb802900fe044c95f894927ea251c4a2811f0016169c0be92d912d2182c97285a70aae00ec21981ef0a8218843c9878f10220fcc5488bcb121a0684aa484c5016e068cb0981a910ad05f6005979b00fd00a6005807f005205e44b4809106c20d44b33823923ae469473e9168805300a49cc807f0226002c2d3812d9b86037e9a98db080530ddc9cc807f02264afc4a392e5128a047c0f7800b0b4e1504305862107d600a406f874b179a4b644b48557294e55241f9881100762434262961329be214a06fd2bf12924fd447889470b4e5e6c96c89690c164b942d38557007619f40f785410c421ff41f9890d098a02dc06f8857261211246df8bad1fbe3462089c07f001600fc4f38cc48017002c096807f0b4e182c089944f272e1ee431b8949127e2c9458b84f115f1044e03f800b0c16044c95f894725ca05f459385a7088505f62d38340822705fc005c113025a0c8cb0c807f02fa4afc4a4893f128a047c0f783230b4e06ec005823912c210941fb950f2c1606742c19449074e350472c87930d961f7a1d3c11f277a0572005c1bb02fa01fc95f894725ca182c00583a728a22f021d3d2bf128e4b942d39353097906ee03f817d257e25149de811f03de0c8c0dd823912c210941fb815d09e506ee0be807f0b4e182c0058e1326a6374a005c405001505f61919619064601fc0be81bb0472258421283f71efa00fc67687930b4e32bcb1f94e2837705f403f803f0f26150c5b9400b80fe169c19b9625284623640058637128e4b94578974504265ad40288285032606ec9be4113874e044c702811300fe12bc58b43a7825a044c59243698312130c0f04341866e10141b441cb866e1014a1193d1293e2bc2089c113025a072c11c807f06824afc4a2811f03de0e9c11c84b31baa1024212831d09eb00fc318847289e70fdc20495af1cd10e9e1d3950e88e70fcc34e41cb825a044c259807f06824afc4a493f5127e072c6e881ad08e61ef4add8b9309e30ec44ed44739ac611cc60041cb80fe4afc4a493f50c16072c278934f2b762e22278c1cb096601fc95f894725ca12f6a288bae83970d0403f84b3039606b45df8d2b08e70ebc5cd41cba57e252c4bb894927ea23c44a2811f03de169c2a0860b0c422f6469f81730342150caa494a31022072c7ef881311fe0aa41578e570ec613d428b8e5e86d3508c1b493d0868300fc66a847309e600fc0be8cc70472182c217831d269e0d02239c4f300fe00fc25e84731a22544c5c1447388e601fa25ec03f19d636545bb447389e211cc01f860b0f26150c25e4473807e11ca278c03f19d62ddc2788ca089e701fc01f896109e6104c68944f3807e104c6578d15170e13c60b998de8987011c0228374897b4d3c5b744b380fe12be2d3860b088b0cdc202942327a24afc4a392e506d32bc49898426822704b403f85a706d211149a98dd10c161ff40f793c707ee10a411c8112888b169c01f8445047210a41fb958b1efa33aa239ccad27f62e12222c03f088a2dcca898cd6888b3744675892b16ed0da6202842906d2109a096c07f025a4e64593860b0b4e05fc95f894725ca12f43189353162e07060538f72825b04b49cc807f0646510c21383f7080a169c3058637128a047c9de81c103de529cad7815d17b5070601f81c1170e33b40b9947f195d07062d3860b0c6e25249fa8945277a00fc5b995d3284205cc81787b90b06072c65094fb011a338a096c07f025a4e64593817f0c16169c95f81c108874d4c58b4211880a407a096c445025a01fc2d392bf128a08e430581c1042207bc22183a72b5d110e305807f0b4e4afc0e093991ba908469de811f03de4d4c0ae83f307ee568c6b341a9918a06a441a412d80fe111495f93990b4e182c0e0812d1ba220c4708412d80fe07bc9cc803f02263754ad78bc102e651fc78a4113a57e251c9d692e5110a251408f81ef0b4e1504305862126a61ff41f98a6714ca2ebc02c88ff0342150caa4985705921e3c409803b098a044cb0984f3095e215c09689348383251c97284bd128a047c9cc8337080a5894a1187cb07b2084457893b701fa2aac0e089b9050a196c2218a56888b01fc2228473273200fc22a8cd90472169c25944bd84b2094c57844b38f861ff430584b307ee3632259c03f084a0c7423fc3f3196111ce03f8445273200fc5b9817308e651fc65785a7007e3c54ac54473888a115601f8cc6888b01fc2d3803f0c160cdc202959707b24edc80f8637128e4b945788445080a0cdc00588d90f96508cb128f7f177111164eb83f316e2110e15d8ac6881f0654121917287c71eec9de85a70a82182c31087930dda55bc82e87fd0fbe05b434d867511fe11543798967110224ec197886c874f0fdc2144385946e0a121bfd5a11e9607821b4c3f32d710cb601f8cc484071b1c67941af834211fa0d4c3310a8905fe01f8af282fb00fc66b4177afb22372096c7c112ad00a62e6823916065fccc1c87cb278a0084009802902ca039425e82848227150c3cc92bf128e4b9416481730ffa252c4bb894927ea22144a293bd0b4e1504305862111fe615c01d80b701be215c42993090966112439b95850ec2160c24181ca80b31e64388403f807e05fa02bc3f1165500fe02b803f035e041c31881a907c620fcc218719134a) (ReplayFast.packedGroup 6 0xcdc1cb88d90a8e1ea47908f7f06dd020e06b89130c16020c0bed3ad1226174c96d815c82ef06342e08991036e151c31687d3139e269c9be828482db5454b62971e82bb244c0b4856b087e5742080c03f199903fe2df838c81bf16bc2d98b7a81a30ec494840838c16540202cc01b056500a66328636801701fc4f3800b00b200a40b680830812202c41587350e8a511c6dc408380fe169c305816d07e607bc02c802901be020c068817d02fe1002068c3771b8607bc2d3860b0c6e252449f8947128a298452e83e31b81020e2d38637128a4ef408f983701065aa41fb95af02ba387a041cd7b1062361202cc02902da05dc02c8dbf00fe002c0f781a900524e642d3860b0c6e252c4bb8949127e37046db80831b6206bc2858db481074e646e097890e6a4cdc68c405982ee01fc2d3860b005218dc4a3816d129224fc9d68945277a04b46df80591b821e4cb0a8dc280b3037c2028029001601fc0f781a9036e13bc2d3860b0c6e252c4bb8949128e4eb44a293bd023e15043108a6114ba370c6db87fd02ba12d404180fd020203fc10695b30b0a1f043df881d00b225a496c88132bb21d9202cc05902d21564566870d25b5020e2d3860b0c6e25140f786210a821ff447f81a9128e221404193bd2a86160c0d581a72b0a1bcc0d180d111cd068e2d386fb12e105de03f85a70c16002c014863702da07bc4a2891d023e05dc204880b273236e4ae081032b8a22740fc8dc082ef36e46df84fd1b8505b6196802981be00fc318816d00524e649c49619063e11ca014c60b00fe05b401481ef07e612cc2d38637128a05dc41895af045235e20bbd3bd023e359cb5483f702ba3752014c16d01be01fc01f860b02ee01fc2d3803f08aa00a4b5483f72b1633620bbc5a70c6e251c9728337080a0844ba2821302d23a3c66b416d81be05dc9c4939902da374403f85a70c1618dc4a4893f1c1e1e4ca718d2882db0d040f780df02ee4e249cc880b081220fc005807f0b4e00fc31883f303524afc4a4893f037606b4aa180a70d3a05b46d481a3311a37d20b6c00b00fe169c0d6954301fe040495f8945023e07bc93c8947110a020c4a4893f0a8218841c086ed0f2641743de81af02da10cc3ef893514e620cc35e8434870301fc2d381ad2a8603f401f800b0c1607bc95f894911e206a46f58df52dfe12d46958351861e0d420ddc00b00fe0d040f792bf128e221404189450352037c0bb93892732206c1f583811ba641742198a651b9206ec2858dca870301fc00593991ba61e4c95f894911e224fc6e394111a350d0601f8cd500fe169c305803f02ee4e6431b8949127e037c9c4834108a9068e376879320ba1ef40b4843f03461f7a1a0c5a719ae583464e41af8f7a5df20d1c6bb2b6905de0bb81a3035d06a62d3860b0c6e251c48981a88377047ca94948924f212c420181ab034e238a0d7ce110c1601fc2d3800b0c6e251c97283411226251408f81ef035e37540d692791bfe142c6fb81a981ae1c4c2e981a8835f002c0f7807f0b4e182c31b8945023e06bc4a3894911e2244c2a0803f0c4237540d695af2a8637b407e8fcd1bee12d41c081bb0e6a072c78a4381860a34b41a8c08b0d9211dcb70848a83970c3c23b41bb896a03f447896cd0a125d6c2338585070e0e04920924b0eba38da0d7cdd5035a5fa20d1c17700fe002c0f787fd0c16169c31b894725ca0d044188dd103521504310890d0952251408f891d2b864ef40ae8dcb0346371c2858dc88353169c3058637128e4eb406b871312fe234c5d241a380161ff4305807f0b4e18dc4a88869129223c44a293bd007e04f478a41778c1601fc2d38637128e4b941a0807f0b4e182c005863712a221a44a488f1128e244c4a293bd007e331c66c8cd503461ff46658a21199e05dc09e8c9c8347169c3058637128e244c4a293bd007e331c66c8cd50ffa1f0c510881f199e1cd40bb846d0a16142466680fd0d6a0c3c64e4177807e182c25484b5285a333209ec08b2fd5037e03f85a70016037c95f813d175a182c03f85a7001618c401f812304864afc09e894725ca072c0bb8949127e2efc3c98a2729c62eba0bbd399178220c45d7413d92924fd44a38885128a047c0f7817303425524a46985681bf00fc662860b00fe169c318803f0016048c1218637128e4b940e5807f007e002c5b981730c62048c12180df144d044eae98cc681bf00fc048d47f198d00a601f847e801701fc014800b01be361c592400b822600a4005807f007e182c318813d02f225a4048878b06a2103c0bb94af23225074942413da732169c3188b3510622ca420287cb2ff2090c2e68177036e533c0b48aca81bf00a40058b14805301fc4f38028816f1014b544029805201fc089800b0b4e02dc09e823901be1f643d8417fa57e252449f8947128a07bc2d3935315122a2c1f140df81be37049cc8dc2827b4afc4a493f5027a1f640bf95bb175905fe5e18b0d0a8504f6191817f034638745e581730279068e95f8945023e4e646d08bcc82ff4afc4a2811f0b4e4d4c6d08bc2816f101458480298052279c03f40298052002c05b807f257e252449f85a71b7e36c4b068d188053002c0148dc082fb39049a98e1c827b169c0f795af25b2182c95f894725ca155c4b4894927ea25142a0862117962044aca890d070213140d78e310a46)) (q (ReplayFast.packedGroup 6 0x4d3a224c30f162d0efe22a85b1089206841fa83bf18c5115664a8c5f1b062da2224cb6d1b022d721aed5bd03990d0ebd78a9685671874a2a965d2dca0aec00980f309021a2c159425d914e5684b79856700265b94a2a418b8b821874a2a825d0ad6062c95b970b0901097612e845b009e0aca12ec0f309021a3415941858b82229cc47856b28aa062c4ce92b681075b0400580170b820e9c2a3803f0c6206dc0c2835d084e058c1a1801f010610e421483872e4259943d786910d0a112415d8ecd08aa09740c581db08e64d64be044738c62463222ac5c10c6217b430e856108e5112600b83a700165974180825d019e05a41f88448870f058c0db96c1042a1f2c3d285f3073e20846d6401f803e26e2041c00b074e005c3188427070e17040b1830506ba061422a82bb057a0bac041988f27c2014c4c6845308ae14f2041cd97001617040db82d70a8e0d0c0b1835d030a5b040f7860b0c6217ac30e847f0316157c4c6802b022e1a5c1f886bb0dd214143dc856f0c7203f44a289471292252c4ec885f127e25dc2b98579010639045618e3e810707bc30586210ffa23fc58a8db7098e020a23fc61d0bda1704318847383ce36a429e445580160e9c00b8631084e0e1c2a385c1036e0b5c0b1835d030a182cb2e988f27c2014c0b483f10892033c180870b0d1a136422a8201131a1bdc390856f0c7203f44a389d90ae6020e58a80831b6d1156b6083df1b5a17c43ea937d073d112696c85b11b810e1e45382e72cba623a1a1c1b70c5a1f4c57089ce85af058c10a87cb0bce17c42f987f5073e0f7c16b8aba802f005c18f96190869058e1a19744802f10d400b8162865b0d145ce4163881218c401f9830802f10d420496c12732202c1d3800b063a0cb41c3816300a2004c00b804b08920bec181882d057a16349ba943928aa5e621c3c409101654ac9cc83a70016182c0fc8455070e1e2c1f884730b4a34dcad58d2e88e70fc47a585d51a3111563058387101654ac30583f10c66252449f93f508aa169468c432d874e10d4204831d084a4e64405978913d20d0c224832d2bd659940a7830288931cd40b4816300a2012c181870b0102182c1f886330452552c4a586cd12ee1d941548d18865b002c1d3843508125e2418e842527320cb4224843b1759112639a800b114e15b42b5861d0b7a0fc45e48bc708ce05b2196c60b07e218cc4a4893f27ea1154196844888cf34cc69b8e3d0d9238ba196cc0b06591156453856b0b7a11266e08d19297e36d221ac40f0c6200fc21a844384865fe221cc2e72c2110d6201840f87e20e9c0f7812d0b662f0c9f68bcc88070c7436143a7801606ac0dd83a6833f06342e08337033e26441b6879d1e6506ee00581ab0806103c18f8cc32c3207bc21a83f7037510d6b5484028867374c4ba8e12842720fc0c685c10ad2631c1ba83710bda10e4133821311520842207c405030d100e00581ab02ee0e9e0c6955f001613d41a8c18d0b821ea4526417783560e9c20783050016202c204883f031a170405797a9129625dc0bb958d2d62168439a81e7014e34a46d48e151a3d05de05797a9129224fc2d8800b031a1024405831d107e05dcb068b1129c6029c6f4878b115230441084177af52252c4bb8949127e002c0bb84331ba102be0058cc31a561024405800b02ee0c7420181ad2a560c14661880b107e00fc30580a7164a383c564894912a22764478886901fa5bfc057807d1b525a9c6f58df50b5e12d41a8440f83560e9c21784090472002c0bb880b198620fc0c685c103de182ca95840f0b625ea44a28949023e24fc47881f9086a06b43de980f014e03f42218d2915f249e469180af03b236a468f86c5271a12543c5945504260dd2057c80b031a556c41f85c12baa079ca0985a1042220b46128267015e0cfc3a34443814e583458885d51b5237a221ac00b081e5ea44a58977129224fc0bb8dd11a36002c0bb843283f31ba4518865103f110ce36385b108122c5c18787670ed21cd4389882d1b921ee469887de881f002c0bb8cc3000606342e084031a5606b4204880b2a562c947078ac9061e25144a8811f10d2582c21991831746081c099807d051a1754207921e88670df48be8207026601f415185d5241a103e3448a308807002c6618dd2874f002c0d58cc3031a00fc305955f074e0fdc21383051e2a100c7098dd5269e3842201c60b12ea37446e986c7159216c44a289471292252c9de93ad127e25dcb0a87691a622af21d3c1ef0377182c13f8e132f52251408f950f1ba906ae1d381a7035600fc31881bb2c32366cb1543e382d616f4ba44387870e2e220d3c631007e069c12181ab0c160e9c0dd9399070e289a1d3c631007e069c12181ef08520fdc9fe438da116204c8434387977e2ebc9a78bbc84235b04b7c41f994624dac60540c18b66068406041a7835607bc0d383f7081207e20d3c1a7035600fc3188211084d0e061e38a2e868301ec5ea432da9ce053c159c2fb06060af439442298b660684bed863284270d946fc856a84230c7423941a7834e0fdc9cc81ab041b07bc0fcd3fd03772fcc5e0418f828626e20c3c337072e63a49e882bd05760cdc3d181af06da0dbc0c781870f5626320d7d3d105762364b60826704d226641e441ab807e18c4bfc8243035310140d3c42903470564213417f880a) (q (ReplayFast.packedGroup 6 0x311c5ac8e2118091156bd3939908aa31221ccc1a10732223a23fcdbf0ace370221eca37138110ce1e381871b2201fa015d7f900551096706840f886a33621ccd3f51f910dfe5ff8435170d0bde1e383bb18a904d636385aa805700ac513405987ee2e2c5cb95d3135e224c95e840716dd01061d88bbe80570164b1580412e5600ac1bf8dd105ee2c5c043840f0732627c09a83c71ba504d6841971b026a0114871820722d1103e31485c523ce3e748469749015a46e4252829923f90e666ea8cc70ace374a1bfc02b2c56016483082f7975e10a41fb84071782574c4d78893257a2dca106c0ad16361ba485b41a7978225d45b940598056016461c411dab163282020ca27005601046e78c39007e005c6634041808200ac8308bba822f38341ff8cd2808301040158117007e047443f840f12922264579411d807e005c5b9411789e62d62020d399008101668f383af16b10106c69962b008200ac02c831f084a0fdc08b81a7023a2f620d3c1a703ff399c0e8cbfb19d1069e1068432822f045c6b8820d19ad045e3de83b1092a47242d88965129224fc3f382f7052a62a202cc42923ce0fdc08b8dd100b20f1c08ece65294e33aa02ccadd00b22f5a08bc3b1075e2e140d38bfc80b3185c00b8ac919d611fc5bb4041805658ac6228041063e10941fb8c4b1efa3122020d62b008210a420381d1073101062788c928057289c2148405008207fc9d79399093a17a421485ef0bda17ac7f2972b2032007c015837f0c52173429b8059090100ae651843d023a00aa02ccf850b9a045cc0f83e1057a01642cf85a1062e142499787f680b318a42e681e90c9e011402c93d5140d045e3f987f10b3a1f2437281170a1112062e6943103c24f34a578acf0ba60c5cc15437f885e12742f785ed0bd218a42e6974930661204173970106fd174e2e6943130663b5c54d8acf184a099c1e5972d060100aea618f850b9a0784ae581e9031252bc0da802b303e5eda21ec43d1946047450381e083ff5fe402085d303fe4e642ee40c3814e030a2eed019092907fe02085d3001631d49cc85dd0bbe10940ff8db1140a0d6c65d89f48bbf041c1fb85df1d9222c466d45df9162387a2eec1070bbe25d42ee8cc48bbf370c2eec3a323cd0dfe2e6837f0fe21fccc0595ca8ba701049cc90190b9f312c6028c452bca30e22d5c5b10c1200a222ac455187115e61de975280835fe4020411d823a144c75744339efa33b2020d72b0081075e75981bb1c8107466228c39173e312a020ca272c56010421781d703a231220ebc0412c5610bc21981d18b82151c7d091e72e9212048dc81d105e60a5c2cf85a102de42340c681d6886735bc8f34399982618241cc41ff8872084c0c2405f9dd628c2020d7f9203207fc66b81ff008201fc80c842f063e289cb158c050c2210cc66c85790a3e017a2bcc6e90dd61eec3088793291e2622219cc050016334a1cccc1518124d3c60941ff83fe58ac2198c4883ff5cac0ff804100fe173c513962b0732177451385ab0af207bc2e983ff1ba2372443584fd1b8e144c6e545ab8f2607bc2d58df70bbe374459f83f10e26035c6d8892d21d205a417a900c8bbf0ec44618b268bbb312c25a857887330e640058ade8b9f01fc21283f70812173c2ee81ef1a5a4fb468d45dd985a308c614860f0f261c4c7f545cf8b9e17742bcc5ab0af117760f785ab0f263754a7189952a1d173e2d58c4b0af361c41d88dd10d8e15e20ffd0190b9e289c0ff86290a3e171c374850d023a2c946fe913d22723cb414c97492269173e513962b0b9e002cc5b8ade8b9f62dc1cccc4508520fdc7be839923cd11566228455188d0e661d88c6280bf331c66a8ccd07620e62020c42f05e60c7c2e7804104b2196433086670cd6017cbb19755173a2bb454945cf8b9e10ba2e9c3ff162d173e4d5828105e612045134573a2a64534145914a890346e48d7828b23cd0976204880b00490106c5b804104b907fe2408ade8083010421483f70ae607fc005922e83ff3df46224041885e0bcc1748a27063e1024405952b07be07fc020850b15310106020918b30522a622c2c2992361089660a8c0d044a2b922b9c573189515e63dd87932ce654d22b9c00b1c1915be3038cc087331c4c1cc456d8b621b1ca69863a8ad7008c00a825304ae5cfc079872505f9159e3dd8e2088ff4fdc551447380fe11cc23f44f18c1213c45b5447f8fc211fc3de8e18813f027c04c82108ac312cc613455f96420c3c7044559988e0c3c574454587e22cd2282c1730b5a14122a1d0c5217e154c83f453d89be29ea282d4a310ee047c59392bd162d040e08185dc8a0750e4ac644f7a256204c89744f59b9e382c704973b164113ce304918915d113c6630918915dd13be7a5922487331eec3fe87930732276a26ccc6318ae0fd464d44c7980a312c61c97d316b112f65c38ced143633821f1c3e3199512d61ff8c38896730b45ab8c032fa63072258c60915d230e48c48b58895f0fc468c449599a62fec706448b973e30e2200cd61195234f44ba8c26868710cc66b42b399f2605a096c965129224fc09687bb080104b62d887e30f2a16c4096425d8902382a012c025056506162e0825d03090ace00c8011004208420c5c3430566062a240c00b189111fe62287e51b7911ce3638e0888b70fc462244558c12) (ReplayFast.packedGroup 6 0xa411b823d01ca034418f804100e602bc04381a71ba2374c1e386c72176517494a41a7810e08dc11e83af217602b487e81be808300ac072802901a20c7c11b823d04ba4e5c2c687d10082069c6e98b171ba24e5c3dc8e21198d069e11b823d034a0ebc0d38087217602b40dfcb8f0a3e144c8a9951b2dfe446cb9d8df2834f2c8c59286c7205a4a5403f86191c0101060208bae826b04d414b82a324a2213490a4135a1524304145884d213d01060208bbf177a1b1c10692950a3e4db4a838bb481a308dc11e961900e6034409a80870702067685d818b8a5602b209ac62915e604d4812850500fe16ec29297490a56199453f4135878e0ebc59e40d1847a08dc03980af010e034402f830f1c1e33543b58e1081a303446e983c724e103461d79270815f2c5c5798975164d01ce0d38bae805300a406880af0c5e102c0df82150f960e7c6d2807328d902be01580d101ca041c01480af1642373c203822f2cc6029c5dd8087075e42ec056818b0b925f7409a418b8f4e0c5cab484c313dd04d620396c125e236b419f961a81a300a4015824301ca034409a8405203e604209ac0d1005203949cc8494825b373c4ba8cd281a300a401582430b9a039400580d1036e101416b8d07070d034601580e50052090c0058cc327320fc46628db112ea370a014c0e5005203440838e0a81a30394014812d01a200a418f856b01ca041c015822f080e598c8198bbb015e2c8404380a71b9e4b7c98e86bb0f16175426190fd0e0103460728029020e00ac11780d101ca04b608384e93021034627a8bba815f041cc08402981a2382c01580af084600a40b1831f025a007c0688243036e0394c088003066e5894aaf83c9030e06bc1cd946902d2076c03f836f0f7218443c594f70d22262425386cb0d8e3a62096d44f0051034601480e5015e0c7c202800b030e339c2028082815f1b0c014c02901ca00ac0578423025a35c40ff811701a104b6057831f005203941a1818b198e04b41de81348317182c9a783b1025a3352057c02901ca12540728029084e0fdc0578342830b40247f140af8056090c00585c10a8e25942d88949127e06140578dd51d92331a0c2c96512a221a400585c10a8e402493897490762491453f9919162e0a6485996a724f6076c0ec980b0d12290c0dd94e719c904f666b83ff03ad04d60dd8db0825b06ec09640af8762533481382952e92493a02fc4491ba100a6015824301ca5e9c09a805f0052382c0578cd6805300ac02f96b10e6a4e5c3e887b9060a04d4204880b2a565e9c12180e5027a0ec46e886c71b9e182c2d88028827b20fc09e856d02ee335209ed24f1502382436392950dd221346d4858080bf04d4204880b2a565e9c015824301ca017c005855f1c1604f41d88dce827b5e9c204880b2a562a0441f92411c121b1c9368a310dd209a46d4921f051a42ea09ac409101654acbd3802b0486039409a8305272e5ac43dc87cd0e6a33ec17482e7030a04f40c583f11c39062e1d18dc0827b04f42bc4185a49e48c488d828d040e42ec0ed9190827b25944a4893f027a0ec41de8dd11c3616aa09ec5b10ada5dd43f141358812202ca9597a70056090c072805f0016382c005857908e5017e2e0854708125b04bd3880b0c5a017c109818d0f5607e42ea85a504ce58446d582bd28aa0f747f09349287219ea02fd7a7081209742e081850316017c2d240e5833a02dc015813d046e08f4314819d026a007c2ac822503f61f2c2e28ba91aca1fdc13e8a55072e108c80392711e6e646453c90b3244a43f4133836701c90e5e112819d005604d409e81fb0b8a1f2cb2c434b8516427a18ad3b72cae508a17bcb59078e31220fdc23d15d22d646248087046e08f41e381fb062a42ea112c02b027a067417b8224862b328c4f742f78ab208f43148423200e49c417b87cb0b8a2ea43fb827d1e6e646453c84ef21650bde17b8b58844b00ac09a813d15d208f4314819d044a1f2c2e28ba9084e1fdc13e95451e6e0e5c3c287b50872186465c8b59010e4072112cae9046e08f45ac8087044a328c4f782f72175089611e8b5915d231240fdc087046e08f41e39153217602b428f85131d46089209ec02b033a07ec121834b08165aa46228243081618bc0df8ae908aa085403f87fd0f960e7c81592bf128a25244a893bd11e221a45ac8c47062a03f411585f90bfa2b842e48c3d027a14ea22acc450c122d646238ac5189107ee0ce80b7005604d40ce822f069606dc00f86c3084611542e687cb1b4a533c46e827d073e505c15b800f003622a40fd83870331115600f8c450c12311c62487bb2f5216c4b4b8947077a4b9419a8c36869704d46254335880a058c0c38337035e2bc403f419d826a06740158237047a30e45748c4b16b20ebca1f87fd180a50dc94b88771d4650ac2898c3c833b06742588c44833b00ac11785cf026b00ac22a840d0fa624dcacb8135047a5dbc39a834b0b1e067418b87f7066a197c997419d95d231240ce8c468697547c2fb87d30c5a0d2c31f8ae0833b067499b897b26e24d2c5ac413588aa24dc09a4481a4724a5415190c0826b156455797890e6a312462381351889115601584552f4e08f481b862d0ab212042e287c7208a1fdcc4d9869084649c48038289323242cc0238edb0fd912065748c3909021ef462444819892)))) (q (q (ReplayFast.packedGroup 6 0xc0c38585233022182c00f8239086a05ac3fe881913464f6443f8cd10c7502be0ba80732732007c04f823f056605d40399399003e027c11f8239063a10d4057817710fe25149de8113884e0fdc089411d9e2a04720bbc01f04722dca0bac0732732010430e801f013e08e418e80ed047e05d4202816301fe1e2c10f83030e1631143048c4b0ffa20644d193d9202218ea0bac4c71889010600f809f047e08e4020800b3021010603f8041257e31446138b6918261e6c1dd817526650106020807e82bb182c21a84250ffa05740bb40af886a02bc1bf41a78c163bfa0cec9af11264fc4669415d82ba21fa0bbcb7b1fda2dda0b5c43517ed05769df8112825b5f4c61c408187324fc2039c1ff025a05ac0398081003e0c740ce807f327205740bb84270d8616cc6e983f72b16529c68a419d825a05ac039854f001608bc0bbc01f063a343c75986c317f504b6117801f063a109c202801f063a01cc21383f702d6007cc0684251efa04b20b5cc49003e08940b580730102007c18e8c95301a109c3fe8b6907ee06742028c5e82d701cc040801f063a109c1fb801f301a10146028f7d18c608545b6407380e60204117821302d608bc705416b82ee335a0aecbfd02ee2e12039c073081a5a8c00f409f9f8a007a039c15d010208bc109816b00e633a41d981a5205a01fc6748d0d1016102465486c725be01f4a9581a680e7029c1178dcf10161024a9581a114c6007c11783b3205a01fc70480730376027c0d3c7bd003e0c740d385d5132607e49b888b483770ecc00f831d0dd2355c936924725be0a4c039416b845e007c18e842f04722eea0aec081045e084c13081bb12ca25249fa893f1016102400585b1003e0c74a95827d0b7a148c0ae8dd102d632aa0aeccc712ca25249fa893f128e182c9a792c3039a3294797878b02b909f649f86eb108232842428ce284c308bc109801f063a10bc11c825d83562dca117c01f044b08fc7e242139892084c62242158b6222dc44789492f46543a109c21308260202109cc470c1230e49a78c1a83ff603400f4081803e0c7421383f7085e08fc11c8213041a020410a8c5481030fdc0408cdd080a33e2040c1ff294e020210acc0718a2291462b4213803e0c74217823f0472084c10683f1003e0c746498c9b182e2dacbe986c318c1084e10683f1003e0c7421383f7085e08fc11c82130d860efa109cc191efa304a106c01f063a58620ffc01716e907ee33c8eb683af59ec9778302837f2ffc0838b6c835f1eec3de8dd4834f16e480a4185911e535a094d78b135a04a409590cc82fb493c85482a324290396389831b2d0900ae65e802a81a3417c81e85531ee102de0d29516815f12f466283a519d9020e21a8ce68103337c7be8ce080b30dd40b2836e8083251c9728c3704c22d62015c243085d00a6014859f08ea25f2014c9250a1217f476e401f80b202dc02c801f0f9602042e287f70052010425784050629007e014802b00b202040209379046e08f400f8b8915f210140418cab195a32bc1f8892b030a327a041c40502c603442574081810200a405740818082016401484051a4e020c64e405981020c7c014802b01ca08f411b96a90ad60fdc60d86172f4e01640be8a3b1a82328431287fd03de4fc41f881a12592223444a8d2f0f7215dc3dd890d136234fc25488230b8a3de439a871f1afd05f604080290056039411b8c1b2f4e05f20ceca092ab902060148d1b01ca00ac0148041010208dc0becc9d12ea34b2040c04101ca0204014939910164e5c2c68d1b15f218a40d28d291a560eccb16902d1a3e01fc28f86191b46277469040e5805202040e2802b048602be02081071a4d0206014802b010208f45c44081805200ac02080af0052020464e40af845e041c5c840818c2e00a410581ef0102100478a827f1a590206014939900e7349c68d8d2b03760fd468c4041983600a60398041005600a411e8629080a5aa40408087015e17145d487cb0fee09f4213843902c60c543da95450c3232e479b901c815f05f4040802900821014b54937900e600ac11b823d01ca058c00f819d015e339a0cec40502c603441f8847e82fb01cc040802900821014b549379005608dc0728405003e05f468a843317ed05f6202816307e2370c068c337030e06bc03f98b506dd02060148041080a00ac11e80e501a217143e587f7062a0202068c02900820394015823d26f2101411b8163084e0c7c00f8081066e061ca1181af2abe5ad41c2836e80e7010401480e5080a01cc2e287cb0fee0c5421b407381ca00a4020807326f2034418f840502fa2c9459183f112562c540c2c18700fd05f62028b5308661512068c6c3008102be0d78337030e508c1b7843d2c8901ce015823d15b5017e3d493850fe21f24c574041805600a411b823d01ca01042e2939900be0c1418f8073015e021c0688dd11baa331c30b81ef09fa372c2868dc901ae1c4c0998861110a519cc2b817d00fd03460438237047a0ebc85d80ad21fa147ca8d911b040e035c0e48ccd2aee37da02fc5c5084e0fdc039805f0a4a14acc5580ad0506266c33295cd00fe061404380d1033a0a448544185830a2cecba78b38830b06941d78efb156a2bd457b405f815e0344187805f19aa25d470840d18c5249c48039749030a646414c90b324f6129405640418056) (q (ReplayFast.packedGroup 6 0x316a1c1c03f187d0e0618e811d17da2d8c00b803f17a625d45be431d80060c7428d837f0646149c2968381327201fc61e8c41187e265c62343818a5a64e403f811d16da16b41bf8323193230b4182800302fe31ec04686c90a4e321474b8717121212321bfc23f085d0d861f68c92823b0474001817f06970fcc60d425b8006111c0bf4239a122482c14b9218823b000c1c0811d047217340f095cb04b6510c1b0434385ca48b4909829721350a36170828d21720a2c853428d85460a34924425b9556636a126c24d05c241b41519116849b4194877829721e904d62c3859503d1047608e842b07026064a218239000605fc1b082710ca21a3c344824d25524a54168813526264982126c2390006510cc0c811d07020d84983842b04e21a247e781e106ca28340bf834906fe3eecc5b8ef502a203ec06d8d53049a396a08ed81902a20d0c12d83813032510c11c800302fe0474001817f260e31c49e58fd30695047608e96bb004e0b7c84f921d05363e9490a4343a886000c0bf94072e9a0d0c9ee80268687510cba698190006501c0bf83431d9a05d212dd819000605fc1c1825b2d4248e212dc25b05c25acc95486fd1d990e0e001817f224e0b9416f92a92d2248e21bfc34900160dfc36486c71d350e060ab981886ff381c758436182fa1bc41aac48106aa0a9415390ba86ab5264918434b88ce0fb41a4cc77192e1b2463c434389ca3c9219ac0032c910c7e001831d87e605fa18dc0032d3205fa18bd26f06c2487a18accf107d63032180c47b0dc90bfe1dc83b71a9d0bf67fc94eb1ead0b1e2f182e3058e0ba6897864322450b8e932917f0aa6497a16bd007058e3c9a159c5890b321fca0bec17d0b020a5c1a54293800609f40bf4027804e440c172923c804f0b84013427da35e0b2c8e2402785be44aa00ec027002a008c00e89d314025fcc50941f983f209861f589fa83f307e4536422f8ef606a2079c0f30351089612b82532e7e43cc0bf421585fa29a40bf41f994be095c129825903f20d541a4922884271944b3b420d9c6a30da0ffc00314e205fa0fcc00302fe48c4165925c83bb0b8491241d18b9a4d9c7fe41cf83ba0bfc0bf417782ee4964168927e837731fc31c41a986023efc0bf419f8f4e2aac1ba40e58b4e1814072417f839e30bc01f8cb1185e0fac6b480171ace30bc0f783eb1ad205fc9cc93ed1af106768b0881322b505fe617817f185e0674abc83eb0d3a35a20cecc2f07d635a400b81ce831f491414b90b282ff00fc0e74177858a0b6c931417582ea48f4168921c82eb0b2c170926282d739ec1f58c8082bb095c589413d9f523472096c3cb1ea904768379103054e449a08bc383058a291a00fc2e524fd005e00f800b000630bc00b801f00fe169c3048444802f007c0058016808302440018041185d041e8e482ad210503feafe936f14d1007e001801f121e007c0838003185e007c0838016803f06a400f86310885037e0018326815f320c86d401f8006067c057801f00066004057c003033e02461f98016810346bc90182e321d901061f980033001007e0018c2e802f0fbc61b4003803e100c07f815d003e0c740209619084e0fdc3019443015e000c11780910802037c3fe8cd312ea07bc0d092c9002e1ee472a9385011a020403f40df803e0c74b0c800301bd03fe0578003045e007c18e961901fe04747068d3b025a045c0e8412d8ffa0674aae411d81fe007c18e9619015e000c11781ff0121037e1178e0c815f02bc001c0ff0005005e020852f003d000e00f831d084e1014020815d003e000c18e842707ee510c096800b002e58643d493850a521fc43dc86df023a037ca10411d99da2e1c6818caf1f2e33fa001c01f063a1b0c00f831d2c3207fc0ba816b0006005c0ae8347045e2e1467585b3027a562a001c017001616c45b9811d198e5ea44a493f5127e182443d85b10a8e0574001801f063a0f8a0b5c17502d631220bac40f189505ae2458c0482c718243fe88bb103105760ae822f1b7a0574117845a82bb057401f81ff002e33141f8815d803e0104301801f063a1b0c096c1ff041a131a089ce4119be3874be98bca81ff618400f409f9c9a2d52020c01f30c20102041d2e5110a615c9bf82c880e7634439d89730ec1010600f809f047e020c669809f003e08fc0418e09025a07bc0898073013e007c11f80832732010430b81630ffa03fc6f8817f02ba01fc7498dfb0a8213e20aec01f080a0cdc9e8942328d213fc9bd95e68227027c00f823f025a6044041c073025a002c9cc801f013e08e421a815d010605fc0b1887f128a4ef400f831d0225058e09680732732007c04f8239047e1092041c12d00e64e6400f809f0472020a0aec12d00e64e6400f809f0472058a057c01f013e08fc6224041803e0c7436180732732027c02080af003e08fc24a40ff83de03fa048c091170103fe7318dce81232f5c4ba8bfe808302bc020809f00e6002c9cc985d0f5205fc9ef8169003e08e421a823f02ba3c540488b72815f007c04f823f188a182400f809f015e010411c818f16b216cc31d894725ca16cc19a80fe82c710d45b9412d803e027c11f8c45015e007c04f823916b2007c18e86c301ff30140968c4a815f4e64039404182ea01cc9cc80410c3a007c04f8239063a03b411f80af080a058c07f878b043e) (ReplayFast.packedGroup 6 0x4c4c41484b50fb218a432986550d260afcb2280c921fa0f5c35f904b0c7a180235fccfd25361f7492a92a72dae4ac233dc23f0a4a000cc42867a8ccb1a4c33297190a6d1ade11f85250006621435b877b12051af6168912a8d6f0b94167877b24c51ad6bcf8c4c8d631bf430645dd8b9a62aa1a1c5dd14e1007e00f9114849b093414683428d5b1df43bb83028bbb17740bb46a7a4060b848d7469d82466212106c20d00060fcc61b460590121812222c5a908891a6e09180e08d330cbc61d466b85322e8225cc4b90005157e2af80028867095c219460d857e000a2d4ccbf03f116662db87da89f71f344034339ad820ce21f1c59907c50eb63588e2683ab1db421e412787d62d640ea85c50a561a64292812707d630f409183eb011223acb178c390f96034c05690be824f19ac28c852b0d320fac6208c3d1886022409341d58a32075217dc6e105f50756295869907d6149434d81d5187e0fac61e881b0112564c7d985a9191e13ec07e83ac8b530fac3dd83c51ece310a0eacb6716c62d845b584410b5218340ea469b8a560fac2928c73190e31f45b28c890f760f147b3460d925e643c497891712522474220860d25aa049480046998a623d42093c4fb024e3ed233dc77b004d0c0eafe83028ce317b453b466d8c323c744679747262e57f40bf466b87d6149461f43ad87d631046248c3d18962d64a3684690f760eb461c464d9f5a227c32688588cbf3fbc16282d11ffd195e1f583c116b1193e09194c68c9b25645f24643af0e2dca165c2cb24320b8492d42cb85960b4491642d585aa3eac16d8fbc85ab0b541708ffe8c673f544098fdc84ef17dc2fa82770c650ff6862881321850cbe1f583fd18950bfe3d583fe85730bfc32b4009915a220419783310012193415c4637872e0f8231aceb91d761802319d041207e180216ed0ed24060b748ea44338d5210ca307c1b70f9617345fa45019c9600fc62c44bf8a0212fa17fc3471e320bfa302c62d0dfe575a301cde51b8a25d466440ab88f602aa12ed6ed25ed04ae12e900481bb04ac06e45f38ff24ad2071c03b00064cd42a988fd10b6038c1f580d51d0517c6338869f05361b3a2f3ccb517c1178e1dc82228bbf1a3c138847e8bbb369c3704555a74215522e9c5bf1869173e55587a706dd17269e882bb073516ce2df87a90b6510f618f87ce85830b0421e45b985823a420ebc2c12d4105fe0eb817e814f029c0bf40ff858203fa1a8c2c106a110ae215817e8b670b04526453d8a7a05fa012c02502fd0846108817e830f061c0bf4003800605fa2d5c2c115ad169616092ce8b370b04a45426f858209ba2c4c2c11e7916061608f448af30b04b61457785823daa2b6c2c11ebd15ae1608ef48acf0b0477944b9858212e22afc2c1143d1566160957c81ef0b0407b4339867205fa2a2cc2502fd09e613c817e87eb0fd40bf43ef87de05fa0e9c2c103a514de1608a568a1328640bf45058582228a281c2c1324113fe1608a5889f30b0445944f585822902279c2c127b913c61608698877b0ef40bf433385820cca277c2c1268d13a61608f3289b30b04a8144c78582501a261c2c121bd12f61608e86896b0b04b134275858209d21d1c3a302fd12ce1608f3a89630b047b144af85824132254c2c12d2112561609030891b0b046ba448b85824dda242c2c10e091206390817e85f30be40bf42f585ea05fa133c26702fd0bb6176817e85e70bcc0bf42f185e205fa077c0ef02fd0bbe177817e85cf0b9c0bf42eb85d605fa15ec2bd02fd03a6074817e84e30b04138426d858209b2193c2c1064d0c86190817e88ff1c940bf447385821cba233c2c10e610c0e181817e88b71c9c0bf44558e4605fa135c26b02fd09a6134817e85f70bec0bf444985821caa073c0e702fd03ae075817e85770aec0bf4447ac9a26f2076c0ed02fd0c7e18f8c46888b0f243fa44439fde0b141658faa887b0524a4544398d5e213221bcb4d1609087610e82d905b64484894855321a910d674a82cf237e458c2a991c2843b402c172821c88671c0c0d5409f813e057618e80032929029e053815c8053029c014442b814e462a212c0a72d05104e05385028423029c108440f814e3b52206c0a71dbd102e0538edc8807029c5074401814e2fe21ffc0a71b3d09e6053827887eb029c35b43ef814e2afa1f6c0a7194d0f8e05389f68793029c9f743bf814e1d021dec0a72c950eee05396308773029ca4e43b7814e166a1d3c0a727250e9605394188747029ca38439b814e26621ccc0a71e210e5e0539348870f029c3a34383814e26021c0c0a727a9097605394388417029c97841cd814e1e1a0dcc0a725e506ae053866c813f639c08e81ab04ba047408081b90356005c04f41ab83560c7c60241ab820206e408e80172a4e06ac25a41bf80060fbc0bf41b9863a383418e811d03722db40df81ab170d06e6001817f039a0fcc10580171832318c1d98407014e08cc00b943b142a18240dc8c331981082e08e8017000605fcb98820b07de315a105c03f0979073600b87d9000605fc0e683f309b10736304863312924fd4105811d002e0e9c63181cd2a2605a403f94e718f621ec2594101863a04740808bf11d3e3214ac1803f1c660e9c681410182020c746f84101870204741c2810107063032080c11d02020e1600b97d30356))) (q (ReplayFast.packedGroup 6 0x26ec4f287772d9223cc78f8fef115a1bd416b82b48303001c7ab820703010bf67918007200507ee1b9854704da37bc2c3859106b2129c344877d03f640e479184c90cf6414a0fdc26d0a8e01fc2c3859106b2129c3be837305fa0f7415c81fa87bb1a2433d42fdae2a0b4e4098f1a84db161c2c88359094e1a24071837308f60f7417e877d05a609b41b980e30b0e16441ac84a70d120f7417e877d0cf60ae400181fb85ce07ea169c3dd05fa3c8c33d82b905a6042a33dc72d05ea0b3c7f743dd860a19ea1acc0e308f60f7475f83590d6e0bf433dc67b000e3c8a35bc54718d63afc0c08007083e3c3a0c0c54718d60d1c78490031eae3fe44dd803711e623e44408873139606047f983371fea0eac62e435981c60f7475f8373004217e42fb854707d60d6433d83f305de35241f083370d6e3c241038f568d6f001c78782ab05223c5c7778f048cf70bf4003826c87bb0dcc2a380d11bde415c1b1c3450992204c81c434590263c8a169d0391e46225c00382d305fa0b9c7f742b987e60d1408582b905ca3c8a1a2c54707d231aa15cc10b05ca09b677c85531e25038e1a2804704da0d14c05854b0a8e164c2c380e30d2627fa071c345008e098c35b80e3068a011c129854d039e0ae404d836286b33dbc1038f228573038c35b89eb0d9a000c2c383453016164c1ac8155049214ac3f782b886c70aec5ea42b98a8e19ec15c902086b33e3c4098f98868b0d6400185870b22129c344954513d60d142a383572f3e0f74712434586b2000c1a243598b0e164426384a6868b161c2c884a70d1255144f583450d6a0d5e1ac8f6f06ae40821acc35906c63d6a1a2c6b701c627ac36685870b2a4bac36a847b0a8e164c1f583450d861fcc6b9434585de17e42fb854b0a9a0f7c1f0841106891b56122852d04811b3e623830d18751b362a38f571e120bf48018363040e313a361cf6f1dda40e47919053040e3ad235fc7710daa254a071c5470a9a39e435b85910b0e038c253877d098e000c17382f503f73fbc0fd8159065507ee23d8efd1f1e3e1c7a680b5040e07ea071c6b708f6011c75f84af00060b9c13981571fde19bc07186bf1dfa3e3c7c38f4d016a081c75b46bf8d7e0922071c0470bee1adc2fc84af05ce094c2fa854d01362f5406680e30afa0842071c4af0d6e3afc7a581570006038c35fc52b0655038e1738fef1dfa3e3c7c384c901c51ade2c8858713161adc4da82f3095e129a35bc6b703ae000a35bc04d0b22161cc09980b02960dcc02680f51fde094c05d8da708f65d8413986510d863af46d397610d7e0134139866f0d6e1b343ab820d06c6198c79546cd8a8e164c2c387f70cf51b0ec378ffe8d7f17a42fc82768d6f414c3af86631e8d19ee6b98ea51ad9198e2fc85e90c6609dc14a930086e70dcc29085f50bd2198c27689cd0ccb3fbc1678f268cc713941b9866300c6197a331d71720ae204c82f43738cca27ac2fa85e906e613b42a3854b0cca356433182ef1fde147c26080e38a8e3bf47c38f991e9a02d407146658bea17a41b984ed05ea0bbc50186548cc717d42f4837309da0bbc2fc85f70cc60144b8097368cc7148c001851f0492071412385f50bd20dcc27682f50a96148426085470caa35643318ea707d600fca2c46639eae3fe48018f0906c6081c4684655a00e001c793437384a615342ca842b06e6026c97582ed0bf217dc2a3854d2e025a3a1b9c0030a3e148c1248f9c84df01fc5ef83eb16cd0086010877b04dd059621186e08043000c1b986e102ca1bf4010800282cb09bc3bd8373063501662dc805902ca2e7410643738e0e2e9c0018a71000662140a68292869b0dcc1a6820c8833196c3288418870b0634c794101823a04041c2463fb10a000a1c2ce9d1d4234041c28bee8b730dd421dc43b041911e61b7820c85bf48cc16f911c888b0b348b644198b7e11121eecf871e9a154c7cc428ba3c246dc1ee8419051612cc8d44435886a01fa233d01b05323f521eec3dd23c110668f091b7052e421a1eed1b7053247da1a0c81323c90b2e2ca85910a9a0d0211cc2cb051a0f7411c829705a2484a1eed09105a2426a18ec68f00a209c2137c473000508fe78d82df1f7908be11f962b0639073625a82268027004c21783230a4a000cc4281cd045e2bb43bc8080845f0734009842f045e1de4576422f802610bc0e683230a4a000cc42852b0fb22bb4a2d86890a6e5a720e6c013085e0c8c2928003310a14acb3487d9045e19940e6969c845f004c21783230a4a000cc4296690fb2009c0e6c5b92ddd070e11782fa81931bf4010c68f08cd004e3ec80130042109c11f85250006621411e863d0a56146437098850c52032c0e98bab044e151cb5b8f2705b22b543a68ff4804308fc2928003310a08f420c81cf06061464064877f0e0614ac306931700220084b0c850303261d5410e8170819308f420c823f0a4a000cc4283031d96140c0b881cf0a32032c21382250c5218f40649719043a5ad4b5b805117aa153411340c98d1214dc00140138efa108c11f8003046e08f420c86b704ae146433d919f04de140c0b880132d6a5adc1b28051072e12141ee4013a33e140c1379313284620a425a82570fb218a4064827109d214dc00780130cb6198cb8c81c30c7a14ac31f96450d7e11e41ea904b039903268cf850304de) (q (ReplayFast.packedGroup 6 0x1714085851f0a5a095c129801500462414079410b8b8a036c33087c7159d03e676983eb1d4503d61f8820c81b728a43b880d18b8a576a05cc5cd0f96067c0db95cf2fe60cdca6c8627008e13a403683f4806f1c0c3bf40078a8e001c03f800501a200dc0a491751eb900de068804d006e569c05c89ec806f001c2a380d101b6053458f82f3136a0134067830504a6164c2ca8587006e0b447f79313017e03d416580fd0afa04bc1cf832910ca14943fb894b0f1218ec8128a351d5100de0688891136a00dc0038547000a21d481a901b207e3b947b48483038e2fa206dc0d1009a151c2a6813501b6065c05cc3650171036e09a80d105e600dc003854700c6111413740d1800a151c43a8037000e17d42f484ed1bde00142a388751b3100de17a870710521992003c00705ea0344008804d03a600dc00382f50d1e151c00288750bf217dc2a585930b0e3fbc1f080db06ce1ecc26387f681b70b3c78980db1df1034600382f50d1e09c201bc007063a0bd2003c5470a9a001c01b80070a8e001443a80f906ce034207cc54701f25fbc00340f986ae083206dc5531e4500de02883650331001e82b85f90bee001c98983e0800f17e42fb8037000e02e424a82e50689001e05c85f90bee036c003869331ba0f8206dc5f50bd2151c0028875017213b42fc85f7006e569c2c98595073a17e42fb85f50bd203e4085815f06f6036c1728ef9038e18d206dc547000a21d45ae8bd317a2036c789415f85ca3c3a085c2e51e1903e61728f0481730bcc02682530bf217dc2a685910b2a0f8405c9313017e194c5ea84e909de01ea05cc5f90bee3b341f0409989520bd2003c5f90a8e001443a85f7057200da002c0050bf217dc45380991f465c042a38005013211940038655114d026600285472b9a1a542c985870a46093c24d851f013256843fa80b901f102660038005233e000c2ca92eb0131001e002919f0006151c00395cc81f3152c2a387ad20bd038e05f8bd48173204c82b40998492151c00295cd0a42137c02a854d03263dec7c08ec31f163d347c781c70ebe2ef2003c5230a420caa002c0e3000a0dac04c80b930de038c002836b017203e438585f90bd2001c15582a9052209dc31986af1d7a204c77640078172038c0038003000a0d941b583730bf217dc0858d4506c60bb41f0410b81c600141b580b9083e03e64099020817302640718007000600141b2836b0a8e164c2ca80b9073a03e47f782ef20a63ffc80d841f021653ec1bc82ab055240fc1898ee48217026400380f91fde0bbc7ff80e3000a406c20f836b20a6164c2ca836501720e74001854702160de41558439207d042e04c800701f23fbc1778fff01c6001480d841f06ca02e42c98595073a000c1b585870fea1b5c75e8ee50552347207cc5f70bf2038c0028365021502e6071800506ca17e42fb83e10132038c0038003000a0d941778fff2036403c20f80b913e23f5205cc5910b0e3d0c46b84a68133038c003800506ca17e42fb803785ce0f82003c0e3000a0d941b585910b0e00dc05d84a71d7e026417280e3000a0dac1b280370176001c05c818126263fba05dc689091902e6071800520360d948078fd506f6164c2ca839d06d6161c3fa80b9207e119c69f409981c600141b5800705a63c8a01bc007000a0c7401b8f1b05b63c2201bc2d905ca3ffa003c3730b22161c00380370cbe03d40a584b1094d00de1b985910b0e26d4253814b3109001e18e800581c617e42fb800506ce03e404c85870b2200dc253800706e6057c78482d705ca3fbc05d8ffe82bf026400280370b0e1644253869306e61df40af832902b23bf4172867b1f1d057e2c38591006e129c3be809906e6057c193418185a20b3c78d415f804205647c782e51df90266071800506ce17e42fb809901f303e41f040998b2a00dc975800706e6026417382ef1fea3d5c7fc8fff1e121d34264820716c500de071800506ce17e42fb803702be0bbc1f0415f800a1a4c2744037800a1a4c274800701c600141b3834706e611ec001815f1fde0b9c07c8ff51eae3fe47f98fff1e12081c01b84c9112e308c63388f9078221cc0bd415f81c600141b3815e82170ac41f0400781c600141b385f90bee0f8408580e3000e001434980f91e1e060478d84e905dd060616d8003083e129478b875f0556353460f852f0a56352c77e803f048d042e071800706e617e42fb85f50b2216542f48587094e4bac04c80f91e1e3be431a82a9083e071c05d8f1b05b6000c5c640bb8eee5b2204cc5f70bf2038c4458005821602640c080f91fde400c16280031ede16540028eed25d6408415481c7083e2e32002c10b0132060407c8fef20060b1417c905304a602ec7a38005115a22e425290470ebe40841559342821706041b985910b0e26d417984a70292621204cc18101f2026408587070cbd042e17c88131ffd02660c080f91fde026416282f9102640d204cc67d030203e47f782c505f20264409810a81f30dcc07c40998302038c23d82530a8e153400182f905da09a413680bb01322c7c0fd84a5056a01b401e877e856b3fbc3ab86631e91026604c83a284db000c2a385910b0e129c35f81fb163e053c4098f8e83f707ec185830f1d0907ee6a483111ab90606071837308f6094c2c8858706b2129c13681fb05fa060477c8f1305a6) (ReplayFast.packedGroup 6 0x150c147816f0852634c2b083cb052e0b8c1679104851f000c0ac832684eb1fc43bc80588133000c21383cb0dc1024e13a809904ea000c25784c709b20a3c049429b802e612213ac003053609d400886b106850a2e166828a85670e64001429b803e000a146c1770005097e168926483bb0b6c0ee423fa53e0b9488f41c786da0f64211810482170534b5e40fb874218444c44095893e5b74b65985d0dd1024e001803526260e1a02ed0c325520a6c92940358006086c01a80fb05ca0de486140358006042c0e382e521864a8c9549253012600d4241805d0986568404a83672332212412f9288838f448c895912720de441433c8483006a017434f88508217000c0e382e52246449c837910500ba042c876866b0846447a0e3d0c30126071c24a919884731054205413b8d6604ec75681a8843f14dc17341fb88f6158a0ccc4b105d9032606485251399041624a9699092a04120cbc1990006065c31f851f07e62b9a0ccc003316e62120cbc003310a139428f8525063e000c03e81970aee13d40cc83f30e2a1ba41a492a8832f000c292831f060e147c2e281970dd21b1c193927a8333138428f8525008218a42af832d2f760dd41b687a703321fdc09a80dd0b42164cb2d419980061b943578239051a0f5c7e183d514f9065e31f98b70a3e10da0c9c1b500de079a0a4c1750326009a07bc23f05c20b9478040e3973a11e202cc7f1073a12c42dc804b00b216a436f86d30db20acca4081970b7e4e0c2ce87cb0792082c07b81990ee613bc0a48283131e01ec0714199842a02fc294848a832f0e7425885b900b20e7c1ce84b10332085436986d9017e103c16a82b30b72012c0cb836f07aa29f42454199873a12c42dc804b00b216a436986d90ee60eb40cb81fb017e2f54bdd85cd03320534581419780b216e410f87c5032d07ee4a782b30b7216a41db818103f6082c25b8504876f0164bdd85b8875b16e402c839f91ba5eea1cec77d003d0e661478387a4c60b94885428f859e1af2097d0fd0b350376097909901ba0a3c84a40dd854e1d22017c0b5005e0372049d0c325464aa4895925300e2024a1bfc6cf18350dee1dc953086f30abc95442c3a38a46bc16191d486e710f41b1c36325564aa43ad927a807300e42f9436b8e06104a1b1d81b24fe1d643af9280806f00dc0e743618d160d6637e844886af009c001402d805a06aa00fc2b5003d0d1660f83b118b10cf619e8bd4865b3fdc41c87a926b50ca620383d8862b3b142b642fd86c238e209bc61d07c9024e33a8092825f4264152812e81d704dc07380eb08150b7e0018d1c85af2d7c01f8be085a7053498242cb9bbe0b1601f8c3a857319e4264871b261a000215ac2d905b644aa039c7fd0e2601ca049c4830d3e024c36842b1ab9e12cc1ba428781ae185446085d708823f4203cd53b059101de03c8077315a5d2213bc25304ae0852137c5a10b1a166c2ac81e6818f149406340d592d20352136d17b06da083209ac7cb0269093e168881324c9087e02c832d0419086e94c82e5223507ee2f5939a833f0b7c17282e121ed06662b68193817e15642dc41818b9a10020afc01104e104be14c82af211d042e4558941114a23d42418a4f0e2e17c2049c48312be258c47a884f149e036404940f381a20b4493040db8af206a2069c64315b50346bd68071a5621f749544057a732015c06980db0655015e069904501e6036c3e385c5025e03442f685ef0c361864a3d95d700ae1e843d3838700e25fbc3fb8ef107c101c61818215017e0f2c959836c80af17143e3810b0332034430c812f0bda575c1d6947b0bd24e6406980db0c5a057c0e792f500e206041f5819300ad0666c0587f6832718f452d4181a7321ad41f38c3a80e3141c062807082bf034430c80d302164114bf785ed0bde3d841f0410b825e03442f695d70c3217141d6947b0c364e64069904501b60c0c10a80bf2a364acc4d583cb25ea513c289828702161a14997410b92aa042c6378c1e821745ecbcf40d1825e411407985c501a2042c1818215017e28a40c9815f042a0c0c31687a10f4e06020afc3ad02be12fc7c498688327085418187c70c5a11343cf8181870e61a454784d7044d057e514812f0216085406d850d25e9042e2e287c70fee042c822869301e6171409780db0f8e087c26185090cba100c56785131de1042e82280f30d261e842e280d3273204bc24e80d106d6042c41d81aa82170eec32d88090c0a100c10d8ec70866073c0268241076e079a068d04501e6036c41380d10aa2042c0028c20826b17143fb412f825e171406d850d120904be40585c50f8e1fdc06d95d7272a2782069c12f026a0dfc06941358b8a036c2938905025e411431686190f5214b4c1381350a36202c334866d039e575c0bf87030bc9034ec2980d2826b053c24e40d38a36171406d8527120a04bc82280f30f8e034cc1385ef200a274410987f71dd210cc10a97ef0371034e06980db0a4e04d418a852d16f104d61f5813507ee2ec49f884311bb904d6079839881a7171429387c70a5a034c7eb85c501b6149c482812f208a1f1c31e814f0606073c34980cb026a1e843fb8433200904d682284fb1aa904be2e2852701b6241406d87c70b8a05440ac852d0a3612742f695d713a2084c3fb8ee908664ffc0d4410b8e061bdc10a40f381b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c370400b80561c2c01b8409006a005c013801300e2024c08e800306461c7437083d107a61ac409b96b706e21e2c0ae803708120fdc0058163189500ae0138003003e00dc2048017004e004c00183050646467c21e802b09da144430e807f0016075478540378852068c0094027802e018c013402b82ba004a013c0130006026416980990519005e009802b002e1024ac692d10fa2054400980270352008428889e2804f004c191800325ea056428880210101005e009802b0006005c20382332bee04e408680af03a6020200bc0130056000c01b8041002e1a9c0a68026802f004c01580030646024400b40418026000c085827c802f004c01084c1013e00d4001811d05fa005c0df8112806f004c0158323000600dc0a6815306ae0084260809f2d7a1bf41ac805909e6162406e8d2a806f004c0158003006e054404040378852004c0158323000609f400183cb06c20dba01ac22f002500ae12d80510005004e0098003018605d400980030056109c1e5804a8057000c01a84b50186004c0a4802b004e02fcc428ecd0ab21214b8c972104da151c1c5861d1b1100d60618013000605d40618035008218a40618013000662dc292861b063e00dc05f84b5090a143406480d1085208dc2ac84f1150a0db403f83d50c02034c7a082e11e61034e06987151ed103463148003084607342c386408193000c21382d5039900de01b80c38132030c06f80990ef6030e009831a81331394010405180a20774ba0405183ba49fa01ac003310a00da015c051005600d406f405982c21122028c03500060c9c01a801300a201641818003012305841ac405980a217340098003310a02fc137855901e2116421383cb066a1fcc1b6857080a3004c0ff40358026000c01a8427009604b41e583cd079e110c10a82fb09b60082025c26d01c60414181804b01fd00d6009800304ea00d401081610e3a1de402881f9041a0f247fe87f70b7e5fb40ca917a80a3000c13a87a1006a1de43b780210e3a05840098051038210040d5858b0ace0a04007801901e25af2028c035000609d4009825904ae071c14940378006004c01340358082000c00980270006004c01b8035080e030c0e09033025e05f41a5403784ae036a01ac01306ae00d40098003058202fc0ba4035800609d49cc8013006a15e42bb8037050202443d4817d00fe000c1f98c2d183a300c9e08c26806f000c0e0829a806b4e6400180f71e0600d4202860f153900d60d480030ace093478a80810846067a009c00301e600d40098051006e001c21183250b02157c04c816f043e515406480590d26125429b81eb2cc61df40e840c980a2004c2af818a81771fc43fb87c90701026601b80512626004c00180c90abe16048cf8099064d00de00180370d1209c402880110d6212c400f403780a2004c05d80d101c200dc2ef80110d6103864e680030fe21a4c138801104be1c0c1b940d1802602ec01080d1006f000c01b87f104be1a4c0af40d18042034402880130006467c129981d0b8a1fc43fb869307921c0c10d40d18026000c65b84e88177018c028c01301e6000c2af80510176149401081cf01a2016205dc0130abe014401a80f304a605bc05d83290846090c0e7816100421c740c040518006004c2af80f300a2059405d405180a2004c00185a50042157c079851f27ce1fc4b088423047d02ee0b783d880a3004c2af82b2802703cc00180e1047a004c383856d025e1a4c0cb83fc80270384001919f0a0601fc00980510176467c0e7831d097a0b1a028c0f301c208f4001919f0a06004c064832700fe000c8cf8177043a0144b5b82710ca6097a0bbc0030d265c64138801104bd038600980f301c201c40bb818b939a000c768801e82ef000c0b283d881c3000c3838f6102ee02ee0018013064d00d600181d70125004e0098003006a1a3c254870700e2123401a8707000603cc41481652c2100d60798003006a1a4c2b680bb039e034621196108177000c01a869304e2004400984c30ada36ac079919f0a6e1214b8c961b04860e14a2a8423003d00d6001803502ee3d8400f40358026000c01a84b11ec213fc2bb9885062a0344695852122ea093c02e403581e6108c001919f012601c4246837101760f643299313057e006491d8034802703cc001919f0082140c11e8525002601fc5a7818b0042621414580e105d20e641b29313051f02ec01a428b8a4a0084001919f0a06010434983672e3209c4008825f08460afc1ec425f8c1a073a079c0f3051e10ba079c0030ada194c19a80030ada1a4c258855f0e0e10a4202856b0515034606897ad01e6097a145c00305162bb469541178e0e045a079c7dd01e50a5e211828f800643b417282cf2406087c8e2423f81921b8209bc6e1096a151c30e8601026e0b64794421b86c60c7a070c2b52229034e069817301c104de803900909f102663be803480e30a3c049833706ce026410f9313026e05bc0018297096608fc1f9821b09ee0b94929807106fa318214bc00307fa08fc1f9821b09ee0b9492982970d41087e34786fd043d0a3e09b84290132000c1cc800302b21dec193413781260d9c04c8007064a0d94001842307960f341e783990042139c09b843482df4e64049836706ca0cdc00187f129021a2425985b30562467c138800f1dee026413a807f2536) (q (ReplayFast.packedGroup 6 0x27a14ec29d013d086e10d809e8147028c04f40ed81da027a171c529013d0b86293809e85af144404f42d58a3a027a169c51b013d050e0a1809e829f053c04f415982b2027a0a6c14d013d05160a2809e82a3054404f42d18a62027a09fc13f013d05560aa809e82af055c04f414b8296027a11ac235013d0446088809e81cf039c04f4097812e027a116c22d013d027604e809e847b08f404f42cf8c26569203cc61500f108e60fe8238822f045cc4440f9807e03e2054c47b01510b3623d853a859711ec22e42c788f6118a162c47b08bd0b0e23d86e88127142c04942c18a2a024a15fc49901250ad624d80928567113c04942b18a46024a14ec51701250a6e2498092852f114c04942938dae024a147c6dd01250a362508092851712440494289893e024a143c4a501250a0e24b80928503128c049409b8136024a050c0a1012509fe2de809284fb11c4049426188de024a0a9c15307d62d720d5c17707d627e20bac26102e9060e0c183eb13f9051e1d59059034a559209ac135181e2ea2082d025083e401a017c41f223642ec017925c81f303d41f5812f028e00840d6810501e65ea4c078949127e06ac02c8b110126145429780f8835703cc305843d269e0162082c1ab031a20fc2e083eb028e18c407b8195025e00840d681750a8e0d44c7a8c75300a1f1c2a48451031617ac0c988c7020906ae0a383eb004204bc07b880b00b218c41f5813910fe25249fa94a707ee625c04f81ab28f603ca0a3c27d01e65ea44a493f504ea18c41f583f1028e09fc09c81ab0342027c9a5805884ff09d41f981ef0c160fac9c4811d030e0fdc13f427d9aca03d213ac3eb025d09ce3ec86ed1efa05a41fb846a84e32fd412c8b7e84df1644bae425f812614b404f407780ee0a1212dc52b0125068e0d1843c84b30cdc09640278f8e009c03f8ffd142e094c144805880f3035c03c92d4849f06cca6192cb279a0114212424d8a26024a11dc23b013d07269fa84872b3e0722084d0fb21920424877424984d20c0a123c5cb012500b61c083c900590916585908c84870a7402c42418d8a03ca071c2830726038a11fc20b032d08f611f823d064108fe1f48320847b0fcc005423793e6024a0eacc4107d6042a0d1c1d507d6068a119c4a7012508be2908092839b0c440e6421f86061a2c102415b82b6296c04f4117822e0b0a10ec41f23c1086e2978092840b0c0cb9782fa81cb1ffc3c780e483ff11b404941f98b86024a0f5c18d13210776318899102d206343768ad083af011c75e8a0b0ca20654139402f840a00ba0e9d7b3027902b623d8123015907460c48bd48007000c1a241cd80064caa07cc00301f1071e00186b48383000c326416b800605aa0dfc0030d3106c600190288357000c24441a38006292a019c0030065067e001841c832f000c76c41958006165a0c5c003048d060e0018a6e82ef000c5354175800629b20b7c00306550596001824482c7000c120415f80063a020aec0031d11054e0018bce8293000c6334147800636ca09ec0031bb104ee0018dde8273000c5d84137800633d2097c003199104b60018416823b000c6f2411392aa0162087d1af211a31b415382b723f9043612a974907362b82085c0031bb500162a3800510e904165ea839707460aec06640a38146024a080c8fb30d61d6448540ff8baa016207bc0030c05029e28a80a681e72fac06940f18a3e024a075c1fd08224f3a070d689290d037e838913b090644f2068c00325fe034206dca1d31c1034628083b305ad031e0338b94815f037402c40a781a2029c00b80db1ea2513c00180d1014e005c06d80af07d62ae40498b5918720224b1a962d18861f3c30c80c681b7563c0018b191572015c20a81fd0b42164c3e9956901fa034c61d80031016024c6e28e6117624f5c4b6887d1bb6219454396531bb1034e0018de281a3029c001842d1029029e0538d350006029c01f8c3b000600fc20a92d11d4e1cd404980af2f52252c4bb8e150f9d029e05380030589029e04980af01a21054b60882d0fa2029a068c0af01261d0c20a96c1014f000c1f583e70d6a0fa44d28217067e029c1348415156e202c53186090c620ef406880fd01a65ea44a48059127e1d4c5888aea81a70c8408783a306050346001841503fa1c64afb832101d60c0a064c00306fd030e9f5813a815f614c5f5409f80063d4a04cc099066e0f4c19d83ef04f102662e493b681273e9c0018dd68123000c12440818782016203fc383004d01c630b89111252111a031c173050d0166001813c80a3000c16540438086011c181404b87021fc2020c003028d00de7a7835f1ee900d6001812304920502015d0b5069e41fa013c1f9004e0e9caed4027af4217342df8057041a513c01380030bcd009e0018ddd00060fc45af879b2fc500860018dc4803f06c40c181e6802f000c40a4013800610f47d788e90279002e0018c3a800f2a9c20a836b1349000e01a80130006009c01b8409080e002c010801f0646108c21e800709a60402003c00b006a005c0138003004200dc00f8007008200ac0498325044e187c8cf931300e216043d4828e8083002c0108037004e000c0e784232d3900ae01a8017004e01c400185fb0bfa12d41f0400b806a005c0138071001617ec2fe84b907c1002e01b8017004e000c015800b139a) (ReplayFast.packedGroup 6 0x9430c85bb013a04e4051856500b1028e0128fe7052e0ffa04ed4db0049025e0da8097259501fea618bd5031202740f040458316028a01fc1b504f900961f5813b022e0fac028812f0276188401f81390a82169c95f8945129224fc4f3820d004a163c12385cd01f20464069402587d604ec028812f03de030409e89e7041a009401f813902b6008407b95af07ee20fc40580450316025c04e83f3042101160ba81ef13ce08341f580212b5e0fdc405817901e601fc21e882f0e6a01140a4819902d5011641f860b008a0fcc10880970136072c02c41998f8e202c41f83f7032a512c0c983f3040e08444b4878b06d105e695f8949127e25e402c416b87d600840ca8efd2e9243741be90e28293279c10692bf107e252449f8947110a05d41f580cf2b0e0fcc0b4842b00d601649e6814882b70fac09d8051004a4afc4a392e5007e04e4072818b272205a44b48e8f0f16237407940e580b205540ab803c804b0fac028813b257e251401f8139025e03940c5815b004a0474a1b95ef004100960f7817507d62f8c079950900420fcc1f895af041a0fdc0f192cb101600940f081b503a1056e1f5805101ca062c09d803f027217345f180d281cb0fac028813b257e252449f89450b4e1504310803f027204bc072858f048e17340698d87041a03e408cc7930aaa04648098020823306b43de956b126903e61f5813b00a204bc01f81390b9a034c6c3820d0b1e4afc4a2854f023a50dc010833704e503961f5813b00a204bc01f8139018204f404f83f307e203b410680e5023a03dc3fe81a703ba0fdc80f80f281cb0fac09d83f1041a4afc4a4893f018200fc09c80e501a607740108b1100b103961f5813b00a20fc410683f3257e252c4bb812f03de00fc09c817500fe1f1c21e80e512d21e2c4099365289e202c35d80211fd21d82072c03f07d604e40ba807f087a007c028813b025e07bc30581691322573c0108059036a56bc1fb8207101620bc108873504ce0a7c23b40c180b2030403e83eb0276182c0288639128e4b94442812f03de188401f813901f205c42d38119048e039410489690aae13144088a2481cb0fac07c81710b4e182c31c8949127e04bc0ba8169040e2644010935301ca047421e807f029325e406941198c1618e44a392e51226577c220857b040e204c26740c187d604ec30580510c72254443480c103165a9c182803c81830fac09d860b018210f410d82d503aa489c220811681830fac09d860b00a218e44a488f1128e221401f8139025e03e406081712b0e169c0b480e500420464515824681cb182c31c8947110a561c0bc8913269e1c4c07284cf1492176c1674119932205549c840c18c1618e44a392e5128a07bc31083eb040e03e40b885410b4e25a42ab84c5102223fa01fc3eb038a005c01f860b10fe05944a2811f00b200f4097811902de055c0a880c10452081c83140c1838a005c01f816510fe251408f805907d604bc08c843d007a05bc060813d034207bc182894b12ee251c9728885029205c41649857173613241578768829303e400b40c18182023404f40c187d600fc0978a39041a068443f894927ea182c11480c11f9205a41e3831502e104661f5803f025e07bc01e8305047a021cb87883703aa143c09e411781f205c203ac0750231043626f846081b31aa418040d58a32075205ec69d21da0fa41f980d9029102d63ab82c280c300f402c404d817e191201ec7d700120c4c004803d016a056c541819503321c1c02682550d121abc10591d500c203541ec8671037202f42fe8f431efe0e543b8810d0e120a3401686e6820f0d048f040d580121abc01e80b502b614fc54140b5915e0022030cec305523e0201ec0090d5e3af4bce40098c9605ac01e91cd23920abc8408047022e01b406a87070d1e098c87084e9068e0bbc46b91bb016a011c1bb8061113656848e391650012214cb434061a3923f0412e80f2807b380c325806102d6477c08381170e0e438c16c82ef237a02d403691df007a478c3ae867f115a22e41c8831882d705ac67b91df052a46ca0b5d1cd0b0a472208bc64b00da011c05280a9048e045c0eb806106160c3c17c843d0bbe05ac005813d01ae3bf20ebc64b008e01b405280a9048e3dec0b5c8d7036e075a08bc4e90b12045a06ac061239a4724157908101aa052c16e40d580c247348e482af21020a648d8806d007a14cc03091cd23920abc8408299236201b4325803d029643848e791d10dde10f417182d12dd6472c15c84c9040e05ac40980f901a90186325831d05020b6c15582950ebe041c8d9806d052200f421e91e3027e052c17186ef2272438cb7591dd05720fac03042918c960a041558107008e0a548d9806d1f023e0c05280a9048e0c7c14082ab052a46cc75e810685030c7432591df083e0aa41489085236a01b414280470d6614cc8fc843d050204fc0a582e3227a439cb75806123d90a060368f8b1f1a02940548281063f4df40db88d6863b478415591f6863710f436482c3015a421218ad85d01e50c1e292843c85fb086c21e41eb8b8207aa176c691058d09f613e85a28247048cc4140a9824602a2174c1230a690b960918f58859b048c16640a582460292158c1230a71046609181188237048c08d418b8246062a0b7c12302dd0246091809082c7048c0b1409f8562))) (q (ReplayFast.packedGroup 6 0x4304943808b010a023407691270002215c43880e1232e56840c692950832045a055c5ed06ce0d9419b85692f9e0704161929480071a5402a82c700b2094c10585ed000a000c21e86c901560d9c1b283370ad25f3c04a81c1252902ae2ff869500aa0b1c02c80051016094c1058003087a1b240ca813731ba0aec1e980c9015601ac034822b091e03e4939400385c601640ca80ad0152630c2e081b501e601bc94586cb252a1f541c78002826f1a5402a82c700b2094c1058195000a10f43648137015a02a4c6185c1058603cc0378203252a1f541c78020826f03b40ab813589be073a055c0ab17aa26fc0b3411f8616018a017c25b08790036006802e823b00347834119801a39ba01cc00d0071045e00682f68007003400140c9801a032200ec00d003903ee006869a81f300340df40f7801a3cd207ac00d04c90386006817a81af00349a84001801a000206ac00d1871034e0068b588183003462540b7801a310a050c00d1809027634486ac801700340e383e70015026e0b783028107091c2e082c680f3027c117816e80c70034005402581220912006c0f507e60032011c0a100f10036012800d00c603c2006c00d00c6096c012400d887a008c041806300b20c3c00680f30d8e026c93d8059050e213453a409b887a020c02c8023061e018c04d82870d5e063c938409b80b210f4041800d01e61b1ca598022801b00940118059061e0274041806303f249c4006826105261f244108ee90d7100360118059061e0274041800d24f6533c157829921663b8c922400d804a0274031824d03f20a1c011800d07d604bc09e81d5317222fc8bb40838106030401283eb0a4a04f2041c00d07d604bc04180250a320302041c305004603840ea40638046009404d86190b76151c006862907d60164031803d02c633bc1c2818d310203cc3ce80b70f1616d4365861708c2005413392ef02fe0bec10f870b0a325f1c54783bf0239018e04d806307d6020c0c6813881070c1402c80230106026c01298c101e652e406a80c182de008a05bc0f300b21b2c0128525087a0b0c18784e1221d026e00683eb025e008c04d80f300b2022c060843d074202dc187955110c62b4a060c09b01e601643658023011600941f5852501821e4cc49813c81830094292851907d637bcb07815e816f03cc1d08793087a1b1430b81ef1d1e03ec494892f1266160c2bf811f25f2222410793bb1f8d027603180d28137018c04d802500ae1714011800d0c520fac02c808b027205c401081b70f9609c404e8525026a04f204ec059087a05bc18790068137009402b83eb12ea0472031c023038a026c260809d01820fac006812f013a008c04d80d70c2a00940f781a100c663040b492dd2811018e011800d038a058c04d809d00c6022405b80f70636016207bc02507d61464b34815e816f008c006802507d6583cb348136813b0094011800d013609341f5825b087a04bcc5d81d4813700941f5809b013a03cc01180830c4600941f581d50a1a04f204ec00d004a0fac04e81d30a4a143421e81d5025e0094011805707d607bc4ea84fd02d205ccc60815c813b00941f5809b81e204f2043c2d1087900b67c2802c8107003413a4023804a0b841f5813d004a0b4412f82d3087a1c4c30b800d004a0fac09781d5004612ac234805701e64ecc2da86c5108a05c448387350c3210fc1c28f1d1fce04e40b4878b2f125c1401040718a3210f2006c00d004a08d417082d104be0b4c21e802507d604f40ea802300ae03cc422873503e9008e0ea843d07d64bf408e400d81360fac09e802300e2003404383a1004a0fac08e8a8d049a0752038c00d01360e846c58024801b026c0e98087004602741f580f7030605dc01081a5016e04743e186250b5a05cc06b86110a821c4c3fe89310f1e1e6404185e103e207cc0388a51277a24d448a95850d464fd439b800d1f91020e3fe86250b5a18442a098570106220c43c89a9120223fc7e486472b0902de0128057100203ca043c09b010e02dc060c3eb027205c4031813c816f02dc3c5809b010e027401285bb0c324f847f38169087e0fac09c8021027a0694abf8e3a816f026c0438023013a07f405b83eb027a009430c85bb0eae18a461a871301821ea495840b78136021c04e8dbb07d604e40b8817307d604e40108171011202da04dc02301f2021c04e80250a1a026a060c0c101e503e6078802481ef021c069c3eb027103061f581392c5a008204dc02507d604e401081d50136015cb1680f281370fac2ec811c810f009411880230eae01640b7803c80f3026c5ea4023887a009401182312cd206cc292851907d604f40ea817101ae01e407992cb00fa3ed412d4079804a14640ea83eb0a4a04f4659825a8047009421e8525013a0fac03c80f30046021c9af8fe702d210fc09c813d06ba0082043c617013a1e2c01286190b76149428c83eb027204f401081d5034a035c25583b30f7a4e04a2f89150999008e079809d07d60e8409c88010041005601180150c8a089203cc43d013a016404387a900f1021e012851907d6075409c802100f2021c1d7859904b501e6012851907d607542928139027a05c403c844104b502766bb809c81471d5c0b7409d81e602741f58139004a028c0b8817328a224cc2d593b1108e08d40cd82de814703cc01282ff07d6) (q (ReplayFast.packedGroup 6 0x184024800f021e0162030c01101e6547402ec0590d9647f201ac01101e610f436280350016000421f85b9009b1e2caf48949006f5b6400b40118022000401b805d009e070c026405d805608540d4815109c21912026c43d006e0004007804f009206a434684df00b25cb4364828506025afa01bc035000200dc026869105961ea41ad820c809b000401a85b8806f00d400084df09ba135401b834d1b2e013201bc69100ba0834aa2917b006e50f202ec05900ba003c024810e80330b9416681152d99004601a800100320044058802b00c210f403680e70606055c02c86c900ee0adc0be4077a1ce469c8fb916b06be03d2036c061002200ac0b7804480c3004400c800100c20b8c02c80a9021d00d60008053005600d403b84e100d901de01a80530056002c000806105ca039c036c2bb0351018600c802b0002017c073823d0605017e23086512a3a000402c80a9050a037201ac053005607ec000805f2a3a00d402c808b07fa28b4054403580a6017c2308651058a1574a8e81fb0056002c0008035047a018201ac5471d8218ac01a80618606052c1214035887a055c02c80350d9201dcb5f405f83f6014c015800109c214f402f82e302ae10f402c86c903f65ca434383010d5e31b202fc1a904ae05bc287805901160ff402a80a900da15cc1bd80fa809b3e74a1e4045800214f4022402b8d1a0432005c00b087a0b4428c8525000201343bd877d00b2022c02f804f0386032c015405f88c20b1434886190b7659a41fe93e103b602b2015c2570c52003c008804900a60ff434882cb0a8e186401583ed110e03ca015c20d287a00aa026c00b087a0b4428c85250002011422a8461001e00440278049023604a2022c303042a013c026400b8eae0114005816f05c101763d482ec80ab0314025c0690235002e02580550d220b2c3c58053087e002cc6080f32daa24544d0911303a501560258053000210ec029800106e9012e022875702de0004230868d0096018c1f386910cde547402287570046051402c86c900aa204c8fd4055a24a48dc08e91568097118434882c50b7618649f0868d2a3a01141828001087e033c0a8804b027a1c4c267891b10d23fc4106818d17ba04e2025c6590ca619441f3820d2e52012c12040458eae000429e80450d1a1a1c1818215009e02fc32282d30046052c089950b0a650116230804f0409008e0a7815906061a3410240018002229a002c2c10879000600095cd00ba0014b758a0c800b0004ae6805d198603cc02c8023000a1a5402a846104fe017c0f58061031608f421e86c7008901860c681b303cd017e00096ea8047000402e80592b9a0634c6080f300465bac1e183b103d60082002c0012b9a01740c6869500aa118402f800500b203cc6c7819104763b2c12d824d087a048407d914e800b017c02e80012b9a1a5402a8461000a1aec14481eb01e6011603180170b625ea44a4893f018d0016030808300ba0004ae6869500aa118413f8195000a01140f5974901fd020e00095cd0d2a0154230827f00ba06cc0c696eb03cd017e00095cd19860176031805f0002020c02c95cd0f52021402e809102760bd40834085ab9a0f041d48d6502a5017600080830d2a0154ae6846103a6086c21e871300b20c3413f8195000a3b2cb758f2124e20bd4ba4805c80bf0004041805f2b99020e000808300b203cc08b80850122008e34a805508c23b2c12d80230879021602c811723cd020e00095cd0d2a01542308059022e479c129808304be0592041c059022e03cc11a8083010a001c0d7929100b2018c20d801724e21824bcb808d847a10f2042c0f307ee105400b8f7d0181020e2088186807f14940b74035815610f2011c6c72529000602a8695000a094c000808d006a020c01f82f305ce02542f585ef0ce21874b2e8365066e0b1c0b7883f032a5d2407080cd010a008c7b2819281c315f40f281b30582048204ac03f05ce00d441f869500aa020c0468001032a001412994a117aa03940da80950a4a062c0fe83e106ce0d942b481e7058e008a04ac03f02de023201fc03504a6015441f8005032a00040a48bd5036a039434a8083011a0164070843d061e138409a82bd012a04dc01f83c901e607dca5d409580b210f4187825303b6008c04a94b48293080407482bb09ce073a070c035107e01542ef80e101ca03a415d81ce81cb1a5402a808304a62f540da81e90046515c16340e18a4a02340008195000a062c0fe84dd1ab500d604680e500b200d4292813a806b0394070808d026e00d209dc091007900d627080f1006904de21e8059061e015434a82c701161b2485684df058642bc3d490b081cb0384046816f0a4a0164048822f01164232070c08d015a0ad2046c001032a015434a800504a6016426f82e3013e137426a82e101ca10f416386c90c0207f41cb80e102ca04dc3d4838d011a034a09bc2c323f9038602a8695010606d496940858c6e5f2419e400382ae0182000c00105661a54129820b101e137c14182bf045e10f400180850157016407986c72e5102162ff85ed04a60f8c3fb400384a602ec51b400180aa1a541638059000600042ef82e301160ff4ad087a90ab642ec079811707620f0c4c880208003000c34a8055058e094c10580010d564e14161400180b210f436480ab04a6082c02c84c1068e) (ReplayFast.packedGroup 6 0x1f1c054900700dd0066004804900b21b24008808b005a00fc08f80ef24f642cc01180a9010a0062016c0110012016401f802d09ca03c402180690a1a047c012804b046203ec8a8404b8012009427196f0807f004401f800900920c140128059019e03bc008805300fa01e405481b500d202b402a804b03160146099956928da219402883f711da252c21096d90361012ea98804a815b028c008405380120124179801100b2028c0298354804b032c00880d9015a036c0518053060e009206dc01101b202b402c802d0275036602c8011016203c4051813a819b03ac06a40cb8092003a019c757006501ae3ab806a80871d5c02140458eae011200cc757003103263ab8300818f1d5c17240c58eae0b32061c757056102fe3ab81a2816308bc21e4027804e10f2057c757043d004e3ab8012814f029c21e40ab8eae030a052c7570191027e093843c813b1d5c2e9409b8eae278204bc75708e50256645843c810b1d5c7b640838eae241203fc75726d501ee3ab932280ef1d5c9b640758eae5cb2036c7572e1501863ab94f680bb1d5ca8540558a1e10f2029c77d0879011e3ba843c80831d1421e403788aa10f2019c01100920024016813b0b9a10f418784e504ee03bc07490b30116024c1458033006b49fc409928280671fac8049007081a01d40c59680805b004429280f1087a022c18790b28047010401e40098022008c1178049005a116c02c808b013a143c0048651265200cc349826b006a0ff2019c1a900aa0372011c049087a00b422d801100b2026c34486932e521b1c3f880f280130124016845b00120c0c01b8023009200b422d80090606003c0088525045e027434b805100b2018407987a72f41008e024802d08b6003c80b80110046143c117809d048a450c056947501f5008e01680490012116c01b830280130024024802d04d200440118525041a0f9c0284023802205bc008802d0092016421e830f04d20834349845b0d12003c80b81cf006603c4048818b1e72008c0ed83cb14a500ce21e830f2969002601680590d12004400480330a1e05ba019c02d0cb20124135800f08b6405c02c868900120b9cbe485e300960042016c047006600b40088121009703ec8a140478a1e00440b78047002100ce019850f002205bc00880330a1e011e21e81cd005a4752019c02d002200cc21e81cd23aa00cc01bc16f002100ce0168049001e0044260822f08fe405c01987750efa47d48769207240609148fe803b01ee02b4058804b28e900ce18181cf028201540239475044606f4091402d802200b421e81cd00660174048818b036618bc01b805900a6024c035c1a33191014e803843d01161b24859927b03be014a01bc01102de00b602e801101220124007850f045e11fc79f901700a200b40e181cf04a61dd402c84b700c203cc0c097a0805b024402c8037005a01863be86cb07864a5201bc091006e00b601680f280a301440c5402d8bba00b201bc08b0d9600dc1859184808705bc02180a88067004402e818b00c200ccb60800680c3004402e8aa1031501760088525087a016418780f1011601740b790b280bb149421e850d01e2186c008807d00ba1c2c02c80ad0d920c3c98d876912f6219c07d813080bf01bc054405d8022149421e8059061e03c4364805d0b8e186c024800f09da17d431496f103b2014c0b7927a80bb03c4056801080a74a2c180404d9b5e03ca01bc10b002e036cb6c401180a60b8c16b80370ea2004201bc2e1013e0b8c21e80590d920134076805300c6003c02e803707ce017c0a2815701be47b48d390e70d02047202fc05900a600dc004405d80a600dc171843d05c2027c02c86c9009a018c1f3820d0012202c00780ed013e0b8c21e80590d9200dc17a82e7202e0f841b3972880a7027c1718053087a1b2402c405385c6032401b815924f5013e04b807e806f017c07686bb05c610f417082d7013e014c38586830902013c01b8225002e5b644a589770ec204ac0d140378e161aec21e8305006d014e02f800f01da0b5c171809f05c23cfc02983050586016402e821301b1017621e95d703464abc40b805c80a7017c00780ed1e7e0b5c171809f039e3bc406482c32bae014a02fc6bb05c610f404f82e1009b013438a80378ed225ec9ec803680bb11dc00b405383464a02016c3e7041a0af4016404f8d522782026c30900c501261f48062808b0f2435586e2806b01a4054402b80d606cc052402994220282011c3fd09ee04940ce400f801e0afc15a8001005500460d19206801f0004007801102b214f40118001001e00440a7815902aa1ab41214011800200440148035058e1a1c01540358002014c02780110016003c048818b036610fc01a843d2b9e03cc2dc86c5009900d6356802b86aa0162014c0110016003c048818b03661704014805303cd00a6008800b001e02440c581b3000200ac022803505ca0ba4230805f0eea11d432886590d22045401480e300f500d60158011001e002c00084e109ba135422b81a90a8e02440c581b3006a18bc1139568806b095c04885c10a8e062c0d9862f04320af41d2937d251602ba008c0490002002c007809103b616e434884610002012401584e10352135426e800b001e02440ed818b0c5e16e413682ed0a8e50f2007c001002203cc01a800f09c21ab402e400f8002)))) (q (q (ReplayFast.packedGroup 6 0x2c02c400f801200ac02a82f110520bac35d800f053a005400e802f2126007c839909720ca423c01d808f01ad007e35d89c9003e43248a28221228d007e4db884910964c9442a80d7021100760159235213a452487f803b055a26dcbb680d6802b015441482eb0286044c03391aa8013015441482eb244a0154178800905d60054833815521c1005602a82eb00120bc4007910d09060a9c125805b2196050c87040098012015417580150cee434c01c4015801202cc02c882900aa0bac35d82a70016255483a829d0c92050c9d896f4801320a402a82f105d601ac33b882900aa0bac00480b3023a00e4152831680130154175813f02aa44da003c6290b8a017c6ac92f6800b00b40368015000a00242e38629004e001c02b801d003e0cbc93a401f87d204b40cf81b707ce083441f825904e215142e785f70bf202640cb401d804e007402181d5000a00242ba8231000e01b400a824f2f4100760028025000f016407983c3000d002606980590782001e0138006800b009c002800780da49c2002c059000a1aec01e8091078603cc1d48ffd0f960352002c03d012201641e180f3076a08340e283a9003a005c1f48027000a01f42e680710012003c14d828731ea014c4a8894b10d225dc098800701fa1cd425d80ba800b00f40488059078603cc2e683b5041a07141d4801d031606cc3178017004e079c00f8189031a014c4a58977000e1cd40388009008a07fc212826f051e12ec00285a2808b00241f48071001e07fc11b403d80b201b401e4005808a0012039c0c90009002600480c7000901c6002800901850056004801480df02fc002406d81460012035c005001202ba009c013000901a6080800480cf02ac0024065814a0012030c0730009017e00280090139017604d800480ab002404b800480a700240dd4051923e0012026c16d0009012e7e58004809300240418004808f0014004807a808761040024041800a002403b403f800a002403a4037801201b40024035800a0024b81402f80ba0012015c75d0009009e188800480471c4c002402180124d34002401b8eca001200cc0090c3d002e3648004800f1d9c002c0630012001c00b80050182002c00c823101a6008c04f8619005e02242db85bb03a601c40ea84ab028e035400d80fd28d9006e01180892aaa248449381c910d2107cbbd40198012074c0118007002e01c40ea800501820cbc0508923005d002e00481d3004602f4b34800f016e4f4c01740078012001c00281d319220302003c0d52f42001c079863107d20cdc005949b06da1e2c3d4816912d202da005c0231aee062c0008059007a0b9c17982f50e65001e00383c300b1001e003899327b25c7a003c00b005a17444a293bd000e416406a400b803209442d88377005a181c2e889471226002c3c080070f761e540c187e7066219cc46488cb00b213ac36586c112ba1c3c25687930996134401d844a8033002c0118019003600b42e8895111de0fa43ca820d066e0164185979507ee4f4417392688037002c2d88005035e1f9c3398005035e006c00340198016001400c802d0c0e001c0d796950ce6006e011802d0ba225444778945277a233430385b101aa060c0d583fb11b60e24bca8065104a201440186a480331e2c3ca949b0419002e2d880052c460302003c0c1000b00240058175000a008c5508217134a105455380070666563415d80410236193c00d864500324dd2005c005008e2a9a002c0a1289e0354004944f0016018c0148023031602f400791f51f3e3e6c40581ad002e48fc0ea8005012a16bc07980210ba2074a010c7bd128a252449f847d00cd002e011807100ae513c07d812101e6450c038802107ce0fa410681d50046058c038812101f602840048023005e18f4005810322aa0e1408c4021804601c4097810b0042040c017402380c6008c04683908047018c015822d006a03e401b802701e63df40114037818200d6015822d0046009c07980a104f600cea2780d4805700240e9802b004618c40b282fd2db2251448e80332002578407e8735153e0302019c0230c6200ac0b280c1014e0752015c0230c62059401380f30056034417e87bb005a15bcb6c894927ea251446687bb01a603546ce81a507f60d4ca7f402b80120bf4011863102ca51b407e811103a65b644a2891d20020752013c02b01a600cc011808d045a009c30480c10c720284b2380d48067008c015802d01a60bf4bd080b91abe05a4aef80b6805b00240e9402b8012074c0118631038a0594c29802d0056008c31881c502ca51b408881d480574aec4a293bd005500b60118631257625149de891d038a0594c2982fd200203f4a36802b81aa4164060402580ae0302011c087002d006601b8248802308d400b40098022016400c80b1011600fc08f90b30022002402480ef007e016400c8055060e02c406780231f2a00ac045811f00a254c200cc0110012016401f811f004a139427180cb005a00640628043050e00cc01a807f00c20e14afd4043805a004402c803f023e0064035862d004a031412380cb008608cc2cf859d0b222b842ea4043805a004400c80090092016401f811f00d6139413b80ef01d2008c7ca823880330024024801100b200fc08f802501de18ac049808b0d920064021804d215a3fec2e687c700bd010e05a90b30b9a) (q (ReplayFast.packedGroup 4 0xc01180271d9e1734024806d24fd0046016800d0f8e4014011800f240500260058009005a0034005801100060592008c06300060044096884323d64a4420f815924e9004603183e7041a018ca6788dd0d0a06dc3e594030b9a000c1f48195107e02e419b87a1031209e4313882115c217e411f400f82c200d2001c00b00060044004c02d00c60fa4011920323ce0e440ab82f5211a46bc15180588007018c002802d0c620034004822d0366000a004c00f02b200b40318023020a0024009d27f083e4a62004c02d00c6034c0fe86310012003431783e9007e00dc0b08047067200641fb83e7041a4e143dc983b0181003e031801301a50026016800f0c6200343e38415134a4f9439a802d00c6008cb8f804d12961aec004897700360c1420d841f0095003e031802d0c6200343e386130046009c31c894b12ee003c00d40138102479a001c0032595003e39a93e4801b005c03180f3001a09ec0198012801b184c01180f32d1616c44a38949275a24fc050800d10321fec03183e72ece0334106400d81e61e4c3ca878b00460834031800507d2003c06983e90f221e541e2929923ce05540a781590286446c9389153023a00344149230801f02dcc63818d000216e2005c00500c50026004800b05420162005c00b02aa20a48d7400b801e) (ReplayFast.packedGroup 3 0xb4031800703da002c00480030c260284007803101e6015c06082d30ffa07540378f9300a1003e03180030142002411d80d307ce083400780c107b60b4c037400f80c6000c050800900ae5e24079802901aa22dc0c2400780c6002c00780210dfa199c01f800900060284003823b01a60f9c10681b9047e0cdc02b80d501e601941fc400780c6000c05086fd0df200dc004803101e6015c2e283df032e067c09680070fea18642b8400f805a1aec01f8009008201cc02b824d018201840ea400d80c608748e74009805a003400487c7200a004400a802d00c6008c0079299083e00b4011815924fd0056031802d001a))) (q (ReplayFast.packedGroup 2 0x18c0078023000e0f9c106800307d206a412b82bb000a0284018805901e6013c069801187824782007c02d00c6001c01180092532107c93f806d0476195c02c400b805a008c951400780c600fc004800700ba001416940078012001c347868b0d1a3f9c2dc80b702d2018c016800505a6097c03481d4800f) (q (ReplayFast.packedGroup 1 0x544006400180c600b41f48023000e0f9c10680150002003c0048003000a028402c800b006203cc00880d318ea02dc220825e802300440314015805a) (ReplayFast.packedGroup 0 0x1c0008003005a018c0118005029a004a001c02d00c600040118007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37432 : (runProg 6 (evenMask 217) (s37432,get4 s37432 0) p37432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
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
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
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
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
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
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37432 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R u45 Z3113 45) 62),Z6480,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4142 u78 78),(R Z7393 u16 16),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1593 u23 23) u29 29),Z5051,(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2328 109),(R (R Z5572 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z152,Z3439,(R Z6767 u16 16),Z152⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4404 u23 23) u87 87),(R (R Z7686 u64 64) u128 128),(R (R Z983 u84 84) u87 87)⟩,⟨Z1847,(R Z5167 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z5768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z305,Z3649,Z6944,Z305⟩,⟨(R Z1146 u94 94),(R Z4791 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 Z2025 104),Z5289,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R u113 Z2719 113),Z6042,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z485,Z3837,Z7227,Z485⟩,⟨Z1367,Z4932,Z1367,Z1367⟩,⟨(R u43 Z2223 43),Z5439,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R Z6562 u92 92),(R u65 Z28 65)⟩,⟨Z767,Z4204,Z7429,Z767⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5079 u78 78) u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5608,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z182,Z3496,Z6794,Z182⟩,⟨Z1002,Z4496,Z7827,Z1002⟩,⟨(R u104 Z1880 104),(R Z5196 u84 84),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2586 49),Z5836,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3683,Z7018,(R Z352 u87 87)⟩,⟨Z1243,(R (R Z4821 u23 23) u87 87),Z1243,Z1243⟩,⟨(R u104 Z2087 104),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2770,Z6092,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z519 43),Z3876,(R Z7295 u16 16),(R u43 Z519 43)⟩,⟨Z1412,Z4958,Z1412,Z1412⟩,⟨(R u107 Z2240 107),Z5493,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2976,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,Z6676,(R u1 Z45 1)⟩,⟨(R Z824 u78 78),(R Z4276 u84 84),(R Z7502 u92 92),(R Z824 u78 78)⟩,⟨Z1742,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1742,Z1742⟩,⟨(R Z2484 u128 128),Z5651,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3553,(R (R Z6877 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1095,Z4628,Z1095,Z1095⟩,⟨Z1943,Z5219,Z1943,Z1943⟩,⟨Z2637,Z5964,Z2637,Z2637⟩⟩,⟨⟨Z387,Z3737,(R Z7066 u16 16),Z387⟩,⟨(R u93 Z1292 93),Z4859,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5362 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,Z6154,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3996 u23 23) u87 87),(R Z7328 u16 16),(R u107 Z558 107)⟩,⟨Z1430,(R (R Z4978 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u107 Z2272 107),(R (R Z5518 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3016 43),Z6342,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3393,(R (R Z6712 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z906,(R (R Z4371 u23 23) u87 87),(R (R Z7626 u64 64) u128 128),Z906⟩,⟨Z1780,(R Z5135 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2514 113),Z5695,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z271,Z3608,(R Z6920 u16 16),Z271⟩,⟨(R u30 Z1113 30),Z4745,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u104 Z1982 104),Z5246,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2675,Z6010,Z2675,Z2675⟩⟩,⟨⟨Z429,Z3795,(R (R Z7172 u64 64) u128 128),Z429⟩,⟨(R u30 Z1325 30),(R Z4912 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2200,(R Z5411 u84 84),Z2200,Z2200⟩,⟨(R (R Z2861 u40 40) u64 64),Z6206,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4068 u23 23) u87 87),(R (R Z7358 u16 16) u92 92),(R Z612 u92 92)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5016,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z5547 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R (R Z6400 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3145 109),(R (R Z6492 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R Z4160 u78 78),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z693 u16 16)⟩,⟨(R u93 Z1602 93),(R Z5061 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5577 u23 23) u87 87),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z159,Z3458,(R Z6776 u16 16),Z159⟩,⟨Z990,Z4421,(R (R Z7729 u64 64) u128 128),Z990⟩,⟨Z1861,(R Z5175 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z5778,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3654,Z6967,(R Z321 u23 23)⟩,⟨Z1216,Z4800,Z1216,Z1216⟩,⟨Z2048,Z5300,Z2048,Z2048⟩,⟨Z2731,Z6054,Z2731,Z2731⟩⟩,⟨⟨Z499,Z3858,(R (R Z7237 u64 64) u128 128),Z499⟩,⟨Z1381,(R (R (R Z4938 u23 23) u84 84) u87 87),Z1381,Z1381⟩,⟨(R u107 Z2227 107),Z5446,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z6268 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),Z6616,(R u65 Z32 65)⟩,⟨Z775,Z4220,(R (R Z7443 u64 64) u128 128),Z775⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5084 u78 78) u84 84),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5614,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3505,(R (R Z6805 u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1006,Z4560,(R (R Z7845 u64 64) u128 128),Z1006⟩,⟨Z1890,(R Z5203 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2602 113),Z5854,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,Z3707,Z7032,Z359⟩,⟨(R Z1251 u87 87),Z4826,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u104 Z2091 104),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R Z2781 u126 126),(R (R Z6100 u64 64) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u43 Z528 43),Z3882,(R Z7303 u16 16),(R u43 Z528 43)⟩,⟨Z1418,Z4963,Z1418,Z1418⟩,⟨(R u43 Z2244 43),Z5500,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2988,Z6300,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z6684,(R u65 Z65 65)⟩,⟨(R Z829 u78 78),(R Z4300 u84 84),(R Z7527 u92 92),(R Z829 u78 78)⟩,⟨Z1754,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z5666,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3560,Z6886,(R u65 Z237 65)⟩,⟨Z1099,Z4676,Z1099,Z1099⟩,⟨Z1962,(R (R Z5225 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2647,Z5972,Z2647,Z2647⟩⟩,⟨⟨Z391,Z3760,Z7079,Z391⟩,⟨(R u30 Z1308 30),Z4867,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5376 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R (R Z6166 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R Z586 u16 16),Z4016,(R (R Z7333 u16 16) u92 92),(R Z586 u16 16)⟩,⟨Z1439,Z4987,Z1439,Z1439⟩,⟨(R u107 Z2276 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3033 107),(R Z6362 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R Z6721 u92 92),(R u65 Z115 65)⟩,⟨Z927,(R (R Z4376 u23 23) u87 87),(R (R Z7642 u64 64) u128 128),Z927⟩,⟨(R u43 Z1789 43),(R Z5150 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z5706,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z283,Z3614,(R Z6928 u16 16),Z283⟩,⟨Z1124,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1124,Z1124⟩,⟨Z1988,Z5253,Z1988,Z1988⟩,⟨(R Z2679 u84 84),Z6018,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z459,Z3811,(R (R Z7178 u16 16) u92 92),Z459⟩,⟨Z1343,(R Z4916 u78 78),Z1343,Z1343⟩,⟨Z2204,(R (R Z5421 u23 23) u87 87),Z2204,Z2204⟩,⟨(R (R Z2866 u40 40) u64 64),Z6218,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4092,(R Z7373 u16 16),(R Z616 u92 92)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z5023,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u109 Z2314 109),(R (R Z5555 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3078 u64 64),Z6434,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R u30 Z3165 30) 62),(R (R Z6530 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R Z4176 u78 78),Z7406,(R Z747 u16 16)⟩,⟨(R u93 Z1610 93),(R Z5067 u78 78),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2336 45),(R (R Z5583 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z163,Z3464,Z6780,Z163⟩,⟨Z994,Z4457,(R (R (R Z7747 u64 64) u92 92) u128 128),Z994⟩,⟨(R u104 Z1869 104),(R Z5182 u78 78),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2556 113),Z5796,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z335,Z3671,Z6978,Z335⟩,⟨Z1221,Z4810,Z1221,Z1221⟩,⟨(R u104 Z2079 104),Z5307,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u62 Z2745 62),Z6072,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z506 u78 78),Z3862,(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z506 u78 78)⟩,⟨Z1385,(R Z4947 u84 84),Z1385,Z1385⟩,⟨(R u107 Z2232 107),Z5451,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2957 62),(R Z6280 u16 16),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R (R Z6628 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z810,Z4252,(R (R (R Z7452 u64 64) u92 92) u128 128),Z810⟩,⟨Z1678,(R Z5094 u78 78),Z1678,Z1678⟩,⟨Z2435,Z5629,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3521,Z6827,Z194⟩,⟨Z1042,Z4585,(R (R Z7851 u64 64) u128 128),Z1042⟩,⟨(R u45 Z1905 45),(R (R Z5208 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),Z5863,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3713,Z7050,(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1276 u29 29),Z4834,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u104 Z2095 104),(R Z5342 u84 84),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R Z2785 u126 126),Z6110,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3886,(R Z7308 u16 16),(R u107 Z542 107)⟩,⟨Z1422,(R (R Z4969 u23 23) u87 87),Z1422,Z1422⟩,⟨(R u43 Z2248 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2995 u126 126),(R Z6312 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,Z6692,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4321,(R (R Z7560 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,(R Z5122 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z5671,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3578,Z6905,Z249⟩,⟨(R u30 Z1104 30),Z4708,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1967 u40 40),(R (R Z5229 u23 23) u87 87),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2652,Z5982,Z2652,Z2652⟩⟩,⟨⟨(R u104 Z395 104),Z3764,(R (R Z7117 u64 64) u128 128),(R u104 Z395 104)⟩,⟨(R u30 Z1314 30),Z4891,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2169,(R Z5381 u84 84),Z2169,Z2169⟩,⟨(R Z2837 u87 87),Z6174,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4048,(R Z7340 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1506 93),Z4993,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2299 45),(R (R Z5528 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3042 107),Z6382,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3415,(R Z6732 u16 16),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R (R Z4384 u23 23) u87 87),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z932 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5156 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z5757,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3620,Z6933,(R Z294 u78 78)⟩,⟨Z1131,Z4769,Z1131,Z1131⟩,⟨Z2008,Z5269,Z2008,Z2008⟩,⟨(R u49 Z2688 49),(R (R Z6025 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z471,Z3823,(R Z7186 u16 16),Z471⟩,⟨(R (R Z1356 u92 92) u94 94),Z4922,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z5425 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u104 Z2872 104),(R (R Z6230 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u45 Z625 45),Z4120,(R Z7380 u16 16),(R u45 Z625 45)⟩,⟨(R u62 (R u30 Z1538 30) 62),Z5035,(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u109 Z2320 109),(R (R Z5561 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6448 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u62 Z3179 62) u64 64),(R Z6552 u92 92),(R u65 Z24 65)⟩,⟨Z752,(R Z4192 u84 84),(R Z7413 u92 92),Z752⟩,⟨Z1625,(R Z5072 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2356 109),Z5593,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z174,Z3489,Z6788,Z174⟩,⟨Z998,Z4476,(R (R (R Z7765 u64 64) u92 92) u128 128),Z998⟩,⟨(R u104 Z1875 104),(R Z5189 u78 78),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2575,Z5807,Z2575,Z2575⟩⟩,⟨⟨Z348,Z3677,(R Z6999 u92 92),Z348⟩,⟨(R Z1225 u23 23),(R (R Z4816 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u104 Z2083 104),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u62 Z2754 62),Z6084,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z510 u78 78),Z3868,(R (R Z7289 u64 64) u128 128),(R Z510 u78 78)⟩,⟨(R Z1408 u92 92),(R (R Z4952 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2236 107),Z5482,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2963 62),(R Z6286 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,Z6646,(R u1 Z41 1)⟩,⟨Z820,(R Z4264 u84 84),(R (R Z7482 u64 64) u128 128),Z820⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5644,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3545,(R Z6844 u92 92),(R u1 Z206 1)⟩,⟨(R Z1067 u29 29),Z4600,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1925 109),Z5214,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z5954,Z2626,Z2626⟩⟩,⟨⟨Z382,Z3719,(R (R Z7058 u16 16) u92 92),Z382⟩,⟨Z1283,Z4840,Z1283,Z1283⟩,⟨(R u104 Z2099 104),(R Z5353 u84 84),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨Z2792,(R Z6130 u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u107 Z551 107),Z3934,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z551 107)⟩,⟨Z1426,(R (R Z4973 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u43 Z2252 43),(R (R Z5514 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,Z6330,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3378,(R (R Z6700 u64 64) u128 128),Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z4357,(R (R Z7577 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,(R Z5128 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z5679,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3601,(R (R Z6916 u64 64) u128 128),Z263⟩,⟨(R u30 Z1109 30),Z4736,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1975,(R (R Z5234 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2665,(R Z5992 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u104 Z399 104),Z3771,Z7165,(R u104 Z399 104)⟩,⟨(R u30 Z1320 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2178,(R Z5387 u84 84),Z2178,Z2178⟩,⟨Z2841,Z6190,Z2841,Z2841⟩⟩,⟨⟨Z596,(R Z4060 u84 84),(R Z7351 u16 16),Z596⟩,⟨(R (R u93 Z1513 93) u94 94),Z4999,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,Z6390,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,(R (R Z6747 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R Z958 u23 23),(R (R Z4396 u23 23) u87 87),(R (R Z7672 u64 64) u128 128),(R Z958 u23 23)⟩,⟨Z1833,(R Z5162 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z5762,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3637,Z6939,(R Z298 u78 78)⟩,⟨Z1140,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1140,Z1140⟩,⟨(R Z2017 u40 40),Z5279,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u113 Z2712 113),Z6034,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z478,Z3830,Z7200,Z478⟩,⟨Z1361,Z4927,Z1361,Z1361⟩,⟨(R u43 Z2218 43),(R (R Z5430 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R Z6244 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4133 u23 23) u78 78) u87 87),(R Z7389 u16 16),(R u109 Z657 109)⟩,⟨Z1578,Z5044,Z1578,Z1578⟩,⟨(R u109 Z2324 109),(R (R Z5566 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6466,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3117 45),Z6486,(R u1 Z5 1)⟩,⟨(R u30 Z677 30),(R Z4144 u78 78),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u30 Z677 30)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5057 u78 78) u84 84),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨Z2329,(R (R Z5573 u23 23) u87 87),Z2329,Z2329⟩⟩,⟨⟨Z156,Z3451,(R (R Z6769 u16 16) u92 92),Z156⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4408 u23 23) u87 87),(R (R Z7687 u64 64) u128 128),(R (R Z984 u84 84) u87 87)⟩,⟨Z1853,(R Z5169 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z5774,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3651,(R (R Z6945 u64 64) u128 128),Z309⟩,⟨(R Z1147 u94 94),(R Z4793 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 Z2032 104),Z5291,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R u113 Z2720 113),Z6044,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z3845,(R Z7228 u92 92),Z488⟩,⟨Z1372,Z4933,Z1372,Z1372⟩,⟨(R u43 Z2224 43),Z5440,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2916,(R (R Z6256 u16 16) u92 92),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u65 Z29 65)⟩,⟨Z772,Z4206,Z7430,Z772⟩,⟨Z1659,(R (R Z5080 u78 78) u84 84),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5609,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z185,Z3498,(R Z6796 u92 92),Z185⟩,⟨Z1003,Z4500,(R (R Z7829 u64 64) u128 128),Z1003⟩,⟨(R u104 Z1881 104),(R Z5199 u84 84),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2587 49),Z5839,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3684,(R (R Z7021 u64 64) u128 128),Z353⟩,⟨Z1247,(R (R Z4822 u23 23) u87 87),Z1247,Z1247⟩,⟨(R u104 Z2088 104),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2773,Z6094,Z2773,Z2773⟩⟩,⟨⟨(R u43 Z521 43),Z3878,(R Z7296 u16 16),(R u43 Z521 43)⟩,⟨Z1415,Z4959,Z1415,Z1415⟩,⟨(R u107 Z2241 107),Z5494,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2982,Z6294,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,Z6678,(R u65 Z62 65)⟩,⟨(R Z825 u78 78),(R Z4280 u84 84),Z7507,(R Z825 u78 78)⟩,⟨Z1743,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1743,Z1743⟩,⟨(R u49 Z2490 49),Z5663,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3555,(R (R Z6880 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1096,Z4632,Z1096,Z1096⟩,⟨Z1949,Z5221,Z1949,Z1949⟩,⟨Z2639,(R Z5966 u16 16),Z2639,Z2639⟩⟩,⟨⟨(R u104 Z388 104),Z3756,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u104 Z388 104)⟩,⟨(R u93 Z1293 93),Z4860,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5373 u84 84),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2818,Z6156,Z2818,Z2818⟩⟩,⟨⟨Z559,Z3997,(R Z7330 u16 16),Z559⟩,⟨Z1431,Z4979,Z1431,Z1431⟩,⟨(R u107 Z2273 107),(R (R Z5520 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R (R Z6346 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3394,(R Z6715 u16 16),(R u1 Z101 1)⟩,⟨Z907,(R (R Z4372 u23 23) u87 87),(R (R Z7629 u64 64) u128 128),Z907⟩,⟨Z1781,(R Z5137 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z5697,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,Z3609,(R (R Z6922 u16 16) u92 92),Z272⟩,⟨Z1114,Z4748,Z1114,Z1114⟩,⟨(R u104 Z1984 104),Z5249,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨(R Z2676 u84 84),Z6012,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R Z7175 u16 16),(R u65 Z437 65)⟩,⟨(R u30 Z1326 30),(R Z4913 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2201,(R Z5412 u84 84),Z2201,Z2201⟩,⟨(R Z2862 u64 64),Z6208,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z613,Z4076,(R (R Z7359 u16 16) u92 92),Z613⟩,⟨(R u93 Z1518 93),Z5017,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2311 45),(R (R Z5548 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z6404,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 (R u93 Z3147 93) 109),(R Z6494 u92 92),(R u1 Z16 1)⟩,⟨Z724,(R Z4166 u78 78),Z7398,Z724⟩,⟨Z1604,(R Z5064 u78 78),Z1604,Z1604⟩,⟨(R u45 Z2333 45),(R (R Z5578 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z160,Z3460,(R Z6777 u16 16),Z160⟩,⟨Z991,Z4423,(R (R Z7732 u64 64) u128 128),Z991⟩,⟨(R Z1862 u40 40),(R Z5178 u78 78),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2553 113),Z5785,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3656,(R (R Z6970 u64 64) u128 128),(R Z323 u23 23)⟩,⟨Z1218,Z4801,Z1218,Z1218⟩,⟨(R u104 Z2076 104),Z5302,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2734,Z6056,Z2734,Z2734⟩⟩,⟨⟨Z500,Z3859,Z7246,Z500⟩,⟨Z1382,(R Z4940 u84 84),Z1382,Z1382⟩,⟨(R u107 Z2228 107),Z5447,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z6274 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),Z6620,(R u65 Z34 65)⟩,⟨Z776,Z4224,(R Z7448 u92 92),Z776⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z5085 u78 78) u84 84),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5616,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3506,(R Z6819 u92 92),(R Z191 u84 84)⟩,⟨Z1007,Z4568,(R (R Z7847 u64 64) u128 128),Z1007⟩,⟨(R u45 Z1892 45),(R Z5204 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2603 113),Z5857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3708,(R (R Z7033 u64 64) u128 128),Z365⟩,⟨(R (R Z1252 u84 84) u87 87),Z4828,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u104 Z2092 104),(R (R (R Z5337 u23 23) u84 84) u87 87),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2782 u126 126),Z6102,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u43 Z530 43),Z3883,(R Z7304 u16 16),(R u43 Z530 43)⟩,⟨Z1419,Z4965,Z1419,Z1419⟩,⟨(R u43 Z2245 43),Z5502,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,Z6302,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R (R Z6686 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4312 u84 84),(R Z7528 u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z5667,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3561,Z6889,(R u65 Z239 65)⟩,⟨(R u30 Z1100 30),Z4680,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1964 u40 40),(R (R Z5226 u23 23) u87 87),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2648,Z5974,Z2648,Z2648⟩⟩,⟨⟨(R u104 Z392 104),Z3761,(R (R Z7081 u64 64) u128 128),(R u104 Z392 104)⟩,⟨Z1310,Z4870,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5377 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R (R Z6168 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z587 u16 16),Z4020,(R Z7336 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1503 93),Z4988,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2277 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3035 107),(R Z6364 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3401,Z6724,(R u65 Z116 65)⟩,⟨Z928,(R (R Z4381 u23 23) u87 87),(R Z7644 u92 92),Z928⟩,⟨Z1807,(R Z5151 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2519 113),Z5753,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3616,(R Z6930 u16 16),Z285⟩,⟨Z1125,(R Z4756 u78 78),Z1125,Z1125⟩,⟨Z1989,Z5255,Z1989,Z1989⟩,⟨(R Z2680 u84 84),Z6020,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z460,Z3813,(R Z7183 u16 16),Z460⟩,⟨Z1353,(R Z4918 u78 78),Z1353,Z1353⟩,⟨Z2205,(R (R Z5422 u23 23) u87 87),Z2205,Z2205⟩,⟨Z2867,Z6220,Z2867,Z2867⟩⟩,⟨⟨(R Z617 u92 92),Z4100,(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z617 u92 92)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z5026,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2315 109),(R (R Z5556 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,Z6440,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R u30 Z3176 30) 62),(R Z6540 u92 92),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z4178 u78 78),Z7407,(R Z748 u16 16)⟩,⟨(R u93 Z1611 93),(R Z5068 u78 78),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5585 u23 23) u87 87),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z164,Z3465,Z6781,Z164⟩,⟨Z995,Z4458,(R (R (R Z7753 u64 64) u92 92) u128 128),Z995⟩,⟨(R u104 Z1870 104),(R Z5184 u78 78),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2557 113),Z5803,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z3672,Z6980,Z341⟩,⟨(R Z1222 u23 23),Z4812,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u104 Z2080 104),Z5309,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u62 Z2748 62),Z6074,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z507 u78 78),Z3863,Z7276,(R Z507 u78 78)⟩,⟨Z1397,(R Z4948 u84 84),Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z5453,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2958 62),(R Z6281 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z6634,(R u1 Z38 1)⟩,⟨Z811,(R (R (R Z4257 u23 23) u84 84) u87 87),Z7464,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5631,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3522,(R (R Z6828 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4586,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1913,Z5209,Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z5867,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3715,(R (R Z7052 u64 64) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨Z1278,Z4835,Z1278,Z1278⟩,⟨(R u104 Z2096 104),(R Z5343 u84 84),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R Z2786 u126 126),Z6112,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z3910 u84 84),(R (R Z7310 u16 16) u92 92),(R u107 Z545 107)⟩,⟨Z1423,(R (R Z4970 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2996,Z6318,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3372,Z6694,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4324,(R (R Z7563 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R Z5123 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z5674,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z258,Z3583,Z6910,Z258⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨(R Z1969 u40 40),(R (R Z5230 u23 23) u87 87),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2659,Z5984,Z2659,Z2659⟩⟩,⟨⟨Z396,Z3765,(R (R (R Z7136 u64 64) u92 92) u128 128),Z396⟩,⟨Z1317,Z4902,Z1317,Z1317⟩,⟨Z2175,(R Z5382 u84 84),Z2175,Z2175⟩,⟨(R Z2838 u87 87),Z6178,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4050 u78 78),(R Z7341 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1507 93),Z4994,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2300 45),(R (R Z5529 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3044 107),Z6384,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z6733,(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R (R Z4385 u23 23) u87 87),Z7662,(R Z933 u84 84)⟩,⟨(R u107 Z1827 107),(R Z5158 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z5758,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3632,Z6934,(R Z295 u78 78)⟩,⟨Z1133,(R (R Z4770 u23 23) u87 87),Z1133,Z1133⟩,⟨Z2009,Z5270,Z2009,Z2009⟩,⟨(R u49 Z2693 49),(R (R Z6026 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z472,Z3826,(R (R (R Z7187 u16 16) u64 64) u128 128),Z472⟩,⟨(R Z1358 u94 94),(R (R Z4923 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2214 43),(R (R Z5426 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2873,(R (R Z6232 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z627 45),(R Z4124 u78 78),(R Z7381 u16 16),(R u45 Z627 45)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z5036,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,⟨(R u109 Z2321 109),(R (R Z5562 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6450,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R Z6554 u92 92),(R u65 Z25 65)⟩,⟨Z753,Z4194,Z7419,Z753⟩,⟨(R u30 Z1627 30),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2357 109),Z5594,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3491,Z6789,Z176⟩,⟨Z999,Z4480,(R (R (R Z7768 u64 64) u92 92) u128 128),Z999⟩,⟨(R u104 Z1876 104),(R Z5191 u78 78),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2576 49),Z5808,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3679,(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z349 u87 87)⟩,⟨Z1227,(R (R Z4817 u23 23) u87 87),Z1227,Z1227⟩,⟨(R u104 Z2084 104),(R (R (R Z5328 u23 23) u84 84) u87 87),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2757,Z6086,Z2757,Z2757⟩⟩,⟨⟨(R Z511 u78 78),Z3873,(R (R Z7291 u64 64) u128 128),(R Z511 u78 78)⟩,⟨(R Z1409 u92 92),Z4953,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2237 107),Z5485,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2965 62),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,Z6648,(R u1 Z42 1)⟩,⟨Z821,(R Z4268 u84 84),Z7484,Z821⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5646,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R (R (R Z6847 u64 64) u92 92) u128 128),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4604,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1930 109),Z5215,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z5956,Z2628,Z2628⟩⟩,⟨⟨(R u104 Z383 104),Z3722,(R Z7061 u16 16),(R u104 Z383 104)⟩,⟨Z1284,Z4841,Z1284,Z1284⟩,⟨(R u104 Z2100 104),(R Z5357 u84 84),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2795,Z6140,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),Z3976,(R Z7320 u16 16),(R u107 Z554 107)⟩,⟨Z1427,(R (R Z4974 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u107 Z2269 107),(R (R Z5515 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),Z6332,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,(R (R Z6705 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z883,Z4359,(R Z7593 u92 92),Z883⟩,⟨Z1777,(R Z5130 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z5684,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3602,(R Z6917 u16 16),Z267⟩,⟨(R u30 Z1110 30),(R (R Z4737 u23 23) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1979,Z5235,Z1979,Z1979⟩,⟨Z2666,Z5998,Z2666,Z2666⟩⟩,⟨⟨Z400,Z3773,(R (R Z7169 u64 64) u128 128),Z400⟩,⟨Z1321,(R Z4908 u78 78),Z1321,Z1321⟩,⟨Z2195,(R Z5393 u84 84),Z2195,Z2195⟩,⟨Z2844,(R Z6194 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z602,Z4061,(R (R (R Z7352 u16 16) u64 64) u128 128),Z602⟩,⟨(R (R u93 Z1514 93) u94 94),Z5001,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2307 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3061,Z6392,Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z139,Z3434,(R Z6748 u16 16),Z139⟩,⟨(R Z959 u23 23),(R (R Z4397 u23 23) u87 87),(R (R Z7681 u64 64) u128 128),(R Z959 u23 23)⟩,⟨Z1837,(R Z5164 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z5763,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3639,Z6941,(R Z299 u78 78)⟩,⟨(R Z1142 u94 94),(R Z4787 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2018 u40 40),Z5281,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u113 Z2713 113),Z6036,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z480,Z3831,(R (R Z7201 u64 64) u128 128),Z480⟩,⟨Z1362,Z4928,Z1362,Z1362⟩,⟨(R u43 Z2219 43),Z5431,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u104 Z2882 104),(R Z6246 u16 16),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7390 u16 16),(R u109 Z659 109)⟩,⟨Z1579,Z5046,Z1579,Z1579⟩,⟨(R u109 Z2325 109),(R (R Z5567 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z6474,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3119 45),Z6488,(R u1 Z8 1)⟩,⟨(R u30 Z679 30),(R Z4152 u78 78),(R Z7395 u16 16),(R u30 Z679 30)⟩,⟨(R u93 Z1599 93),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2330 45),(R (R Z5574 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z157,Z3452,(R Z6774 u16 16),Z157⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4412 u23 23) u87 87),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1858 u40 40),(R Z5171 u78 78),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2550 113),Z5775,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z315,Z3652,(R (R Z6958 u64 64) u128 128),Z315⟩,⟨Z1201,(R Z4796 u84 84),Z1201,Z1201⟩,⟨Z2038,Z5292,Z2038,Z2038⟩,⟨(R u113 Z2725 113),Z6046,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z489,Z3847,Z7233,Z489⟩,⟨Z1377,Z4934,Z1377,Z1377⟩,⟨(R u43 Z2225 43),Z5442,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2928 113),(R Z6264 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3236 u64 64),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u65 Z30 65)⟩,⟨Z773,Z4208,(R (R Z7433 u64 64) u128 128),Z773⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5082 u78 78) u84 84),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5611,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3500,Z6801,(R Z188 u84 84)⟩,⟨Z1004,Z4512,(R (R Z7831 u64 64) u128 128),Z1004⟩,⟨(R u104 Z1882 104),(R Z5200 u84 84),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2588 49),Z5840,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3686,Z7027,Z354⟩,⟨(R (R Z1249 u84 84) u87 87),(R (R Z4823 u23 23) u87 87),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u104 Z2089 104),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2776,Z6096,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z522 43),Z3880,(R (R Z7297 u16 16) u92 92),(R u43 Z522 43)⟩,⟨Z1416,Z4960,Z1416,Z1416⟩,⟨Z2242,Z5495,Z2242,Z2242⟩,⟨Z2986,Z6296,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z6680,(R u65 Z63 65)⟩,⟨(R Z826 u78 78),(R Z4284 u84 84),(R (R Z7511 u64 64) u128 128),(R Z826 u78 78)⟩,⟨Z1745,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1745,Z1745⟩,⟨(R u49 Z2491 49),Z5664,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3557,(R (R Z6883 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u30 Z1097 30),Z4636,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1950,(R (R Z5222 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2645,(R Z5968 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u104 Z389 104),Z3758,Z7068,(R u104 Z389 104)⟩,⟨Z1304,Z4861,Z1304,Z1304⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5374 u84 84),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,Z6160,Z2821,Z2821⟩⟩,⟨⟨Z565,Z4004,(R (R (R Z7331 u16 16) u64 64) u128 128),Z565⟩,⟨Z1432,Z4981,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),(R (R Z6348 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3395,Z6716,(R u1 Z102 1)⟩,⟨Z908,(R (R Z4373 u23 23) u87 87),(R (R Z7632 u64 64) u128 128),Z908⟩,⟨Z1782,(R Z5148 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2516 113),Z5699,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z273,Z3612,(R Z6925 u16 16),Z273⟩,⟨(R u30 Z1115 30),(R Z4751 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u104 Z1985 104),Z5250,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R Z2677 u84 84),Z6014,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z7176 u16 16),(R u65 Z440 65)⟩,⟨Z1341,(R Z4914 u78 78),Z1341,Z1341⟩,⟨Z2202,(R (R Z5418 u23 23) u87 87),Z2202,Z2202⟩,⟨(R (R Z2864 u40 40) u64 64),Z6214,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4084,(R (R Z7360 u16 16) u92 92),(R Z614 u92 92)⟩,⟨(R u30 Z1531 30),Z5018,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2312 45),(R (R Z5550 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3076,Z6424,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),Z6508,(R u1 Z18 1)⟩,⟨Z741,(R Z4168 u78 78),Z7399,Z741⟩,⟨Z1605,(R Z5065 u78 78),Z1605,Z1605⟩,⟨(R u45 Z2334 45),(R (R Z5580 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z161,Z3462,(R (R (R Z6778 u16 16) u64 64) u128 128),Z161⟩,⟨Z992,Z4432,(R Z7743 u92 92),Z992⟩,⟨(R Z1863 u40 40),(R Z5179 u78 78),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2554 113),Z5787,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3661,Z6975,Z328⟩,⟨Z1219,Z4804,Z1219,Z1219⟩,⟨(R u104 Z2077 104),Z5303,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u62 Z2736 62),Z6058,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z501,Z3860,(R (R Z7247 u64 64) u128 128),Z501⟩,⟨Z1383,(R Z4942 u84 84),Z1383,Z1383⟩,⟨(R u107 Z2229 107),Z5449,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2947 62),(R Z6276 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩⟩,⟨⟨⟨Z35,(R Z3262 u128 128),Z6624,Z35⟩,⟨Z808,Z4232,(R Z7449 u92 92),Z808⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5087 u78 78) u84 84),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5621,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3517,Z6824,(R Z192 u84 84)⟩,⟨Z1008,Z4572,(R (R Z7848 u64 64) u128 128),Z1008⟩,⟨(R u45 Z1898 45),(R Z5205 u84 84),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2604 113),Z5859,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3710,(R (R Z7035 u64 64) u128 128),(R (R Z375 u16 16) u40 40)⟩,⟨Z1254,Z4829,Z1254,Z1254⟩,⟨(R u104 Z2093 104),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2783,(R Z6106 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z531 43),Z3884,(R Z7305 u16 16),(R u43 Z531 43)⟩,⟨Z1420,(R (R Z4966 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z5503,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2993 u126 126),Z6304,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R (R Z6688 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4313 u23 23) u87 87),(R Z7529 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1756,(R Z5117 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z5668,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z244,Z3572,(R (R Z6900 u64 64) u128 128),Z244⟩,⟨Z1102,Z4692,Z1102,Z1102⟩,⟨(R Z1965 u40 40),(R (R Z5227 u23 23) u87 87),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2650,Z5976,Z2650,Z2650⟩⟩,⟨⟨Z393,Z3762,(R (R Z7094 u64 64) u128 128),Z393⟩,⟨(R u30 Z1312 30),Z4873,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5378 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2835 u87 87),(R Z6170 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4032,(R Z7338 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1504 93),Z4990,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2278 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3037 107),Z6374,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3403,Z6727,(R u65 Z117 65)⟩,⟨(R Z930 u84 84),(R (R Z4382 u23 23) u87 87),(R Z7647 u92 92),(R Z930 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5152 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z5754,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3617,(R (R (R Z6931 u16 16) u64 64) u128 128),Z289⟩,⟨Z1127,(R Z4762 u78 78),Z1127,Z1127⟩,⟨Z1994,Z5257,Z1994,Z1994⟩,⟨Z2681,Z6022,Z2681,Z2681⟩⟩,⟨⟨Z466,Z3816,(R Z7184 u16 16),Z466⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4920 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2206,(R (R Z5423 u23 23) u87 87),Z2206,Z2206⟩,⟨(R u104 Z2869 104),Z6222,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z618,Z4104,(R Z7378 u16 16),Z618⟩,⟨(R u30 Z1536 30),Z5031,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2316 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3092,Z6444,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R u30 Z3177 30) 62),(R Z6542 u92 92),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R Z4186 u78 78),(R (R Z7410 u64 64) u128 128),(R Z749 u16 16)⟩,⟨(R u93 Z1614 93),(R Z5069 u78 78),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2338 45),Z5588,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3467,(R Z6783 u92 92),Z165⟩,⟨Z996,Z4460,(R (R (R Z7762 u64 64) u92 92) u128 128),Z996⟩,⟨Z1873,(R Z5186 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z5804,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z3674,(R (R Z6981 u64 64) u128 128),Z344⟩,⟨(R Z1223 u23 23),(R (R Z4813 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u104 Z2081 104),Z5311,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u62 Z2749 62),Z6076,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z508 u78 78),Z3864,Z7285,(R Z508 u78 78)⟩,⟨Z1404,(R Z4949 u84 84),Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z5478,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z2959 62),(R Z6284 u16 16),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,Z6638,(R u1 Z39 1)⟩,⟨Z812,(R (R (R Z4259 u23 23) u84 84) u87 87),Z7471,Z812⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5639,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3524,(R (R Z6838 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4588,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 Z1918 109),Z5210,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z5875,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z380,Z3716,(R Z7054 u16 16),Z380⟩,⟨(R Z1279 u29 29),Z4837,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u104 Z2097 104),(R Z5348 u84 84),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2787,Z6114,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z3918 u23 23) u87 87),(R Z7315 u16 16),(R u107 Z547 107)⟩,⟨Z1424,(R (R Z4971 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u43 Z2250 43),(R (R Z5512 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2997 u126 126),Z6320,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3373,Z6696,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4340,(R (R Z7566 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z5124 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z5675,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3598,Z6913,Z261⟩,⟨(R u30 Z1106 30),(R Z4733 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u104 Z1970 104),(R (R Z5231 u23 23) u87 87),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2660,Z5986,Z2660,Z2660⟩⟩,⟨⟨(R u104 Z397 104),Z3767,(R (R Z7157 u64 64) u128 128),(R u104 Z397 104)⟩,⟨(R u30 Z1318 30),(R Z4904 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2176,(R Z5384 u84 84),Z2176,Z2176⟩,⟨(R Z2839 u87 87),Z6184,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z592,(R Z4052 u78 78),(R (R (R Z7342 u16 16) u64 64) u128 128),Z592⟩,⟨(R u93 Z1509 93),Z4996,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2301 45),(R (R Z5531 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3045 107),Z6386,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3418,Z6736,(R u65 Z127 65)⟩,⟨Z934,(R (R Z4388 u23 23) u87 87),(R (R Z7666 u64 64) u128 128),Z934⟩,⟨(R u107 Z1828 107),(R Z5159 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z5760,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z296,Z3633,(R Z6936 u92 92),Z296⟩,⟨Z1134,Z4775,Z1134,Z1134⟩,⟨Z2012,Z5271,Z2012,Z2012⟩,⟨(R u49 Z2694 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z475,Z3828,Z7191,Z475⟩,⟨(R (R Z1359 u92 92) u94 94),Z4924,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z5427 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2876 104),(R Z6236 u16 16),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4128 u78 78) u84 84),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z631 45)⟩,⟨(R u30 (R Z1540 u29 29) 30),Z5042,(R u30 (R Z1540 u29 29) 30),(R u30 (R Z1540 u29 29) 30)⟩,⟨(R u109 Z2322 109),(R (R Z5563 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3102 u92 92),(R Z6454 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3229,(R Z6558 u92 92),(R u65 Z26 65)⟩,⟨Z756,Z4196,(R (R Z7422 u64 64) u128 128),Z756⟩,⟨Z1630,(R (R Z5076 u78 78) u84 84),Z1630,Z1630⟩,⟨(R u109 Z2360 109),Z5595,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,Z3493,Z6790,Z178⟩,⟨Z1000,Z4484,Z7799,Z1000⟩,⟨Z1877,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1877,Z1877⟩,⟨(R u49 Z2578 49),Z5829,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3680,Z7012,(R Z350 u87 87)⟩,⟨Z1241,(R (R Z4818 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u104 Z2085 104),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2763,Z6088,Z2763,Z2763⟩⟩,⟨⟨Z512,Z3874,(R Z7293 u16 16),Z512⟩,⟨(R Z1410 u92 92),Z4954,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z5487,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2970,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R (R Z6650 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z822,(R Z4273 u84 84),(R (R Z7485 u64 64) u128 128),Z822⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u104 Z2476 104),Z5647,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3547,Z6859,(R u65 Z225 65)⟩,⟨(R u93 Z1077 93),Z4608,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1931 109),Z5217,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2633,Z5960,Z2633,Z2633⟩⟩,⟨⟨Z384,Z3733,(R Z7063 u16 16),Z384⟩,⟨(R u93 Z1286 93),Z4846,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2101 104),(R Z5358 u84 84),(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2801,Z6144,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),(R Z3980 u78 78),(R (R Z7322 u16 16) u92 92),(R u107 Z556 107)⟩,⟨Z1428,(R (R Z4975 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u107 Z2270 107),(R (R Z5516 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3009 43),Z6334,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3382,(R (R Z6708 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z904,(R (R Z4369 u23 23) u87 87),(R (R (R Z7596 u64 64) u92 92) u128 128),Z904⟩,⟨Z1778,(R Z5132 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2512 113),Z5687,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z268,Z3603,(R Z6918 u16 16),Z268⟩,⟨Z1111,Z4739,Z1111,Z1111⟩,⟨(R u104 Z1980 104),Z5242,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2668,Z6000,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z414 1),Z3774,Z7170,(R u1 Z414 1)⟩,⟨Z1323,(R Z4909 u78 78),Z1323,Z1323⟩,⟨Z2196,(R Z5404 u84 84),Z2196,Z2196⟩,⟨Z2847,Z6202,Z2847,Z2847⟩⟩,⟨⟨Z606,Z4062,(R (R Z7355 u16 16) u92 92),Z606⟩,⟨(R (R u93 Z1515 93) u94 94),Z5013,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z5545 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,Z6394,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z141,Z3436,Z6761,Z141⟩,⟨Z960,(R (R Z4399 u23 23) u87 87),Z7683,Z960⟩,⟨Z1840,(R Z5165 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z5764,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3641,Z6942,Z300⟩,⟨(R Z1143 u94 94),(R Z4789 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2020 u40 40),Z5282,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6038 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z482,Z3833,Z7203,Z482⟩,⟨Z1365,Z4929,Z1365,Z1365⟩,⟨(R u43 Z2221 43),Z5434,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u104 Z2885 104),(R Z6248 u16 16),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1582,Z5048,Z1582,Z1582⟩,⟨(R u109 Z2326 109),(R (R Z5569 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6476,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R (R Z6490 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u30 Z688 30),(R Z4156 u78 78),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u30 Z688 30)⟩,⟨(R u93 Z1601 93),(R Z5060 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2331 45),(R (R Z5576 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z158,Z3454,(R Z6775 u16 16),Z158⟩,⟨(R Z988 u87 87),(R (R Z4420 u23 23) u87 87),(R (R Z7726 u64 64) u128 128),(R Z988 u87 87)⟩,⟨(R Z1859 u40 40),(R Z5172 u78 78),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2551 113),Z5776,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z318,Z3653,Z6959,Z318⟩,⟨Z1214,(R (R Z4799 u23 23) u87 87),Z1214,Z1214⟩,⟨Z2041,Z5299,Z2041,Z2041⟩,⟨(R u113 Z2726 113),Z6048,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z495,Z3854,Z7234,Z495⟩,⟨Z1378,Z4936,Z1378,Z1378⟩,⟨(R u107 Z2226 107),Z5445,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2930 113),(R Z6266 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u128 128),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u65 Z31 65)⟩,⟨Z774,Z4216,Z7442,Z774⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5083 u78 78) u84 84),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5612,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z189,Z3501,Z6802,Z189⟩,⟨Z1005,Z4556,(R (R Z7832 u64 64) u128 128),Z1005⟩,⟨Z1887,(R Z5202 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2591 49),Z5842,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,Z3688,(R (R Z7030 u64 64) u128 128),Z356⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R Z4825 u23 23) u87 87),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u104 Z2090 104),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2779,(R (R Z6098 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),Z3881,(R Z7302 u16 16),(R u43 Z525 43)⟩,⟨Z1417,Z4961,Z1417,Z1417⟩,⟨(R u43 Z2243 43),Z5499,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2987,Z6298,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,Z6682,(R u65 Z64 65)⟩,⟨(R Z827 u78 78),(R Z4292 u84 84),(R Z7526 u92 92),(R Z827 u78 78)⟩,⟨Z1746,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1746,Z1746⟩,⟨(R u49 Z2492 49),Z5665,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3559,(R Z6885 u16 16),(R u65 Z233 65)⟩,⟨Z1098,Z4648,Z1098,Z1098⟩,⟨Z1953,(R (R Z5223 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2646,Z5970,Z2646,Z2646⟩⟩,⟨⟨Z390,Z3759,Z7075,Z390⟩,⟨Z1307,Z4865,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5375 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,Z6162,Z2827,Z2827⟩⟩,⟨⟨Z579,Z4012,(R Z7332 u16 16),Z579⟩,⟨Z1433,Z4983,Z1433,Z1433⟩,⟨(R u107 Z2275 107),(R (R Z5523 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3031 107),Z6356,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,Z6719,(R u1 Z104 1)⟩,⟨Z926,(R (R Z4375 u23 23) u87 87),(R Z7633 u92 92),Z926⟩,⟨Z1784,(R Z5149 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z5701,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3613,(R Z6927 u16 16),Z276⟩,⟨Z1122,(R (R Z4752 u78 78) u84 84),Z1122,Z1122⟩,⟨Z1986,Z5252,Z1986,Z1986⟩,⟨(R Z2678 u84 84),Z6016,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z455,Z3810,(R Z7177 u16 16),Z455⟩,⟨Z1342,(R Z4915 u78 78),Z1342,Z1342⟩,⟨Z2203,(R (R Z5419 u23 23) u87 87),Z2203,Z2203⟩,⟨(R (R Z2865 u40 40) u64 64),Z6216,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4088,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z615 u92 92)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5020,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2313 109),(R (R Z5553 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3077 u64 64),Z6432,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),Z6518,(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4172 u78 78),(R Z7401 u92 92),(R Z746 u16 16)⟩,⟨Z1608,(R Z5066 u78 78),Z1608,Z1608⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5581 u23 23) u87 87),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z162,Z3463,Z6779,Z162⟩,⟨Z993,Z4448,(R Z7744 u92 92),Z993⟩,⟨Z1866,(R Z5180 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2555 113),Z5792,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3670,Z6977,Z331⟩,⟨Z1220,Z4809,Z1220,Z1220⟩,⟨(R u104 Z2078 104),Z5304,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 Z2742 62),(R Z6062 u92 92),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z505,Z3861,(R Z7255 u92 92),Z505⟩,⟨Z1384,(R Z4946 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z5450,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2952 62),(R Z6278 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,(R (R Z6626 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z809,Z4240,(R Z7451 u92 92),Z809⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5622,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3519,Z6825,(R Z193 u84 84)⟩,⟨Z1009,Z4576,(R (R Z7850 u64 64) u128 128),Z1009⟩,⟨(R u45 Z1904 45),(R Z5207 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),Z5861,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3712,(R (R Z7036 u64 64) u128 128),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1275 u29 29),Z4830,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u104 Z2094 104),(R Z5340 u84 84),(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R Z2784 u126 126),(R Z6108 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u43 Z532 43),Z3885,(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z532 43)⟩,⟨Z1421,(R (R Z4967 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u43 Z2247 43),Z5505,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2994 u126 126),(R Z6310 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z6690,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4315 u23 23) u87 87),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1768,(R Z5121 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z5669,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3575,(R Z6901 u16 16),Z247⟩,⟨(R u30 Z1103 30),Z4696,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1966 u40 40),(R (R Z5228 u23 23) u87 87),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2651,Z5980,Z2651,Z2651⟩⟩,⟨⟨(R u104 Z394 104),Z3763,Z7113,(R u104 Z394 104)⟩,⟨(R u30 Z1313 30),Z4880,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2155,(R Z5379 u84 84),Z2155,Z2155⟩,⟨(R Z2836 u87 87),(R Z6172 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z589,Z4036,(R Z7339 u16 16),Z589⟩,⟨(R u93 Z1505 93),Z4992,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2294,(R (R Z5527 u23 23) u87 87),Z2294,Z2294⟩,⟨(R u107 Z3041 107),Z6376,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R (R Z6730 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R (R Z4383 u23 23) u87 87),(R Z7650 u92 92),(R Z931 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5153 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z5755,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3619,Z6932,Z292⟩,⟨Z1128,(R Z4765 u78 78),Z1128,Z1128⟩,⟨Z1996,Z5268,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6024,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z470,Z3817,(R Z7185 u16 16),Z470⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4921 u84 84),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z5424 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z6226,Z2870,Z2870⟩⟩,⟨⟨(R u45 Z622 45),Z4108,(R Z7379 u16 16),(R u45 Z622 45)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z5033,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u109 Z2317 109),(R (R Z5560 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),(R (R Z6446 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R u30 Z3178 30) 62),(R Z6550 u92 92),(R u65 Z23 65)⟩,⟨Z750,(R Z4188 u78 78),Z7411,Z750⟩,⟨(R Z1623 u87 87),(R Z5070 u78 78),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5592,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z172,Z3488,Z6786,Z172⟩,⟨Z997,Z4468,(R Z7764 u92 92),Z997⟩,⟨(R u104 Z1874 104),(R Z5187 u78 78),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2574,Z5806,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u87 87),Z3675,(R Z6997 u92 92),(R Z347 u87 87)⟩,⟨(R Z1224 u23 23),(R (R Z4814 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u104 Z2082 104),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2750,Z6082,Z2750,Z2750⟩⟩,⟨⟨Z509,Z3866,(R (R Z7286 u64 64) u128 128),Z509⟩,⟨(R Z1407 u92 92),(R Z4951 u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2235 107),Z5480,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2962,(R Z6285 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,Z6640,(R u1 Z40 1)⟩,⟨Z813,(R (R (R Z4260 u23 23) u84 84) u87 87),Z7479,Z813⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5640,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3525,(R Z6843 u92 92),(R u1 Z201 1)⟩,⟨(R Z1065 u23 23),Z4592,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1924 109),Z5213,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z5953,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z381,Z3718,(R Z7056 u16 16),Z381⟩,⟨(R u93 Z1281 93),Z4839,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2098 104),(R Z5349 u84 84),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨Z2789,Z6124,Z2789,Z2789⟩⟩,⟨⟨(R u107 Z548 107),Z3926,(R Z7316 u16 16),(R u107 Z548 107)⟩,⟨Z1425,(R (R Z4972 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u43 Z2251 43),(R (R Z5513 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2998 u126 126),Z6322,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3375,(R (R Z6698 u64 64) u128 128),Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z4352,Z7574,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,(R Z5126 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z5677,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3599,Z6914,Z262⟩,⟨Z1107,(R Z4735 u84 84),Z1107,Z1107⟩,⟨(R u104 Z1973 104),(R (R Z5232 u23 23) u87 87),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2662,(R Z5990 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u104 Z398 104),Z3769,Z7163,(R u104 Z398 104)⟩,⟨(R u30 Z1319 30),(R (R Z4905 u78 78) u84 84),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2177,(R Z5385 u84 84),Z2177,Z2177⟩,⟨Z2840,Z6186,Z2840,Z2840⟩⟩,⟨⟨Z593,Z4056,(R (R Z7343 u16 16) u92 92),Z593⟩,⟨(R u93 Z1510 93),Z4997,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2303 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3047,Z6388,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,Z6745,(R u65 Z128 65)⟩,⟨(R Z957 u23 23),(R (R Z4392 u23 23) u87 87),Z7669,(R Z957 u23 23)⟩,⟨(R u107 Z1830 107),(R Z5161 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z5761,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3635,Z6938,(R Z297 u78 78)⟩,⟨Z1137,Z4776,Z1137,Z1137⟩,⟨Z2015,Z5273,Z2015,Z2015⟩,⟨(R u113 Z2708 113),Z6032,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3829,(R Z7192 u92 92),Z477⟩,⟨Z1360,Z4925,Z1360,Z1360⟩,⟨(R u43 Z2217 43),(R (R Z5428 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2878 104),(R Z6240 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4132 u78 78),(R Z7388 u16 16),(R u45 Z633 45)⟩,⟨Z1572,Z5043,Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R (R Z5565 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6456 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),(R Z6560 u92 92),(R u65 Z27 65)⟩,⟨Z758,(R (R Z4200 u23 23) u87 87),(R Z7424 u92 92),Z758⟩,⟨(R u30 Z1636 30),(R (R Z5078 u78 78) u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5597,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z180,Z3495,(R (R Z6792 u64 64) u128 128),Z180⟩,⟨Z1001,Z4492,(R (R Z7814 u64 64) u128 128),Z1001⟩,⟨Z1879,(R Z5195 u84 84),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z5831,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3682,(R (R Z7015 u64 64) u128 128),(R Z351 u87 87)⟩,⟨Z1242,(R (R Z4820 u23 23) u87 87),Z1242,Z1242⟩,⟨(R u104 Z2086 104),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2764,Z6090,Z2764,Z2764⟩⟩,⟨⟨(R u43 Z516 43),Z3875,(R Z7294 u16 16),(R u43 Z516 43)⟩,⟨(R Z1411 u92 92),Z4957,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2239 107),Z5491,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2975,(R (R (R Z6291 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,Z6674,(R u1 Z44 1)⟩,⟨Z823,(R Z4275 u84 84),(R (R Z7488 u64 64) u128 128),Z823⟩,⟨Z1731,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1731,Z1731⟩,⟨(R u104 Z2479 104),Z5649,(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3548,(R (R Z6868 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1091 u87 87),Z4620,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1939,Z5218,Z1939,Z1939⟩,⟨Z2636,Z5962,Z2636,Z2636⟩⟩,⟨⟨(R u104 Z386 104),Z3735,(R Z7065 u16 16),(R u104 Z386 104)⟩,⟨(R u93 Z1287 93),Z4848,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2102,(R Z5360 u84 84),Z2102,Z2102⟩,⟨Z2804,Z6152,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z557 107),(R Z3988 u84 84),(R Z7325 u16 16),(R u107 Z557 107)⟩,⟨Z1429,(R (R Z4976 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2271 107),(R (R Z5517 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3011 43),Z6336,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,(R (R Z6710 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z905,(R (R Z4370 u23 23) u87 87),(R (R Z7617 u64 64) u128 128),Z905⟩,⟨Z1779,(R Z5133 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2513 113),Z5690,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z270,Z3606,(R Z6919 u16 16),Z270⟩,⟨(R u30 Z1112 30),Z4743,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u104 Z1981 104),Z5244,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2671,Z6002,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R (R Z7171 u64 64) u128 128),(R u1 Z420 1)⟩,⟨(R u30 Z1324 30),(R Z4911 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2199,(R Z5407 u84 84),Z2199,Z2199⟩,⟨Z2853,Z6204,Z2853,Z2853⟩⟩,⟨⟨Z609,Z4063,(R (R Z7357 u16 16) u92 92),Z609⟩,⟨(R (R u93 Z1516 93) u94 94),Z5015,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z5546 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),(R (R Z6398 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3437,(R (R Z6763 u64 64) u128 128),Z146⟩,⟨Z982,(R (R Z4400 u23 23) u87 87),(R (R Z7684 u64 64) u128 128),Z982⟩,⟨Z1841,(R Z5166 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z5767,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3644,Z6943,Z302⟩,⟨(R Z1145 u94 94),(R Z4790 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2021 u40 40),Z5284,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u113 Z2718 113),(R Z6040 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z484,Z3835,(R (R Z7226 u64 64) u128 128),Z484⟩,⟨Z1366,Z4931,Z1366,Z1366⟩,⟨(R u43 Z2222 43),Z5438,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R (R Z6253 u16 16) u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7392 u16 16),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1591,Z5050,Z1591,Z1591⟩,⟨(R u109 Z2327 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),Z6478,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37432 ok37432)
